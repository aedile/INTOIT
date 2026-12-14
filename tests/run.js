#!/usr/bin/env node
/* Checks every level's reference solutions against the game's checker.
 * With LEAN=/path/to/lean it also checks them (and the must-fail cases) against real Lean 4:
 *   LEAN=~/.elan/bin/lean node tests/run.js */
const fs = require('fs'), os = require('os'), path = require('path'), cp = require('child_process');
const Lean = require('../js/lean.js');
const { REALMS } = require('../js/levels.js');

const cases = [];
for (const r of REALMS) for (const l of r.levels) {
  for (const s of [l.sol].concat(l.alts || [])) cases.push({ id: l.id, stmt: l.stmt, script: s, ok: true, banned: l.banned });
}
// Scripts that must NOT be accepted (by the game or by Lean).
const bad = [
  ['(x : Nat) : 0 + x = x', 'rfl'],
  ['(x : Nat) : x * 1 = x', 'rfl'],
  ['(P Q : Prop) (hp : P) : Q', 'exact hp'],
  ['(P Q : Prop) (hp : P) (hq : Q) : P ∧ Q', 'constructor\n· exact hp'],
  ['(P Q : Prop) (hp : P) (hq : Q) : P ∧ Q', 'constructor\n· exact hp\n· exact hq\nrfl'],
  ['(P Q : Prop) (hp : P) : P ∨ Q', 'right\nexact hp'],
  ['(P Q : Prop) (h : P ∨ Q) : Q ∨ P', 'cases h with\n| inl hp => right; exact hp'],
  ['(x y : Nat) (h : x = y) : x + 0 = y', 'rw [h]'],
  ['(a b : Nat) : a + 1 + b = a + b + 1', 'induction b with\n| zero => rfl\n| succ k ih => rw [← Nat.add_assoc, ih]'],
  ['(a b : Nat) : a + b = b + a', 'induction b with\n| zero => rw [Nat.zero_add]\n| succ k ih => rw [← Nat.add_assoc, ih, Nat.add_right_comm]'],
  ['(P : Prop) : ¬¬P → P', 'intro h\nexact h'],
  ['(P : Prop) : P → P', 'intro h\nexact P'],
  ['(x y : Nat) (h : x = y) : y + 1 = 3', 'rw [h]'],
  [': ∃ n : Nat, n + 2 = 5', 'exists 4'],
  ['(P Q : Prop) (hpq : P → Q) : Q', 'apply hpq'],
  ['(n : Nat) : 0 + n = n', 'induction n with\n| zero => rfl\n| succ k ih => rfl'],
  ['(P Q : Prop) (h : P ∧ Q) : Q', 'exact h.1'],
  ['(P : Prop) (h : P) : P', 'exact h\nexact h'],
  ['(P : Prop) (h : P) : P', '  exact h\n exact h'],
  ['(P Q R : Prop) : P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R)', 'intro ⟨hp, hq | hr⟩\n· exact Or.inl ⟨hp, hq⟩\n· exact Or.inr ⟨hp, hr⟩'],
  ['(a b : Nat) : a + b + 0 = b + a', 'rw [Nat.add_comm a b]'],
  ['(P Q : Prop) (hp : P) (hnq : ¬Q) : Q', 'contradiction'],
  ['(n : Nat) : n + 0 = n', 'simp', 'game-only'], // real Lean accepts; the game seals automation on purpose
  ['(P Q R : Prop) : P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R)', 'intro ⟨hp, (hq | hr)⟩\n· exact Or.inl ⟨hp, hq⟩\n· exact Or.inr ⟨hp, hr⟩'],
  ['(n : Nat) : n + 0 = n', 'sorry'],
  ['(P Q : Prop) (h : P ∧ Q) : P', 'cases h with\n| inl a => exact a'],
  ['(P Q : Prop) (h : P → Q) : Q', 'exact h'],
  ['(a b : Nat) : a + b = b + a', 'rw [add_comm]'],
];
for (const [stmt, script, gameOnly] of bad) cases.push({ id: 'bad', stmt, script, ok: false, gameOnly });
// Extra scripts that must be accepted.
const good = [
  ['(a b c : Nat) : a + b + c = a + (b + c)', 'induction c with\n| zero => rfl\n| succ k ih => rw [Nat.add_succ, Nat.add_succ, Nat.add_succ, ih]'],
  ['(a b c : Nat) : a + b + c = c + (b + a)', 'rw [Nat.add_comm]\nrw [Nat.add_comm a]'],
  ['(h : 2 = 3) : False', 'contradiction'],
  ['(a b : Nat) (h : a = b) : b = a', 'rw [h]'],
  ['(a b : Nat) (h : a = b) : b = a', 'exact h.symm'],
  ['(x : Nat) : x + 2 = x + 1 + 1', 'rfl'],
  ['(P Q : Prop) (h : P → Q) (hp : P) : Q', 'apply h\nassumption'],
  ['(P Q : Prop) (hp : P) (hq : Q) : P ∧ Q', 'have h : P ∧ Q := ⟨hp, hq⟩\nexact h'],
  ['(P Q : Prop) (hp : P) (hq : Q) : Q ∧ P', 'have h : Q ∧ P := by\n  constructor\n  · exact hq\n  · exact hp\nexact h'],
  ['(P Q : Prop) (h : P ↔ Q) (hq : Q) : P', 'exact h.mpr hq'],
  ['(P Q : Prop) (h : P ↔ Q) (hq : Q) : P', 'apply h.2\nexact hq'],
  ['(x y : Nat) (h : x = y) (h2 : x + 1 = 5) : y + 1 = 5', 'rw [h] at h2\nexact h2'],
  ['(P : Nat → Prop) (h : ∀ x, P x) : P 3 ∧ P 4', 'exact ⟨h 3, h 4⟩'],
  ['(n : Nat) : 2 * n = n + n', 'rw [Nat.two_mul]'],
  ['(n : Nat) : 0 + n = n', 'induction n with\n| zero => rfl\n| succ n ih => rw [← Nat.add_assoc, ih]'],
  ['(P Q : Prop) : P ∨ Q → Q ∨ P', 'intro h\nrcases h with hp | hq\n· exact Or.inr hp\n· exact Or.inl hq'],
  ['(P : Prop) (hp : P) : P ∧ True', 'constructor\n· exact hp\n· trivial'],
  ['(n : Nat) : n = 0 ∨ ∃ k, n = k + 1', 'cases n with\n| zero =>\n  left\n  rfl\n| succ k =>\n  right\n  exists k'],
];
for (const [stmt, script] of good) cases.push({ id: 'good', stmt, script, ok: true });

let fails = 0;
for (const c of cases) {
  const res = Lean.run(Lean.parseStatement(c.stmt), c.script, { banned: c.banned });
  if (res.solved !== c.ok) {
    fails++;
    console.log(`GAME MISMATCH [${c.id}] expected ${c.ok ? 'solved' : 'rejected'}\n  ${c.stmt}\n${c.script.replace(/^/gm, '    ')}\n  errors: ${JSON.stringify(res.errors)} goals: ${res.goals.length}`);
  }
}
console.log(`game checker: ${cases.length - fails}/${cases.length} cases behave as expected`);

if (process.env.LEAN) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'intoit-'));
  let n = 0;
  cases.forEach((c, i) => {
    if (c.gameOnly) { n++; return; }
    const f = path.join(dir, `c${i}.lean`);
    fs.writeFileSync(f, `example ${c.stmt} := by\n${c.script.replace(/^/gm, '  ')}\n`);
    let ok = true, out = '';
    try { out = cp.execFileSync(process.env.LEAN, [f], { encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] }); }
    catch (e) { ok = false; out = (e.stdout || '') + (e.stderr || ''); }
    if (/error|sorry/.test(out)) ok = false;
    if (ok !== c.ok) { fails++; console.log(`REAL LEAN MISMATCH [${c.id}] Lean ${ok ? 'accepts' : 'rejects'}:\n  ${c.stmt}\n${c.script.replace(/^/gm, '    ')}\n${out}`); }
    else n++;
  });
  console.log(`real Lean: ${n}/${cases.length} cases agree`);
}
process.exit(fails ? 1 : 0);
