/* INTOIT mini-Lean: a small checker for a teaching fragment of Lean 4 tactic proofs.
 * It is NOT Lean. It accepts a subset of real Lean 4 syntax (propositional logic,
 * Nat arithmetic, ∀/∃ over Nat) and aims to behave like Lean on that subset.
 * Works in the browser (window.Lean) and in Node (module.exports). */
(function (root) {
'use strict';

class LeanError extends Error {
  constructor(msg, line) { super(msg); this.line = line; }
}
const fail = (msg, line) => { throw new LeanError(msg, line); };

/* ───────────────────────── Lexer ───────────────────────── */
const SYMS = ['<;>', '<->', '->', '<-', ':=', '=>', '/\\', '\\/', '↔', '→', '←', '∧', '∨', '¬', '⟨', '⟩',
  '(', ')', '[', ']', ',', ':', '|', '·', '.', '+', '*', '=', '∀', '∃', 'λ', '≠', '↦', '⊢'];
const ALIAS = { '<->': '↔', '->': '→', '<-': '←', '/\\': '∧', '\\/': '∨', '↦': '=>' };
const ID_RE = /^[A-Za-z_α-κμ-ωℕ][A-Za-z0-9_'!?₀-₉]*(\.[A-Za-z0-9_][A-Za-z0-9_']*)*/;
const KW = new Set(['with', 'at', 'by', 'fun', 'from', 'using', 'generalizing', 'then', 'else']);

function lex(src) {
  const toks = [];
  const lines = src.replace(/\/-[\s\S]*?-\//g, m => m.replace(/[^\n]/g, ' ')).split('\n');
  let semi = false;
  lines.forEach((text, line) => {
    const c = text.indexOf('--');
    if (c >= 0) text = text.slice(0, c);
    let i = 0, first = true;
    while (i < text.length) {
      const ch = text[i];
      if (ch === ' ' || ch === '\t' || ch === '\r') { i++; continue; }
      if (ch === ';') { semi = true; i++; continue; }
      const rest = text.slice(i);
      let tok = null;
      const sym = SYMS.find(s => rest.startsWith(s));
      const idm = ID_RE.exec(rest);
      const numm = /^\d+/.exec(rest);
      if (sym && sym !== '.') tok = { t: 'sym', v: ALIAS[sym] || sym, len: sym.length };
      else if (idm) tok = { t: 'id', v: idm[0] === 'ℕ' ? 'Nat' : idm[0], len: idm[0].length };
      else if (numm) tok = { t: 'num', v: parseInt(numm[0], 10), len: numm[0].length };
      else if (sym) tok = { t: 'sym', v: sym, len: 1 };
      else fail(`unexpected character '${ch}'`, line);
      tok.line = line; tok.col = i; tok.first = first; tok.semi = semi;
      first = false; semi = false;
      toks.push(tok);
      i += tok.len;
    }
  });
  return toks;
}

/* ───────────────────────── Parser ───────────────────────── */
const OPS = { '↔': [20, 21], '→': [25, 25], '∨': [30, 30], '∧': [35, 35], '=': [50, 51], '≠': [50, 51], '+': [65, 66], '*': [70, 71] };
const NOARG = new Set(['rfl', 'constructor', 'left', 'right', 'contradiction', 'exfalso', 'assumption', 'trivial',
  'symm', 'sorry', 'done', 'skip']);
const AUTOMATION = new Set(['simp', 'simp_all', 'omega', 'decide', 'tauto', 'aesop', 'linarith', 'nlinarith', 'norm_num',
  'ring', 'grind', 'exact?', 'apply?', 'rw?', 'positivity', 'itauto', 'bv_decide', 'dsimp', 'simp?', 'ring_nf']);

class Parser {
  constructor(toks) { this.toks = toks; this.i = 0; this.end = toks.length; }
  pk() { return this.i < this.end ? this.toks[this.i] : null; }
  lastLine() { return this.toks[Math.max(0, this.i - 1)].line; }
  is(v) { const t = this.pk(); return !!t && t.v === v && (t.t === 'sym' || t.t === 'id'); }
  eat(v) { if (this.is(v)) { this.i++; return true; } return false; }
  expect(v, ctx) {
    if (!this.eat(v)) {
      const t = this.pk();
      fail(`expected '${v}'${ctx ? ' ' + ctx : ''}${t ? `, found '${t.v}'` : ''}`, t ? t.line : this.lastLine());
    }
  }
  ident(what) {
    const t = this.pk();
    if (!t || t.t !== 'id' || KW.has(t.v)) fail(`expected ${what || 'a name'}${t ? `, found '${t.v}'` : ''}`, t ? t.line : this.lastLine());
    this.i++;
    return t.v;
  }

  /* terms */
  term(minP = 0) {
    let lhs = this.prefix();
    for (;;) {
      const t = this.pk();
      if (!t || t.t !== 'sym') break;
      const op = OPS[t.v];
      if (!op || op[0] < minP) break;
      this.i++;
      const rhs = this.term(op[1]);
      lhs = { k: 'bin', op: t.v, a: lhs, b: rhs, line: t.line };
    }
    return lhs;
  }
  prefix() {
    const t = this.pk();
    if (!t) fail('expected a term here', this.lastLine());
    if (t.v === '¬' && t.t === 'sym') { this.i++; return { k: 'not', a: this.term(40), line: t.line }; }
    if ((t.t === 'id' && t.v === 'fun') || (t.t === 'sym' && t.v === 'λ')) {
      this.i++;
      const xs = [];
      while (this.pk() && !this.is('=>')) {
        if (this.eat('(')) {
          while (!this.is(':') && !this.is(')')) xs.push(this.ident('a binder name'));
          if (this.eat(':')) this.term(0);
          this.expect(')');
        } else if (this.is('⟨')) xs.push(this.patAtom());
        else xs.push(this.ident('a binder name'));
      }
      this.expect('=>', 'after the binders of `fun`');
      if (!xs.length) fail('`fun` needs at least one binder, e.g. `fun h => h`', t.line);
      return { k: 'lam', xs, body: this.term(0), line: t.line };
    }
    if (t.t === 'sym' && (t.v === '∀' || t.v === '∃')) {
      this.i++;
      const xs = [];
      const ty = () => {
        const n = this.ident('a type');
        if (n !== 'Nat') fail(`this realm only quantifies over Nat, not '${n}'`, t.line);
      };
      while (this.pk() && !this.is(',')) {
        if (this.eat('(')) {
          while (!this.is(':')) xs.push(this.ident('a variable name'));
          this.expect(':'); ty(); this.expect(')');
        } else if (this.eat(':')) ty();
        else xs.push(this.ident('a variable name'));
      }
      this.expect(',', `after the variables of ${t.v}`);
      if (!xs.length) fail(`${t.v} needs a variable name`, t.line);
      let body = this.term(0);
      for (let j = xs.length - 1; j >= 0; j--) body = { k: t.v === '∀' ? 'all' : 'ex', n: xs[j], body, line: t.line };
      return body;
    }
    const f = this.arg();
    const args = [];
    while (this.startsArg()) args.push(this.arg());
    return args.length ? { k: 'app', f, args, line: f.line } : f;
  }
  startsArg() {
    const t = this.pk();
    return !!t && ((t.t === 'id' && !KW.has(t.v)) || t.t === 'num' || (t.t === 'sym' && (t.v === '(' || t.v === '⟨')));
  }
  arg() {
    const t = this.pk();
    if (!t) fail('expected a term here', this.lastLine());
    let e;
    if (t.t === 'id' && !KW.has(t.v)) { this.i++; e = { k: 'id', n: t.v, line: t.line }; }
    else if (t.t === 'num') { this.i++; e = { k: 'num', v: t.v, line: t.line }; }
    else if (t.t === 'sym' && t.v === '(') {
      this.i++; e = this.term(0);
      if (this.eat(':')) this.term(0);
      this.expect(')', 'to close the parenthesis');
      e = Object.assign({}, e, { paren: true });
    } else if (t.t === 'sym' && t.v === '⟨') {
      this.i++;
      const xs = [];
      if (!this.is('⟩')) { do xs.push(this.term(0)); while (this.eat(',')); }
      this.expect('⟩', 'to close the anonymous constructor');
      e = { k: 'anon', xs, line: t.line };
    } else fail(`unexpected '${t.v}' — expected a term`, t.line);
    while (this.is('.') && this.toks[this.i + 1] && this.i + 1 < this.end &&
           (this.toks[this.i + 1].t === 'id' || this.toks[this.i + 1].t === 'num')) {
      this.i++;
      e = { k: 'proj', e, f: String(this.toks[this.i++].v), line: t.line };
    }
    return e;
  }

  /* rcases patterns */
  pat() {
    const xs = [this.patAtom()];
    while (this.eat('|')) xs.push(this.patAtom());
    return xs.length > 1 ? { k: 'alt', xs } : xs[0];
  }
  patAtom(noAlt) {
    const t = this.pk();
    if (!t) fail('expected a pattern (a name, or ⟨a, b⟩)', this.lastLine());
    if (t.t === 'id' && !KW.has(t.v)) { this.i++; return { k: 'name', n: t.v === '_' ? null : t.v }; }
    if (this.eat('⟨')) {
      const xs = [];
      if (!this.is('⟩')) { do xs.push(noAlt ? this.patAtom(true) : this.pat()); while (this.eat(',')); }
      if (noAlt && this.is('|')) fail("`intro ⟨…⟩` cannot split an ∨ with '|'. Introduce it with a name, then use `rcases h with a | b` or `cases h with`.", t.line);
      this.expect('⟩', 'to close the pattern');
      return { k: 'tuple', xs };
    }
    if (this.eat('(')) { const p = noAlt ? this.patAtom(true) : this.pat(); this.expect(')'); return p; }
    fail(`unexpected '${t.v}' in pattern`, t.line);
  }

  /* tactic blocks */
  seq(limit) {
    const C = this.toks[this.i].col;
    const tacs = [];
    while (this.i < limit) {
      const tok = this.toks[this.i];
      if (tacs.length && !((tok.first && tok.col === C) || tok.semi)) break;
      let e = this.i + 1;
      while (e < limit) {
        const u = this.toks[e];
        if (u.semi && u.line === tok.line) break;
        if (u.first && u.col <= C && !(u.v === '|' && u.col >= C)) break;
        e++;
      }
      const saved = this.end;
      this.end = e;
      const tac = this.tactic();
      if (this.i < e && this.toks[this.i].v !== '|') {
        const u = this.toks[this.i];
        fail(`unexpected '${u.v}' after the '${tac.tac}' tactic`, u.line);
      }
      this.end = saved;
      tacs.push(tac);
    }
    return tacs;
  }
  block() {
    if (!this.pk() || this.is('|')) return [];
    return this.seq(this.end);
  }
  tactic() {
    const t0 = this.toks[this.i];
    const line = t0.line;
    const mk = o => Object.assign(o, { line, endLine: this.lastLine() });
    if (t0.t === 'sym' && (t0.v === '·' || t0.v === '.')) { this.i++; return mk({ tac: 'bullet', block: this.block() }); }
    if (t0.t !== 'id') fail(`expected a tactic, found '${t0.v}'`, line);
    this.i++;
    const name = t0.v;
    if (NOARG.has(name)) return mk({ tac: name });
    if (AUTOMATION.has(name)) { this.i = this.end; return mk({ tac: 'auto', name }); }
    switch (name) {
      case 'exact': case 'apply': case 'refine': case 'show': case 'specialize':
        return mk({ tac: name === 'refine' ? 'exact' : name, term: this.term(0) });
      case 'intro': case 'rintro': case 'intros': {
        const xs = [];
        while (this.pk()) {
          if (this.is('⟨')) xs.push(this.patAtom(true));
          else { const n = this.ident('a name to introduce'); xs.push({ k: 'name', n: n === '_' ? null : n }); }
        }
        return mk({ tac: 'intro', xs });
      }
      case 'rw': case 'rewrite': case 'rwa': {
        this.expect('[', '— write `rw [h]` with square brackets');
        const rules = [];
        if (!this.is(']')) {
          do {
            const symm = this.eat('←');
            rules.push({ symm, term: this.term(0) });
          } while (this.eat(','));
        }
        this.expect(']', 'to close the rewrite list');
        let at = null;
        if (this.eat('at')) at = this.ident('a hypothesis name');
        return mk({ tac: 'rw', rules, at });
      }
      case 'cases': case 'induction': {
        const target = this.ident(name === 'cases' ? 'a hypothesis or variable' : 'a Nat variable');
        let alts = null;
        if (this.eat('with')) {
          alts = [];
          while (this.is('|')) {
            const aline = this.pk().line;
            this.i++;
            const ctor = this.ident('a case name like `zero` or `inl`');
            const names = [];
            while (this.pk() && !this.is('=>')) { const n = this.ident('a name'); names.push(n === '_' ? null : n); }
            this.expect('=>', `after the case '${ctor}'`);
            alts.push({ ctor, names, block: this.block(), line: aline });
          }
        }
        return mk({ tac: name, target, alts });
      }
      case "cases'": case "induction'": case 'rcases\'':
        fail(`${name} is Mathlib syntax. In core Lean 4 write:  ${name.slice(0, -1)} x with  and then one line per case, e.g.  | zero => ...`, line);
      // falls through
      case 'rcases': {
        const target = this.ident('a hypothesis name');
        this.expect('with', '— e.g. `rcases h with ⟨a, b⟩`');
        return mk({ tac: 'rcases', target, pat: this.pat() });
      }
      case 'obtain': {
        const pat = this.pat();
        this.expect(':=', '— e.g. `obtain ⟨a, b⟩ := h`');
        return mk({ tac: 'obtain', pat, term: this.term(0) });
      }
      case 'exists': case 'existsi': {
        const xs = [];
        do xs.push(this.term(0)); while (this.eat(','));
        return mk({ tac: 'exists', xs });
      }
      case 'use':
        fail('`use` is a Mathlib tactic. In core Lean 4, write `exists 2` (or `exact ⟨2, proof⟩`).', line);
      // falls through
      case 'by_cases': {
        const h = this.ident('a name, e.g. `by_cases h : P`');
        this.expect(':', '— e.g. `by_cases h : P`');
        return mk({ tac: 'by_cases', h, prop: this.term(0) });
      }
      case 'have': {
        let h = 'this', type = null;
        if (this.pk() && this.pk().t === 'id' && !this.is(':=')) h = this.ident();
        if (this.eat(':')) type = this.term(0);
        this.expect(':=', '— e.g. `have h : P := proof`');
        if (this.eat('by')) {
          if (!type) fail('`have h := by …` needs a type: `have h : P := by …`', line);
          return mk({ tac: 'have', h, type, block: this.block() });
        }
        return mk({ tac: 'have', h, type, term: this.term(0) });
      }
      case 'by':
        fail('`by` already opens the proof above — just write tactics here.', line);
      // falls through
      default:
        fail(`unknown tactic '${name}'`, line);
    }
  }
}

/* ───────────────────────── Core terms ───────────────────────── */
const V = n => ({ t: 'var', n });
const Num = v => ({ t: 'num', v });
const Succ = a => ({ t: 'succ', a });
const Add = (a, b) => ({ t: 'add', a, b });
const Mul = (a, b) => ({ t: 'mul', a, b });
const Imp = (a, b) => ({ t: 'imp', a, b });
const Not = a => ({ t: 'not', a });
const Eq = (a, b) => ({ t: 'eq', a, b });
const FALSE = { t: 'false' }, TRUE = { t: 'true' };
const BINDER = e => e.t === 'all' || e.t === 'ex';

let MV = { n: 0, val: new Map() };
const newMv = () => ({ t: 'mv', id: ++MV.n });
const saveMv = () => new Map(MV.val);
const restoreMv = m => { MV.val = m; };
let fresh = 0;

function mapKids(e, f) {
  const o = Object.assign({}, e);
  if (e.a && typeof e.a === 'object') o.a = f(e.a);
  if (e.b && typeof e.b === 'object') o.b = f(e.b);
  return o;
}
function hasFv(e, name) {
  if (e.t === 'var') return e.n === name;
  if (BINDER(e)) return e.n !== name && hasFv(e.b, name);
  return (e.a && typeof e.a === 'object' && hasFv(e.a, name)) || (e.b && typeof e.b === 'object' && hasFv(e.b, name)) || false;
}
function subst(e, name, r) {
  if (e.t === 'var') return e.n === name ? r : e;
  if (BINDER(e)) {
    if (e.n === name) return e;
    if (hasFv(r, e.n)) {
      let nn = e.n;
      do nn += "'"; while (hasFv(r, nn) || hasFv(e.b, nn));
      return Object.assign({}, e, { n: nn, b: subst(subst(e.b, e.n, V(nn)), name, r) });
    }
    return Object.assign({}, e, { b: subst(e.b, name, r) });
  }
  return mapKids(e, k => subst(k, name, r));
}
function inst(e) {
  if (e.t === 'mv') return MV.val.has(e.id) ? inst(MV.val.get(e.id)) : e;
  return mapKids(e, inst);
}
function hasMv(e) {
  if (e.t === 'mv') return true;
  return (e.a && typeof e.a === 'object' && hasMv(e.a)) || (e.b && typeof e.b === 'object' && hasMv(e.b)) || false;
}
const deref = e => { while (e.t === 'mv' && MV.val.has(e.id)) e = MV.val.get(e.id); return e; };

/* Nat normal form — mirrors how Lean unfolds + and * (recursion on the SECOND argument). */
function mkSucc(x, k) {
  if (k === 0) return x;
  if (x.t === 'num') return Num(x.v + k);
  let r = x;
  for (let i = 0; i < k; i++) r = Succ(r);
  return r;
}
function peel(y) { // y in normal form → [number of succs, base or null for zero]
  if (y.t === 'num') return [y.v, null];
  let k = 0;
  while (y.t === 'succ') { k++; y = y.a; }
  if (y.t === 'num') return [k + y.v, null];
  return [k, y];
}
function nf(e) {
  e = deref(e);
  switch (e.t) {
    case 'succ': return mkSucc(nf(e.a), 1);
    case 'add': {
      const [k, base] = peel(nf(e.b));
      const x = nf(e.a);
      return base ? mkSucc(Add(x, base), k) : mkSucc(x, k);
    }
    case 'mul': {
      const [k, base] = peel(nf(e.b));
      const x = nf(e.a);
      if (k > 2000) fail('numbers too large for this realm');
      let r = base ? Mul(x, base) : Num(0);
      for (let i = 0; i < k; i++) r = nf(Add(r, x));
      return r;
    }
    default: return e;
  }
}
function evalClosed(e) {
  e = deref(e);
  switch (e.t) {
    case 'num': return e.v;
    case 'succ': { const a = evalClosed(e.a); return a === null ? null : a + 1; }
    case 'add': { const a = evalClosed(e.a), b = evalClosed(e.b); return a === null || b === null ? null : a + b; }
    case 'mul': { const a = evalClosed(e.a), b = evalClosed(e.b); return a === null || b === null ? null : a * b; }
    default: return null;
  }
}
function pred(e) {
  if (e.t === 'num' && e.v >= 1) return Num(e.v - 1);
  if (e.t === 'add') {
    const b = deref(e.b);
    if (b.t === 'num' && b.v >= 1) return b.v === 1 ? e.a : Add(e.a, Num(b.v - 1));
  }
  return null;
}
/* Syntactic equality (up to succ/+1 and, when lit, closed arithmetic); assigns metavariables. */
function sEq(a, b, lit) {
  a = deref(a); b = deref(b);
  if (a.t === 'mv') { if (b.t === 'mv' && a.id === b.id) return true; MV.val.set(a.id, b); return true; }
  if (b.t === 'mv') { MV.val.set(b.id, a); return true; }
  if (lit) {
    const x = evalClosed(a), y = evalClosed(b);
    if (x !== null && y !== null) return x === y;
  }
  if (a.t === 'succ' && b.t !== 'succ') { const p = pred(b); return p ? sEq(a.a, p, lit) : false; }
  if (b.t === 'succ' && a.t !== 'succ') { const p = pred(a); return p ? sEq(p, b.a, lit) : false; }
  if (a.t !== b.t) return false;
  switch (a.t) {
    case 'var': return a.n === b.n;
    case 'num': return a.v === b.v;
    case 'succ': return sEq(a.a, b.a, lit);
    default: return sEq(a.a, b.a, lit) && sEq(a.b, b.b, lit);
  }
}
const natDefEq = (a, b) => sEq(nf(a), nf(b), true);
const natSynEq = (a, b) => sEq(a, b, true);

function pEq(a, b, natEq) {
  if (a.t === 'not' && b.t === 'imp') return b.b.t === 'false' && pEq(a.a, b.a, natEq);
  if (a.t === 'imp' && b.t === 'not') return a.b.t === 'false' && pEq(a.a, b.a, natEq);
  if (a.t !== b.t) return false;
  switch (a.t) {
    case 'pv': return a.n === b.n;
    case 'papp': return a.n === b.n && natEq(a.a, b.a);
    case 'true': case 'false': return true;
    case 'eq': return natEq(a.a, b.a) && natEq(a.b, b.b);
    case 'not': return pEq(a.a, b.a, natEq);
    case 'all': case 'ex': {
      const z = V('§' + (++fresh));
      return pEq(subst(a.b, a.n, z), subst(b.b, b.n, z), natEq);
    }
    default: return pEq(a.a, b.a, natEq) && pEq(a.b, b.b, natEq);
  }
}
const defEq = (a, b) => pEq(a, b, natDefEq);
function tryDefEq(a, b) {
  const s = saveMv();
  if (defEq(a, b)) return true;
  restoreMv(s);
  return false;
}
const whnf = e => (e.t === 'not' ? Imp(e.a, FALSE) : e);

/* ───────────────────────── Pretty printer ───────────────────────── */
function pp(e, p = 0) {
  const par = (s, q) => (p > q ? '(' + s + ')' : s);
  switch (e.t) {
    case 'var': return e.n;
    case 'num': return String(e.v);
    case 'mv': return MV.val.has(e.id) ? pp(deref(e), p) : '?' + e.id;
    case 'succ': return (e.a.t === 'var' || e.a.t === 'num' ? pp(e.a) : '(' + pp(e.a) + ')') + '.succ';
    case 'add': return par(pp(e.a, 65) + ' + ' + pp(e.b, 66), 65);
    case 'mul': return par(pp(e.a, 70) + ' * ' + pp(e.b, 71), 70);
    case 'pv': return e.n;
    case 'papp': return par(e.n + ' ' + pp(e.a, 1024), 1023);
    case 'true': return 'True';
    case 'false': return 'False';
    case 'not':
      if (e.a.t === 'eq') return par(pp(e.a.a, 51) + ' ≠ ' + pp(e.a.b, 51), 50);
      return par('¬' + pp(e.a, 40), 40);
    case 'eq': return par(pp(e.a, 51) + ' = ' + pp(e.b, 51), 50);
    case 'and': return par(pp(e.a, 36) + ' ∧ ' + pp(e.b, 35), 35);
    case 'or': return par(pp(e.a, 31) + ' ∨ ' + pp(e.b, 30), 30);
    case 'imp': return par(pp(e.a, 26) + ' → ' + (BINDER(e.b) ? pp(e.b, 0) : pp(e.b, 25)), 25);
    case 'iff': return par(pp(e.a, 21) + ' ↔ ' + pp(e.b, 21), 20);
    case 'all': {
      const ns = [e.n]; let b = e.b;
      while (b.t === 'all') { ns.push(b.n); b = b.b; }
      return par(`∀ (${ns.join(' ')} : Nat), ` + pp(b, 0), 0);
    }
    case 'ex': {
      const ns = [e.n]; let b = e.b;
      while (b.t === 'ex') { ns.push(b.n); b = b.b; }
      return par(`∃ ${ns.join(' ')}, ` + pp(b, 0), 0);
    }
  }
  return '?';
}

/* ───────────────────────── Goals & contexts ───────────────────────── */
const lookup = (g, name) => { for (let i = g.hyps.length - 1; i >= 0; i--) if (g.hyps[i].n === name) return g.hyps[i]; return null; };
function shadow(g, name) {
  const old = lookup(g, name);
  if (!old) return g;
  const dead = name + '✝';
  let hyps = g.hyps.map(h => (h === old ? Object.assign({}, h, { n: dead }) : h));
  let target = g.target;
  if (old.k === 'nat') {
    hyps = hyps.map(h => (h.k === 'hyp' ? Object.assign({}, h, { ty: subst(h.ty, name, V(dead)) }) : h));
    target = subst(target, name, V(dead));
  }
  return Object.assign({}, g, { hyps, target });
}
function addHyp(g, name, ty) {
  name = name || 'a✝';
  g = shadow(g, name);
  return Object.assign({}, g, { hyps: g.hyps.concat([{ n: name, k: 'hyp', ty }]) });
}
function addNat(g, name) {
  g = shadow(g, name);
  return Object.assign({}, g, { hyps: g.hyps.concat([{ n: name, k: 'nat' }]) });
}
const dropHyp = (g, h) => Object.assign({}, g, { hyps: g.hyps.filter(x => x !== h) });
const withTarget = (g, target, tag) => Object.assign({}, g, { target, tag: tag === undefined ? g.tag : tag });

/* ───────────────────────── Library ───────────────────────── */
const LEMMA_SRC = {
  'Nat.add_zero': '∀ n, n + 0 = n',
  'Nat.zero_add': '∀ n, 0 + n = n',
  'Nat.add_succ': '∀ n m, n + succ m = succ (n + m)',
  'Nat.succ_add': '∀ n m, succ n + m = succ (n + m)',
  'Nat.add_one': '∀ n, n + 1 = succ n',
  'Nat.succ_eq_add_one': '∀ n, succ n = n + 1',
  'Nat.add_comm': '∀ n m, n + m = m + n',
  'Nat.add_assoc': '∀ n m k, n + m + k = n + (m + k)',
  'Nat.add_left_comm': '∀ n m k, n + (m + k) = m + (n + k)',
  'Nat.add_right_comm': '∀ n m k, n + m + k = n + k + m',
  'Nat.mul_zero': '∀ n, n * 0 = 0',
  'Nat.zero_mul': '∀ n, 0 * n = 0',
  'Nat.mul_one': '∀ n, n * 1 = n',
  'Nat.one_mul': '∀ n, 1 * n = n',
  'Nat.mul_succ': '∀ n m, n * succ m = n * m + n',
  'Nat.succ_mul': '∀ n m, succ n * m = n * m + m',
  'Nat.mul_comm': '∀ n m, n * m = m * n',
  'Nat.mul_assoc': '∀ n m k, n * m * k = n * (m * k)',
  'Nat.mul_add': '∀ n m k, n * (m + k) = n * m + n * k',
  'Nat.left_distrib': '∀ n m k, n * (m + k) = n * m + n * k',
  'Nat.add_mul': '∀ n m k, (n + m) * k = n * k + m * k',
  'Nat.right_distrib': '∀ n m k, (n + m) * k = n * k + m * k',
  'Nat.two_mul': '∀ n, 2 * n = n + n',
  'Nat.mul_two': '∀ n, n * 2 = n + n',
};
const LEMMAS = {};
const EMPTY = { hyps: [], target: TRUE };
const SPECIAL = new Set(['rfl', 'trivial', 'True.intro', 'Iff.rfl', 'Or.inl', 'Or.inr', 'And.intro', 'Iff.intro',
  'Exists.intro', 'False.elim', 'absurd', 'Eq.symm', 'Eq.refl']);
let BANNED = new Set();

/* ───────────────────────── Elaboration ───────────────────────── */
function elabNat(s, g) {
  switch (s.k) {
    case 'num': return Num(s.v);
    case 'id': {
      if (s.n === '_') return newMv();
      if (s.n === 'Nat.zero') return Num(0);
      const h = lookup(g, s.n);
      if (h && h.k === 'nat') return V(s.n);
      if (s.n.endsWith('.succ')) return Succ(elabNat({ k: 'id', n: s.n.slice(0, -5), line: s.line }, g));
      if (h) fail(`'${s.n}' is not a natural number here`, s.line);
      fail(`unknown identifier '${s.n}'`, s.line);
    }
    // falls through
    case 'app':
      if (s.f.k === 'id' && (s.f.n === 'Nat.succ' || s.f.n === 'succ') && s.args.length === 1) return Succ(elabNat(s.args[0], g));
      break;
    case 'proj':
      if (s.f === 'succ') return Succ(elabNat(s.e, g));
      break;
    case 'bin':
      if (s.op === '+') return Add(elabNat(s.a, g), elabNat(s.b, g));
      if (s.op === '*') return Mul(elabNat(s.a, g), elabNat(s.b, g));
      break;
  }
  fail('expected a natural number expression here', s.line);
}
function elabProp(s, g) {
  switch (s.k) {
    case 'id': {
      if (s.n === 'True') return TRUE;
      if (s.n === 'False') return FALSE;
      const h = lookup(g, s.n);
      if (h && h.k === 'prop') return { t: 'pv', n: s.n };
      if (h) fail(`'${s.n}' is not a proposition`, s.line);
      fail(`unknown identifier '${s.n}'`, s.line);
    }
    // falls through
    case 'app': {
      const h = s.f.k === 'id' && lookup(g, s.f.n);
      if (h && h.k === 'pred' && s.args.length === 1) return { t: 'papp', n: s.f.n, a: elabNat(s.args[0], g) };
      break;
    }
    case 'not': return Not(elabProp(s.a, g));
    case 'bin': {
      const T = { '→': 'imp', '∧': 'and', '∨': 'or', '↔': 'iff' }[s.op];
      if (T) return { t: T, a: elabProp(s.a, g), b: elabProp(s.b, g) };
      if (s.op === '=') return Eq(elabNat(s.a, g), elabNat(s.b, g));
      if (s.op === '≠') return Not(Eq(elabNat(s.a, g), elabNat(s.b, g)));
      break;
    }
    case 'all': case 'ex': {
      const g2 = addNat(g, s.n);
      return { t: s.k, n: s.n, b: elabProp(s.body, g2) };
    }
  }
  fail('expected a proposition here', s.line);
}

const headName = s => (s.k === 'id' ? s.n : null);

function inferId(s, g) {
  const n = s.n;
  const h = lookup(g, n);
  if (h) {
    if (h.k === 'hyp') return h.ty;
    fail(`'${n}' is a ${h.k === 'nat' ? 'number' : 'proposition'}, not a proof. You need a hypothesis (a proof OF a proposition).`, s.line);
  }
  if (LEMMAS[n]) {
    if (BANNED.has(n)) fail(`'${n}' is sealed in this battle — it is the very thing you must prove!`, s.line);
    return LEMMAS[n];
  }
  if (SPECIAL.has(n)) fail(`cannot work out the type of '${n}' on its own here`, s.line);
  const dot = n.lastIndexOf('.');
  if (dot > 0) {
    const base = { k: 'id', n: n.slice(0, dot), line: s.line };
    if (lookup(g, base.n) || base.n.includes('.')) return inferProj(infer(base, g), n.slice(dot + 1), s.line);
  }
  if (LEMMAS['Nat.' + n]) fail(`unknown identifier '${n}' — in core Lean this lemma is called 'Nat.${n}'`, s.line);
  fail(`unknown identifier '${n}'`, s.line);
}
function inferProj(T, f, line) {
  if (T.t === 'and') {
    if (f === '1' || f === 'left') return T.a;
    if (f === '2' || f === 'right') return T.b;
  }
  if (T.t === 'iff') {
    if (f === '1' || f === 'mp') return Imp(T.a, T.b);
    if (f === '2' || f === 'mpr') return Imp(T.b, T.a);
    if (f === 'symm') return { t: 'iff', a: T.b, b: T.a };
  }
  if (T.t === 'eq' && f === 'symm') return Eq(T.b, T.a);
  fail(`'.${f}' does not make sense for a proof of\n  ${pp(T)}`, line);
}
function infer(s, g) {
  switch (s.k) {
    case 'id': return inferId(s, g);
    case 'proj': return inferProj(infer(s.e, g), s.f, s.line);
    case 'app': {
      const hn = headName(s.f);
      if (hn === 'And.intro' && s.args.length === 2) return { t: 'and', a: infer(s.args[0], g), b: infer(s.args[1], g) };
      if (hn === 'Eq.symm' && s.args.length === 1) return inferProj(infer(s.args[0], g), 'symm', s.line);
      let T = infer(s.f, g);
      for (const a of s.args) {
        T = whnf(T);
        if (T.t === 'imp') { check(a, T.a, g); T = T.b; }
        else if (T.t === 'all') T = subst(T.b, T.n, elabNat(a, g));
        else fail(`too many arguments: this is already a proof of\n  ${pp(T)}`, s.line);
      }
      return T;
    }
    case 'anon': fail('cannot infer what ⟨…⟩ should build here — use it with `exact` against a known goal', s.line);
    // falls through
    case 'lam': fail('cannot infer the type of this `fun` — use it with `exact` against a known goal', s.line);
  }
  fail('expected a proof term here', s.line);
}
function check(s, T, g) {
  const W = whnf(T);
  if (s.k === 'lam') {
    let cur = T;
    for (const x of s.xs) {
      const w = whnf(cur);
      if (typeof x !== 'string') fail('patterns in `fun` are not supported here — use `intro` + `obtain`', s.line);
      if (w.t === 'imp') { g = addHyp(g, x === '_' ? null : x, w.a); cur = w.b; }
      else if (w.t === 'all') { g = addNat(g, x); cur = subst(w.b, w.n, V(x)); }
      else fail(`\`fun ${x} => …\` builds a proof of an implication or ∀, but the goal is\n  ${pp(cur)}`, s.line);
    }
    return check(s.body, cur, g);
  }
  if (s.k === 'anon') {
    const xs = s.xs;
    const rest = () => (xs.length > 2 ? { k: 'anon', xs: xs.slice(1), line: s.line } : xs[1]);
    if (W.t === 'true' && xs.length === 0) return;
    if (xs.length < 2) fail(`⟨…⟩ needs two components to prove\n  ${pp(T)}`, s.line);
    if (W.t === 'and') { check(xs[0], W.a, g); return check(rest(), W.b, g); }
    if (W.t === 'iff') {
      if (xs.length !== 2) fail('⟨…⟩ for ↔ needs exactly two components', s.line);
      check(xs[0], Imp(W.a, W.b), g); return check(xs[1], Imp(W.b, W.a), g);
    }
    if (W.t === 'ex') return check(rest(), subst(W.b, W.n, elabNat(xs[0], g)), g);
    fail(`⟨…⟩ can build a proof of ∧, ↔ or ∃, but the goal is\n  ${pp(T)}`, s.line);
  }
  const hn = s.k === 'id' ? s.n : s.k === 'app' ? headName(s.f) : null;
  const args = s.k === 'app' ? s.args : [];
  const arity = k => { if (args.length !== k) fail(`'${hn}' expects ${k} argument${k === 1 ? '' : 's'} here`, s.line); };
  if (hn && SPECIAL.has(hn) && !lookup(g, hn)) {
    switch (hn) {
      case 'rfl': case 'Eq.refl': case 'Iff.rfl':
        if (W.t === 'eq') {
          if (natDefEq(W.a, W.b)) return;
          fail(`rfl failed: the two sides are not equal by pure computation\n  ${pp(W.a)}\n  ${pp(W.b)}`, s.line);
        }
        if (W.t === 'iff' && defEq(W.a, W.b)) return;
        fail(`rfl proves goals of the form a = a, but the goal is\n  ${pp(T)}`, s.line);
      // falls through
      case 'trivial': case 'True.intro':
        if (W.t === 'true') return;
        fail(`'${hn}' proves True, but the goal is\n  ${pp(T)}`, s.line);
      // falls through
      case 'Or.inl': case 'Or.inr':
        arity(1);
        if (W.t !== 'or') fail(`'${hn}' proves an ∨, but the goal is\n  ${pp(T)}`, s.line);
        return check(args[0], hn === 'Or.inl' ? W.a : W.b, g);
      case 'And.intro': case 'Iff.intro': case 'Exists.intro':
        arity(2);
        return check({ k: 'anon', xs: args, line: s.line }, T, g);
      case 'False.elim':
        arity(1);
        return check(args[0], FALSE, g);
      case 'absurd': {
        arity(2);
        const A = infer(args[0], g);
        return check(args[1], Not(A), g);
      }
      case 'Eq.symm':
        arity(1);
        if (W.t !== 'eq') fail(`Eq.symm proves an equation, but the goal is\n  ${pp(T)}`, s.line);
        return check(args[0], Eq(W.b, W.a), g);
    }
  }
  const T2 = infer(s, g);
  if (!tryDefEq(T2, T)) {
    fail(`type mismatch: this is a proof of\n  ${pp(inst(T2))}\nbut the goal is\n  ${pp(T)}`, s.line);
  }
}

/* ───────────────────────── Tactics ───────────────────────── */
function rcasesGo(g, ty, pat, line) {
  if (!pat || pat.k === 'name') return [addHyp(g, pat ? pat.n : null, ty)];
  const W = whnf(ty);
  if (pat.k === 'alt') {
    if (W.t !== 'or') fail(`the pattern 'a | b' splits an ∨, but this is\n  ${pp(ty)}`, line);
    const restPat = pat.xs.length > 2 ? { k: 'alt', xs: pat.xs.slice(1) } : pat.xs[1];
    return rcasesGo(withTarget(g, g.target, 'inl'), W.a, pat.xs[0], line)
      .concat(rcasesGo(withTarget(g, g.target, 'inr'), W.b, restPat, line));
  }
  const xs = pat.xs;
  if (xs.length === 0) { if (W.t === 'false') return []; fail('empty pattern ⟨⟩ only works on False', line); }
  if (xs.length === 1) return rcasesGo(g, ty, xs[0], line);
  const restPat = xs.length > 2 ? { k: 'tuple', xs: xs.slice(1) } : xs[1];
  if (W.t === 'and' || W.t === 'iff') {
    const A = W.t === 'and' ? W.a : Imp(W.a, W.b), B = W.t === 'and' ? W.b : Imp(W.b, W.a);
    let out = [];
    for (const g1 of rcasesGo(g, A, xs[0], line)) out = out.concat(rcasesGo(g1, B, restPat, line));
    return out;
  }
  if (W.t === 'ex') {
    if (xs[0].k !== 'name' || !xs[0].n) fail('the first part of an ∃ pattern must be a name for the witness', line);
    const g1 = addNat(g, xs[0].n);
    return rcasesGo(g1, subst(W.b, W.n, V(xs[0].n)), restPat, line);
  }
  fail(`the pattern ⟨…⟩ takes apart ∧, ↔ or ∃, but this is\n  ${pp(ty)}`, line);
}

function natSplit(g, hv, isInd, kName, ihName) {
  const name = hv.n;
  const others = g.hyps.filter(h => h !== hv);
  const dep = h => h.k === 'hyp' && hasFv(h.ty, name);
  const zero = {
    hyps: others.map(h => (dep(h) ? Object.assign({}, h, { ty: subst(h.ty, name, Num(0)) }) : h)),
    target: subst(g.target, name, Num(0)), tag: 'zero',
  };
  const deps = others.filter(dep);
  let s = { hyps: others.filter(h => !dep(h)), target: g.target, tag: 'succ' };
  const kn = kName || 'n✝';
  if (kn !== name) s = addNat(s, kn); else s = Object.assign({}, s, { hyps: s.hyps.concat([{ n: kn, k: 'nat' }]) });
  if (isInd) {
    const ihTy = deps.reduceRight((acc, h) => Imp(subst(h.ty, name, V(kn)), acc), subst(g.target, name, V(kn)));
    s = Object.assign({}, s, { hyps: s.hyps.concat([{ n: ihName || 'a✝', k: 'hyp', ty: ihTy }]) });
  }
  const k1 = Add(V(kn), Num(1));
  s = Object.assign({}, s, {
    hyps: s.hyps.concat(deps.map(h => Object.assign({}, h, { ty: subst(h.ty, name, k1) }))),
    target: subst(s.target, name, k1),
  });
  return [zero, s];
}

/* rewriting */
function findInst(e, lhs) {
  if (BINDER(e)) return false;
  const isNat = ['var', 'num', 'succ', 'add', 'mul'].includes(e.t);
  if (isNat) {
    const head = deref(lhs).t;
    if (e.t === head || (head === 'succ' && (e.t === 'add' || e.t === 'num'))) {
      const s = saveMv();
      if (sEq(lhs, e, false)) return true;
      restoreMv(s);
    }
  }
  if (e.a && typeof e.a === 'object' && findInst(e.a, lhs)) return true;
  if (e.b && typeof e.b === 'object' && findInst(e.b, lhs)) return true;
  return false;
}
function replaceAll(e, lhs, rhs) {
  if (BINDER(e)) return e;
  if (['var', 'num', 'succ', 'add', 'mul'].includes(e.t)) {
    const head = lhs.t;
    if ((e.t === head || (head === 'succ' && (e.t === 'add' || e.t === 'num'))) && sEq(lhs, e, false)) return rhs;
  }
  return mapKids(e, k => replaceAll(k, lhs, rhs));
}
function rewrite(ty, rule, g, line) {
  let T = infer(rule.term, g);
  while (T.t === 'all') T = subst(T.b, T.n, newMv());
  if (T.t === 'iff') fail('rewriting with ↔ is not available in this realm — `rw` needs an equation `a = b`', line);
  if (T.t !== 'eq') fail(`rw needs a proof of an equation a = b, but this is a proof of\n  ${pp(T)}`, line);
  let lhs = rule.symm ? T.b : T.a, rhs = rule.symm ? T.a : T.b;
  if (deref(lhs).t === 'mv') fail('rw cannot tell what to rewrite — give the lemma its arguments, e.g. `Nat.add_zero n`', line);
  if (!findInst(ty, lhs)) {
    fail(`rw failed: did not find the pattern\n  ${pp(inst(lhs))}\nin\n  ${pp(ty)}`, line);
  }
  lhs = inst(lhs); rhs = inst(rhs);
  if (hasMv(rhs)) fail('rw could not work out all the arguments — give them explicitly', line);
  return replaceAll(ty, lhs, rhs);
}
const closedByRfl = t => (t.t === 'eq' && natSynEq(t.a, t.b)) || (t.t === 'iff' && pEq(t.a, t.b, natSynEq)) || t.t === 'true';

function tryAssumption(g) {
  return g.hyps.some(h => h.k === 'hyp' && tryDefEq(h.ty, g.target));
}

function runTac(tac, goals, rest, R) {
  MV = { n: 0, val: new Map() };
  const g = goals[0];
  const others = goals.slice(1);
  const line = tac.line;
  const done = out => out.concat(others);
  const T = whnf(g.target);
  switch (tac.tac) {
    case 'skip': return goals;
    case 'done': fail('unsolved goals remain', line);
    // falls through
    case 'sorry': R.sorry = true; return done([]);
    case 'auto':
      fail(`'${tac.name}' is one of the Great Automations of real Lean — but its magic is sealed in these halls. Prove it by hand, apprentice!`, line);
    // falls through
    case 'rfl':
      check({ k: 'id', n: 'rfl', line }, g.target, g);
      return done([]);
    case 'exact':
      check(tac.term, g.target, g);
      return done([]);
    case 'show': {
      const P = elabProp(tac.term, g);
      if (!defEq(P, g.target)) fail(`show: this is not the same as the goal\n  ${pp(g.target)}`, line);
      return done([withTarget(g, P)]);
    }
    case 'intro': {
      let cur = [g];
      const xs = tac.xs.length ? tac.xs : [{ k: 'name', n: null }];
      for (const x of xs) {
        const next = [];
        for (const c of cur) {
          const w = whnf(c.target);
          if (w.t === 'imp') {
            if (x.k === 'name') next.push(withTarget(addHyp(c, x.n, w.a), w.b));
            else next.push(...rcasesGo(withTarget(c, w.b), w.a, x, line));
          } else if (w.t === 'all') {
            if (x.k !== 'name') fail('a ∀ variable needs a plain name', line);
            const n = x.n || w.n + '✝';
            next.push(withTarget(addNat(c, n), subst(w.b, w.n, V(n))));
          } else {
            fail(`intro failed: nothing left to introduce. The goal\n  ${pp(c.target)}\nis not an implication (→), a negation (¬) or a ∀.`, line);
          }
        }
        cur = next;
      }
      return done(cur);
    }
    case 'apply': {
      const hn = headName(tac.term);
      if (hn && !lookup(g, hn)) {
        if (hn === 'And.intro' || hn === 'Iff.intro') return runTac({ tac: 'constructor', line }, goals, rest, R);
        if (hn === 'Or.inl') return runTac({ tac: 'left', line }, goals, rest, R);
        if (hn === 'Or.inr') return runTac({ tac: 'right', line }, goals, rest, R);
        if (hn === 'rfl' || hn === 'trivial' || hn === 'True.intro') { check(tac.term, g.target, g); return done([]); }
      }
      let H = infer(tac.term, g);
      const H0 = H;
      const news = [];
      for (;;) {
        if (tryDefEq(H, g.target)) break;
        const w = whnf(H);
        if (w.t === 'imp') { news.push(w.a); H = w.b; }
        else if (w.t === 'all') H = subst(w.b, w.n, newMv());
        else if (w.t === 'iff') fail(`apply: this is an ↔. Use '.mp' or '.mpr' to pick a direction.`, line);
        else fail(`apply failed: the conclusion of\n  ${pp(H0)}\ndoes not match the goal\n  ${pp(g.target)}`, line);
      }
      const out = news.map(n => withTarget(g, inst(n), undefined));
      if (out.some(o => hasMv(o.target))) fail('apply could not work out all the arguments — give them explicitly', line);
      return done(out);
    }
    case 'constructor':
      if (T.t === 'and') return done([withTarget(g, T.a, 'left'), withTarget(g, T.b, 'right')]);
      if (T.t === 'iff') return done([withTarget(g, Imp(T.a, T.b), 'mp'), withTarget(g, Imp(T.b, T.a), 'mpr')]);
      if (T.t === 'true') return done([]);
      if (T.t === 'ex') fail('for an ∃ goal, name your witness: `exists 3` (or `exact ⟨3, proof⟩`)', line);
      if (T.t === 'or') fail('for an ∨ goal you must choose a side: `left` or `right`', line);
      fail(`constructor splits ∧ and ↔ goals, but the goal is\n  ${pp(g.target)}`, line);
    // falls through
    case 'left': case 'right':
      if (T.t !== 'or') fail(`'${tac.tac}' chooses a side of an ∨ goal, but the goal is\n  ${pp(g.target)}`, line);
      return done([withTarget(g, tac.tac === 'left' ? T.a : T.b)]);
    case 'exfalso': return done([withTarget(g, FALSE)]);
    case 'symm':
      if (T.t === 'eq' || T.t === 'iff') return done([withTarget(g, { t: T.t, a: T.b, b: T.a })]);
      fail('symm flips an = or ↔ goal', line);
    // falls through
    case 'assumption':
      if (tryAssumption(g)) return done([]);
      fail(`assumption failed: no hypothesis is exactly the goal\n  ${pp(g.target)}`, line);
    // falls through
    case 'trivial':
      if (T.t === 'true' || (T.t === 'eq' && natDefEq(T.a, T.b)) || tryAssumption(g)) return done([]);
      fail(`trivial could not close the goal\n  ${pp(g.target)}`, line);
    // falls through
    case 'contradiction': {
      const hs = g.hyps.filter(h => h.k === 'hyp');
      for (const h of hs) {
        const w = whnf(h.ty);
        if (w.t === 'false') return done([]);
        if (w.t === 'eq') { // 2 = 3, or n + 1 = 0: different constructors
          const [k1, b1] = peel(nf(w.a)), [k2, b2] = peel(nf(w.b));
          if ((!b1 && !b2 && k1 !== k2) || (!b1 && k1 === 0 && k2 > 0) || (!b2 && k2 === 0 && k1 > 0)) return done([]);
        }
        if (w.t === 'imp' && w.b.t === 'false') {
          if (w.a.t === 'eq' && natDefEq(w.a.a, w.a.b)) return done([]);
          if (hs.some(h2 => tryDefEq(h2.ty, w.a))) return done([]);
        }
      }
      fail('contradiction failed: no hypothesis is False, and no pair of hypotheses h : P and h\' : ¬P was found', line);
    }
    // falls through
    case 'by_cases': {
      const P = elabProp(tac.prop, g);
      return done([withTarget(addHyp(g, tac.h, P), g.target, 'pos'), withTarget(addHyp(g, tac.h, Not(P)), g.target, 'neg')]);
    }
    case 'exists': {
      let cur = g.target;
      for (const x of tac.xs) {
        const w = whnf(cur);
        if (w.t !== 'ex') fail(`exists provides a witness for an ∃ goal, but the goal is\n  ${pp(cur)}`, line);
        cur = subst(w.b, w.n, elabNat(x, g));
      }
      const g2 = withTarget(g, cur);
      if (cur.t === 'true' || (cur.t === 'eq' && natDefEq(cur.a, cur.b)) || tryAssumption(g2)) return done([]);
      return done([g2]);
    }
    case 'specialize': {
      const hn = tac.term.k === 'app' ? headName(tac.term.f) : null;
      const h = hn && lookup(g, hn);
      if (!h || h.k !== 'hyp') fail('specialize needs a hypothesis applied to arguments, e.g. `specialize h 3`', line);
      const ty = infer(tac.term, g);
      return done([Object.assign({}, g, { hyps: g.hyps.map(x => (x === h ? Object.assign({}, x, { ty }) : x)) })]);
    }
    case 'have': {
      let ty;
      if (tac.block) {
        ty = elabProp(tac.type, g);
        runBlock(tac.block, withTarget(g, ty, undefined), others.concat(rest), R, line, tac.endLine);
      } else if (tac.type) {
        ty = elabProp(tac.type, g);
        check(tac.term, ty, g);
      } else ty = inst(infer(tac.term, g));
      return done([addHyp(g, tac.h, ty)]);
    }
    case 'rw': {
      if (!tac.rules.length) fail('rw needs at least one rule: `rw [h]`', line);
      if (tac.at) {
        const h = lookup(g, tac.at);
        if (!h || h.k !== 'hyp') fail(`unknown hypothesis '${tac.at}'`, line);
        let ty = h.ty;
        for (const r of tac.rules) { MV = { n: 0, val: new Map() }; ty = rewrite(ty, r, g, line); }
        return done([Object.assign({}, g, { hyps: g.hyps.map(x => (x === h ? Object.assign({}, x, { ty }) : x)) })]);
      }
      let ty = g.target;
      for (const r of tac.rules) { MV = { n: 0, val: new Map() }; ty = rewrite(ty, r, g, line); }
      if (closedByRfl(ty)) return done([]);
      return done([withTarget(g, ty)]);
    }
    case 'rcases': case 'obtain': {
      let ty, g2 = g;
      const src = tac.tac === 'rcases' ? { k: 'id', n: tac.target, line } : tac.term;
      if (src.k === 'id' && lookup(g, src.n) && lookup(g, src.n).k === 'hyp') {
        const h = lookup(g, src.n);
        ty = h.ty; g2 = dropHyp(g, h);
      } else ty = inst(infer(src, g));
      return done(rcasesGo(g2, ty, tac.pat, line));
    }
    case 'cases': case 'induction': {
      const h = lookup(g, tac.target);
      if (!h) fail(`unknown identifier '${tac.target}'`, line);
      const isInd = tac.tac === 'induction';
      let ctors; // [{name, arity, build(names) → goals[]}]
      if (h.k === 'nat') {
        ctors = [
          { name: 'zero', arity: 0, build: () => [natSplit(g, h, isInd)[0]] },
          { name: 'succ', arity: isInd ? 2 : 1, build: ns => [natSplit(g, h, isInd, ns[0], ns[1])[1]] },
        ];
      } else if (isInd) {
        fail(`induction works on a natural number, but '${tac.target}' is not one`, line);
      } else if (h.k !== 'hyp') {
        fail(`cannot do cases on '${tac.target}'`, line);
      } else {
        const W = whnf(h.ty);
        const g2 = dropHyp(g, h);
        const nm = n => ({ k: 'name', n: n || null });
        if (W.t === 'or') {
          ctors = [
            { name: 'inl', arity: 1, build: ns => [withTarget(addHyp(g2, ns[0] || 'h✝', W.a), g.target, 'inl')] },
            { name: 'inr', arity: 1, build: ns => [withTarget(addHyp(g2, ns[0] || 'h✝', W.b), g.target, 'inr')] },
          ];
        } else if (W.t === 'and' || W.t === 'ex' || W.t === 'iff') {
          ctors = [{
            name: 'intro', arity: 2,
            build: ns => rcasesGo(withTarget(g2, g.target, 'intro'), h.ty,
              { k: 'tuple', xs: [nm(ns[0] || (W.t === 'ex' ? 'w✝' : null)), nm(ns[1])] }, line),
          }];
        } else if (W.t === 'false') ctors = [];
        else fail(`cannot do cases on\n  ${tac.target} : ${pp(h.ty)}\n(cases takes apart ∧, ∨, ∃, False, or a Nat)`, line);
      }
      if (!tac.alts) {
        let out = [];
        for (const c of ctors) out = out.concat(c.build([]));
        return done(out);
      }
      const built = ctors.map(c => {
        const alt = tac.alts.find(a => a.ctor === c.name);
        if (!alt) return { alt: null, c, goals: c.build([]) };
        if (alt.names.length > c.arity) fail(`too many names for case '${c.name}' (it takes at most ${c.arity})`, alt.line);
        return { alt, goals: c.build(alt.names) };
      });
      for (const a of tac.alts) {
        if (!ctors.some(c => c.name === a.ctor)) {
          fail(`'${a.ctor}' is not a case here. The cases are: ${ctors.map(c => c.name).join(', ') || '(none)'}`, a.line);
        }
      }
      const restAll = others.concat(rest);
      R.snaps.push({ line, goals: built.reduce((acc, b) => acc.concat(b.goals), []).concat(restAll) });
      built.forEach((b, i) => {
        const later = built.slice(i + 1).reduce((acc, x) => acc.concat(x.goals), []);
        if (!b.alt) {
          const names = { succ: isInd ? ' k ih' : ' k', inl: ' h', inr: ' h', intro: ' a b' }[b.c.name] || '';
          R.errors.push({ line: tac.endLine, soft: true, msg: `the case '${b.c.name}' is still missing — add a line:  | ${b.c.name}${names} => …` });
          R.open.push({ line: tac.endLine, goals: b.goals.concat(later, restAll) });
          return;
        }
        runBlock(b.alt.block, b.goals[0], later.concat(restAll), R, b.alt.line,
          b.alt.block.length ? b.alt.block[b.alt.block.length - 1].endLine : b.alt.line);
      });
      return done([]);
    }
    case 'bullet':
      runBlock(tac.block, g, others.concat(rest), R, line, tac.endLine);
      return done([]);
  }
  fail(`unknown tactic '${tac.tac}'`, line);
}

function runBlock(block, g, rest, R, line, endLine) {
  R.snaps.push({ line, goals: [g].concat(rest) });
  if (!block.length) {
    R.errors.push({ line, soft: true, msg: 'this case is still open — write its proof after the =>' });
    R.open.push({ line, goals: [g].concat(rest) });
    return;
  }
  const res = runSeq(block, [g], rest, R);
  if (!res.failed && res.goals.length) {
    R.errors.push({ line: endLine, soft: true, msg: 'this part of the proof is not finished yet — its goal is still open' });
    R.open.push({ line: endLine, goals: res.goals.concat(rest) });
  }
}
function runSeq(tacs, goals, rest, R) {
  for (const tac of tacs) {
    if (!goals.length) {
      R.errors.push({ line: tac.line, msg: `no goals left here — this '${tac.tac === 'bullet' ? '·' : tac.tac}' has nothing to prove. Remove it.` });
      return { goals: [], failed: true };
    }
    try {
      goals = runTac(tac, goals, rest, R);
    } catch (e) {
      if (!(e instanceof LeanError)) throw e;
      R.errors.push({ line: e.line === undefined ? tac.line : e.line, msg: e.message });
      R.snaps.push({ line: tac.line, goals: goals.concat(rest) });
      R.open.push({ line: tac.line, goals: goals.concat(rest) });
      return { goals: [], failed: true };
    }
    R.steps++;
    R.snaps.push({ line: tac.endLine, goals: goals.concat(rest) });
  }
  return { goals };
}

/* ───────────────────────── Public API ───────────────────────── */
function parseStatement(src) {
  const p = new Parser(lex(src));
  let g = { hyps: [], target: TRUE };
  while (p.eat('(')) {
    const names = [];
    while (!p.is(':')) names.push(p.ident());
    p.expect(':');
    const t = p.pk();
    if (t.t === 'id' && t.v === 'Prop') { p.i++; names.forEach(n => { g.hyps.push({ n, k: 'prop' }); }); }
    else if (t.t === 'id' && t.v === 'Nat' && p.toks[p.i + 1] && p.toks[p.i + 1].v === ')') { p.i++; names.forEach(n => { g.hyps.push({ n, k: 'nat' }); }); }
    else if (t.t === 'id' && t.v === 'Nat') { p.i += 3; names.forEach(n => { g.hyps.push({ n, k: 'pred' }); }); }
    else { const ty = elabProp(p.term(0), g); names.forEach(n => { g.hyps.push({ n, k: 'hyp', ty }); }); }
    p.expect(')');
  }
  p.expect(':');
  g = { hyps: g.hyps, target: elabProp(p.term(0), g) };
  if (p.i < p.toks.length) fail('trailing tokens in statement');
  return g;
}

function run(goal, script, opts) {
  opts = opts || {};
  BANNED = new Set(opts.banned || []);
  const R = { errors: [], snaps: [{ line: -1, goals: [goal] }], open: [], sorry: false, steps: 0 };
  let goals = [goal];
  try {
    const toks = lex(script);
    if (toks.length && toks[0].t === 'id' && toks[0].v === 'by') toks.shift();
    if (toks.length) {
      const p = new Parser(toks);
      const tacs = p.seq(toks.length);
      if (p.i < toks.length) {
        const u = toks[p.i];
        fail(u.first ? 'indentation mismatch: tactics in the same block must start in the same column' : `unexpected '${u.v}'`, u.line);
      }
      const res = runSeq(tacs, goals, [], R);
      goals = res.goals;
    }
  } catch (e) {
    if (!(e instanceof LeanError)) throw e;
    R.errors.push({ line: e.line === undefined ? 0 : e.line, msg: e.message });
    goals = [];
  }
  return {
    goals, errors: R.errors, snaps: R.snaps, open: R.open, sorry: R.sorry, steps: R.steps,
    hard: R.errors.filter(e => !e.soft),
    solved: !R.errors.length && !goals.length && !R.sorry,
  };
}

function showGoal(g) {
  const rows = [];
  for (const h of g.hyps) {
    const ty = h.k === 'nat' ? 'Nat' : h.k === 'prop' ? 'Prop' : h.k === 'pred' ? 'Nat → Prop' : pp(h.ty);
    const last = rows[rows.length - 1];
    if (last && last.type === ty) last.names.push(h.n);
    else rows.push({ names: [h.n], type: ty });
  }
  return { tag: g.tag || null, hyps: rows, target: pp(g.target) };
}
function stateAt(result, line) {
  let s = result.snaps[0];
  for (const x of result.snaps) if (x.line <= line) s = x;
  if (!s.goals.length) { // nothing in focus: fall back to the nearest unfinished case, if any
    const before = result.open.filter(o => o.line <= line);
    const top = before.length ? Math.max(...before.map(o => o.line)) : null;
    const open = before.find(o => o.line === top) || result.open[0];
    if (open) s = open;
  }
  return s.goals.map(showGoal);
}

for (const k of Object.keys(LEMMA_SRC)) {
  LEMMAS[k] = elabProp(new Parser(lex(LEMMA_SRC[k])).term(0), EMPTY);
}

const api = { parseStatement, run, showGoal, stateAt, pp, LEMMA_SRC, LeanError };
if (typeof module !== 'undefined' && module.exports) module.exports = api;
else root.Lean = api;
})(typeof window !== 'undefined' ? window : globalThis);
