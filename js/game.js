/* INTOIT — game shell: dungeon map, battles, spellbook, save data. */
(function () {
'use strict';
const { REALMS, SPELLS } = window.Game;
const Lean = window.Lean;
const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
/* tiny markup: `code`, **bold**, *em*, blank line = paragraph */
function rich(text) {
  return text.split(/\n\n+/).map(par => '<p>' + par.split('`').map((seg, i) => {
    if (i % 2) return '<code>' + esc(seg) + '</code>';
    return esc(seg).replace(/\*\*(.+?)\*\*/g, '<b>$1</b>').replace(/\*(.+?)\*/g, '<em>$1</em>').replace(/\n/g, '<br>');
  }).join('') + '</p>').join('');
}

/* ───────── save data (localStorage only) ───────── */
const SAVE_KEY = 'intoit-save-v1';
const blank = () => ({ done: {}, drafts: {}, realm: 0, muted: false, seenEnd: false });
function loadSave() {
  try {
    const s = JSON.parse(localStorage.getItem(SAVE_KEY));
    if (s && typeof s.done === 'object') return Object.assign(blank(), s);
  } catch (e) { /* ignore */ }
  return blank();
}
let save = loadSave();
function persist() { try { localStorage.setItem(SAVE_KEY, JSON.stringify(save)); } catch (e) { /* storage full or blocked */ } }

const ALL = [];
REALMS.forEach((r, ri) => r.levels.forEach((l, li) => { l.realm = ri; l.idx = li; ALL.push(l); }));
const isDone = l => !!save.done[l.id];
const nextIn = ri => REALMS[ri].levels.find(l => !isDone(l)) || null;
const realmCleared = ri => !nextIn(ri);
const realmOpen = ri => ri === 0 || realmCleared(ri - 1);
const doneCount = () => ALL.filter(isDone).length;
const RANKS = [[0, 'Novice'], [3, 'Apprentice'], [8, 'Adept'], [14, 'Conjurer'], [20, 'Magus'], [27, 'Archmage'], [ALL.length, 'Grand Proof-Master']];
const rank = () => RANKS.filter(r => doneCount() >= r[0]).pop()[1];

/* ───────── sound (generated, no files) ───────── */
let actx = null;
function beep(freq, dur, type, vol, slide) {
  if (save.muted) return;
  try {
    actx = actx || new (window.AudioContext || window.webkitAudioContext)();
    const o = actx.createOscillator(), g = actx.createGain(), t = actx.currentTime;
    o.type = type || 'square';
    o.frequency.setValueAtTime(freq, t);
    if (slide) o.frequency.linearRampToValueAtTime(Math.max(30, freq + slide), t + dur);
    g.gain.setValueAtTime(vol || 0.05, t);
    g.gain.exponentialRampToValueAtTime(0.0001, t + dur);
    o.connect(g); g.connect(actx.destination);
    o.start(t); o.stop(t + dur);
  } catch (e) { /* no audio */ }
}
const sfx = {
  step: () => beep(170, 0.04, 'triangle', 0.025),
  bump: () => beep(90, 0.08, 'square', 0.04),
  zap: () => beep(620, 0.13, 'sawtooth', 0.04, 600),
  hit: () => beep(150, 0.16, 'square', 0.06, -90),
  err: () => beep(120, 0.32, 'sawtooth', 0.05, -60),
  win: () => [523, 659, 784, 1047].forEach((f, i) => setTimeout(() => beep(f, 0.2, 'square', 0.05), i * 110)),
  door: () => beep(80, 0.4, 'triangle', 0.09, 70),
  learn: () => [784, 988].forEach((f, i) => setTimeout(() => beep(f, 0.12, 'triangle', 0.05), i * 90)),
};

/* ───────── sprites ───────── */
const TS = 16;
const tiles = new Image();
tiles.src = 'assets/tiles.png';
function sprite(ctx, idx, x, y, scale, alpha) {
  if (!tiles.complete || !tiles.naturalWidth) return;
  scale = scale || 1;
  if (alpha !== undefined) ctx.globalAlpha = alpha;
  ctx.drawImage(tiles, (idx % 12) * TS, Math.floor(idx / 12) * TS, TS, TS, Math.round(x), Math.round(y), TS * scale, TS * scale);
  ctx.globalAlpha = 1;
}
const HERO = 84;
const TINTS = [null, 'rgba(40,170,70,.16)', 'rgba(110,120,220,.12)', 'rgba(80,30,150,.30)', 'rgba(210,215,235,.16)', 'rgba(120,205,255,.24)'];

/* ───────── screens ───────── */
let screen = 'title';
function show(name) {
  screen = name;
  for (const s of ['title', 'world', 'battle']) $(s).hidden = s !== name;
  window.scrollTo(0, 0);
}

/* ───────── dungeon map ───────── */
const MW = 15, MH = 9, DOOR_Y = 4;
const DECOR = [
  [[1, 1, 82], [13, 7, 82], [13, 1, 63]],
  [[1, 1, 82], [1, 7, 82], [13, 1, 82], [7, 4, 66]],
  [[1, 1, 63], [2, 1, 63], [13, 1, 63], [6, 4, 72], [7, 4, 73], [13, 7, 82]],
  [[1, 1, 65], [4, 4, 65], [8, 4, 65], [13, 7, 65], [1, 7, 65], [13, 1, 65]],
  [[1, 1, 74], [13, 1, 82], [1, 7, 82], [7, 4, 64]],
  [[1, 1, 64], [13, 1, 64], [1, 7, 63], [13, 7, 63]],
];
let room = null;
const hero = { x: 1, y: DOOR_Y, fx: 1, fy: DOOR_Y, path: [] };
const keys = {};

function lcg(seed) { return () => (seed = (seed * 1664525 + 1013904223) >>> 0) / 4294967296; }
function buildRoom(ri, fromRight) {
  const rnd = lcg(ri * 7919 + 17);
  const base = [], solid = [];
  for (let y = 0; y < MH; y++) {
    base.push([]); solid.push([]);
    for (let x = 0; x < MW; x++) {
      const border = x === 0 || x === MW - 1 || y === 0 || y === MH - 1;
      solid[y][x] = border;
      if (y === 0) base[y][x] = x % 5 === 2 ? 29 : (rnd() < 0.15 ? 28 : 40);
      else if (border) base[y][x] = 57 + Math.floor(rnd() * 3);
      else { const r = rnd(); base[y][x] = r < 0.1 ? 49 : r < 0.14 ? 42 : 48; }
    }
  }
  const decor = DECOR[ri].map(d => ({ x: d[0], y: d[1], t: d[2] }));
  decor.forEach(d => { solid[d.y][d.x] = true; });
  const lv = REALMS[ri].levels;
  const minions = lv.filter(l => !l.boss);
  const mons = lv.map(l => {
    if (l.boss) return { x: 12, y: DOOR_Y, level: l };
    const i = minions.indexOf(l);
    return { x: 3 + Math.round(i * 8 / Math.max(1, minions.length - 1)), y: i % 2 ? 6 : 2, level: l };
  });
  room = { ri, base, solid, decor, mons };
  save.realm = ri; persist();
  hero.x = fromRight ? MW - 2 : 1; hero.y = DOOR_Y;
  if (fromRight && monAt(hero.x, hero.y)) hero.x--;
  hero.fx = hero.x; hero.fy = hero.y; hero.path = [];
  $('realm-name').textContent = `Realm ${ri + 1} · ${REALMS[ri].name}`;
  $('realm-blurb').textContent = REALMS[ri].blurb;
  $('rank').textContent = `${rank()} · ${doneCount()}/${ALL.length}`;
}
const monAt = (x, y) => room.mons.find(m => m.x === x && m.y === y && !isDone(m.level)) || null;
const blocked = (x, y) => x < 0 || y < 0 || x >= MW || y >= MH || room.solid[y][x] || !!monAt(x, y);
const isExit = (x, y) => x === MW - 1 && y === DOOR_Y;
const isEntry = (x, y) => x === 0 && y === DOOR_Y && room.ri > 0;

let toastTimer = 0;
function toast(msg, ms) {
  const t = $('toast');
  t.textContent = msg; t.hidden = false;
  clearTimeout(toastTimer);
  toastTimer = setTimeout(() => { t.hidden = true; }, ms || 2600);
}

function step(dx, dy) {
  const x = hero.x + dx, y = hero.y + dy;
  const m = monAt(x, y);
  if (m) {
    hero.path = [];
    if (m.level === nextIn(room.ri)) return startBattle(m.level);
    sfx.bump();
    return toast(`${m.level.name} is fast asleep. Defeat ${nextIn(room.ri).name} first.`);
  }
  if (isExit(x, y)) {
    hero.path = [];
    if (!realmCleared(room.ri)) { sfx.bump(); return toast('The door is sealed. Defeat every guardian in this realm.'); }
    if (room.ri + 1 < REALMS.length) { sfx.door(); buildRoom(room.ri + 1, false); return toast(REALMS[room.ri].name, 3000); }
    return showEnding();
  }
  if (isEntry(x, y)) { hero.path = []; sfx.door(); return buildRoom(room.ri - 1, true); }
  if (blocked(x, y)) { hero.path = []; return; }
  hero.x = x; hero.y = y;
  sfx.step();
}
function pathTo(tx, ty) {
  const special = !!monAt(tx, ty) || isExit(tx, ty) || isEntry(tx, ty);
  if (!special && blocked(tx, ty)) return [];
  const prev = new Map(), key = (x, y) => y * MW + x, q = [[hero.x, hero.y]];
  prev.set(key(hero.x, hero.y), null);
  while (q.length) {
    const [x, y] = q.shift();
    if (x === tx && y === ty) {
      const out = [];
      let k = key(x, y);
      while (prev.get(k) !== null) { const p = prev.get(k); out.unshift([(k % MW) - (p % MW), Math.floor(k / MW) - Math.floor(p / MW)]); k = p; }
      return out;
    }
    for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) {
      const nx = x + dx, ny = y + dy, k = key(nx, ny);
      if (prev.has(k)) continue;
      if (!(nx === tx && ny === ty) && blocked(nx, ny)) continue;
      if (nx < 0 || ny < 0 || nx >= MW || ny >= MH) continue;
      prev.set(k, key(x, y));
      q.push([nx, ny]);
    }
  }
  return [];
}
function updateWorld(dt) {
  const sp = 9 * dt;
  const ddx = hero.x - hero.fx, ddy = hero.y - hero.fy;
  if (Math.abs(ddx) > 0.001 || Math.abs(ddy) > 0.001) {
    hero.fx += Math.sign(ddx) * Math.min(Math.abs(ddx), sp);
    hero.fy += Math.sign(ddy) * Math.min(Math.abs(ddy), sp);
    return;
  }
  if (!$('modal').hidden) return;
  if (hero.path.length) { const [dx, dy] = hero.path.shift(); return step(dx, dy); }
  if (keys.ArrowLeft || keys.a) step(-1, 0);
  else if (keys.ArrowRight || keys.d) step(1, 0);
  else if (keys.ArrowUp || keys.w) step(0, -1);
  else if (keys.ArrowDown || keys.s) step(0, 1);
}
function drawWorld(t) {
  const c = $('map').getContext('2d');
  c.imageSmoothingEnabled = false;
  for (let y = 0; y < MH; y++) for (let x = 0; x < MW; x++) sprite(c, room.base[y][x], x * TS, y * TS);
  // doors
  const exitOpen = realmCleared(room.ri);
  c.fillStyle = '#1b1626';
  c.fillRect((MW - 1) * TS, DOOR_Y * TS, TS, TS);
  sprite(c, exitOpen ? 33 : 45, (MW - 1) * TS, DOOR_Y * TS);
  if (room.ri > 0) { c.fillRect(0, DOOR_Y * TS, TS, TS); sprite(c, 33, 0, DOOR_Y * TS); }
  if (exitOpen && Math.floor(t * 2) % 2) { c.fillStyle = '#f2c14e'; c.fillRect((MW - 1) * TS - 5, DOOR_Y * TS + 6, 3, 1); c.fillRect((MW - 1) * TS - 4, DOOR_Y * TS + 5, 1, 3); }
  room.decor.forEach(d => sprite(c, d.t, d.x * TS, d.y * TS));
  const next = nextIn(room.ri);
  room.mons.forEach((m, i) => {
    if (isDone(m.level)) return;
    const awake = m.level === next;
    const bob = awake ? Math.round(Math.sin(t * 4 + i)) : 0;
    c.fillStyle = 'rgba(0,0,0,.25)';
    c.fillRect(m.x * TS + 3, m.y * TS + 14, 10, 2);
    sprite(c, m.level.sprite, m.x * TS, m.y * TS - 1 + bob, 1, awake ? 1 : 0.5);
    if (awake) {
      const by = m.y * TS - 8 + Math.round(Math.sin(t * 6));
      c.fillStyle = '#000'; c.fillRect(m.x * TS + 6, by - 1, 4, 8);
      c.fillStyle = m.level.boss ? '#ff6b6b' : '#f2c14e'; c.fillRect(m.x * TS + 7, by, 2, 4); c.fillRect(m.x * TS + 7, by + 5, 2, 1);
    } else {
      c.fillStyle = '#cfe'; const zx = m.x * TS + 11, zy = m.y * TS - 4 - (Math.floor(t * 2) % 3);
      c.fillRect(zx, zy, 3, 1); c.fillRect(zx + 1, zy + 1, 1, 1); c.fillRect(zx, zy + 2, 3, 1);
    }
  });
  const moving = Math.abs(hero.x - hero.fx) + Math.abs(hero.y - hero.fy) > 0.01;
  c.fillStyle = 'rgba(0,0,0,.25)';
  c.fillRect(hero.fx * TS + 3, hero.fy * TS + 14, 10, 2);
  sprite(c, HERO, hero.fx * TS, hero.fy * TS - 1 - (moving ? Math.abs(Math.round(Math.sin(t * 20))) : 0));
  if (TINTS[room.ri]) { c.fillStyle = TINTS[room.ri]; c.fillRect(0, 0, MW * TS, MH * TS); }
}

/* ───────── battle ───────── */
let cur = null; // { level, goal, result, hints, busy }
const fx = { bolts: [], parts: [], texts: [], flash: 0, cast: 0, lunge: 0, foeAlpha: 1, hp: 0 };
const HEAD = l => `example ${l.stmt} := by`;
const TAUNTS = ['Ha! Your spell fizzles!', 'Is that the best you have, little wizard?', 'The runes reject you. Read them again.', 'My ward does not even flicker!', 'Sloppy casting. Try again.'];

function startBattle(level) {
  cur = { level, goal: Lean.parseStatement(level.stmt), result: null, hints: 0, busy: false };
  Object.assign(fx, { bolts: [], parts: [], texts: [], flash: 0, cast: 0, lunge: 0, foeAlpha: 1, hp: level.hp });
  $('foe-name').textContent = (level.boss ? '☠ ' : '') + level.name;
  $('lesson-title').textContent = level.title;
  $('lesson-body').innerHTML = rich(level.teach);
  $('hints').innerHTML = '';
  $('btn-hint').disabled = false;
  $('btn-hint').textContent = '💡 Hint';
  $('thm-head').textContent = HEAD(level);
  $('code').value = save.drafts[level.id] || '';
  say(level.taunt);
  drawHp();
  show('battle');
  liveCheck();
  if (window.matchMedia('(min-width: 861px)').matches) $('code').focus();
  if ((level.spells || []).length && !isDone(level)) sfx.learn();
}
function say(text, cls) {
  const s = $('speech');
  s.className = 'speech' + (cls ? ' ' + cls : '');
  s.textContent = text;
}
function drawHp() {
  const l = cur.level;
  $('foe-hp').textContent = '♥'.repeat(Math.max(0, fx.hp)) + '♡'.repeat(l.hp - Math.max(0, fx.hp));
}
function caretLine() {
  const ta = $('code');
  return ta.value.slice(0, ta.selectionStart).split('\n').length - 1;
}
function liveCheck() {
  const ta = $('code');
  const res = cur.result = Lean.run(cur.goal, ta.value, { banned: cur.level.banned });
  save.drafts[cur.level.id] = ta.value; persist();
  ta.className = res.hard.length ? 'err' : res.solved ? 'ok' : '';
  const lines = ta.value.split('\n');
  const body = lines.map(l => '  ' + l).join('\n');
  $('btn-real').href = 'https://live.lean-lang.org/#code=' + encodeURIComponent(HEAD(cur.level) + '\n' + body + '\n');
  renderInfo();
}
function renderInfo() {
  const res = cur.result;
  const atEnd = caretLine() >= $('code').value.split('\n').length - 1;
  const goals = Lean.stateAt(res, atEnd ? 1e9 : caretLine());
  $('goal-count').textContent = goals.length > 1 ? `(${goals.length} goals)` : '';
  let html = '';
  if (!goals.length) {
    html = res.hard.length ? '' : res.sorry
      ? '<div class="nogoals">No goals… but you used <code>sorry</code>. The ward is not fooled.</div>'
      : '<div class="nogoals">No goals left 🎉 — cast your proof!</div>';
  }
  goals.forEach((g, i) => {
    html += `<div class="goal${i ? ' later' : ''}">` + (g.tag ? `<span class="tag">case ${esc(g.tag)}</span>\n` : '') +
      g.hyps.map(h => `<span class="hn">${esc(h.names.join(' '))}</span> : ${esc(h.type)}`).join('\n') +
      (g.hyps.length ? '\n' : '') + `<span class="turn">⊢</span> <span class="tgt">${esc(g.target)}</span></div>`;
  });
  $('goals').innerHTML = html;
  $('errors').innerHTML = res.errors.map(e => `<div class="${e.soft ? 'note' : 'error'}"><b>line ${e.line + 1}:</b> ${esc(e.msg)}</div>`).join('');
}

function cast() {
  if (!cur || cur.busy) return;
  liveCheck();
  const res = cur.result;
  if (!$('code').value.trim()) return say('…You have not written anything yet. ' + cur.level.taunt, '');
  cur.busy = true;
  $('btn-cast').disabled = true;
  const shots = res.solved ? cur.level.hp : res.hard.length ? 1 : Math.min(2, Math.max(1, res.steps));
  for (let i = 0; i < shots; i++) {
    setTimeout(() => {
      fx.cast = 1; sfx.zap();
      fx.bolts.push({ t: 0, ok: res.solved || !res.hard.length, dmg: res.solved });
    }, i * 230);
  }
  setTimeout(() => {
    if (res.solved) return victory();
    cur.busy = false;
    $('btn-cast').disabled = false;
    if (res.hard.length) {
      fx.lunge = 1; sfx.err();
      const wrap = document.querySelector('.arena-wrap');
      wrap.classList.remove('shake'); void wrap.offsetWidth; wrap.classList.add('shake');
      say(TAUNTS[Math.floor(Math.random() * TAUNTS.length)] + ' (See the error below your proof.)', 'angry');
    } else if (res.sorry) {
      say('"sorry"?! You cannot apologise your way past me!', 'angry');
    } else {
      const n = res.goals.length || res.open.length;
      say(`Urgh! A fine hit… but my ward still holds. ${n} goal${n === 1 ? '' : 's'} remain${n === 1 ? 's' : ''}!`, '');
    }
  }, shots * 230 + 420);
}
function victory() {
  const l = cur.level;
  const first = !isDone(l);
  const stars = cur.hints === 0 ? 3 : cur.hints < l.hints.length ? 2 : 1;
  const old = save.done[l.id] ? save.done[l.id].stars : 0;
  save.done[l.id] = { stars: Math.max(old, stars) };
  persist();
  fx.foeAlpha = 0.999; // start fading
  sfx.win();
  say('Q.E.D.!', 'hero');
  for (let i = 0; i < 40; i++) fx.parts.push({ x: foePos().cx, y: foePos().cy, vx: (Math.random() - 0.5) * 120, vy: -Math.random() * 110, life: 0.6 + Math.random() * 0.6, c: ['#f2c14e', '#fff', '#7bd88f', '#ff6b6b'][i % 4] });
  setTimeout(() => {
    const spells = first ? (l.spells || []) : [];
    const cleared = first && realmCleared(l.realm);
    const last = cleared && l.realm === REALMS.length - 1;
    let html = `<div class="victory"><h2>${l.boss ? 'Boss defeated!' : 'Victory!'}</h2>
      <p><b>${esc(l.name)}</b> dissolves into a puff of logic.</p>
      <div class="stars">${'★'.repeat(stars)}${'☆'.repeat(3 - stars)}</div>
      <p class="fine">${stars === 3 ? 'Flawless — no hints used.' : stars === 2 ? 'Well fought. (Solve without hints for three stars.)' : 'A win is a win. (Rematch from the Spellbook for more stars.)'}</p>`;
    if (spells.length) {
      html += '<div class="loot"><h3>Added to your Spellbook</h3>' + spells.map(s => spellCard(s)).join('') + '</div>';
    }
    if (cleared && !last) html += `<p><b>The realm is cleared.</b> The door to <b>${esc(REALMS[l.realm + 1].name)}</b> grinds open…</p>`;
    html += `<div class="row" style="justify-content:center"><button class="btn primary big" id="btn-onward">${last ? 'Claim your title' : 'Onward'}</button></div></div>`;
    openModal(html, () => {
      cur = null;
      $('btn-cast').disabled = false;
      buildRoomKeepPos(l.realm);
      show('world');
      $('map').focus();
      if (last) showEnding();
      else if (cleared) { sfx.door(); toast('A door has opened to the east →', 4000); }
    });
    $('btn-onward').onclick = closeModal;
    $('btn-onward').focus();
  }, 900);
}
function buildRoomKeepPos(ri) {
  const keep = room && room.ri === ri ? { x: hero.x, y: hero.y } : null;
  buildRoom(ri, false);
  if (keep) { hero.x = hero.fx = keep.x; hero.y = hero.fy = keep.y; }
}
function flee() {
  cur = null;
  buildRoomKeepPos(room.ri);
  show('world');
  $('map').focus();
}
function hint() {
  const l = cur.level;
  if (cur.hints >= l.hints.length) return;
  const h = document.createElement('div');
  h.className = 'hint';
  h.innerHTML = rich(l.hints[cur.hints]).replace(/^<p>|<\/p>$/g, '');
  $('hints').appendChild(h);
  cur.hints++;
  const left = l.hints.length - cur.hints;
  $('btn-hint').textContent = left ? `💡 Another hint (${left})` : '💡 No more hints';
  $('btn-hint').disabled = !left;
}

const foePos = () => {
  const s = cur && cur.level.boss ? 3 : 2;
  const x = 150 - s * 8 - (s === 3 ? 6 : 0), y = 62 - s * 16;
  return { s, x, y, cx: x + s * 8, cy: y + s * 8 };
};
function updateBattle(dt) {
  fx.cast = Math.max(0, fx.cast - dt * 4);
  fx.flash = Math.max(0, fx.flash - dt * 5);
  fx.lunge = Math.max(0, fx.lunge - dt * 2.5);
  if (fx.foeAlpha < 1) fx.foeAlpha = Math.max(0, fx.foeAlpha - dt * 1.4);
  const f = foePos();
  fx.bolts = fx.bolts.filter(b => {
    b.t += dt * 3.2;
    if (b.t < 1) return true;
    if (b.ok) {
      fx.flash = 1; sfx.hit();
      if (b.dmg) { fx.hp--; drawHp(); }
      for (let i = 0; i < 8; i++) fx.parts.push({ x: f.cx, y: f.cy, vx: (Math.random() - 0.5) * 90, vy: (Math.random() - 0.7) * 90, life: 0.4, c: b.dmg ? '#f2c14e' : '#7cc4ff' });
    } else {
      for (let i = 0; i < 6; i++) fx.parts.push({ x: f.x - 4, y: f.cy, vx: -Math.random() * 60, vy: (Math.random() - 0.5) * 60, life: 0.35, c: '#888' });
    }
    return false;
  });
  fx.parts = fx.parts.filter(p => { p.life -= dt; p.x += p.vx * dt; p.y += p.vy * dt; p.vy += 160 * dt; return p.life > 0; });
}
function drawBattle(t) {
  const c = $('arena').getContext('2d');
  c.imageSmoothingEnabled = false;
  const l = cur.level, W = 176;
  for (let x = 0; x < W; x += TS) {
    sprite(c, 40, x, 0); sprite(c, (x / TS) % 4 === 1 ? 29 : 40, x, 16);
    sprite(c, 48, x, 32); sprite(c, (x / TS) % 3 === 0 ? 49 : 48, x, 48); sprite(c, 48, x, 64);
  }
  if (TINTS[l.realm]) { c.fillStyle = TINTS[l.realm]; c.fillRect(0, 0, W, 72); }
  // hero
  const hx = 20 + fx.cast * 5, hy = 30 + Math.round(Math.sin(t * 3));
  c.fillStyle = 'rgba(0,0,0,.25)'; c.fillRect(24, 60, 24, 3);
  sprite(c, HERO, hx, hy, 2);
  sprite(c, 130, hx + 24, hy + 2 - fx.cast * 3, 1);
  // foe
  const f = foePos();
  const fxo = -fx.lunge * 26 * Math.sin(fx.lunge * Math.PI), fyo = Math.round(Math.sin(t * 2.5 + 1) * (l.boss ? 2 : 1));
  if (fx.foeAlpha > 0) {
    c.fillStyle = 'rgba(0,0,0,.25)'; c.fillRect(f.x + 4, 60, f.s * 16 - 8, 3);
    if (l.boss) { c.fillStyle = `rgba(255,80,80,${0.10 + 0.06 * Math.sin(t * 4)})`; c.beginPath(); c.arc(f.cx, f.cy, f.s * 11, 0, 7); c.fill(); }
    sprite(c, l.sprite, f.x + fxo, f.y + fyo, f.s, fx.foeAlpha);
    if (fx.flash > 0) { c.fillStyle = `rgba(255,255,255,${fx.flash * 0.7})`; c.fillRect(f.x + fxo + 2, f.y + fyo + 2, f.s * 16 - 4, f.s * 16 - 4); }
  }
  // bolts
  fx.bolts.forEach(b => {
    const x = 50 + (f.x - 50) * b.t, y = 44 + (f.cy - 44) * b.t - Math.sin(b.t * Math.PI) * 10;
    c.fillStyle = '#fff'; c.fillRect(x - 2, y - 2, 5, 5);
    c.fillStyle = '#b388ff'; c.fillRect(x - 5, y - 1, 3, 3); c.fillRect(x - 8, y, 2, 1);
  });
  fx.parts.forEach(p => { c.fillStyle = p.c; c.fillRect(p.x, p.y, 2, 2); });
}

/* ───────── editor niceties ───────── */
const ABBR = {
  to: '→', r: '→', imp: '→', rightarrow: '→', l: '←', leftarrow: '←', gets: '←', and: '∧', wedge: '∧', or: '∨', vee: '∨',
  not: '¬', neg: '¬', iff: '↔', lr: '↔', forall: '∀', all: '∀', ex: '∃', exists: '∃', ne: '≠', lam: 'λ', fun: 'λ',
  N: 'ℕ', nat: 'ℕ', cdot: '·', langle: '⟨', rangle: '⟩', '<': '⟨', '>': '⟩', '.': '·', '|-': '⊢', goal: '⊢',
};
function expandAbbr() {
  const ta = $('code'), pos = ta.selectionStart, before = ta.value.slice(0, pos);
  let m = /\\(<|>|\.|\|-)$/.exec(before), sym = null, keep = '';
  if (m) sym = ABBR[m[1]];
  else {
    m = /\\([A-Za-z]+)([^A-Za-z\\])$/.exec(before);
    if (m && ABBR[m[1]]) { sym = ABBR[m[1]]; keep = m[2]; }
  }
  if (!sym) return;
  const start = pos - m[0].length;
  ta.value = ta.value.slice(0, start) + sym + keep + ta.value.slice(pos);
  ta.selectionStart = ta.selectionEnd = start + sym.length + keep.length;
}
function insertText(s) {
  const ta = $('code'), a = ta.selectionStart, b = ta.selectionEnd;
  ta.value = ta.value.slice(0, a) + s + ta.value.slice(b);
  ta.selectionStart = ta.selectionEnd = a + s.length;
  ta.focus();
  liveCheck();
}
let checkTimer = 0;
function wireEditor() {
  const ta = $('code');
  ta.addEventListener('input', () => {
    expandAbbr();
    clearTimeout(checkTimer);
    checkTimer = setTimeout(liveCheck, 120);
  });
  ta.addEventListener('keydown', e => {
    e.stopPropagation();
    if (e.key === 'Enter' && (e.ctrlKey || e.metaKey)) { e.preventDefault(); clearTimeout(checkTimer); return cast(); }
    if (e.key === 'Tab') { e.preventDefault(); return insertText('  '); }
    if (e.key === 'Enter') {
      const before = ta.value.slice(0, ta.selectionStart);
      const lineText = before.slice(before.lastIndexOf('\n') + 1);
      let ind = /^\s*/.exec(lineText)[0];
      if (/=>\s*$/.test(lineText)) ind += '  ';
      else if (/^\s*·\s/.test(lineText)) ind += '  ';
      e.preventDefault();
      insertText('\n' + ind);
    }
    if (e.key === 'Escape') ta.blur();
  });
  for (const ev of ['keyup', 'click', 'select']) ta.addEventListener(ev, () => { if (cur && cur.result) renderInfo(); });
  $('symbols').innerHTML = ['→', '←', '∧', '∨', '¬', '↔', '∀', '∃', '⟨', '⟩', '·', '≠', '|', '[', ']']
    .map(s => `<button type="button" data-s="${s}" aria-label="insert ${s}">${s}</button>`).join('');
  $('symbols').addEventListener('click', e => { const s = e.target.getAttribute && e.target.getAttribute('data-s'); if (s) insertText(s); });
  $('btn-cast').onclick = cast;
  $('btn-reset').onclick = () => { ta.value = ''; ta.focus(); liveCheck(); };
  $('btn-hint').onclick = hint;
  $('btn-flee').onclick = flee;
  $('btn-book2').onclick = () => openBook('spells');
}

/* ───────── modal, spellbook, ending ───────── */
let onClose = null;
function openModal(html, cb) {
  $('modal-body').innerHTML = html;
  $('modal').hidden = false;
  onClose = cb || null;
}
function closeModal() {
  $('modal').hidden = true;
  const cb = onClose; onClose = null;
  if (cb) cb();
}
function knownSpells() {
  const out = [];
  const frontier = ALL.find(l => !isDone(l));
  ALL.forEach(l => { if (isDone(l) || l === frontier || (cur && l === cur.level)) (l.spells || []).forEach(s => { if (!out.includes(s)) out.push(s); }); });
  return out;
}
function spellCard(k, locked) {
  const s = SPELLS[k];
  return `<div class="spell${locked ? ' locked' : ''}"><div class="sig">${locked ? '???' : esc(s[0])}</div><div class="desc">${locked ? 'Not yet discovered.' : rich(s[1]).replace(/^<p>|<\/p>$/g, '')}</div></div>`;
}
function miniSprite(idx) { return `<canvas width="16" height="16" data-sprite="${idx}"></canvas>`; }
function paintMini() {
  document.querySelectorAll('#modal canvas[data-sprite]').forEach(cv => sprite(cv.getContext('2d'), +cv.getAttribute('data-sprite'), 0, 0));
}
function openBook(tab) {
  const tabs = [['spells', 'Spells'], ['lemmas', 'Lemma shelf'], ['symbols', 'Symbols'], ['beasts', 'Bestiary'], ['about', 'About']];
  let html = '<h2>📖 Spellbook</h2><div class="tabs">' + tabs.map(t => `<button class="btn${t[0] === tab ? ' on' : ''}" data-tab="${t[0]}">${t[1]}</button>`).join('') + '</div>';
  if (tab === 'spells') {
    const known = knownSpells();
    html += '<p class="fine">Each spell is a real Lean 4 tactic or piece of syntax.</p>' +
      Object.keys(SPELLS).map(k => spellCard(k, !known.includes(k))).join('');
  } else if (tab === 'lemmas') {
    html += '<p class="fine">Proven facts from Lean\'s library. Use them with <code>rw [Nat.add_comm]</code>, or give arguments: <code>exact Nat.add_comm a b</code>. In each battle, the lemma you are asked to prove is sealed.</p><table class="shelf">' +
      Object.keys(Lean.LEMMA_SRC).map(k => `<tr><td>${esc(k)}</td><td>${esc(Lean.LEMMA_SRC[k].replace(/^∀ ([^,]+), /, '($1 : Nat) : '))}</td></tr>`).join('') + '</table>' +
      '<p class="fine"><code>succ n</code> is the successor of n — the same number as <code>n + 1</code>.</p>';
  } else if (tab === 'symbols') {
    const rows = [['→', '\\to', '->', 'implies'], ['←', '\\l', '<-', 'rewrite backwards'], ['∧', '\\and', '/\\', 'and'], ['∨', '\\or', '\\/', 'or'], ['¬', '\\not', '', 'not'],
      ['↔', '\\iff', '<->', 'if and only if'], ['∀', '\\forall', '', 'for all'], ['∃', '\\ex', '', 'there exists'], ['⟨ ⟩', '\\< \\>', '', 'anonymous constructor'], ['·', '\\.', '.', 'focus bullet'], ['≠', '\\ne', '', 'not equal']];
    html += '<p>Type the code, then a space, and it turns into the symbol — just like in the real Lean editor. Or use the buttons under the spell box.</p><table class="shelf"><tr><td>symbol</td><td>type</td><td>plain-text form</td><td></td></tr>' +
      rows.map(r => `<tr><td>${r[0]}</td><td>${esc(r[1])}</td><td>${esc(r[2])}</td><td>${r[3]}</td></tr>`).join('') + '</table>';
  } else if (tab === 'beasts') {
    REALMS.forEach((r, ri) => {
      const open = realmOpen(ri);
      html += `<h3>Realm ${ri + 1} · ${open ? esc(r.name) : '???'}</h3>`;
      if (!open) return;
      const nxt = nextIn(ri);
      r.levels.forEach(l => {
        const d = save.done[l.id], can = d || l === nxt;
        html += `<div class="beast${can ? '' : ' locked'}">${miniSprite(can ? l.sprite : 60)}<div class="nm">${can ? esc(l.name) : '???'}<small>${can ? esc(l.stmt.replace(/^: /, '')) : ''}</small></div>` +
          `<span class="stars">${d ? '★'.repeat(d.stars) + '☆'.repeat(3 - d.stars) : ''}</span>` +
          (can ? `<button class="btn" data-fight="${l.id}">${d ? 'Rematch' : 'Fight'}</button>` : '') + '</div>';
      });
    });
  } else {
    html += `<p><b>INTOIT</b> teaches the basics of proving theorems in <a href="https://lean-lang.org" target="_blank" rel="noopener">Lean 4</a>, a programming language and proof assistant used for verified mathematics and software.</p>
      <p>The game runs entirely in your browser. To stay small it uses its own checker for the fragment of Lean it teaches (logic, natural numbers, quantifiers) rather than the real Lean compiler. Everything you type is genuine Lean 4 syntax; use <b>Check in real Lean ↗</b> in any battle to run your proof in the official web editor.</p>
      <p>Progress is stored only in this browser (<code>localStorage</code>). Nothing is sent anywhere.</p>
      <p class="fine">Sprites: Tiny Dungeon by Kenney (kenney.nl), CC0. Lean is a project of the Lean FRO and its community; this game is not affiliated with them.</p>
      <div class="row"><button class="btn danger" id="btn-wipe">Erase all progress</button></div>`;
  }
  const cb = onClose;
  openModal(html, cb);
  paintMini();
  $('modal-body').querySelectorAll('[data-tab]').forEach(b => { b.onclick = () => openBook(b.getAttribute('data-tab')); });
  $('modal-body').querySelectorAll('[data-fight]').forEach(b => {
    b.onclick = () => {
      const l = ALL.find(x => x.id === b.getAttribute('data-fight'));
      onClose = null; closeModal();
      if (!room || room.ri !== l.realm) buildRoom(l.realm, false);
      startBattle(l);
    };
  });
  const wipe = $('btn-wipe');
  if (wipe) wipe.onclick = () => {
    if (!window.confirm('Erase all progress and start over?')) return;
    save = blank(); persist();
    onClose = null; closeModal(); cur = null;
    refreshTitle(); show('title');
  };
}
function showEnding() {
  save.seenEnd = true; persist();
  sfx.win();
  const stars = ALL.reduce((n, l) => n + (save.done[l.id] ? save.done[l.id].stars : 0), 0);
  openModal(`<div class="victory"><h2>👑 Grand Proof-Master</h2>
    <p>The Dragon of Infinity bows its head. Every guardian has fallen to nothing but <em>reason</em>.</p>
    <div class="stars">${stars} / ${ALL.length * 3} ★</div></div>
    <p>You can now read and write real Lean 4 proofs: equalities and rewriting, implication, ∧ ∨ ¬ ↔, case analysis, induction, ∀ and ∃. That is the core of how every proof in Lean is built.</p>
    <h3>Where the road goes next</h3>
    <p>Real Lean has far more: automation that proves in one word what you did by hand (<code>simp</code>, <code>omega</code>, <code>decide</code>), a vast mathematical library (Mathlib), and a full programming language.</p>
    <ul>
      <li><a href="https://live.lean-lang.org" target="_blank" rel="noopener">live.lean-lang.org</a> — real Lean in your browser, nothing to install</li>
      <li><a href="https://adam.math.hhu.de/#/g/leanprover-community/nng4" target="_blank" rel="noopener">The Natural Number Game</a> — build arithmetic from scratch</li>
      <li><a href="https://lean-lang.org/theorem_proving_in_lean4/" target="_blank" rel="noopener">Theorem Proving in Lean 4</a> — the official book</li>
      <li><a href="https://leanprover-community.github.io/mathematics_in_lean/" target="_blank" rel="noopener">Mathematics in Lean</a> — proving real maths with Mathlib</li>
      <li><a href="https://lean-lang.org/functional_programming_in_lean/" target="_blank" rel="noopener">Functional Programming in Lean</a> — Lean as a programming language</li>
    </ul>
    <p class="fine">Rematch any guardian from the Spellbook → Bestiary to earn missing stars.</p>
    <div class="row" style="justify-content:center"><button class="btn primary big" id="btn-onward">Return to the dungeon</button></div>`);
  $('btn-onward').onclick = closeModal;
}

/* ───────── title & wiring ───────── */
function refreshTitle() {
  const has = doneCount() > 0;
  $('btn-continue').hidden = !has;
  $('btn-new').textContent = has ? 'New game (erase progress)' : 'Begin the descent';
  $('btn-new').classList.toggle('primary', !has);
  $('btn-sound').textContent = save.muted ? '🔇' : '🔊';
}
function enterWorld() {
  buildRoom(Math.min(save.realm || 0, REALMS.length - 1), false);
  show('world');
  $('map').focus();
  if (doneCount() === 0) toast('A slime blocks the way. Walk into it to begin!', 5000);
}
function wire() {
  $('btn-continue').onclick = enterWorld;
  $('btn-new').onclick = () => {
    if (doneCount() > 0 && !window.confirm('Erase all progress and start a new game?')) return;
    const muted = save.muted;
    save = blank(); save.muted = muted; persist();
    enterWorld();
  };
  $('btn-book').onclick = () => openBook('beasts');
  $('btn-sound').onclick = () => { save.muted = !save.muted; persist(); refreshTitle(); if (!save.muted) sfx.learn(); };
  $('modal-close').onclick = closeModal;
  $('modal').addEventListener('click', e => { if (e.target === $('modal')) closeModal(); });
  document.addEventListener('keydown', e => {
    if (e.key === 'Escape' && !$('modal').hidden) return closeModal();
    if (screen !== 'world' || !$('modal').hidden) return;
    const k = e.key.length === 1 ? e.key.toLowerCase() : e.key;
    if (['ArrowLeft', 'ArrowRight', 'ArrowUp', 'ArrowDown', 'a', 's', 'd', 'w'].includes(k)) { keys[k] = true; hero.path = []; e.preventDefault(); }
    if (k === 'b') openBook('beasts');
  });
  document.addEventListener('keyup', e => { const k = e.key.length === 1 ? e.key.toLowerCase() : e.key; keys[k] = false; });
  window.addEventListener('blur', () => { for (const k of Object.keys(keys)) keys[k] = false; });
  $('map').addEventListener('click', e => {
    const r = $('map').getBoundingClientRect();
    const tx = Math.floor((e.clientX - r.left) / r.width * MW), ty = Math.floor((e.clientY - r.top) / r.height * MH);
    hero.path = pathTo(tx, ty);
  });
  wireEditor();
}
let last = 0;
function frame(ms) {
  const t = ms / 1000, dt = Math.min(0.05, t - last);
  last = t;
  if (screen === 'world' && room) { updateWorld(dt); if (screen === 'world') drawWorld(t); }
  else if (screen === 'battle' && cur) { updateBattle(dt); drawBattle(t); }
  else if (screen === 'title') {
    const c = $('title-art').getContext('2d');
    c.clearRect(0, 0, 96, 32);
    [HERO, 108, 121, 110, 96].forEach((s, i) => sprite(c, s, 4 + i * 18 + (i ? 4 : 0), 8 + Math.round(Math.sin(t * 3 + i))));
  }
  requestAnimationFrame(frame);
}
wire();
refreshTitle();
show('title');
requestAnimationFrame(frame);
})();
