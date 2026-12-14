# INTOIT — a proving adventure in Lean 4

A small fantasy dungeon game that teaches the basics of theorem proving in
[Lean 4](https://lean-lang.org). Every monster is warded by a theorem; you defeat it by
typing a real Lean tactic proof.

35 encounters across 6 realms: `rfl`, `exact`, `rw` → `intro`, `apply` → `∧ ∨ ↔` →
`¬`, `False`, `by_cases` → induction on `Nat` → `∀` and `∃`.

## Run it

It is a static site with no build step and no dependencies. Serve the folder with anything:

```bash
python3 -m http.server 8000
```

## Deploy (Cloudflare Pages)

Create a Pages project from this repository with **no build command** and the output
directory set to `/` (the repo root). The whole site is about 100 KB. There is no backend;
player progress lives in the browser's `localStorage`.

## How proofs are checked

Real Lean cannot run in a browser without a server or a very large download, so the game
ships its own small checker (`js/lean.js`) for the fragment it teaches: propositional
logic, `Nat` arithmetic with `+` and `*`, and `∀`/`∃` over `Nat`. It accepts real Lean 4
syntax, and each battle has a "Check in real Lean" link that opens the proof in
live.lean-lang.org.

It is a teaching simulator, not Lean. Known differences: automation tactics (`simp`,
`omega`, `decide`, …) are deliberately disabled, and anything outside the fragment is
rejected with an explanation.

## Tests

```bash
node tests/run.js
```

runs every level's reference solutions, plus a set of must-fail scripts, through the
game's checker. To also confirm that real Lean agrees on each case:

```bash
LEAN=/path/to/lean node tests/run.js
```

## Adding levels

Levels live in `js/levels.js`: a statement in Lean binder syntax, lesson text, hints, a
reference solution (`sol`) and optional alternatives (`alts`), which the tests check.

## Credits

Sprites: [Tiny Dungeon](https://kenney.nl/assets/tiny-dungeon) by Kenney, CC0
(see `assets/LICENSE-kenney.txt`). This project is not affiliated with the Lean FRO.
