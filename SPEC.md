# Algo Grid — SPEC

Live: https://718labs.github.io/algo-grid/ (assets `?v=11` as of Dec 21, 2026)

## Purpose / audience
Data-structure and algorithm visualizer for coding-interview prep. Audience: interview candidates (incl. Formation fellows) who find abstract structures (backtracking, linked lists, iteration) hard to picture. Thesis: visualization makes the path of the code understandable; pattern recognition over memorization.

## Feature set (as built)
- 56 modules: 46 visualizers + 10 "★ Learn" teaching modules, one per group (Trees, Graphs, Arrays, Lists, Stack & Queue, Heap, Backtracking, Hashing & Tries, Strings, Sorting).
- Visualizers: tree traversals with live call stack/queue, BST search/insert, BFS/DFS/Dijkstra/topological sort, two pointers, sliding window, binary search, list reversal (pointer-flip and functional prepend/unprepend variant, Dec 21, 2026: new-list recursion, honest O(n²) append cost, accumulator bridge to O(n)), fast/slow pointers, monotonic stack, heap insert/extract/heapify, backtracking (subsets, permutations, combination sum, N-Queens, word search, parentheses) with growing recursion trees and pruned branches marked, hash-map internals, trie, union-find, islands, merge intervals, Kadane, prefix sums, rotated search, KMP, LCA, validate BST, 9 sorting modules with comparison/swap counters.
- Every module: full problem statement, precomputed steps (fwd/back, play, speed, keyboard), plain-language narration per step, code line sync, auxiliary-structure panel, output chips, editable inputs + randomize where applicable.
- Learn modules: concept first (what it is, diagram, operation costs), recognition patterns paired with concrete example problem wording (no bare slogans), "in your language" Python-vs-JavaScript support note, accordion problems ordered easy→hard with actual brute-force AND optimized solution code in JS and Python, debugger stepping of one problem with variables panel (changed values lit), optional "neat trick" math aside only where genuine.
- Debugger layout: desktop sticky code panel beside stage+variables+controls; mobile fixed bottom step toolbar, bounded code panel, highlighted executing line auto-centers inside the panel. Visualization, highlighted line, variables, and controls simultaneously visible; no page scroll back-and-forth, no horizontal code scrolling.
- Languages: Python + JavaScript only (Java considered, not approved). Template is language-extensible (`mod.langs`, `codeLangs{lang:[lines]}`, steps carry `lines{lang:i}`).

## Design / UX rules (718labs family)
- Responsive, modern, clean design; phone-first.
- Dark Grid family look where applicable; PNG favicon/apple-touch-icon (Safari ignores SVG-only favicons).
- No horizontal scrolling for code/content on a 360px phone; short code lines (<=41 chars) where code is shown.
- Content voice: plain, specific, no AI tells. Banned: "wearing a costume", "wearing [x]'s clothes", "in disguise" and that cute-metaphor family; verbal tics ("here's the thing", "the whole ___", "sit with that"); em-dash overuse; antithesis as a default move.

## Tech constraints
- Static site, vanilla JS, no build step, zero external requests.
- Deploy: GitHub Pages from `main` root under 718labs; relative paths only.

## Monetization stance
Free (Akito's decision Dec 19, 2026: plenty of paid DSA sites; ads would annoy and hurt focus). Free is the distribution strategy. Possible paid layer later: progress tracking, review queue, cohort licensing (e.g. Formation). Not built.

## Tests
`node test-pilot.js` — module builds, Learn-module structure, step line ranges both languages, solution checks, banned phrases, cache-bust version.

## Open / next
- Suggestions not yet approved: pattern-recognition index, predict-next-step mode, deep links + module search, local progress/review queue, printable complexity cheat sheet.
- Landing-page card may understate module count (45→56).
