# Algo Grid

Data-structure & traversal visualizer — sibling to DP Grid.
Live: https://718labs.github.io/algo-grid/

56 modules (46 visualizers + 10 teaching modules): tree traversals (pre/in/post/level) with live call stack & queue,
BST search/insert, graph BFS/DFS/Dijkstra/topological sort, two pointers,
sliding window, binary search, linked-list reversal (pointer-flip, plus functional prepend/unprepend variant), fast & slow pointers,
valid parentheses, monotonic stack, queue from two stacks, heap
insert/extract and heapify, plus a Backtracking group:
subsets, permutations, combination sum, N-Queens, word search and
generate parentheses — recursion trees that grow as the search explores,
pruned branches marked ✗ — plus hash map internals (collisions, resize/
rehash), trie insert/search/autocomplete, union-find with path compression,
number of islands, merge intervals, Kadane's algorithm, prefix sums,
rotated-array search, KMP string matching, lowest common ancestor,
validate BST, and a nine-module Sorting group: bubble (early exit),
insertion, selection, shell, mergesort, quicksort partition, heapsort,
counting sort and LSD radix sort — bars view with live comparison/swap
counters, stability and in-place notes in every statement. Every module: full problem statement, precomputed
steps (fwd/back), plain-language explanation per step, code line sync,
auxiliary-structure panel, output chips. Vanilla JS, zero external requests.

Deploy: GitHub Pages, branch main, root. Source in ~/workspace/algo-grid.

Teaching-template pilot (Dec 19, 2026): "★ Learn: Heap" (Heap group) and
"★ Learn: Linked List" (Lists group) add, per module: (1) concept first —
what it is, diagram, operation costs, recognition patterns, and an
"In your language" note (Python heapq vs hand-written JS heap class;
deque is not an interview linked list); (2) three LeetCode-style problems
with statement/examples/constraints/brute-vs-optimized/complexity;
(3) a debugger-style stepped solution — Python/JavaScript code toggle with
executing-line highlight, variables panel (changed values lit), play and
step fwd/back. Template: module provides teach{concept,langNote,problems},
code + codePy, and steps carrying line, linePy, vars[[name,value],...].
Rollout to other modules = fill in that shape; engine plumbing is shared.
Checks: node test-pilot.js
Optional teach.trick / problem.trick: "✦ Neat trick" aside for a genuine
mathematical shortcut (formula, why it works, complexity gain) — Heap pilot
has heapify-is-O(n) (geometric series); Linked List has none, deliberately.
Languages: pilot is Python + JavaScript only. Template is language-extensible
(mod.langs list drives generated toggle buttons; codeLangs{lang:[...]} and
step lines{lang:i} maps) so a third language can slot in without redesign.

Full rollout (Dec 19, 2026): every group now has a ★ Learn module —
Trees, Graphs, Arrays, Lists, Stack & Queue, Heap, Backtracking,
Hashing & Tries, Strings, Sorting (56 modules total). Each: concept +
diagram + costs, recognition patterns with concrete problem wording,
"In your language" Python-vs-JS note, accordion problems ordered
easy→hard with brute-force AND optimized solution code in JS and
Python (language toggle), debugger stepping with variables panel.
Debugger layout: desktop sticky code panel beside stage; mobile fixed
step toolbar + bounded auto-centering code panel. Assets v11.
