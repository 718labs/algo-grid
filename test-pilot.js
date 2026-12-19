'use strict';
/* Node checks for the teaching-template pilot (Heap + Linked List).
   Run: node test-pilot.js */
const assert = require('assert');
const { MODULES, ST } = require('./app.js');

assert.strictEqual(MODULES.length, 47, '45 existing + 2 pilot modules');
for (const m of MODULES) assert.ok(ST[m.id], `statement exists for ${m.id}`);

for (const id of ['heaplearn', 'listlearn']) {
  const m = MODULES.find(x => x.id === id);
  assert.ok(m, `${id} registered`);
  const mod = m.make();
  // template shape
  assert.ok(mod.teach && mod.teach.concept.length > 500, `${id} concept present`);
  assert.ok(/Python/.test(mod.teach.langNote) && /JavaScript/.test(mod.teach.langNote),
    `${id} language note covers Python + JS`);
  assert.strictEqual(mod.teach.problems.length, 3, `${id} has 3 problems`);
  for (const p of mod.teach.problems) {
    for (const f of ['title','diff','statement','constraints','brute','optimized','complexity'])
      assert.ok(p[f] && p[f].length > 3, `${id}/${p.title} has ${f}`);
    assert.ok(p.examples.length >= 2, `${id}/${p.title} examples`);
  }
  assert.ok(mod.code.length > 5 && mod.codePy.length > 5, `${id} both code tabs`);
  assert.deepStrictEqual(mod.langs, ['js','py'], `${id} Python+JS only (no Java yet)`);
  // debugger steps
  const inp = {}; mod.inputs().forEach(f => inp[f.id] = f.val);
  const steps = mod.build(inp);
  assert.ok(steps.length >= 10, `${id} has a real step sequence (${steps.length})`);
  steps.forEach((s, i) => {
    assert.ok(s.explain && s.explain.length > 10, `${id} step ${i} narration`);
    assert.ok(s.view && s.view.length > 20, `${id} step ${i} visual`);
    assert.ok(Number.isInteger(s.line) && s.line >= 0 && s.line < mod.code.length,
      `${id} step ${i} JS line ${s.line} in range`);
    assert.ok(Number.isInteger(s.linePy) && s.linePy >= 0 && s.linePy < mod.codePy.length,
      `${id} step ${i} Python line ${s.linePy} in range`);
    assert.deepStrictEqual(Object.keys(s.lines).sort(), ['js','py'],
      `${id} step ${i} lines map is language-extensible`);
    assert.strictEqual(s.lines.js, s.line); assert.strictEqual(s.lines.py, s.linePy);
    assert.ok(Array.isArray(s.vars) && s.vars.length >= 4, `${id} step ${i} variables panel`);
    for (const [n, v] of s.vars) {
      assert.ok(typeof n === 'string' && n.length, `${id} step ${i} var name`);
      assert.ok(typeof v === 'string' && v.length && !/undefined|NaN/.test(v),
        `${id} step ${i} var ${n} = "${v}"`);
    }
    assert.ok(!/undefined/.test(s.explain), `${id} step ${i} narration clean`);
  });
  console.log(`${id}: ${steps.length} steps, JS ${mod.code.length} lines, Python ${mod.codePy.length} lines — OK`);
}

// correctness of the stepped solutions
const heap = MODULES.find(m => m.id === 'heaplearn').make();
let steps = heap.build({ nums: '3,2,1,5,6,4', k: '2' });
assert.deepStrictEqual(steps[steps.length - 1].out, [5], 'kth largest k=2 is 5');
steps = heap.build({ nums: '3,2,3,1,2,4,5,5,6', k: '4' });
assert.deepStrictEqual(steps[steps.length - 1].out, [4], 'kth largest k=4 is 4');
steps = heap.build({ nums: '9,1,8,2,7', k: '1' });
assert.deepStrictEqual(steps[steps.length - 1].out, [9], 'k=1 is the max');
assert.ok(heap.codePy.join('\n').includes('heapq'), 'Python tab uses heapq');
assert.ok(heap.code.join('\n').includes('class MinHeap'), 'JS tab includes heap class');

const list = MODULES.find(m => m.id === 'listlearn').make();
steps = list.build({ arr: '1,2,3,4,5' });
assert.deepStrictEqual(steps[steps.length - 1].out, [5,4,3,2,1], 'list reversed');
steps = list.build({ arr: '7' });
assert.deepStrictEqual(steps[steps.length - 1].out, [7], 'single node');
const lastVars = Object.fromEntries(steps[steps.length - 1].vars);
assert.strictEqual(lastVars.curr, 'null', 'curr ends null');
assert.ok(/deque/.test(list.teach.langNote), 'deque caveat present');

// every pre-existing module still builds with default inputs
for (const m of MODULES) {
  const mod = m.make();
  const inp = {}; mod.inputs().forEach(f => { if (f.type !== 'button') inp[f.id] = f.val; });
  const st = mod.build(inp);
  assert.ok(st.length > 0, `${m.id} builds`);
  st.forEach((s, i) => assert.ok(s.line >= 0 && s.line < mod.code.length,
    `${m.id} step ${i} line in range`));
}
console.log(`all ${MODULES.length} modules build; pilot checks passed`);

// neat-trick callouts: genuine one on Heap, none forced on Linked List
const heapMod = MODULES.find(m => m.id === 'heaplearn').make();
assert.ok(heapMod.teach.trick && /O\(n\)/.test(heapMod.teach.trick.body),
  'heap trick: heapify O(n) geometric series');
const listMod = MODULES.find(m => m.id === 'listlearn').make();
assert.ok(!listMod.teach.trick, 'no forced trick on linked list');
console.log('trick callouts + language structure OK');
