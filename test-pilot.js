'use strict';
/* Node checks for the teaching-template pilot (Heap + Linked List).
   Run: node test-pilot.js */
const assert = require('assert');
const { MODULES, ST } = require('./app.js');

assert.strictEqual(MODULES.length, 56, '46 visualizers + 10 learn modules');
for (const m of MODULES) assert.ok(ST[m.id], `statement exists for ${m.id}`);

const LEARN=['treeslearn','graphslearn','arrayslearn','listlearn','stacklearn','heaplearn','backtracklearn','hashlearn','stringslearn','sortlearn'];
for (const id of LEARN) {
  const m = MODULES.find(x => x.id === id);
  assert.ok(m, `${id} registered`);
  const mod = m.make();
  // template shape
  assert.ok(mod.teach && mod.teach.concept.length > 500, `${id} concept present`);
  assert.ok(/Python/.test(mod.teach.langNote) && /JavaScript/.test(mod.teach.langNote),
    `${id} language note covers Python + JS`);
  assert.ok(mod.teach.problems.length >= 3, `${id} has >=3 problems`);
  const rank=d=>d.startsWith('Easy')?0:d.startsWith('Medium')?1:2;
  const ranks=mod.teach.problems.map(p=>rank(p.diff));
  assert.deepStrictEqual(ranks,[...ranks].sort((a,b)=>a-b),`${id} problems easy->hard`);
  assert.strictEqual(mod.teach.problems.filter(p=>/stepped below/.test(p.diff)).length,1,`${id} one stepped problem`);
  for (const p of mod.teach.problems) {
    for (const f of ['title','diff','statement','constraints','brute','optimized','complexity'])
      assert.ok(p[f] && p[f].length > 3, `${id}/${p.title} has ${f}`);
    assert.ok(p.examples.length >= 2, `${id}/${p.title} examples`);
    for (const cf of ['bruteCode','optCode']) {
      assert.ok(p[cf] && p[cf].js.length && p[cf].py.length, `${id}/${p.title} ${cf} js+py`);
      for (const l of ['js','py']) for (const ln of p[cf][l])
        assert.ok(ln.length <= 41, `${id}/${p.title} ${cf}.${l} line ${ln.length} chars: ${ln}`);
    }
  }
  assert.ok(mod.code.length > 5 && mod.codePy.length > 5, `${id} both code tabs`);
  assert.deepStrictEqual(mod.langs, ['js','py'], `${id} Python+JS only (no Java yet)`);
  // debugger steps
  const inp = {}; mod.inputs().forEach(f => inp[f.id] = f.val);
  const steps = mod.build(inp);
  assert.ok(steps.length >= 10, `${id} has a real step sequence (${steps.length})`);
  steps.forEach((s, i) => {
    assert.ok(s.explain && s.explain.length > 10, `${id} step ${i} narration`);
    const viewHtml=typeof s.view==='function'?s.view():s.view;
    assert.ok(viewHtml && viewHtml.length > 20, `${id} step ${i} visual`);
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

// code panel: full-width card, no horizontal scrolling, short pilot lines
const fs = require('fs');
const html = fs.readFileSync(__dirname + '/index.html', 'utf8');
const css = fs.readFileSync(__dirname + '/style.css', 'utf8');
const appJs = fs.readFileSync(__dirname + '/app.js', 'utf8');
assert.ok(html.includes('id="code-card"'), 'code lives in its own full-width card');
assert.ok(!/id="side-card"[\s\S]*?id="code"/.test(html.split('id="code-card"')[0].split('id="side-card"')[1] || ''),
  'code is not inside the narrow side card');
assert.ok(/grid-template-areas:[^}]*"stage code"/.test(css), 'desktop: stage beside code');
assert.ok(/#code-card\{position:sticky/.test(css), 'desktop: code card sticky/follows scroll');
assert.ok(/overflow-y:auto/.test(css), 'code panel internal vertical scroll');
assert.ok(/position:fixed[^}]*bottom:0/.test(css), 'mobile: fixed step-control toolbar');
assert.ok(appJs.includes('scrollHotLine'), 'executing line auto-scrolls into view in panel');
assert.ok(appJs.includes("querySelector('.ln.hot')"), 'auto-scroll targets highlighted line');
assert.ok(/#code\{[^}]*overflow-x:hidden/.test(css), 'code panel never scrolls horizontally');
assert.ok(/#code \.ln\{[^}]*white-space:pre-wrap/.test(css), 'soft-wrap fallback, nothing clipped');
assert.ok(html.includes('style.css?v=11') && html.includes('app.js?v=11'), 'assets cache-busted to v11');
for (const id of LEARN) {
  const mod = MODULES.find(m => m.id === id).make();
  for (const [lang, code] of [['js', mod.code], ['py', mod.codePy]]) {
    const max = Math.max(...code.map(l => l.length));
    // 360px phone: ~288px usable in the code card; at the 11.5px clamp
    // floor a mono char is ~6.9px, so <=41 chars fits with no wrap.
    assert.ok(max <= 41, `${id} ${lang} longest line ${max} chars fits 360px phone`);
    console.log(`${id} ${lang}: longest code line ${max} chars`);
  }
}
console.log('code panel layout checks OK');

// functional reverse variant: correctness, honest O(n^2) walk count, line ranges
const rfn = MODULES.find(m => m.id === 'reversefn');
assert.ok(rfn && rfn.group === 'Lists', 'reversefn registered in Lists');
const rfnMod = rfn.make();
assert.deepStrictEqual(rfnMod.langs, ['js','py'], 'reversefn JS+Python');
for (const [lang, code] of [['js', rfnMod.code], ['py', rfnMod.codePy]])
  for (const ln of code)
    assert.ok(ln.length <= 41, `reversefn ${lang} line ${ln.length} chars: ${ln}`);
assert.ok(rfnMod.codePy.join('\n').includes('def prepend') &&
          rfnMod.codePy.join('\n').includes('def unprepend') &&
          rfnMod.codePy.join('\n').includes('def append') &&
          rfnMod.codePy.join('\n').includes('def reverse'),
  'reversefn Python shows both primitives + append + reverse');
let rsteps = rfnMod.build({ arr: '1,2,3,4,5' });
assert.deepStrictEqual(rsteps[rsteps.length - 1].out, [5,4,3,2,1],
  'functional reverse result');
assert.ok(/O\(n²\)/.test(rsteps[rsteps.length - 1].explain),
  'functional reverse states O(n²) honestly');
assert.ok(/accumulator/.test(rsteps[rsteps.length - 1].explain),
  'functional reverse names accumulator bridge');
rsteps.forEach((s, i) => {
  assert.ok(s.line >= 0 && s.line < rfnMod.code.length, `reversefn step ${i} JS line`);
  assert.ok(s.linePy >= 0 && s.linePy < rfnMod.codePy.length, `reversefn step ${i} Py line`);
  assert.deepStrictEqual(Object.keys(s.lines).sort(), ['js','py'],
    `reversefn step ${i} lines map`);
  assert.ok(Array.isArray(s.vars) && s.vars.length >= 4, `reversefn step ${i} vars`);
  assert.ok(!/undefined|NaN/.test(s.explain), `reversefn step ${i} narration clean`);
});
rsteps = rfnMod.build({ arr: '7' });
assert.deepStrictEqual(rsteps[rsteps.length - 1].out, [7], 'functional reverse single');
console.log('functional reverse variant OK');

// every group has a Learn module
for (const g of [...new Set(MODULES.map(m=>m.group))])
  assert.ok(MODULES.some(m=>m.group===g && /learn$/.test(m.id)), `${g} has Learn module`);
console.log('all groups covered by Learn modules');
