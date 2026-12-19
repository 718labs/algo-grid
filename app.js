'use strict';
/* Algo Grid — traversal & data-structure visualizer. Vanilla JS, no deps. */
const $=s=>typeof document!=='undefined'?document.querySelector(s):null;
const esc=s=>String(s).replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const rnd=(a,b)=>a+Math.floor(Math.random()*(b-a+1));
const shuffle=a=>{a=[...a];for(let i=a.length-1;i>0;i--){const j=rnd(0,i);[a[i],a[j]]=[a[j],a[i]];}return a;};

/* ---------- pure logic (tested in node) ---------- */
function treeFromLevel(arr){const n=arr.map(v=>v==null?null:{v,l:null,r:null});
  n.forEach((node,i)=>{if(!node)return;node.l=n[2*i+1]||null;node.r=n[2*i+2]||null;});return n[0]||null;}
function traversals(root){const pre=[],inn=[],post=[],level=[];
  (function f(n){if(!n)return;pre.push(n.v);f(n.l);f(n.r);})(root);
  (function f(n){if(!n)return;f(n.l);inn.push(n.v);f(n.r);})(root);
  (function f(n){if(!n)return;f(n.l);f(n.r);post.push(n.v);})(root);
  const q=root?[root]:[];while(q.length){const n=q.shift();level.push(n.v);if(n.l)q.push(n.l);if(n.r)q.push(n.r);}
  return{pre,inn,post,level};}
const GRAPH={nodes:['A','B','C','D','E','F'],
  edges:[['A','B',4],['A','C',2],['B','C',1],['B','D',5],['C','D',8],['C','E',10],['D','E',2],['D','F',6],['E','F',3]],
  pos:{A:[70,90],B:[230,40],C:[230,150],D:[400,90],E:[400,210],F:[560,150]}};
function adjOf(g,dir){const adj={};g.nodes.forEach(n=>adj[n]=[]);
  g.edges.forEach(([u,v,w])=>{adj[u].push([v,w]);if(!dir)adj[v].push([u,w]);});return adj;}
function dijkstra(g,src){const adj=adjOf(g),dist={},done=new Set();
  g.nodes.forEach(n=>dist[n]=Infinity);dist[src]=0;
  while(done.size<g.nodes.length){let u=null,best=Infinity;
    for(const n of g.nodes)if(!done.has(n)&&dist[n]<best){best=dist[n];u=n;}
    if(u===null)break;done.add(u);
    for(const[v,w]of adj[u])if(dist[u]+w<dist[v])dist[v]=dist[u]+w;}
  return dist;}
const DAG={nodes:['A','B','C','D','E','F'],
  edges:[['A','C'],['A','D'],['B','D'],['B','E'],['C','F'],['D','F'],['E','F']],
  pos:{A:[70,60],B:[70,190],C:[250,40],D:[250,130],E:[250,220],F:[440,130]}};
function topoSort(g){const adj=adjOf(g,true),indeg={};g.nodes.forEach(n=>indeg[n]=0);
  g.edges.forEach(([,v])=>indeg[v]++);const q=g.nodes.filter(n=>indeg[n]===0),out=[];
  while(q.length){const u=q.shift();out.push(u);for(const[v]of adj[u])if(--indeg[v]===0)q.push(v);}
  return out;}
function twoPointer(a,t){let l=0,r=a.length-1;while(l<r){const s=a[l]+a[r];
  if(s===t)return[l,r];s<t?l++:r--;}return null;}
function slidingMax(a,k){let s=a.slice(0,k).reduce((x,y)=>x+y,0),best=s,bi=0;
  for(let i=k;i<a.length;i++){s+=a[i]-a[i-k];if(s>best){best=s;bi=i-k+1;}}return{best,bi};}
function binSearch(a,t){let l=0,r=a.length-1;while(l<=r){const m=(l+r)>>1;
  if(a[m]===t)return m;a[m]<t?l=m+1:r=m-1;}return -1;}
function nextGreater(a){const out=Array(a.length).fill(-1),st=[];
  a.forEach((v,i)=>{while(st.length&&a[st[st.length-1]]<v)out[st.pop()]=v;st.push(i);});return out;}
function heapExtractAll(a){const h=[...a],out=[];
  const down=i=>{for(;;){let m=i;const l=2*i+1,r=l+1;
    if(l<h.length&&h[l]<h[m])m=l;if(r<h.length&&h[r]<h[m])m=r;
    if(m===i)break;[h[i],h[m]]=[h[m],h[i]];i=m;}};
  for(let i=(h.length>>1)-1;i>=0;i--)down(i);
  while(h.length){out.push(h[0]);const last=h.pop();if(h.length){h[0]=last;down(0);}}
  return out;}
function subsets(a){const out=[];
  (function f(s,p){out.push([...p]);for(let i=s;i<a.length;i++){p.push(a[i]);f(i+1,p);p.pop();}})(0,[]);
  return out;}
function permutations(a){const out=[],used=Array(a.length).fill(false);
  (function f(p){if(p.length===a.length){out.push([...p]);return;}
    for(let i=0;i<a.length;i++){if(used[i])continue;used[i]=true;p.push(a[i]);f(p);p.pop();used[i]=false;}})([]);
  return out;}
function combinationSum(c,t){const cand=[...new Set(c)].filter(x=>x>0).sort((x,y)=>x-y),out=[];
  (function f(s,p,sum){if(sum===t){out.push([...p]);return;}
    for(let i=s;i<cand.length;i++){if(sum+cand[i]>t)break;p.push(cand[i]);f(i,p,sum+cand[i]);p.pop();}})(0,[],0);
  return out;}
function nQueens(n){const sols=[],cols=[];
  const safe=(r,c)=>cols.every((qc,qr)=>qc!==c&&Math.abs(qc-c)!==r-qr);
  (function f(r){if(r===n){sols.push([...cols]);return;}
    for(let c=0;c<n;c++)if(safe(r,c)){cols.push(c);f(r+1);cols.pop();}})(0);
  return sols;}
function wordSearch(board,word){const R=board.length,C=board[0]?board[0].length:0,seen=new Set();
  const dfs=(r,c,i)=>{if(i===word.length)return true;
    if(r<0||c<0||r>=R||c>=C||seen.has(r+','+c)||board[r][c]!==word[i])return false;
    seen.add(r+','+c);
    const ok=dfs(r+1,c,i+1)||dfs(r-1,c,i+1)||dfs(r,c+1,i+1)||dfs(r,c-1,i+1);
    seen.delete(r+','+c);return ok;};
  for(let r=0;r<R;r++)for(let c=0;c<C;c++)if(dfs(r,c,0))return true;
  return false;}
function genParens(n){const out=[];
  (function f(s,o,c){if(s.length===2*n){out.push(s);return;}
    if(o<n)f(s+'(',o+1,c);if(c<o)f(s+')',o,c+1);})('',0,0);
  return out;}
if(typeof module!=='undefined')module.exports={treeFromLevel,traversals,dijkstra,topoSort,
  twoPointer,slidingMax,binSearch,nextGreater,heapExtractAll,GRAPH,DAG,
  subsets,permutations,combinationSum,nQueens,wordSearch,genParens};

/* ---------- render helpers ---------- */
function layoutTree(root){let x=0;const pos=new Map();let maxD=0;
  (function f(n,d){if(!n)return;f(n.l,d+1);pos.set(n,{x:x++,d});maxD=Math.max(maxD,d);f(n.r,d+1);})(root,0);
  return{pos,w:Math.max(x,1),h:maxD+1};}
function svgTree(root,st={}){if(!root)return'<p class="aux-empty">Empty tree</p>';
  const{pos,w,h}=layoutTree(root),W=Math.max(w*74,320),H=h*86+30;
  const X=n=>40+pos.get(n).x*(W-80)/Math.max(w-1,1)+(w===1?(W-80)/2:0);
  const Y=n=>42+pos.get(n).d*86;let s=`<svg viewBox="0 0 ${W} ${H}" role="img">`;
  (function edges(n){if(!n)return;[n.l,n.r].forEach(c=>{if(!c)return;
    const hot=st.hotEdge&&st.hotEdge[0]===n&&st.hotEdge[1]===c;
    s+=`<line class="edge${hot?' hot':''}" x1="${X(n)}" y1="${Y(n)}" x2="${X(c)}" y2="${Y(c)}"/>`;edges(c);});})(root);
  (function nodes(n){if(!n)return;
    const cls=n===st.cur?'cur':st.done&&st.done.has(n)?'done':st.frontier&&st.frontier.has(n)?'frontier':'';
    s+=`<g class="node ${cls}"><circle cx="${X(n)}" cy="${Y(n)}" r="24"/><text x="${X(n)}" y="${Y(n)}">${esc(n.v)}</text></g>`;
    if(st.labels&&st.labels.get(n))s+=`<text class="ptr-lbl" x="${X(n)}" y="${Y(n)-32}">${esc(st.labels.get(n))}</text>`;
    nodes(n.l);nodes(n.r);})(root);
  return s+'</svg>';}
function svgGraph(g,st={}){const W=640,H=270;let s=`<svg viewBox="0 0 ${W} ${H}" role="img">`;
  const P=n=>g.pos[n];
  g.edges.forEach(([u,v,w])=>{const hot=st.hotEdge&&((st.hotEdge[0]===u&&st.hotEdge[1]===v)||(!st.directed&&st.hotEdge[0]===v&&st.hotEdge[1]===u));
    const[x1,y1]=P(u),[x2,y2]=P(v);
    s+=`<line class="edge${hot?' hot':''}" x1="${x1}" y1="${y1}" x2="${x2}" y2="${y2}"/>`;
    if(st.directed){const a=Math.atan2(y2-y1,x2-x1),tx=x2-28*Math.cos(a),ty=y2-28*Math.sin(a);
      s+=`<path d="M${tx} ${ty} l${-11*Math.cos(a-.42)} ${-11*Math.sin(a-.42)} M${tx} ${ty} l${-11*Math.cos(a+.42)} ${-11*Math.sin(a+.42)}" stroke="#8b949e" stroke-width="2.5" fill="none"/>`;}
    if(w!=null)s+=`<text class="edge-lbl" x="${(x1+x2)/2}" y="${(y1+y2)/2-7}">${w}</text>`;});
  g.nodes.forEach(n=>{const[x,y]=P(n);
    const cls=n===st.cur?'cur':st.done&&st.done.has(n)?'done':st.frontier&&st.frontier.has(n)?'frontier':'';
    s+=`<g class="node ${cls}"><circle cx="${x}" cy="${y}" r="24"/><text x="${x}" y="${y}">${n}</text></g>`;
    if(st.sub&&st.sub[n]!=null)s+=`<text class="edge-lbl" x="${x}" y="${y+42}">${esc(st.sub[n])}</text>`;});
  return s+'</svg>';}
function arrHtml(a,st={}){return'<div class="arr-wrap"><div class="arr">'+a.map((v,i)=>{
  const cls=i===st.cur?'cur':st.done&&st.done.has(i)?'done':st.win&&st.win.has(i)?'win':st.out&&st.out.has(i)?'out':'in';
  const ptr=st.ptrs&&st.ptrs[i]?`<span class="ptr">${esc(st.ptrs[i])}</span>`:'';
  return`<div class="cell ${cls}">${ptr}${esc(v)}<small>${i}</small></div>`;}).join('')+'</div></div>';}
function listHtml(vals,st={}){let s='<div class="listrow">';
  vals.forEach((v,i)=>{const cls=i===st.cur?'cur':st.done&&st.done.has(i)?'done':st.frontier&&st.frontier.has(i)?'frontier':'';
    const ptr=st.ptrs&&st.ptrs[i]?`<span class="ptr">${esc(st.ptrs[i])}</span>`:'';
    s+=`<div class="lnode ${cls}">${ptr}${esc(v)}</div>`;
    s+=i<vals.length-1?`<span class="arrow${st.hotArrow===i?' hot':''}">→</span>`:'<span class="arrow">→</span><span class="null">null</span>';});
  if(st.cycleTo!=null)s+=`<span class="arrow hot">↩ back to index ${st.cycleTo}</span>`;
  return s+'</div>';}
const stackHtml=(items,label)=>items.length?
  `<div class="stackbox">${items.map((v,i)=>`<div class="frame${i===items.length-1?' top':''}">${esc(v)}</div>`).join('')}</div><p class="aux-empty">↑ top of ${label||'stack'}</p>`
  :'<p class="aux-empty">(empty)</p>';
const queueHtml=items=>items.length?
  `<div class="qbox">${items.map((v,i)=>`<div class="frame${i===0?' top':''}">${esc(v)}</div>`).join('')}</div><p class="aux-empty">← front of queue</p>`
  :'<p class="aux-empty">(empty)</p>';
function tableHtml(headers,rows){return'<table class="aux-t"><tr>'+headers.map(h=>`<th>${esc(h)}</th>`).join('')+'</tr>'+
  rows.map(r=>'<tr>'+r.map(c=>`<td class="${c.cls||''}">${esc(c.v)}</td>`).join('')+'</tr>').join('')+'</table>';}
const chips=a=>a.map(v=>`<span class="out-chip">${esc(v)}</span>`).join('');

/* ---------- statements ---------- */
const ST={
pre:{t:'Pre-order Traversal',tag:'Tree DFS · Easy',body:`<p><b>Problem.</b> Visit every node of a binary tree in <b>root → left → right</b> order. The node is processed the moment you first arrive at it, before either subtree.</p><p><b>Example.</b> Tree <code>4(2(1,3),6(5,7))</code> → <code>4,2,1,3,6,5,7</code>.</p><p><b>Recognize it:</b> copying/serializing a tree, "process parent before children", prefix expression of an expression tree.</p><p><b>Complexity:</b> O(n) time, O(h) call-stack space (h = height).</p>`},
inn:{t:'In-order Traversal',tag:'Tree DFS · Easy',body:`<p><b>Problem.</b> Visit <b>left → root → right</b>. On a binary search tree this emits values in sorted order — the single most useful traversal fact in interviews.</p><p><b>Example.</b> BST <code>4(2(1,3),6(5,7))</code> → <code>1,2,3,4,5,6,7</code>.</p><p><b>Recognize it:</b> kth smallest in a BST, validate a BST, anything "sorted order from a tree".</p><p><b>Complexity:</b> O(n) time, O(h) stack.</p>`},
post:{t:'Post-order Traversal',tag:'Tree DFS · Easy',body:`<p><b>Problem.</b> Visit <b>left → right → root</b>: children are fully processed before their parent. Watch the call stack — a frame only emits its value after both recursive calls return.</p><p><b>Example.</b> <code>4(2(1,3),6(5,7))</code> → <code>1,3,2,5,7,6,4</code>.</p><p><b>Recognize it:</b> deleting/freeing a tree, subtree sizes/heights, evaluating expression trees, "answer depends on children's answers".</p><p><b>Complexity:</b> O(n) time, O(h) stack.</p>`},
level:{t:'Level-order Traversal (BFS)',tag:'Tree BFS · Easy',body:`<p><b>Problem.</b> Visit nodes level by level, top to bottom, left to right, using a <b>queue</b>: dequeue a node, emit it, enqueue its children.</p><p><b>Example.</b> <code>4(2(1,3),6(5,7))</code> → <code>4,2,6,1,3,5,7</code>.</p><p><b>Recognize it:</b> shortest path in an unweighted tree/graph, right-side view, zigzag order, minimum depth.</p><p><b>Complexity:</b> O(n) time, O(w) queue space (w = max width).</p>`},
bst:{t:'BST Search & Insert',tag:'Binary Search Tree · Easy',body:`<p><b>Problem.</b> In a BST every left descendant is smaller and every right descendant larger. Search/insert walks one root-to-leaf path, going left or right by comparison — never exploring both sides.</p><p><b>Example.</b> Insert 8 into <code>4(2(1,3),6(5,7))</code>: 8&gt;4 right, 8&gt;6 right, 8&gt;7 right → new right child of 7.</p><p><b>Recognize it:</b> ordered set/map, floor/ceiling, "log-time lookup with sorted order".</p><p><b>Complexity:</b> O(h) — O(log n) balanced, O(n) degenerate.</p>`},
bfs:{t:'Graph BFS',tag:'Graph Search · Easy',body:`<p><b>Problem.</b> Explore a graph in widening rings from a start node using a <b>queue</b>. First time BFS reaches a node is via a shortest path (in edges).</p><p><b>Example.</b> From A: neighbors enter the queue before their neighbors do.</p><p><b>Recognize it:</b> shortest path in unweighted graph, minimum steps, flood fill, word ladder.</p><p><b>Complexity:</b> O(V+E) time and space.</p>`},
dfs:{t:'Graph DFS (iterative)',tag:'Graph Search · Easy',body:`<p><b>Problem.</b> Dive as deep as possible before backtracking, using an explicit <b>stack</b> instead of recursion. Mark visited when pushing so no node enters twice.</p><p><b>Example.</b> From A, DFS commits to one branch to its end before trying siblings.</p><p><b>Recognize it:</b> connected components, cycle detection, path existence, island counting.</p><p><b>Complexity:</b> O(V+E) time and space.</p>`},
dijkstra:{t:"Dijkstra's Shortest Path",tag:'Weighted Graph · Medium',body:`<p><b>Problem.</b> With non-negative edge weights, repeatedly <b>settle</b> the unsettled node with the smallest tentative distance, then relax its edges. Once settled, a distance is final.</p><p><b>Example.</b> A→C direct costs 2, beating A→B→C at 4+1 — relaxation finds this.</p><p><b>Recognize it:</b> cheapest route, network delay, minimum cost with positive weights. Negative weights → Bellman-Ford.</p><p><b>Complexity:</b> O(E log V) with a priority queue.</p>`},
topo:{t:'Topological Sort (Kahn)',tag:'DAG · Medium',body:`<p><b>Problem.</b> Order tasks so every dependency comes first. Repeatedly remove a node with <b>indegree 0</b> (nothing left pointing at it), decrementing its neighbors.</p><p><b>Example.</b> Course prerequisites: a course becomes takeable when its prereq count hits zero.</p><p><b>Recognize it:</b> build order, course schedule, dependency resolution; leftover nodes ⇒ cycle.</p><p><b>Complexity:</b> O(V+E).</p>`},
twopointer:{t:'Two Pointers — Pair Sum',tag:'Array · Easy',body:`<p><b>Problem.</b> In a <b>sorted</b> array, find two values summing to a target. Pointers start at both ends; too small → move left up, too big → move right down. Each step eliminates a whole row/column of pairs.</p><p><b>Example.</b> <code>[1,3,4,6,8,11]</code>, target 10 → 4+6.</p><p><b>Recognize it:</b> sorted input + pair/triple sum, palindrome checks, container with most water.</p><p><b>Complexity:</b> O(n) time, O(1) space — vs O(n²) brute force.</p>`},
sliding:{t:'Sliding Window — Max Sum of k',tag:'Array · Easy',body:`<p><b>Problem.</b> Maximum sum of any <b>k consecutive</b> elements. Slide a fixed window: add the entering element, subtract the leaving one — O(1) per move instead of re-summing.</p><p><b>Example.</b> <code>[2,1,5,1,3,2]</code>, k=3 → window <code>[5,1,3]</code> sums to 9.</p><p><b>Recognize it:</b> "subarray/substring of length k", longest with a constraint, at-most-K problems.</p><p><b>Complexity:</b> O(n) time, O(1) space.</p>`},
binsearch:{t:'Binary Search',tag:'Array · Easy',body:`<p><b>Problem.</b> Find a target in a sorted array by halving the search range each step: compare with the middle, discard the half that cannot contain it.</p><p><b>Example.</b> Searching 7 in 11 elements takes at most 4 comparisons.</p><p><b>Recognize it:</b> sorted anything; also "search on the answer" (minimum feasible X) when feasibility is monotonic.</p><p><b>Complexity:</b> O(log n) time, O(1) space.</p>`},
reverse:{t:'Reverse a Linked List',tag:'Linked List · Easy',body:`<p><b>Problem.</b> Flip every next pointer in place with three pointers — <b>prev, curr, next</b>. Save next before overwriting it; that ordering is the whole trick.</p><p><b>Example.</b> <code>1→2→3</code> becomes <code>3→2→1</code>.</p><p><b>Recognize it:</b> reverse in groups of k, palindrome list, reorder list — all start here.</p><p><b>Complexity:</b> O(n) time, O(1) space.</p>`},
fastslow:{t:'Fast & Slow Pointers',tag:'Linked List · Easy',body:`<p><b>Problem.</b> Two pointers, one moving twice as fast. When fast reaches the end, slow is at the <b>middle</b>. If there's a <b>cycle</b>, fast laps slow and they collide (Floyd's algorithm).</p><p><b>Example.</b> On a 7-node list slow stops at node 4; on a cycle they meet inside the loop.</p><p><b>Recognize it:</b> middle of list, cycle detection, happy number, duplicate in array.</p><p><b>Complexity:</b> O(n) time, O(1) space — no visited set needed.</p>`},
parens:{t:'Valid Parentheses',tag:'Stack · Easy',body:`<p><b>Problem.</b> Brackets must close in reverse order of opening — exactly stack behavior. Push openers; on a closer, the top of the stack must be its match.</p><p><b>Example.</b> <code>"({[]})"</code> valid; <code>"([)]"</code> invalid at the <code>)</code>.</p><p><b>Recognize it:</b> nesting, matching pairs, expression parsing, directory path simplification.</p><p><b>Complexity:</b> O(n) time and space.</p>`},
monotonic:{t:'Monotonic Stack — Next Greater',tag:'Stack · Medium',body:`<p><b>Problem.</b> For each element find the next larger one to its right. Keep a stack of indices with <b>decreasing</b> values; a new element pops and answers everything smaller than it.</p><p><b>Example.</b> <code>[2,1,2,4,3]</code> → <code>[4,2,4,-1,-1]</code>.</p><p><b>Recognize it:</b> next greater/smaller, daily temperatures, largest rectangle in histogram, stock span.</p><p><b>Complexity:</b> O(n) — each index pushed/popped once.</p>`},
heap:{t:'Heap Insert & Extract-Min',tag:'Heap · Medium',body:`<p><b>Problem.</b> A binary heap is a complete tree stored in an <b>array</b>: children of i live at 2i+1 and 2i+2. Insert appends and <b>bubbles up</b>; extract-min moves the last element to the root and <b>bubbles down</b>.</p><p><b>Example.</b> Extracting repeatedly yields sorted order — that's heapsort.</p><p><b>Recognize it:</b> top-K, merge K sorted lists, median stream, Dijkstra's priority queue.</p><p><b>Complexity:</b> O(log n) insert/extract, O(1) peek.</p>`},
heapify:{t:'Heapify (Build Heap)',tag:'Heap · Medium',body:`<p><b>Problem.</b> Turn an arbitrary array into a heap by bubbling down from the last parent to the root. Leaves are already valid heaps, so start at index n/2−1.</p><p><b>Example.</b> <code>[9,4,7,1,8,2]</code> becomes a valid min-heap in a few swaps.</p><p><b>Recognize it:</b> "build a heap from an array" — and the surprise: it's O(n), not O(n log n).</p><p><b>Complexity:</b> O(n) time, O(1) extra space.</p>`},
qstacks:{t:'Queue from Two Stacks',tag:'Stack & Queue · Easy',body:`<p><b>Problem.</b> Implement FIFO queue with two LIFO stacks: push onto <b>in</b>; to dequeue, if <b>out</b> is empty, pour all of in into out (reversing order), then pop.</p><p><b>Example.</b> Enqueue 1,2,3 → dequeue returns 1, then 2, then 3.</p><p><b>Recognize it:</b> amortized analysis questions; each element moves stacks at most once.</p><p><b>Complexity:</b> amortized O(1) per operation.</p>`},
subsets:{t:'Subsets (Power Set)',tag:'Backtracking · Medium',body:`<p><b>Problem.</b> Given distinct numbers, return <b>every subset</b> — the power set. Backtracking builds a path, records it at every node, then tries extending it with each remaining element: <b>choose → explore → unchoose</b>.</p><p><b>Example.</b> <code>[1,2,3]</code> → <code>[], [1], [1,2], [1,2,3], [1,3], [2], [2,3], [3]</code> — 8 = 2³ subsets.</p><p><b>Recognize it:</b> "all subsets / all combinations", include-or-skip decisions, start-index loop to avoid duplicates like [1,2] vs [2,1].</p><p><b>Complexity:</b> O(n·2ⁿ) time (copying each subset), O(n) recursion depth.</p>`},
permutations:{t:'Permutations',tag:'Backtracking · Medium',body:`<p><b>Problem.</b> Return every <b>ordering</b> of the input. A <code>used[]</code> array marks elements already in the current path; at each step try every unused element, recurse, then unmark.</p><p><b>Example.</b> <code>[1,2,3]</code> → 6 permutations: <code>123, 132, 213, 231, 312, 321</code>.</p><p><b>Recognize it:</b> "all orderings/arrangements", scheduling orders, string permutations. Order matters here — unlike subsets, [1,2] and [2,1] are different answers.</p><p><b>Complexity:</b> O(n·n!) time, O(n) extra space besides output.</p>`},
combsum:{t:'Combination Sum',tag:'Backtracking + Pruning · Medium',body:`<p><b>Problem.</b> Given distinct candidates and a target, find all combinations summing to the target. Each candidate may be <b>reused unlimited times</b> — recurse with the same index, not index+1. Sorted candidates let us <b>prune</b>: once the sum overshoots, every later candidate overshoots too.</p><p><b>Example.</b> Candidates <code>[2,3,6,7]</code>, target 7 → <code>[2,2,3]</code> and <code>[7]</code>.</p><p><b>Recognize it:</b> combinations hitting an exact sum, coin-change enumeration (counting version is DP), "reuse allowed" is the tell for same-index recursion.</p><p><b>Complexity:</b> exponential in target/min-candidate worst case; pruning cuts it hard in practice.</p>`},
nqueens:{t:'N-Queens',tag:'Backtracking + Constraints · Hard',body:`<p><b>Problem.</b> Place n queens on an n×n board so none attack each other — no shared row, column, or diagonal. Place one queen per row, try each column, and <b>backtrack</b> the moment a row has no safe square.</p><p><b>Example.</b> n=4 has exactly 2 solutions (queens in columns 1,3,0,2 and its mirror 2,0,3,1). n=8 has 92.</p><p><b>Recognize it:</b> constraint satisfaction — Sudoku solver, graph coloring, "place items so no two conflict". Track columns and both diagonal families in sets for O(1) safety checks.</p><p><b>Complexity:</b> roughly O(n!) worst case, far less with pruning; O(n) space.</p>`},
wordsearch:{t:'Word Search',tag:'Grid DFS Backtracking · Medium',body:`<p><b>Problem.</b> Given a letter grid and a word, can the word be traced through adjacent cells (up/down/left/right), using each cell at most once? DFS from every matching start cell, marking cells visited on the way in and <b>unmarking on the way out</b> so other paths can reuse them.</p><p><b>Example.</b> On <code>ABCE/SFCS/ADEE</code>, <code>ABCCED</code> traces successfully; <code>ABCB</code> fails — it would need the B twice.</p><p><b>Recognize it:</b> path existence on a grid, Boggle-style search, maze with a target sequence. The unmark-on-backtrack is the step everyone forgets.</p><p><b>Complexity:</b> O(R·C·4^L) worst case for word length L; pruning by letter mismatch makes it fast in practice.</p>`},
genparens:{t:'Generate Parentheses',tag:'Backtracking + Pruning · Medium',body:`<p><b>Problem.</b> Generate all well-formed strings of n pairs of parentheses. Two counters drive it: add <code>(</code> while open &lt; n; add <code>)</code> only while <b>close &lt; open</b> — that one rule prunes every invalid prefix before it grows.</p><p><b>Example.</b> n=3 → 5 strings: <code>((())), (()()), (())(), ()(()), ()()()</code> — the Catalan number C₃.</p><p><b>Recognize it:</b> balanced sequences, valid bracket generation, anything counted by Catalan numbers.</p><p><b>Complexity:</b> O(4ⁿ/√n) — proportional to the Catalan count of answers.</p>`},
};

/* ---------- tree modules ---------- */
function treeInputs(){return[
 {id:'tree',label:'Tree (level-order, _ = none)',val:'4,2,6,1,3,5,7'},
 {id:'rand',label:'',type:'button',val:'🎲 Random BST'}];}
function parseTree(s){const a=s.split(',').map(x=>{x=x.trim();return x==='_'||x==='' ?null:+x;});
  return treeFromLevel(a.slice(0,31));}
function dfsModule(order){return{inputs:treeInputs,auxTitle:'Call stack',
 code:order==='pre'
   ?['function dfs(node) {','  if (!node) return;','  visit(node);   // PRE: before children','  dfs(node.left);','  dfs(node.right);','}']
   :order==='inn'
   ?['function dfs(node) {','  if (!node) return;','  dfs(node.left);','  visit(node);   // IN: between children','  dfs(node.right);','}']
   :['function dfs(node) {','  if (!node) return;','  dfs(node.left);','  dfs(node.right);','  visit(node);   // POST: after children','}'],
 build(inp){const root=parseTree(inp.tree),steps=[],out=[],done=new Set(),stack=[];
  const visitLine=order==='pre'?2:order==='inn'?3:4;
  const snap=(cur,explain,line)=>steps.push({view:svgTree(root,{cur,done:new Set(done)}),
    aux:stackHtml([...stack],'call stack'),out:[...out],explain,line});
  snap(null,'The call stack is empty. We call dfs(root) — each recursive call pushes a frame; returning pops it.',0);
  (function dfs(n){if(!n)return;stack.push(`dfs(${n.v})`);
    snap(n,`Call dfs(${n.v}) — frame pushed. ${order==='pre'?'Pre-order visits right now, before any child.':order==='inn'?'In-order waits: left subtree first.':'Post-order waits for both subtrees.'}`,order==='pre'?visitLine:2);
    if(order==='pre'){out.push(n.v);done.add(n);snap(n,`Visit ${n.v} → output. Then recurse left.`,visitLine);}
    dfs(n.l);
    if(order==='inn'){out.push(n.v);done.add(n);snap(n,`Left subtree of ${n.v} is done — visit ${n.v} now, then go right.`,visitLine);}
    dfs(n.r);
    if(order==='post'){out.push(n.v);done.add(n);snap(n,`Both subtrees of ${n.v} are done — visit ${n.v} last.`,visitLine);}
    stack.pop();snap(n,`Return from dfs(${n.v}) — frame popped.${stack.length?` Back in ${stack[stack.length-1]}.`:' Stack empty: traversal complete.'}`,5);
  })(root);
  return steps;}};}
function levelModule(){return{inputs:treeInputs,auxTitle:'Queue',
 code:['const q = [root];','while (q.length) {','  const node = q.shift();','  visit(node);',
   '  if (node.left) q.push(node.left);','  if (node.right) q.push(node.right);','}'],
 build(inp){const root=parseTree(inp.tree),steps=[],out=[],done=new Set(),q=root?[root]:[];
  const snap=(cur,explain,line,frontier)=>steps.push({view:svgTree(root,{cur,done:new Set(done),frontier}),
    aux:queueHtml(q.map(n=>n.v)),out:[...out],explain,line});
  snap(null,'Queue starts with just the root. BFS always takes from the front — that is what makes it level by level.',0);
  while(q.length){const n=q.shift();out.push(n.v);done.add(n);
    snap(n,`Dequeue ${n.v}, visit it. Its children go to the back of the queue, behind everything already waiting.`,3,new Set(q));
    if(n.l)q.push(n.l);if(n.r)q.push(n.r);
    if(n.l||n.r)snap(n,`Enqueued ${[n.l,n.r].filter(Boolean).map(c=>c.v).join(' and ')}. Queue now: [${q.map(x=>x.v).join(', ')}].`,4,new Set(q));}
  snap(null,`Queue empty. Level order: ${out.join(', ')}.`,1);
  return steps;}};}
function bstModule(){return{inputs:()=>[...treeInputs(),{id:'target',label:'Search / insert value',val:'8'}],
 auxTitle:'Comparison path',
 code:['function insert(node, v) {','  if (!node) return new Node(v);',
  '  if (v < node.val) node.left = insert(node.left, v);',
  '  else if (v > node.val) node.right = insert(node.right, v);','  return node;','}'],
 build(inp){const root=parseTree(inp.tree),target=+inp.target||8,steps=[],path=[];
  const snap=(cur,explain,line,extra)=>steps.push({view:svgTree(extra||root,{cur,done:new Set(path)}),
    aux:path.length?stackHtml(path.map(n=>`compare ${n.v}`),'path'):'<p class="aux-empty">No comparisons yet</p>',
    out:[],explain,line});
  snap(null,`Search for ${target}, then insert it if missing. One path down the tree — the BST property tells us which way at each node.`,0);
  let n=root,parent=null,found=false;
  while(n){path.push(n);
    if(target===n.v){found=true;snap(n,`${target} = ${n.v} — found. Search took ${path.length} comparison(s), one per level.`,1);break;}
    const dir=target<n.v?'left':'right';
    snap(n,`${target} ${target<n.v?'<':'>'} ${n.v}, so ${target} can only be in the ${dir} subtree. Go ${dir}; the other side is never touched.`,target<n.v?2:3);
    parent=n;n=target<n.v?n.l:n.r;}
  if(!found&&parent){const node={v:target,l:null,r:null};
    if(target<parent.v)parent.l=node;else parent.r=node;
    snap(node,`Fell off the tree at ${parent.v} — that empty ${target<parent.v?'left':'right'} slot is exactly where ${target} belongs. Inserted; in-order traversal stays sorted.`,1);}
  if(!root)snap(null,'Empty tree — the new node becomes the root.',1);
  return steps;}};}

/* ---------- graph modules ---------- */
function graphInputs(){return[{id:'start',label:'Start node',val:'A'}];}
function bfsModule(){return{inputs:graphInputs,auxTitle:'Queue',
 code:['const q=[start], seen=new Set([start]);','while (q.length) {','  const u=q.shift(); visit(u);',
  '  for (const v of adj[u])','    if (!seen.has(v)) { seen.add(v); q.push(v); }','}'],
 build(inp){const g=GRAPH,adj=adjOf(g),start=g.nodes.includes(inp.start)?inp.start:'A';
  const steps=[],out=[],done=new Set(),seen=new Set([start]),q=[start];
  const snap=(cur,explain,line)=>steps.push({view:svgGraph(g,{cur,done:new Set(done),frontier:new Set(q)}),
    aux:queueHtml(q),out:[...out],explain,line});
  snap(null,`Mark ${start} seen and enqueue it. Marking at enqueue time (not dequeue) prevents duplicates.`,0);
  while(q.length){const u=q.shift();out.push(u);done.add(u);
    const fresh=adj[u].map(([v])=>v).filter(v=>!seen.has(v));
    fresh.forEach(v=>{seen.add(v);q.push(v);});
    snap(u,`Dequeue ${u}, visit it.${fresh.length?` Unseen neighbors ${fresh.join(', ')} join the back of the queue.`:' No unseen neighbors.'} BFS reaches nodes in order of distance from ${start}.`,2);}
  snap(null,`BFS order: ${out.join(' → ')}. Every node was first reached by a shortest (fewest-edge) path.`,1);
  return steps;}};}
function dfsGraphModule(){return{inputs:graphInputs,auxTitle:'Stack',
 code:['const st=[start], seen=new Set([start]);','while (st.length) {','  const u=st.pop(); visit(u);',
  '  for (const v of adj[u])','    if (!seen.has(v)) { seen.add(v); st.push(v); }','}'],
 build(inp){const g=GRAPH,adj=adjOf(g),start=g.nodes.includes(inp.start)?inp.start:'A';
  const steps=[],out=[],done=new Set(),seen=new Set([start]),st=[start];
  const snap=(cur,explain,line)=>steps.push({view:svgGraph(g,{cur,done:new Set(done),frontier:new Set(st)}),
    aux:stackHtml([...st]),out:[...out],explain,line});
  snap(null,`Push ${start}. A stack instead of a queue is the only change from BFS — and it turns rings into dives.`,0);
  while(st.length){const u=st.pop();out.push(u);done.add(u);
    const fresh=adj[u].map(([v])=>v).filter(v=>!seen.has(v));
    fresh.forEach(v=>{seen.add(v);st.push(v);});
    snap(u,`Pop ${u}, visit it.${fresh.length?` Push unseen neighbors ${fresh.join(', ')} — ${fresh[fresh.length-1]} is on top, so we dive there next.`:' Dead end — the stack backtracks for us.'}`,2);}
  snap(null,`DFS order: ${out.join(' → ')}. Same graph, same code shape as BFS; the container decides the character.`,1);
  return steps;}};}
function dijkstraModule(){return{inputs:graphInputs,auxTitle:'Distance table',
 code:['dist[start]=0;','while (unsettled remain) {','  u = unsettled node with min dist; settle u;',
  '  for (const [v,w] of adj[u])','    dist[v] = min(dist[v], dist[u]+w);  // relax','}'],
 build(inp){const g=GRAPH,adj=adjOf(g),start=g.nodes.includes(inp.start)?inp.start:'A';
  const steps=[],dist={},settled=new Set();g.nodes.forEach(n=>dist[n]=Infinity);dist[start]=0;
  const tbl=cur=>tableHtml(['node','dist','settled'],g.nodes.map(n=>[{v:n},
    {v:dist[n]===Infinity?'∞':dist[n],cls:n===cur?'cur':settled.has(n)?'done':''},
    {v:settled.has(n)?'✓':'—',cls:settled.has(n)?'done':''}]));
  const snap=(cur,explain,line,hot)=>steps.push({view:svgGraph(g,{cur,done:new Set(settled),
    frontier:new Set(g.nodes.filter(n=>!settled.has(n)&&dist[n]<Infinity)),hotEdge:hot}),
    aux:tbl(cur),out:[...settled].map(n=>`${n}:${dist[n]}`),explain,line});
  snap(null,`dist[${start}]=0, everything else ∞. Each round settles the closest unsettled node — its distance can never improve after that.`,0);
  while(settled.size<g.nodes.length){let u=null,best=Infinity;
    for(const n of g.nodes)if(!settled.has(n)&&dist[n]<best){best=dist[n];u=n;}
    if(u===null)break;settled.add(u);
    snap(u,`Settle ${u} at distance ${dist[u]} — smallest tentative distance, now final.`,2);
    for(const[v,w]of adj[u]){if(settled.has(v))continue;
      const nd=dist[u]+w;
      if(nd<dist[v]){const old=dist[v];dist[v]=nd;
        snap(v,`Relax ${u}→${v} (weight ${w}): ${dist[u]}+${w}=${nd} beats ${old===Infinity?'∞':old}. dist[${v}] = ${nd}.`,4,[u,v]);}
      else snap(v,`Relax ${u}→${v}: ${dist[u]}+${w}=${nd} does not beat current ${dist[v]}. No change.`,4,[u,v]);}}
  snap(null,`All settled. Shortest distances from ${start}: ${g.nodes.map(n=>`${n}=${dist[n]}`).join(', ')}.`,1);
  return steps;}};}
function topoModule(){return{inputs:()=>[],auxTitle:'Indegrees',
 code:['indeg[v] = number of incoming edges;','q = nodes with indeg 0;','while (q.length) {',
  '  u=q.shift(); output.push(u);','  for (v of adj[u]) if (--indeg[v]===0) q.push(v);','}'],
 build(){const g=DAG,adj=adjOf(g,true),indeg={},steps=[],out=[],done=new Set();
  g.nodes.forEach(n=>indeg[n]=0);g.edges.forEach(([,v])=>indeg[v]++);
  const q=g.nodes.filter(n=>indeg[n]===0);
  const tbl=cur=>tableHtml(['node','indeg'],g.nodes.map(n=>[{v:n},
    {v:indeg[n],cls:n===cur?'cur':done.has(n)?'done':indeg[n]===0?'cur':''}]));
  const snap=(cur,explain,line)=>steps.push({view:svgGraph(g,{cur,done:new Set(done),frontier:new Set(q),directed:true}),
    aux:tbl(cur)+'<p class="aux-empty">Ready queue: ['+q.join(', ')+']</p>',out:[...out],explain,line});
  snap(null,'Count incoming edges per node. Indegree 0 means no prerequisites — those can go first.',0);
  while(q.length){const u=q.shift();out.push(u);done.add(u);
    const freed=[];for(const[v]of adj[u])if(--indeg[v]===0){q.push(v);freed.push(v);}
    snap(u,`Output ${u} and remove its outgoing edges.${freed.length?` ${freed.join(', ')} just hit indegree 0 — unlocked.`:' Nothing new unlocked yet.'}`,3);}
  snap(null,`Topological order: ${out.join(' → ')}. Every arrow points forward in this order.`,2);
  return steps;}};}

/* ---------- array modules ---------- */
const parseNums=(s,fb)=>{const a=s.split(',').map(x=>+x.trim()).filter(x=>!isNaN(x));return a.length?a.slice(0,14):fb;};
function twoPointerModule(){return{inputs:()=>[
  {id:'arr',label:'Sorted array',val:'1,3,4,6,8,11,14'},{id:'target',label:'Target sum',val:'12'}],
 auxTitle:'Pointers',
 code:['let l=0, r=a.length-1;','while (l<r) {','  const sum=a[l]+a[r];',
  '  if (sum===target) return [l,r];','  else if (sum<target) l++;','  else r--;','}'],
 build(inp){const a=parseNums(inp.arr,[1,3,4,6,8,11,14]).sort((x,y)=>x-y),t=+inp.target||12,steps=[];
  let l=0,r=a.length-1;
  const snap=(explain,line,done)=>steps.push({view:arrHtml(a,{win:new Set([l,r]),done,
    ptrs:{[l]:'L▼',[r]:l===r?'L/R▼':'R▼'}}),
    aux:tableHtml(['','value'],[[{v:'L'},{v:`a[${l}]=${a[l]}`}] ,[{v:'R'},{v:`a[${r}]=${a[r]}`}] ,[{v:'sum'},{v:a[l]+a[r]}],[{v:'target'},{v:t}]]),
    out:done?[`pair ${a[l]} + ${a[r]} = ${t}`]:[],explain,line});
  snap('Pointers at both ends of the sorted array. The sum tells us which pointer to move — sortedness makes each move safe.',0);
  while(l<r){const s=a[l]+a[r];
    if(s===t){snap(`${a[l]}+${a[r]} = ${t}. Found the pair at indices ${l} and ${r}.`,3,new Set([l,r]));return steps;}
    if(s<t){snap(`${a[l]}+${a[r]} = ${s} < ${t}. Too small — and ${a[l]} with anything ≤ ${a[r]} is also too small, so ${a[l]} is eliminated. L++.`,4);l++;}
    else{snap(`${a[l]}+${a[r]} = ${s} > ${t}. Too big — ${a[r]} with anything ≥ ${a[l]} is also too big, so ${a[r]} is eliminated. R--.`,5);r--;}}
  snap(`Pointers met with no pair summing to ${t}. Every candidate was eliminated by a proof, not skipped.`,1);
  return steps;}};}
function slidingModule(){return{inputs:()=>[
  {id:'arr',label:'Array',val:'2,1,5,1,3,2,6,1'},{id:'k',label:'Window k',val:'3'}],
 auxTitle:'Window state',
 code:['let sum = sum of first k; best=sum;','for (let i=k;i<a.length;i++) {',
  '  sum += a[i] - a[i-k];  // slide','  best = max(best,sum);','}'],
 build(inp){const a=parseNums(inp.arr,[2,1,5,1,3,2,6,1]),k=Math.max(1,Math.min(+inp.k||3,a.length)),steps=[];
  let sum=a.slice(0,k).reduce((x,y)=>x+y,0),best=sum,bi=0;
  const snap=(start,explain,line)=>steps.push({view:arrHtml(a,{
    win:new Set(Array.from({length:k},(_,j)=>start+j)),
    done:new Set(Array.from({length:k},(_,j)=>bi+j))}),
    aux:tableHtml(['',''],[[{v:'window'},{v:`[${start}..${start+k-1}]`}],[{v:'sum'},{v:sum}],[{v:'best'},{v:best}]]),
    out:[`best ${best}`],explain,line});
  snap(0,`First window ${a.slice(0,k).join('+')} = ${sum}. From here we never re-sum — sliding is one add, one subtract.`,0);
  for(let i=k;i<a.length;i++){const leaving=a[i-k];sum+=a[i]-leaving;
    const start=i-k+1,better=sum>best;if(better){best=sum;bi=start;}
    snap(start,`Slide: +${a[i]} (entering) −${leaving} (leaving) → sum ${sum}. ${better?'New best!':`Best stays ${best}.`}`,2);}
  snap(bi,`Maximum window sum is ${best}, at index ${bi}: [${a.slice(bi,bi+k).join(', ')}]. O(n), one pass.`,3);
  return steps;}};}
function binSearchModule(){return{inputs:()=>[
  {id:'arr',label:'Sorted array',val:'2,5,8,12,16,23,38,45,56,72,91'},{id:'target',label:'Target',val:'23'}],
 auxTitle:'Search range',
 code:['let l=0, r=a.length-1;','while (l<=r) {','  const m=(l+r)>>1;',
  '  if (a[m]===target) return m;','  else if (a[m]<target) l=m+1;','  else r=m-1;','}','return -1;'],
 build(inp){const a=parseNums(inp.arr,[2,5,8,12,16,23,38,45,56,72,91]).sort((x,y)=>x-y),t=+inp.target||23,steps=[];
  let l=0,r=a.length-1;
  const snap=(m,explain,line,done)=>{const out=new Set();
    for(let i=0;i<a.length;i++)if(i<l||i>r)out.add(i);
    steps.push({view:arrHtml(a,{cur:m,out,done,ptrs:{[l]:'L▼',[r]:'R▼',...(m!=null?{[m]:'M▼'}:{})}}),
    aux:tableHtml(['',''],[[{v:'range'},{v:`[${l}..${r}]`}],[{v:'size'},{v:Math.max(r-l+1,0)}],[{v:'target'},{v:t}]]),
    out:done?[`index ${m}`]:[],explain,line});};
  snap(null,`Searching for ${t}. Each comparison discards half the remaining range — greyed cells are eliminated.`,0);
  while(l<=r){const m=(l+r)>>1;
    if(a[m]===t){snap(m,`a[${m}] = ${t}. Found in ${steps.length} comparison(s) — log₂(${a.length}) ≈ ${Math.ceil(Math.log2(a.length))}.`,3,new Set([m]));return steps;}
    if(a[m]<t){snap(m,`a[${m}]=${a[m]} < ${t}. Target must be right of mid; discard [${l}..${m}].`,4);l=m+1;}
    else{snap(m,`a[${m}]=${a[m]} > ${t}. Target must be left of mid; discard [${m}..${r}].`,5);r=m-1;}}
  snap(null,`Range empty — ${t} is not in the array. It would insert at index ${l}.`,7);
  return steps;}};}

/* ---------- linked list modules ---------- */
function reverseModule(){return{inputs:()=>[{id:'arr',label:'List values',val:'1,2,3,4,5'}],
 auxTitle:'Pointers',
 code:['let prev=null, curr=head;','while (curr) {','  const next=curr.next;',
  '  curr.next=prev;','  prev=curr; curr=next;','}','return prev;'],
 build(inp){const a=parseNums(inp.arr,[1,2,3,4,5]),steps=[];
  const order=[...a];let prev=-1,curr=0;
  const view=(explain,line,out)=>{const done=new Set();for(let i=0;i<curr;i++)done.add(i);
    const ptrs={};if(prev>=0)ptrs[prev]='prev▼';if(curr<a.length)ptrs[curr]='curr▼';
    steps.push({view:listHtml(order,{cur:curr<a.length?curr:-1,done,ptrs,hotArrow:curr-1}),
      aux:tableHtml(['ptr','node'],[[{v:'prev'},{v:prev>=0?a[prev]:'null'}],
        [{v:'curr'},{v:curr<a.length?a[curr]:'null'}]]),
      out:out||[],explain,line});};
  view('prev=null, curr=head. Green nodes are already reversed (shown in original positions; watch the pointers, the arrows flip behind curr).',0);
  while(curr<a.length){const v=a[curr];
    view(`Save next (node after ${v}) before touching any pointer — lose it and the rest of the list is gone.`,2);
    view(`Flip: ${v}.next now points back to ${prev>=0?a[prev]:'null'}.`,3);
    prev=curr;curr++;
    view(`Advance: prev=${a[prev]}, curr=${curr<a.length?a[curr]:'null'}.`,4);}
  steps.push({view:listHtml([...a].reverse(),{done:new Set(a.map((_,i)=>i))}),
    aux:'<p class="aux-empty">prev is the new head</p>',out:[...a].reverse(),
    explain:`curr is null; prev (${a[a.length-1]}) is the new head. Reversed: ${[...a].reverse().join(' → ')}.`,line:6});
  return steps;}};}
function fastSlowModule(){return{inputs:()=>[
  {id:'arr',label:'List values',val:'1,2,3,4,5,6,7'},
  {id:'cycle',label:'Cycle back to index (blank = none)',val:'2'}],
 auxTitle:'Pointers',
 code:['let slow=head, fast=head;','while (fast && fast.next) {',
  '  slow=slow.next;','  fast=fast.next.next;',
  '  if (slow===fast) return "cycle!";','}','return slow; // middle'],
 build(inp){const a=parseNums(inp.arr,[1,2,3,4,5,6,7]);
  const cyc=inp.cycle.trim()===''?null:Math.max(0,Math.min(+inp.cycle||0,a.length-1));
  const nxt=i=>i+1<a.length?i+1:(cyc!=null?cyc:-1);
  const steps=[];let slow=0,fast=0;
  const snap=(explain,line,done)=>steps.push({view:listHtml(a,{cur:slow,frontier:new Set([fast]),
    done,ptrs:{[slow]:slow===fast?'S/F▼':'slow▼',...(slow!==fast?{[fast]:'fast▼'}:{})},cycleTo:cyc}),
    aux:tableHtml(['ptr','node'],[[{v:'slow'},{v:a[slow]}],[{v:'fast'},{v:a[fast]}]]),
    out:[],explain,line});
  snap(cyc!=null?`This list cycles back to index ${cyc} (value ${a[cyc]}). Fast moves 2 steps, slow 1 — inside a cycle, fast gains one step per round and must collide.`:'No cycle: when fast runs out of road, slow sits at the middle.',0);
  for(let guard=0;guard<40;guard++){const f1=nxt(fast);if(f1<0)break;const f2=nxt(f1);
    slow=nxt(slow);fast=f2;
    if(fast<0){snap(`Fast fell off the end. Slow is at ${a[slow]} — the middle of ${a.length} nodes.`,6,new Set([slow]));
      steps[steps.length-1].out=[`middle ${a[slow]}`];return steps;}
    if(slow===fast){snap(`slow and fast both at ${a[slow]} — collision! A cycle exists. (Reset one pointer to head and move both by 1 to find the cycle entrance.)`,4,new Set([slow]));
      steps[steps.length-1].out=['cycle detected'];return steps;}
    snap(`slow→${a[slow]}, fast→${a[fast]}. ${cyc!=null?'Fast is gaining one step per round inside the cycle.':'Fast covers twice the ground, so slow is halfway.'}`,2);}
  return steps;}};}

/* ---------- stack & queue modules ---------- */
function parensModule(){return{inputs:()=>[{id:'s',label:'Bracket string',val:'({[]})'}],
 auxTitle:'Stack',
 code:['const match={")":"(","]":"[","}":"{"};','for (const c of s) {',
  '  if (isOpener(c)) stack.push(c);',
  '  else if (stack.pop()!==match[c]) return false;','}','return stack.length===0;'],
 build(inp){const s=(inp.s||'({[]})').slice(0,16),steps=[],stack=[];
  const match={')':'(',']':'[','}':'{'};
  const snap=(i,explain,line,out)=>steps.push({view:arrHtml([...s],{cur:i,
    done:new Set(Array.from({length:Math.max(i,0)},(_,j)=>j))}),
    aux:stackHtml([...stack]),out:out||[],explain,line});
  snap(-1,'Openers push; closers must match the most recent unmatched opener — the top of the stack.',0);
  for(let i=0;i<s.length;i++){const c=s[i];
    if('([{'.includes(c)){stack.push(c);snap(i,`'${c}' is an opener — push it. It must be closed before anything opened earlier.`,2);}
    else if(match[c]){const top=stack.pop();
      if(top!==match[c]){snap(i,`'${c}' needs '${match[c]}' on top, but found ${top?`'${top}'`:'an empty stack'}. Invalid — nesting is broken here.`,3,['invalid']);return steps;}
      snap(i,`'${c}' matches '${top}' on top — pop it. That pair is closed.`,3);}
    else snap(i,`'${c}' is not a bracket — ignored in this classic version.`,1);}
  snap(s.length,stack.length?`End of string but stack still holds ${stack.join(' ')} — unclosed openers. Invalid.`:'End of string, stack empty — every opener closed in the right order. Valid!',5,[stack.length?'invalid':'valid']);
  return steps;}};}
function monotonicModule(){return{inputs:()=>[{id:'arr',label:'Array',val:'2,1,2,4,3'}],
 auxTitle:'Stack of indices (decreasing values)',
 code:['const st=[]; // indices, values decreasing','a.forEach((v,i)=>{',
  '  while (st.length && a[st.at(-1)]<v)','    ans[st.pop()]=v;',
  '  st.push(i);','});'],
 build(inp){const a=parseNums(inp.arr,[2,1,2,4,3]),steps=[],ans=Array(a.length).fill(-1),st=[];
  const snap=(i,explain,line)=>steps.push({view:arrHtml(a,{cur:i,win:new Set(st),
    done:new Set(ans.map((v,j)=>v!==-1?j:-1).filter(j=>j>=0))}),
    aux:stackHtml(st.map(j=>`${j}:${a[j]}`)),out:ans.map(v=>v===-1?'·':v),explain,line});
  snap(-1,'Stack holds indices still waiting for a bigger element, values decreasing bottom→top. Blue cells are waiting.',0);
  a.forEach((v,i)=>{const popped=[];
    while(st.length&&a[st[st.length-1]]<v){const j=st.pop();ans[j]=v;popped.push(j);}
    st.push(i);
    snap(i,popped.length?`${v} is bigger than waiting ${popped.map(j=>a[j]).join(', ')} — it is their next greater element. Pop and answer them, then push index ${i}.`:`${v} beats nobody waiting (stack top is ≥ ${v}). Push index ${i} and wait.`,popped.length?3:4);});
  snap(a.length,`Done. Indices left on the stack (${st.join(', ')||'none'}) never met a bigger element → -1. Each index pushed/popped once: O(n).`,5);
  steps[steps.length-1].out=ans;return steps;}};}
function qstacksModule(){return{inputs:()=>[],auxTitle:'Two stacks',
 code:['enqueue(x){ inStack.push(x); }','dequeue(){','  if (!outStack.length)',
  '    while (inStack.length)','      outStack.push(inStack.pop());',
  '  return outStack.pop();','}'],
 build(){const steps=[],inn=[],outS=[],out=[];
  const snap=(explain,line)=>steps.push({view:'<div class="arr-wrap"><div class="arr">'+
    (out.length?out.map(v=>`<div class="cell done">${v}</div>`).join(''):'<span class="aux-empty">nothing dequeued yet</span>')+'</div></div>',
    aux:`<p class="aux-empty">in-stack</p>${stackHtml([...inn])}<p class="aux-empty">out-stack</p>${stackHtml([...outS])}`,
    out:[...out],explain,line});
  snap('Enqueue pushes onto in-stack. Dequeue pops from out-stack, refilling it by pouring in-stack over (which reverses order) only when empty.',0);
  [1,2,3].forEach(v=>{inn.push(v);snap(`enqueue(${v}) → push onto in-stack.`,0);});
  const deq=()=>{if(!outS.length){while(inn.length)outS.push(inn.pop());
      snap('out-stack empty — pour all of in-stack over. The reversal puts the oldest element (1) on top.',4);}
    const v=outS.pop();out.push(v);snap(`dequeue() → ${v}. FIFO order preserved.`,5);};
  deq();deq();
  [4,5].forEach(v=>{inn.push(v);snap(`enqueue(${v}) → in-stack, while out-stack still serves older elements first.`,0);});
  deq();deq();deq();
  snap('Each element crossed from in to out exactly once — amortized O(1) per operation, even though one dequeue did the pouring.',6);
  return steps;}};}

/* ---------- heap modules ---------- */
function heapView(h,st={}){if(!h.length)return'<p class="aux-empty">Empty heap</p>';
  const nodes=h.map((v,i)=>({v,l:null,r:null,i}));
  nodes.forEach((n,i)=>{n.l=nodes[2*i+1]||null;n.r=nodes[2*i+2]||null;});
  const cur=st.cur!=null?nodes[st.cur]:null;
  const frontier=new Set((st.frontier||[]).map(i=>nodes[i]).filter(Boolean));
  return`<div class="heap-flex"><div>${svgTree(nodes[0],{cur,frontier})}</div><div>${arrHtml(h,{cur:st.cur,win:new Set(st.frontier||[])})}</div></div>`;}
function heapModule(){return{inputs:()=>[
  {id:'arr',label:'Start heap (valid min-heap)',val:'2,5,3,9,7,4'},
  {id:'val',label:'Insert value',val:'1'}],
 auxTitle:'Heap array indices',
 code:['insert(v){ heap.push(v); bubbleUp(last); }','extractMin(){',
  '  min=heap[0]; heap[0]=heap.pop();','  bubbleDown(0); return min; }',
  '// parent(i)=(i-1)>>1, children 2i+1, 2i+2'],
 build(inp){const h=parseNums(inp.arr,[2,5,3,9,7,4]),v=+inp.val||1,steps=[];
  const snap=(cur,explain,line,frontier,out)=>steps.push({view:heapView(h,{cur,frontier}),
    aux:tableHtml(['i','value'],h.map((x,i)=>[{v:i},{v:x,cls:i===cur?'cur':''}])),
    out:out||[],explain,line});
  snap(null,`A min-heap: every parent ≤ its children; the minimum is always at index 0. Tree and array are the same data — watch both. Insert ${v} first.`,4);
  h.push(v);let i=h.length-1;
  snap(i,`Append ${v} at the end (index ${i}) — the only spot that keeps the tree complete. Now bubble up.`,0);
  while(i>0){const p=(i-1)>>1;
    if(h[p]<=h[i]){snap(i,`Parent ${h[p]} ≤ ${h[i]} — heap property restored. Insert done in O(log n) swaps.`,0);break;}
    [h[p],h[i]]=[h[i],h[p]];snap(p,`Parent ${h[i]} > ${h[p]} — swap. ${v} rises toward the root.`,0,[i]);i=p;
    if(i===0)snap(0,`${v} reached the root — it is the new minimum.`,0);}
  const min=h[0],last=h.pop();
  if(h.length){h[0]=last;snap(0,`extractMin: remove root ${min}, move last element ${last} to the root, then bubble down.`,2,[],[min]);
    let j=0;for(;;){let m=j;const l=2*j+1,r=l+1;
      if(l<h.length&&h[l]<h[m])m=l;if(r<h.length&&h[r]<h[m])m=r;
      if(m===j){snap(j,`Both children ≥ ${h[j]} (or none) — heap property restored. Extracted ${min}.`,3,[],[min]);break;}
      snap(j,`Smaller child is ${h[m]} at index ${m} — swap ${h[j]} down with it.`,3,[l,r].filter(x=>x<h.length),[min]);
      [h[j],h[m]]=[h[m],h[j]];j=m;}}
  else snap(null,`Extracted ${min}; heap now empty.`,3,[],[min]);
  return steps;}};}
function heapifyModule(){return{inputs:()=>[{id:'arr',label:'Array to heapify',val:'9,4,7,1,8,2'}],
 auxTitle:'Heap array indices',
 code:['for (let i=(n>>1)-1;i>=0;i--)','  bubbleDown(i);',
  '// leaves are already valid heaps'],
 build(inp){const h=parseNums(inp.arr,[9,4,7,1,8,2]),steps=[];
  const snap=(cur,explain,line,frontier)=>steps.push({view:heapView(h,{cur,frontier}),
    aux:tableHtml(['i','value'],h.map((x,i)=>[{v:i},{v:x,cls:i===cur?'cur':''}])),
    out:[],explain,line});
  snap(null,`Leaves (indices ${h.length>>1}..${h.length-1}) are trivially valid heaps. Start at the last parent, index ${(h.length>>1)-1}, and bubble each down.`,0);
  for(let i=(h.length>>1)-1;i>=0;i--){let j=i;
    snap(j,`bubbleDown(${i}) on value ${h[j]}.`,1,[2*j+1,2*j+2].filter(x=>x<h.length));
    for(;;){let m=j;const l=2*j+1,r=l+1;
      if(l<h.length&&h[l]<h[m])m=l;if(r<h.length&&h[r]<h[m])m=r;
      if(m===j)break;[h[j],h[m]]=[h[m],h[j]];
      snap(m,`Swap down with smaller child ${h[j]} — subtree at ${i} is getting heap-ordered.`,1);j=m;}}
  snap(0,`Valid min-heap: [${h.join(', ')}], minimum ${h[0]} at the root. Total work is O(n) — most nodes are near the leaves and barely move.`,2);
  steps[steps.length-1].out=h;return steps;}};}

/* ---------- backtracking modules ---------- */
/* Recursion-tree recorder: the full tree is laid out once (fixed positions),
   nodes reveal as the search enters them, so the tree grows without jitter. */
function svgRec(root,visible,status){
  let leaf=0,maxD=0;const pos=new Map();
  (function f(n,d){maxD=Math.max(maxD,d);
    if(!n.children.length){pos.set(n.id,{x:leaf++,d});}
    else{n.children.forEach(c=>f(c,d+1));
      const xs=n.children.map(c=>pos.get(c.id).x);
      pos.set(n.id,{x:(xs[0]+xs[xs.length-1])/2,d});}})(root,0);
  const slot=60,W=Math.max(340,leaf*slot),H=(maxD+1)*68+16;
  const X=n=>(pos.get(n.id).x+0.5)*slot+(W-leaf*slot)/2;
  const Y=n=>36+pos.get(n.id).d*68;
  let s=`<svg viewBox="0 0 ${W} ${H}" style="min-width:${W}px" role="img">`;
  (function edges(n){n.children.forEach(c=>{
    if(visible.has(c.id)){
      s+=`<line class="edge${status.get(c.id)==='cur'?' hot':''}" x1="${X(n)}" y1="${Y(n)+15}" x2="${X(c)}" y2="${Y(c)-15}"/>`;
      if(c.edge)s+=`<text class="edge-lbl" x="${(X(n)+X(c))/2}" y="${(Y(n)+Y(c))/2}">${esc(c.edge)}</text>`;}
    edges(c);});})(root);
  (function nodes(n){if(visible.has(n.id)){
      const w=Math.min(128,Math.max(38,n.label.length*7.6+18));
      s+=`<g class="rnode ${status.get(n.id)||''}"><rect x="${X(n)-w/2}" y="${Y(n)-15}" width="${w}" height="30" rx="15"/><text x="${X(n)}" y="${Y(n)}">${esc(n.label)}</text></g>`;}
    n.children.forEach(nodes);})(root);
  return s+'</svg>';}
function btRecorder(){let id=0,root=null;const visible=new Set(),status=new Map(),stack=[];
  return{
   mk(label,edge,parent){const n={id:id++,label,edge:edge||'',children:[]};
     if(parent)parent.children.push(n);else root=n;return n;},
   enter(n){visible.add(n.id);stack.push(n.id);
     stack.forEach((x,i)=>status.set(x,i===stack.length-1?'cur':'path'));},
   leave(n,final){stack.pop();status.set(n.id,final||'done');
     if(stack.length)status.set(stack[stack.length-1],'cur');},
   mark(n,st){visible.add(n.id);status.set(n.id,st);},
   view(){const v=new Set(visible),st=new Map(status);return()=>svgRec(root,v,st);}};}
const pathAux=(path,label)=>`<p class="aux-empty">${label}</p>`+(path.length?
  `<div class="qbox">${path.map((v,i)=>`<div class="frame${i===path.length-1?' top':''}">${esc(v)}</div>`).join('')}</div>`
  :'<p class="aux-empty">(empty path)</p>');
const fmtPath=p=>'['+p.join(',')+']';

function subsetsModule(){return{inputs:()=>[
  {id:'arr',label:'Array (max 5)',val:'1,2,3'},
  {id:'rand',label:'',type:'button',val:'🎲 Random'}],
 auxTitle:'Current path',
 randomize(){const a=shuffle([1,2,3,4,5,6,7,8,9]).slice(0,rnd(3,4)).sort((x,y)=>x-y);
   const el=$('#in-arr');if(el)el.value=a.join(',');rebuild();},
 code:['function subsets(a) { const out = [];','  (function dfs(start, path) {',
  '    out.push([...path]);      // record every node',
  '    for (let i = start; i < a.length; i++) {',
  '      path.push(a[i]);        // choose',
  '      dfs(i + 1, path);       // explore',
  '      path.pop();             // unchoose',
  '    } })(0, []); return out; }'],
 build(inp){const a=[...new Set(parseNums(inp.arr,[1,2,3]))].slice(0,5);
  const rec=btRecorder(),steps=[],results=[];
  const snap=(path,explain,line)=>steps.push({view:rec.view(),
    aux:pathAux(path,'path (this node = one subset)'),
    out:results.map(fmtPath),explain,line});
  const root=rec.mk('[]','',null);
  (function dfs(start,path,node,how){
    rec.enter(node);results.push([...path]);
    snap(path,how+` Record ${fmtPath(path)} — every node in this tree is one subset, including the empty one.`,2);
    for(let i=start;i<a.length;i++){
      const child=rec.mk(fmtPath([...path,a[i]]),'+'+a[i],node);
      path.push(a[i]);
      dfs(i+1,path,child,`Choose ${a[i]} (index ${i}). Starting the loop at ${i+1} next is what prevents duplicates like [2,1].`);
      path.pop();
      snap(path,`Unchoose ${a[i]} — pop it off the path, back to ${fmtPath(path)}.${i+1<a.length?` Next try choosing ${a[i+1]} instead.`:' No more choices at this level; return to the caller.'}`,6);}
    rec.leave(node,'result');
  })(0,[],root,'Start with the empty path.');
  steps.push({view:rec.view(),aux:pathAux([],'path'),
    out:results.map(fmtPath),
    explain:`Done: ${results.length} subsets = 2^${a.length}. Each element is independently in or out — the tree is that decision, drawn.`,line:7});
  return steps;}};}

function permutationsModule(){return{inputs:()=>[
  {id:'arr',label:'Array (max 4)',val:'1,2,3'},
  {id:'rand',label:'',type:'button',val:'🎲 Random'}],
 auxTitle:'used[] + path',
 randomize(){const a=shuffle([1,2,3,4,5,6]).slice(0,rnd(3,4));
   const el=$('#in-arr');if(el)el.value=a.join(',');rebuild();},
 code:['function permute(a) { const out = [], used = Array(a.length).fill(false);',
  '  (function dfs(path) {',
  '    if (path.length === a.length) { out.push([...path]); return; }',
  '    for (let i = 0; i < a.length; i++) {',
  '      if (used[i]) continue;',
  '      used[i] = true; path.push(a[i]);   // choose',
  '      dfs(path);                          // explore',
  '      path.pop(); used[i] = false;        // unchoose',
  '    } })([]); return out; }'],
 build(inp){const a=[...new Set(parseNums(inp.arr,[1,2,3]))].slice(0,4);
  const rec=btRecorder(),steps=[],results=[],used=Array(a.length).fill(false);
  const aux=path=>arrHtml(a,{done:new Set(a.map((_,i)=>i).filter(i=>used[i])),
    cur:path.length?a.indexOf(path[path.length-1]):null})+pathAux(path,'path so far');
  const snap=(path,explain,line)=>steps.push({view:rec.view(),aux:aux(path),
    out:results.map(fmtPath),explain,line});
  const root=rec.mk('[]','',null);
  (function dfs(path,node,how){
    rec.enter(node);
    if(path.length===a.length){results.push([...path]);
      snap(path,how+` Path is full length ${a.length} — record permutation ${fmtPath(path)}.`,2);
      rec.leave(node,'result');return;}
    const free=a.filter((_,i)=>!used[i]);
    snap(path,how+` Unused candidates: ${free.join(', ')}. Try each in turn.`,3);
    for(let i=0;i<a.length;i++){if(used[i])continue;
      const child=rec.mk(fmtPath([...path,a[i]]),'+'+a[i],node);
      used[i]=true;path.push(a[i]);
      dfs(path,child,`Choose ${a[i]} — mark used[${i}] so it can't repeat in this branch.`);
      path.pop();used[i]=false;
      snap(path,`Unchoose ${a[i]} — unmark used[${i}], path back to ${fmtPath(path)}. The next sibling branch gets a clean slate.`,7);}
    rec.leave(node,'done');
  })([],root,'Empty path, nothing used.');
  steps.push({view:rec.view(),aux:aux([]),out:results.map(fmtPath),
    explain:`Done: ${results.length} permutations = ${a.length}! — ${a.length} choices, then ${a.length-1}, then ${a.length-2}… the tree's leaf count.`,line:8});
  return steps;}};}

function combSumModule(){return{inputs:()=>[
  {id:'arr',label:'Candidates',val:'2,3,6,7'},
  {id:'target',label:'Target',val:'7'},
  {id:'rand',label:'',type:'button',val:'🎲 Random'}],
 auxTitle:'Path + remaining',
 randomize(){const presets=[['2,3,6,7','7'],['2,3,5','8'],['3,4,5','9'],['2,4,6','10'],['3,5,7','12']];
   const p=presets[rnd(0,presets.length-1)];
   const e1=$('#in-arr'),e2=$('#in-target');if(e1)e1.value=p[0];if(e2)e2.value=p[1];rebuild();},
 code:['function combinationSum(cand, target) {',
  '  cand.sort((a,b) => a-b); const out = [];',
  '  (function dfs(start, path, sum) {',
  '    if (sum === target) { out.push([...path]); return; }',
  '    for (let i = start; i < cand.length; i++) {',
  '      if (sum + cand[i] > target) break;   // prune',
  '      path.push(cand[i]);',
  '      dfs(i, path, sum + cand[i]);  // same i: reuse allowed',
  '      path.pop();',
  '    } })(0, [], 0); return out; }'],
 build(inp){let cand=[...new Set(parseNums(inp.arr,[2,3,6,7]).filter(x=>x>0))].sort((x,y)=>x-y).slice(0,5);
  if(!cand.length)cand=[2,3,6,7];
  let target=Math.min(Math.max(+inp.target||7,1),cand[0]===1?8:12);
  const rec=btRecorder(),steps=[],results=[];
  const aux=(path,sum)=>pathAux(path,'path')+
    tableHtml(['sum','target','remaining'],[[{v:sum},{v:target},{v:target-sum,cls:sum===target?'done':'cur'}]]);
  const snap=(path,sum,explain,line)=>steps.push({view:rec.view(),aux:aux(path,sum),
    out:results.map(fmtPath),explain,line});
  const root=rec.mk('[] = 0','',null);
  (function dfs(start,path,sum,node,how){
    rec.enter(node);
    if(sum===target){results.push([...path]);
      snap(path,sum,how+` Sum hits ${target} exactly — record ${fmtPath(path)} and backtrack; adding anything more would overshoot.`,3);
      rec.leave(node,'result');return;}
    snap(path,sum,how+` Sum ${sum}, need ${target-sum} more. Try candidates from index ${start} (${cand.slice(start).join(', ')}).`,4);
    for(let i=start;i<cand.length;i++){
      if(sum+cand[i]>target){
        const dead=rec.mk(fmtPath([...path,cand[i]])+' ✗','+'+cand[i],node);
        rec.mark(dead,'pruned');
        snap(path,sum,`Prune: ${sum} + ${cand[i]} = ${sum+cand[i]} > ${target}. Candidates are sorted, so every later one overshoots too — break, don't just skip.`,5);
        break;}
      const child=rec.mk(`${fmtPath([...path,cand[i]])} = ${sum+cand[i]}`,'+'+cand[i],node);
      path.push(cand[i]);
      dfs(i,path,sum+cand[i],child,`Choose ${cand[i]}. Recurse with the SAME index ${i} — reuse is allowed, so ${cand[i]} can be picked again.`);
      path.pop();
      snap(path,sum,`Unchoose ${cand[i]} — back to ${fmtPath(path)} (sum ${sum}).${i+1<cand.length?` Next candidate: ${cand[i+1]}.`:' Candidates exhausted here; return.'}`,8);}
    rec.leave(node,'done');
  })(0,[],0,root,`Candidates sorted: [${cand.join(', ')}], target ${target}.`);
  steps.push({view:rec.view(),aux:aux([],0),out:results.map(fmtPath),
    explain:results.length?`Done: ${results.length} combination(s) — ${results.map(fmtPath).join(' and ')}. Pruned branches (✗) are where sorting saved us from exploring dead ends.`
      :`Done: no combination of [${cand.join(', ')}] sums to ${target}. Every branch either overshot or ran out of candidates.`,line:9});
  return steps;}};}

function boardHtml(n,queens,st={}){
  const attacked=new Set();
  queens.forEach((c,r)=>{if(c==null)return;
    for(let rr=0;rr<n;rr++)for(let cc=0;cc<n;cc++)
      if(rr===r||cc===c||Math.abs(rr-r)===Math.abs(cc-c))attacked.add(rr+','+cc);});
  let s=`<div class="board" style="grid-template-columns:repeat(${n},auto)">`;
  for(let r=0;r<n;r++)for(let c=0;c<n;c++){
    const isQ=queens[r]===c,isTry=st.try&&st.try[0]===r&&st.try[1]===c;
    const cls=['bcell',(r+c)%2?'alt':'',
      isQ?(st.solution?'sol':'queen'):'',
      isTry?(st.conflict?'bad':'cur'):'',
      !isQ&&!isTry&&attacked.has(r+','+c)?'attacked':''].join(' ');
    s+=`<div class="${cls}">${isQ?'♛':isTry&&st.conflict?'✗':''}</div>`;}
  return s+'</div>';}
function nQueensModule(){return{inputs:()=>[
  {id:'n',label:'Board size n (4–6)',val:'4'},
  {id:'rand',label:'',type:'button',val:'🎲 Random n'}],
 auxTitle:'Queens placed',
 randomize(){const el=$('#in-n');if(el)el.value=rnd(4,6);rebuild();},
 code:['function solveNQueens(n) { const cols = [], out = [];',
  '  const safe = (r, c) => cols.every((qc, qr) =>',
  '    qc !== c && Math.abs(qc - c) !== r - qr);',
  '  (function dfs(r) {',
  '    if (r === n) { out.push([...cols]); return; }',
  '    for (let c = 0; c < n; c++)',
  '      if (safe(r, c)) { cols.push(c); dfs(r + 1); cols.pop(); }',
  '  })(0); return out; }'],
 build(inp){const n=Math.min(6,Math.max(4,+inp.n||4));
  const steps=[],sols=[],cols=Array(n).fill(null);
  const aux=()=>tableHtml(['row','queen col'],cols.map((c,r)=>[{v:r},{v:c==null?'—':c,cls:c==null?'':'done'}]))+
    `<p class="aux-empty">Solutions so far: ${sols.length}</p>`;
  const snap=(explain,line,st)=>steps.push({view:boardHtml(n,[...cols],st||{}),
    aux:aux(),out:sols.map((s,i)=>`S${i+1}: cols ${s.join(',')}`),explain,line});
  snap(`Place one queen per row, top to bottom. Shaded squares are under attack. A row with no safe square means an earlier choice was wrong — backtrack.`,0);
  (function dfs(r){
    if(r===n){sols.push(cols.map(c=>c));
      snap(`All ${n} queens placed, none attacking — solution ${sols.length}: columns [${cols.join(', ')}]. Record it, then keep searching for more.`,4,{solution:true});
      return;}
    const conflicts=[];
    for(let c=0;c<n;c++){
      const attacker=cols.findIndex((qc,qr)=>qc!=null&&(qc===c||Math.abs(qc-c)===r-qr));
      if(attacker>=0){conflicts.push([c,attacker]);continue;}
      if(conflicts.length){
        snap(`Row ${r}: column(s) ${conflicts.map(([cc])=>cc).join(', ')} under attack (${conflicts.map(([cc,aa])=>`col ${cc} by queen at (${aa}, ${cols[aa]})${cols[aa]===cc?' same column':' diagonal'}`).join('; ')}). Skip them.`,2,{try:[r,conflicts[conflicts.length-1][0]],conflict:true});
        conflicts.length=0;}
      cols[r]=c;
      snap(`Row ${r}, column ${c} is safe — place the queen ♛ and move to row ${r+1}.`,6,{try:[r,c]});
      dfs(r+1);
      cols[r]=null;
      snap(`Backtrack: lift the queen from row ${r} (was column ${c}) and try the next column. Everything below row ${r} has been fully explored with her there.`,6);}
    if(conflicts.length)
      snap(`Row ${r}: remaining column(s) ${conflicts.map(([cc])=>cc).join(', ')} all under attack (${conflicts.map(([cc,aa])=>`col ${cc} by queen at (${aa}, ${cols[aa]})`).join('; ')}).`,2,{try:[r,conflicts[conflicts.length-1][0]],conflict:true});
    snap(`Row ${r} exhausted — no column works with the queens above. Return to row ${r-1} and move that queen.`,5);
  })(0);
  steps.push({view:boardHtml(n,Array(n).fill(null),{}),aux:aux(),
    out:sols.map((s,i)=>`S${i+1}: cols ${s.join(',')}`),
    explain:`Done: ${sols.length} solution(s) for n=${n}${n===4?' — the classic pair of mirror images':n===5?'':''}. Pruning by attack checks is what makes this feasible; blind placement would try ${n}ⁿ boards.`,line:7});
  return steps;}};}

function wordBoardHtml(grid,path,st={}){
  const pos=new Map(path.map((p,i)=>[p[0]+','+p[1],i]));
  let s=`<div class="board" style="grid-template-columns:repeat(${grid[0].length},auto)">`;
  grid.forEach((row,r)=>row.forEach((ch,c)=>{
    const k=r+','+c,inPath=pos.has(k);
    const isCur=st.cur&&st.cur[0]===r&&st.cur[1]===c;
    const cls=['bcell','letter',(r+c)%2?'alt':'',
      inPath?(isCur?'cur':'pathcell'):'',
      st.bad&&st.bad[0]===r&&st.bad[1]===c?'bad':''].join(' ');
    s+=`<div class="${cls}">${esc(ch)}${inPath?`<small>${pos.get(k)+1}</small>`:''}</div>`;}));
  return s+'</div>';}
function wordSearchModule(){return{inputs:()=>[
  {id:'grid',label:'Grid (rows split by /)',val:'ABCE/SFCS/ADEE'},
  {id:'word',label:'Word',val:'ABCCED'},
  {id:'rand',label:'',type:'button',val:'🎲 Random'}],
 auxTitle:'Word progress',
 randomize(){const presets=[['ABCE/SFCS/ADEE','ABCCED'],['ABCE/SFCS/ADEE','SEE'],
    ['ABCE/SFCS/ADEE','ABCB'],['CODE/GRID/TREE','CODE'],['CATS/DOGS/BIRD','DOG']];
   const p=presets[rnd(0,presets.length-1)];
   const e1=$('#in-grid'),e2=$('#in-word');if(e1)e1.value=p[0];if(e2)e2.value=p[1];rebuild();},
 code:['function exist(board, word) {',
  '  const dfs = (r, c, i) => {',
  '    if (i === word.length) return true;',
  '    if (out of bounds || visited || board[r][c] !== word[i]) return false;',
  '    visited.add(r,c);                       // mark',
  '    const ok = dfs(r+1,c,i+1) || dfs(r-1,c,i+1)',
  '            || dfs(r,c+1,i+1) || dfs(r,c-1,i+1);',
  '    visited.delete(r,c);                    // unmark!',
  '    return ok; };',
  '  for each cell: if (dfs(r,c,0)) return true;',
  '  return false; }'],
 build(inp){let grid=String(inp.grid||'ABCE/SFCS/ADEE').toUpperCase().split('/')
    .map(r=>r.replace(/[^A-Z]/g,'').split('')).filter(r=>r.length).slice(0,5);
  if(!grid.length)grid=[['A','B'],['C','D']];
  const C=Math.min(5,Math.max(...grid.map(r=>r.length)));
  grid=grid.map(r=>{while(r.length<C)r.push('·');return r.slice(0,C);});
  const word=(String(inp.word||'ABCCED').toUpperCase().replace(/[^A-Z]/g,'')||'A').slice(0,8);
  const R=grid.length,steps=[],path=[],seen=new Set();let found=false,foundPath=null;
  const aux=()=>`<div class="qbox">${word.split('').map((ch,i)=>
    `<div class="frame${i===path.length-1?' top':''}" style="${i<path.length?'':'opacity:.4'}">${ch}</div>`).join('')}</div>`+
    pathAux(path.map(p=>`(${p[0]},${p[1]})`),'path cells (row, col)');
  const snap=(explain,line,st)=>steps.push({view:wordBoardHtml(grid,path,st||{}),
    aux:aux(),out:found?[`"${word}" found ✓`]:[],explain,line});
  snap(`Find "${word}" as a path of adjacent cells (up/down/left/right), each cell used at most once. Numbers on cells will show the path order.`,0);
  const dfs=(r,c,i)=>{
    if(found)return true;
    if(i===word.length){found=true;foundPath=[...path];
      snap(`All ${word.length} letters matched — "${word}" traced through ${path.map(p=>`(${p[0]},${p[1]})`).join(' → ')}.`,2,{cur:path[path.length-1]});
      return true;}
    if(r<0||c<0||r>=R||c>=C||seen.has(r+','+c)||grid[r][c]!==word[i])return false;
    seen.add(r+','+c);path.push([r,c]);
    snap(`Match '${word[i]}' at (${r},${c}) — mark visited, path is now "${word.slice(0,i+1)}". ${i+1<word.length?`Look for '${word[i+1]}' in the 4 neighbors.`:'That was the last letter.'}`,4,{cur:[r,c]});
    const dirs=[[1,0,'down'],[-1,0,'up'],[0,1,'right'],[0,-1,'left']];
    for(const[dr,dc,name]of dirs){
      const nr=r+dr,nc=c+dc;
      if(nr<0||nc<0||nr>=R||nc>=C)continue;
      if(seen.has(nr+','+nc)){
        snap(`Neighbor ${name} (${nr},${nc}) is already in the path — a cell can't be reused. Skip.`,3,{cur:[r,c],bad:[nr,nc]});continue;}
      if(grid[nr][nc]!==word[i+1]){
        snap(`Neighbor ${name} is '${grid[nr][nc]}', need '${word[i+1]}'. Skip.`,3,{cur:[r,c],bad:[nr,nc]});continue;}
      if(dfs(nr,nc,i+1))return true;}
    path.pop();seen.delete(r+','+c);
    if(!found)snap(`Dead end at (${r},${c}) — no neighbor continues "${word.slice(0,i+1)}…". Backtrack: unmark (${r},${c}) so other paths may use it. Forgetting this unmark is the classic bug.`,7,
      {cur:path.length?path[path.length-1]:null,bad:[r,c]});
    return false;};
  outer:
  for(let r=0;r<R;r++)for(let c=0;c<C;c++){
    if(grid[r][c]!==word[0])continue;
    snap(`Start candidate: '${word[0]}' at (${r},${c}). Try to trace the whole word from here.`,9,{bad:[r,c]});
    if(dfs(r,c,0))break outer;
    if(!found)snap(`Starting at (${r},${c}) failed. Every cell is unmarked again — try the next '${word[0]}'.`,9);}
  if(!found)steps.push({view:wordBoardHtml(grid,[],{}),aux:aux(),out:[`"${word}" not found ✗`],
    explain:`Exhausted every start cell and every path — "${word}" cannot be traced on this board. Backtracking proved a negative by exploring the whole search tree.`,line:10});
  return steps;}};}

function genParensModule(){return{inputs:()=>[
  {id:'n',label:'Pairs n (1–4)',val:'3'},
  {id:'rand',label:'',type:'button',val:'🎲 Random n'}],
 auxTitle:'Open / close counts',
 randomize(){const el=$('#in-n');if(el)el.value=rnd(2,4);rebuild();},
 code:['function generateParenthesis(n) { const out = [];',
  '  (function dfs(s, open, close) {',
  '    if (s.length === 2 * n) { out.push(s); return; }',
  '    if (open < n)  dfs(s + "(", open + 1, close);',
  '    if (close < open) dfs(s + ")", open, close + 1);',
  '    // close === open: ")" would be invalid — pruned',
  '  })("", 0, 0); return out; }'],
 build(inp){const n=Math.min(4,Math.max(1,+inp.n||3));
  const rec=btRecorder(),steps=[],results=[];
  const aux=(o,c)=>tableHtml(['open','close','balance'],[[{v:o},{v:c},
    {v:o-c,cls:o-c===0?'done':'cur'}]])+
    `<p class="aux-empty">Rule: ")" allowed only when close &lt; open</p>`;
  const snap=(o,c,explain,line)=>steps.push({view:rec.view(),aux:aux(o,c),
    out:results.map(s=>s),explain,line});
  const root=rec.mk('""','',null);
  (function dfs(s,o,c,node,how){
    rec.enter(node);
    if(s.length===2*n){results.push(s);
      snap(o,c,how+` Length ${2*n} and balanced — record "${s}".`,2);
      rec.leave(node,'result');return;}
    snap(o,c,how+` open=${o}, close=${c}, balance=${o-c}. ${o<n?`Can add "(" (${n-o} left).`:'No "(" left.'} ${c<o?'Can add ")" — balance is positive.':'Cannot add ")" — balance is 0, it would close nothing.'}`,1);
    const openChild=o<n?rec.mk(s+'(','(',node):null;
    const closeChild=c<o?rec.mk(s+')',')',node):null;
    const prunedChild=c>=o?rec.mk(s+') ✗',')',node):null;
    if(prunedChild){rec.mark(prunedChild,'pruned');
      snap(o,c,`Prune "${s})": close (${c}) is not < open (${o}), so this prefix can never become valid. Cutting it here saves exploring a whole invalid subtree.`,5);}
    if(openChild)dfs(s+'(',o+1,c,openChild,`Choose "(" → "${s+'('}".`);
    if(closeChild)dfs(s+')',o,c+1,closeChild,`Choose ")" → "${s+')'}" — legal because close (${c}) < open (${o}).`);
    if(openChild||closeChild)snap(o,c,`Back at "${s||'""'}" (open=${o}, close=${c}) — both choices explored, return to caller.`,1);
    rec.leave(node,'done');
  })('',0,0,root,`Generate all well-formed strings of ${n} pair(s).`);
  steps.push({view:rec.view(),aux:aux(0,0),out:results.map(s=>s),
    explain:`Done: ${results.length} valid string(s) for n=${n} — the Catalan number. Every ✗ branch was an invalid prefix pruned before it could grow.`,line:6});
  return steps;}};}

/* ---------- registry & engine ---------- */
const MODULES=[
 {id:'pre',group:'Trees',label:'Pre-order',make:()=>dfsModule('pre')},
 {id:'inn',group:'Trees',label:'In-order',make:()=>dfsModule('inn')},
 {id:'post',group:'Trees',label:'Post-order',make:()=>dfsModule('post')},
 {id:'level',group:'Trees',label:'Level-order',make:levelModule},
 {id:'bst',group:'Trees',label:'BST search/insert',make:bstModule},
 {id:'bfs',group:'Graphs',label:'BFS',make:bfsModule},
 {id:'dfs',group:'Graphs',label:'DFS',make:dfsGraphModule},
 {id:'dijkstra',group:'Graphs',label:'Dijkstra',make:dijkstraModule},
 {id:'topo',group:'Graphs',label:'Topological sort',make:topoModule},
 {id:'twopointer',group:'Arrays',label:'Two pointers',make:twoPointerModule},
 {id:'sliding',group:'Arrays',label:'Sliding window',make:slidingModule},
 {id:'binsearch',group:'Arrays',label:'Binary search',make:binSearchModule},
 {id:'reverse',group:'Lists',label:'Reverse list',make:reverseModule},
 {id:'fastslow',group:'Lists',label:'Fast & slow',make:fastSlowModule},
 {id:'parens',group:'Stack & Queue',label:'Valid parentheses',make:parensModule},
 {id:'monotonic',group:'Stack & Queue',label:'Monotonic stack',make:monotonicModule},
 {id:'qstacks',group:'Stack & Queue',label:'Queue from stacks',make:qstacksModule},
 {id:'heap',group:'Heap',label:'Insert & extract',make:heapModule},
 {id:'heapify',group:'Heap',label:'Heapify',make:heapifyModule},
 {id:'subsets',group:'Backtracking',label:'Subsets',make:subsetsModule},
 {id:'permutations',group:'Backtracking',label:'Permutations',make:permutationsModule},
 {id:'combsum',group:'Backtracking',label:'Combination sum',make:combSumModule},
 {id:'nqueens',group:'Backtracking',label:'N-Queens',make:nQueensModule},
 {id:'wordsearch',group:'Backtracking',label:'Word search',make:wordSearchModule},
 {id:'genparens',group:'Backtracking',label:'Generate parentheses',make:genParensModule}];
let cur=null,mod=null,steps=[],idx=0,timer=null,curGroup='Trees';
function stopPlay(){if(timer){clearInterval(timer);timer=null;$('#btn-play').textContent='▶ Play';}}
function render(){const s=steps[idx];if(!s)return;
  $('#stage').innerHTML=typeof s.view==='function'?s.view():s.view;$('#aux').innerHTML=s.aux;
  $('#aux-title').textContent=mod.auxTitle||'Bookkeeping';
  $('#output').innerHTML=s.out&&s.out.length?chips(s.out):'<span class="aux-empty">—</span>';
  $('#explain').textContent=s.explain;
  $('#counter').textContent=`Step ${idx+1} / ${steps.length}`;
  $('#progress-fill').style.width=(steps.length>1?idx/(steps.length-1)*100:100)+'%';
  $('#code').innerHTML=mod.code.map((ln,i)=>`<span class="ln${i===s.line?' hot':''}">${esc(ln)}</span>`).join('');}
function rebuild(){stopPlay();const inp={};
  mod.inputs().forEach(f=>{if(f.type!=='button'){const el=$('#in-'+f.id);inp[f.id]=el?el.value:f.val;}});
  try{steps=mod.build(inp);}catch(e){steps=[{view:'',aux:'',out:[],explain:'Could not build with those inputs — check the format.',line:0}];}
  idx=0;render();}
function selectModule(m){cur=m;mod=m.make();stopPlay();
  const st=ST[m.id];$('#st-title').textContent=st.t;
  $('#st-tags').innerHTML=`<span class="tag-pill">${esc(st.tag)}</span>`;
  $('#st-body').innerHTML=st.body;
  $('#statement').open=innerWidth>=700;
  $('#inputs').innerHTML=mod.inputs().map(f=>f.type==='button'
    ?`<button class="btn" id="in-${f.id}">${esc(f.val)}</button>`
    :`<label>${esc(f.label)}<input id="in-${f.id}" value="${esc(f.val)}"></label>`).join('')+
    '<button class="btn" id="btn-apply">Apply</button>';
  mod.inputs().forEach(f=>{const el=$('#in-'+f.id);if(!el)return;
    if(f.type==='button')el.addEventListener('click',()=>mod.randomize?mod.randomize():randomizeTree());
    else el.addEventListener('change',rebuild);});
  $('#btn-apply').addEventListener('click',rebuild);
  document.querySelectorAll('#tabs .chip').forEach(c=>c.classList.toggle('active',c.dataset.id===m.id));
  rebuild();}
function randomizeTree(){const vals=shuffle([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]).slice(0,rnd(7,11));
  let root=null;const ins=(n,v)=>!n?{v,l:null,r:null}:v<n.v?(n.l=ins(n.l,v),n):(n.r=ins(n.r,v),n);
  vals.forEach(v=>root=ins(root,v));
  const level=[];const q=[root];let lastReal=0;
  while(q.length&&level.length<31){const n=q.shift();level.push(n?n.v:'_');
    if(n){lastReal=level.length;q.push(n.l,n.r);}}
  const el=$('#in-tree');if(el)el.value=level.slice(0,lastReal).join(',');
  rebuild();}
function renderNav(){const groups=[...new Set(MODULES.map(m=>m.group))];
  $('#groups').innerHTML=groups.map(g=>`<button class="chip${g===curGroup?' active':''}" data-g="${g}">${g}</button>`).join('');
  $('#tabs').innerHTML=MODULES.filter(m=>m.group===curGroup)
    .map(m=>`<button class="chip" data-id="${m.id}">${m.label}</button>`).join('');
  document.querySelectorAll('#groups .chip').forEach(c=>c.addEventListener('click',()=>{
    curGroup=c.dataset.g;renderNav();selectModule(MODULES.find(m=>m.group===curGroup));}));
  document.querySelectorAll('#tabs .chip').forEach(c=>c.addEventListener('click',()=>
    selectModule(MODULES.find(m=>m.id===c.dataset.id))));}
typeof document!=='undefined'&&$('#btn-fwd').addEventListener('click',()=>{stopPlay();idx=Math.min(idx+1,steps.length-1);render();});
typeof document!=='undefined'&&$('#btn-back').addEventListener('click',()=>{stopPlay();idx=Math.max(idx-1,0);render();});
typeof document!=='undefined'&&$('#btn-reset').addEventListener('click',()=>{stopPlay();idx=0;render();});
typeof document!=='undefined'&&$('#btn-play').addEventListener('click',()=>{
  if(timer){stopPlay();return;}
  if(idx>=steps.length-1)idx=0;
  $('#btn-play').textContent='⏸ Pause';
  const tick=()=>{if(idx>=steps.length-1){stopPlay();return;}idx++;render();};
  timer=setInterval(tick,1600-$('#speed').value*140);render();});
typeof document!=='undefined'&&$('#speed').addEventListener('input',()=>{if(timer){$('#btn-play').click();$('#btn-play').click();}});
typeof document!=='undefined'&&addEventListener('keydown',e=>{if(/INPUT|TEXTAREA/.test(document.activeElement.tagName))return;
  if(e.code==='Space'){e.preventDefault();$('#btn-play').click();}
  if(e.key==='ArrowRight')$('#btn-fwd').click();
  if(e.key==='ArrowLeft')$('#btn-back').click();});
typeof document!=='undefined'&&addEventListener('resize',()=>{$('#statement').open=innerWidth>=700;});
if(typeof document!=='undefined'){renderNav();selectModule(MODULES[0]);}

if(typeof module!=='undefined'){module.exports.MODULES=MODULES;module.exports.ST=ST;}
