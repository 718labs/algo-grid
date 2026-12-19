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
/* ---------- pure logic: hashing, tries, union-find, arrays, strings, sorting ---------- */
function hashKey(key){let h=7;for(const c of String(key))h=(h*31+c.charCodeAt(0))>>>0;return h;}
function hashMapSim(keys,cap0){let cap=cap0||4,size=0,buckets=Array.from({length:cap},()=>[]);
  const put=k=>{const b=hashKey(k)%cap;if(!buckets[b].includes(k)){buckets[b].push(k);size++;}
    if(size/cap>0.75){const old=buckets.flat();cap*=2;buckets=Array.from({length:cap},()=>[]);
      old.forEach(x=>buckets[hashKey(x)%cap].push(x));}};
  keys.forEach(put);
  return{buckets,cap,size,has:k=>buckets[hashKey(k)%cap].includes(k)};}
function trieNode(ch){return{ch,children:{},end:false};}
function trieInsert(root,word){let n=root;for(const c of word){if(!n.children[c])n.children[c]=trieNode(c);n=n.children[c];}n.end=true;return root;}
function trieWalk(root,s){let n=root;for(const c of s){if(!n.children[c])return null;n=n.children[c];}return n;}
function trieSearch(root,word){const n=trieWalk(root,word);return !!(n&&n.end);}
function triePrefixWords(root,prefix){const start=trieWalk(root,prefix);if(!start)return[];const out=[];
  (function f(n,s){if(n.end)out.push(s);Object.keys(n.children).sort().forEach(c=>f(n.children[c],s+c));})(start,prefix);
  return out;}
function unionFindSim(n,pairs){const parent=Array.from({length:n},(_,i)=>i),rank=Array(n).fill(0);
  const find=x=>{while(parent[x]!==x){parent[x]=parent[parent[x]];x=parent[x];}return x;};
  let components=n;
  pairs.forEach(([a,b])=>{let ra=find(a),rb=find(b);if(ra===rb)return;
    if(rank[ra]<rank[rb])[ra,rb]=[rb,ra];
    parent[rb]=ra;if(rank[ra]===rank[rb])rank[ra]++;components--;});
  return{parent,rank,components,find};}
function numIslands(grid){const R=grid.length,C=grid[0]?grid[0].length:0,seen=new Set();let count=0;
  const dfs=(r,c)=>{if(r<0||c<0||r>=R||c>=C||seen.has(r+','+c)||grid[r][c]!=='1')return;
    seen.add(r+','+c);dfs(r+1,c);dfs(r-1,c);dfs(r,c+1);dfs(r,c-1);};
  for(let r=0;r<R;r++)for(let c=0;c<C;c++)
    if(grid[r][c]==='1'&&!seen.has(r+','+c)){count++;dfs(r,c);}
  return count;}
function mergeIntervals(iv){const a=iv.map(x=>[...x]).sort((x,y)=>x[0]-y[0]),out=[];
  a.forEach(([s,e])=>{const last=out[out.length-1];
    if(last&&s<=last[1])last[1]=Math.max(last[1],e);else out.push([s,e]);});
  return out;}
function kadane(a){let cur=a[0],best=a[0],cs=0,bs=0,be=0;
  for(let i=1;i<a.length;i++){if(cur<0){cur=a[i];cs=i;}else cur+=a[i];
    if(cur>best){best=cur;bs=cs;be=i;}}
  return{best,start:bs,end:be};}
function prefixSums(a){const p=[0];a.forEach(v=>p.push(p[p.length-1]+v));return p;}
const rangeSum=(p,l,r)=>p[r+1]-p[l];
function kmpLPS(pat){const lps=Array(pat.length).fill(0);let len=0;
  for(let i=1;i<pat.length;){if(pat[i]===pat[len])lps[i++]=++len;
    else if(len>0)len=lps[len-1];else lps[i++]=0;}
  return lps;}
function kmpSearch(text,pat){if(!pat)return 0;const lps=kmpLPS(pat);let j=0;
  for(let i=0;i<text.length;i++){while(j>0&&text[i]!==pat[j])j=lps[j-1];
    if(text[i]===pat[j])j++;if(j===pat.length)return i-j+1;}
  return -1;}
function lcaBST(root,p,q){let n=root;while(n){if(p<n.v&&q<n.v)n=n.l;
  else if(p>n.v&&q>n.v)n=n.r;else return n.v;}return null;}
function lcaTree(root,p,q){if(!root||root.v===p||root.v===q)return root?root.v:null;
  const L=lcaTree(root.l,p,q),R=lcaTree(root.r,p,q);
  if(L!=null&&R!=null)return root.v;return L!=null?L:R;}
function isValidBST(root){const f=(n,lo,hi)=>!n||(n.v>lo&&n.v<hi&&f(n.l,lo,n.v)&&f(n.r,n.v,hi));
  return f(root,-Infinity,Infinity);}
function searchRotated(a,t){let l=0,r=a.length-1;while(l<=r){const m=(l+r)>>1;
    if(a[m]===t)return m;
    if(a[l]<=a[m]){if(t>=a[l]&&t<a[m])r=m-1;else l=m+1;}
    else{if(t>a[m]&&t<=a[r])l=m+1;else r=m-1;}}
  return -1;}
function quickSort(a){const x=[...a];
  (function qs(lo,hi){if(lo>=hi)return;const pivot=x[hi];let i=lo;
    for(let j=lo;j<hi;j++)if(x[j]<pivot){[x[i],x[j]]=[x[j],x[i]];i++;}
    [x[i],x[hi]]=[x[hi],x[i]];qs(lo,i-1);qs(i+1,hi);})(0,x.length-1);
  return x;}
function mergeSort(a){if(a.length<2)return[...a];const m=a.length>>1;
  const L=mergeSort(a.slice(0,m)),R=mergeSort(a.slice(m)),out=[];let i=0,j=0;
  while(i<L.length&&j<R.length)out.push(L[i]<=R[j]?L[i++]:R[j++]);
  return out.concat(L.slice(i),R.slice(j));}
function bubbleSortStats(a){const x=[...a];let comparisons=0,swaps=0,passes=0;
  for(let end=x.length-1;end>0;end--){passes++;let swapped=false;
    for(let j=0;j<end;j++){comparisons++;
      if(x[j]>x[j+1]){[x[j],x[j+1]]=[x[j+1],x[j]];swaps++;swapped=true;}}
    if(!swapped)break;}
  return{sorted:x,comparisons,swaps,passes};}
const bubbleSort=a=>bubbleSortStats(a).sorted;
function insertionSort(a){const x=[...a];
  for(let i=1;i<x.length;i++){const key=x[i];let j=i-1;
    while(j>=0&&x[j]>key){x[j+1]=x[j];j--;}
    x[j+1]=key;}
  return x;}
function selectionSort(a){const x=[...a];
  for(let i=0;i<x.length-1;i++){let m=i;
    for(let j=i+1;j<x.length;j++)if(x[j]<x[m])m=j;
    if(m!==i)[x[i],x[m]]=[x[m],x[i]];}
  return x;}
function heapSort(a){const x=[...a],n=x.length;
  const down=(i,size)=>{for(;;){let m=i;const l=2*i+1,r=l+1;
    if(l<size&&x[l]>x[m])m=l;if(r<size&&x[r]>x[m])m=r;
    if(m===i)break;[x[i],x[m]]=[x[m],x[i]];i=m;}};
  for(let i=(n>>1)-1;i>=0;i--)down(i,n);
  for(let end=n-1;end>0;end--){[x[0],x[end]]=[x[end],x[0]];down(0,end);}
  return x;}
function countingSort(a){if(!a.length)return[];
  const min=Math.min(...a),max=Math.max(...a),count=Array(max-min+1).fill(0);
  a.forEach(v=>count[v-min]++);
  for(let i=1;i<count.length;i++)count[i]+=count[i-1];
  const out=Array(a.length);
  for(let i=a.length-1;i>=0;i--){const v=a[i];out[--count[v-min]]=v;}
  return out;}
function radixSort(a){if(!a.length)return[];
  const min=Math.min(...a),off=min<0?-min:0;
  let x=a.map(v=>v+off);const max=Math.max(...x);
  for(let exp=1;Math.floor(max/exp)>0;exp*=10){
    const buckets=Array.from({length:10},()=>[]);
    x.forEach(v=>buckets[Math.floor(v/exp)%10].push(v));
    x=buckets.flat();}
  return x.map(v=>v-off);}
function shellSort(a){const x=[...a];
  for(let gap=x.length>>1;gap>0;gap>>=1)
    for(let i=gap;i<x.length;i++){const key=x[i];let j=i-gap;
      while(j>=0&&x[j]>key){x[j+gap]=x[j];j-=gap;}
      x[j+gap]=key;}
  return x;}
if(typeof module!=='undefined')module.exports={treeFromLevel,traversals,dijkstra,topoSort,
  twoPointer,slidingMax,binSearch,nextGreater,heapExtractAll,GRAPH,DAG,
  subsets,permutations,combinationSum,nQueens,wordSearch,genParens,
  hashKey,hashMapSim,trieNode,trieInsert,trieSearch,triePrefixWords,unionFindSim,
  numIslands,mergeIntervals,kadane,prefixSums,rangeSum,kmpLPS,kmpSearch,
  lcaBST,lcaTree,isValidBST,searchRotated,quickSort,mergeSort,
  bubbleSort,bubbleSortStats,insertionSort,selectionSort,heapSort,
  countingSort,radixSort,shellSort};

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
hashmap:{t:'Hash Map Internals',tag:'Hashing · Medium',body:`<p><b>Problem.</b> A hash map turns a key into a bucket index via a <b>hash function</b>, then stores the entry in that bucket. Two keys landing in the same bucket is a <b>collision</b> — handled here by chaining (a small list per bucket). When the <b>load factor</b> (size ÷ capacity) passes 0.75, the table doubles and every key is <b>rehashed</b> into the bigger array.</p><p><b>Example.</b> Inserting a 4th key into capacity 4 makes load factor 1.0 &gt; 0.75, so the table grows to 8 buckets and chains spread out.</p><p><b>Recognize it:</b> \"how does a hash map work\", O(1) lookup questions, two-sum, frequency counting, deduplication.</p><p><b>Complexity:</b> average O(1) insert/lookup; worst case O(n) if everything collides. Resize is O(n) but amortized O(1) per insert.</p>`},
trie:{t:'Trie (Prefix Tree)',tag:'Hashing & Tries · Medium',body:`<p><b>Problem.</b> Store words as paths in a tree, one character per node, sharing common prefixes. A node flagged <b>end-of-word</b> marks a complete word. Search walks the word's characters; autocomplete walks the prefix, then collects every word in the subtree below it.</p><p><b>Example.</b> Insert <code>cat, car, card, care, dog</code> — prefix <code>car</code> completes to <code>car, card, care</code>.</p><p><b>Recognize it:</b> autocomplete, spell-check, prefix queries, word search with a dictionary, IP routing tables.</p><p><b>Complexity:</b> O(L) insert/search for word length L, independent of how many words are stored; space O(total characters) worst case, less with shared prefixes.</p>`},
unionfind:{t:'Union-Find (Disjoint Set)',tag:'Graphs · Medium',body:`<p><b>Problem.</b> Maintain groups of connected elements under two operations: <b>find</b> (which group is x in?) and <b>union</b> (merge two groups). Each element points to a parent; roots represent groups. <b>Union by rank</b> attaches the shorter tree under the taller, and <b>path compression</b> flattens the tree on every find.</p><p><b>Example.</b> Union 0-1, 2-3, 1-2 merges {0,1} and {2,3} into one component of four.</p><p><b>Recognize it:</b> connected components, Kruskal's MST, cycle detection in undirected graphs, accounts merge, percolation.</p><p><b>Complexity:</b> near O(1) amortized per operation — inverse Ackermann α(n), effectively constant.</p>`},
islands:{t:'Number of Islands',tag:'Grid DFS/BFS · Medium',body:`<p><b>Problem.</b> Given a grid of land (<code>1</code>) and water (<code>0</code>), count islands: groups of land connected up/down/left/right. Scan every cell; when you find unvisited land, that's a new island — flood-fill it with DFS/BFS so none of its cells get counted again.</p><p><b>Example.</b> The default grid has 3 islands: a 2×2 block, a single cell, and a pair.</p><p><b>Recognize it:</b> flood fill, connected regions on a grid, rotting oranges (multi-source BFS), surrounded regions.</p><p><b>Complexity:</b> O(R·C) time — each cell visited once; O(R·C) worst-case stack/visited space.</p>`},
mergeintervals:{t:'Merge Intervals',tag:'Arrays · Medium',body:`<p><b>Problem.</b> Given intervals that may overlap, merge them into the smallest set of non-overlapping intervals covering the same ranges. <b>Sort by start</b> first; then sweep once, extending the current interval whenever the next starts before it ends.</p><p><b>Example.</b> <code>[1,3],[2,6],[8,10],[15,18]</code> → <code>[1,6],[8,10],[15,18]</code>.</p><p><b>Recognize it:</b> calendar conflicts, meeting rooms, insert interval, free-time gaps. Sorting is the insight; the sweep is trivial after it.</p><p><b>Complexity:</b> O(n log n) for the sort, O(n) sweep, O(n) output.</p>`},
kadane:{t:"Kadane's Algorithm — Max Subarray",tag:'Arrays · Medium',body:`<p><b>Problem.</b> Find the contiguous subarray with the largest sum. Track the best sum <b>ending at the current position</b>: either extend the previous run or restart here. Restarting is right exactly when the running sum has gone negative — carrying it only drags you down.</p><p><b>Example.</b> <code>[-2,1,-3,4,-1,2,1,-5,4]</code> → <code>[4,-1,2,1]</code> sums to 6.</p><p><b>Recognize it:</b> maximum subarray, best time to buy/sell stock (same skeleton), maximum product subarray variant.</p><p><b>Complexity:</b> O(n) time, O(1) space. It is DP with the table compressed to one variable.</p>`},
prefixsums:{t:'Prefix Sums — Range Queries',tag:'Arrays · Easy',body:`<p><b>Problem.</b> Precompute cumulative sums <code>P[i]</code> = sum of the first i elements. Then any range sum is one subtraction: <code>sum(l..r) = P[r+1] − P[l]</code>. Pay O(n) once, answer every query in O(1).</p><p><b>Example.</b> <code>[3,1,4,1,5]</code> → P = <code>[0,3,4,8,9,14]</code>; sum of indices 1..3 = P[4]−P[1] = 9−3 = 6.</p><p><b>Recognize it:</b> many range-sum queries, subarray sum equals K (prefix + hash map), 2D version for submatrix sums.</p><p><b>Complexity:</b> O(n) build, O(1) per query, O(n) space.</p>`},
kmp:{t:'KMP String Matching',tag:'Strings · Hard',body:`<p><b>Problem.</b> Find a pattern in a text without ever moving the text pointer backward. Precompute the <b>LPS table</b>: for each prefix of the pattern, the longest proper prefix that is also a suffix. On a mismatch, fall back to <code>lps[j-1]</code> instead of restarting — the matched prefix already tells you where to resume.</p><p><b>Example.</b> Pattern <code>ABABCABAB</code> in <code>ABABDABACDABABCABAB</code> matches at index 10, with zero backtracking in the text.</p><p><b>Recognize it:</b> substring search in O(n+m), repeated substring patterns, shortest palindrome by prepending.</p><p><b>Complexity:</b> O(n+m) time, O(m) space — vs O(n·m) naive.</p>`},
lca:{t:'Lowest Common Ancestor',tag:'Trees · Medium',body:`<p><b>Problem.</b> Find the deepest node that has both p and q in its subtree. In a <b>BST</b>, walk down: both smaller → go left, both larger → go right, otherwise this node is the split point and the answer. In a plain <b>binary tree</b>, recurse: a node whose left and right subtrees each report one target is the LCA.</p><p><b>Example.</b> In <code>6(2(0,4(3,5)),8(7,9))</code>, LCA(2,8) = 6 and LCA(3,5) = 4.</p><p><b>Recognize it:</b> distance between two nodes, \"first common manager\", tree queries. Ask whether it's a BST — that changes the solution.</p><p><b>Complexity:</b> BST O(h); general tree O(n) time, O(h) stack.</p>`},
validatebst:{t:'Validate Binary Search Tree',tag:'Trees · Medium',body:`<p><b>Problem.</b> Check that every node satisfies the BST property against <b>all</b> its ancestors, not just its parent. Carry a (low, high) bound down the recursion, narrowing it at each step: going left caps the high bound, going right raises the low bound.</p><p><b>Example.</b> <code>5(1,4(3,6))</code> is invalid: 4 sits in 5's right subtree but 4 &lt; 5 — parent-only checks miss this.</p><p><b>Recognize it:</b> BST validation traps, range-bounded recursion, in-order-must-be-sorted alternative.</p><p><b>Complexity:</b> O(n) time, O(h) stack.</p>`},
rotated:{t:'Search in Rotated Sorted Array',tag:'Binary Search · Medium',body:`<p><b>Problem.</b> A sorted array was rotated at some pivot, e.g. <code>[4,5,6,7,0,1,2]</code>. Binary search still works: at each mid, <b>one half is guaranteed sorted</b> — check whether the target lies inside that sorted half's range to decide which side to keep.</p><p><b>Example.</b> Target 0 in <code>[4,5,6,7,0,1,2]</code> → index 4.</p><p><b>Recognize it:</b> rotated arrays, find-minimum-in-rotated-array, any binary search where a monotonic half can be identified.</p><p><b>Complexity:</b> O(log n) time, O(1) space (with duplicates it can degrade to O(n)).</p>`},
quicksort:{t:'Quicksort — Partition',tag:'Sorting · Medium',body:`<p><b>Problem.</b> Pick a pivot, <b>partition</b> the range so smaller elements land left of it and larger right, then recurse on both sides. Lomuto partition keeps a boundary index: everything left of it is &lt; pivot. The pivot ends in its final sorted position after one pass.</p><p><b>Example.</b> Partitioning around the last element places it exactly where it belongs in the sorted array — then the two sides never interact again.</p><p><b>Recognize it:</b> quickselect (kth smallest) is partition without full recursion; in-place sorting; average-case speed.</p><p><b>Complexity:</b> best/average O(n log n), worst O(n²) (sorted input, bad pivots); O(log n) stack. <b>In-place</b> (aside from recursion), <b>not stable</b>.</p>`},
mergesort:{t:'Mergesort — Divide & Merge',tag:'Sorting · Medium',body:`<p><b>Problem.</b> Split the array in half, sort each half recursively, then <b>merge</b> two sorted halves by repeatedly taking the smaller front element. The merge is where the work happens; the split is free.</p><p><b>Example.</b> Merging <code>[3,7]</code> and <code>[1,5]</code>: take 1, then 3, then 5, then 7.</p><p><b>Recognize it:</b> stable sort requirement, linked-list sorting (O(1) extra space there), count-inversions problems.</p><p><b>Complexity:</b> best/average/worst O(n log n) guaranteed; O(n) extra space. <b>Stable</b>, <b>not in-place</b> for arrays.</p>`},
bubble:{t:'Bubble Sort',tag:'Sorting · Easy',body:`<p><b>Problem.</b> Repeatedly sweep left to right, swapping any adjacent pair that is out of order. After each pass the largest remaining element has <b>bubbled</b> into its final slot at the end, so the sorted suffix grows by one. If a full pass makes <b>zero swaps</b>, the array is already sorted — stop early.</p><p><b>Example.</b> <code>[5,2,4,2,8,1,6]</code>: pass 1 ends with 8 home; the two 2s never cross, because equal neighbors are not swapped.</p><p><b>Recognize it:</b> teaching sorting, nearly-sorted data with early exit, "swap adjacent out-of-order pairs" phrasing. Rarely the right production choice.</p><p><b>Complexity:</b> best O(n) (sorted, one pass), average/worst O(n²). <b>Stable</b>, <b>in-place</b>, O(1) extra space.</p>`},
insertion:{t:'Insertion Sort',tag:'Sorting · Easy',body:`<p><b>Problem.</b> Grow a <b>sorted prefix</b> one element at a time: lift the next value out as a key, shift larger prefix elements one slot right, and drop the key into the gap. Like sorting a hand of cards.</p><p><b>Example.</b> <code>[5,2,4,6,1,3]</code>: key 1 shifts 6, 4, 5, 2 right before landing at the front.</p><p><b>Recognize it:</b> nearly-sorted input (its superpower — few shifts), tiny arrays, online sorting as data arrives, the finishing pass inside hybrid sorts like Timsort/introsort.</p><p><b>Complexity:</b> best O(n) (sorted/nearly), average/worst O(n²). <b>Stable</b> (shift only strictly larger), <b>in-place</b>.</p>`},
selection:{t:'Selection Sort',tag:'Sorting · Easy',body:`<p><b>Problem.</b> Each pass scans the unsorted remainder for its <b>minimum</b> and swaps it into the next slot of the sorted prefix. At most <b>one swap per pass</b> — at most n−1 swaps total, the fewest writes of any simple sort.</p><p><b>Example.</b> <code>[7,2,9,4,1,8,3]</code>: pass 1 finds 1 and swaps it with 7; pass 2 finds 2, already in place.</p><p><b>Recognize it:</b> writes are expensive (flash memory, wear leveling), or as the baseline every other sort is compared against. It never adapts: sorted input costs the same scans.</p><p><b>Complexity:</b> best/average/worst O(n²) comparisons, O(n) swaps. <b>Not stable</b> (the swap can jump an element over an equal), <b>in-place</b>.</p>`},
heapsort:{t:'Heapsort',tag:'Sorting · Medium',body:`<p><b>Problem.</b> Build a <b>max-heap</b> in the array itself, then repeatedly swap the root (the maximum) into the last slot of the shrinking heap and bubble the new root down. The sorted suffix grows from the right; the heap lives in the prefix — same array, two regions.</p><p><b>Example.</b> Heapify <code>[7,2,9,4,1,8,3]</code> puts 9 at the root; swap it home to the end, re-heapify the rest, repeat.</p><p><b>Recognize it:</b> guaranteed O(n log n) with O(1) extra space, priority-queue internals, top-K extraction. Loses to quicksort in practice on cache locality.</p><p><b>Complexity:</b> best/average/worst O(n log n). <b>Not stable</b>, <b>in-place</b>, O(1) extra space.</p>`},
counting:{t:'Counting Sort',tag:'Sorting · Medium',body:`<p><b>Problem.</b> Sort integers <b>without comparing them</b>: count how many times each value occurs, turn counts into <b>prefix sums</b> (each value's ending position), then place elements into an output array — scanning the input right-to-left so equal values keep their original order.</p><p><b>Example.</b> <code>[4,2,2,0,3,3,1,4]</code> with values in 0..4: counts [1,1,2,2,2], prefix [1,2,4,6,8] — the 0s end at position 1, the 1s at 2, and so on.</p><p><b>Recognize it:</b> small integer range (ages, grades, bytes), radix sort's subroutine, beating the O(n log n) comparison lower bound by using the values themselves as addresses. Useless when the range dwarfs n.</p><p><b>Complexity:</b> best/average/worst O(n+k) for range size k; O(n+k) space. <b>Stable</b>, <b>not in-place</b>.</p>`},
radix:{t:'Radix Sort (LSD)',tag:'Sorting · Medium',body:`<p><b>Problem.</b> Sort by one <b>digit at a time</b>, least significant first, using a stable bucket pass per digit. Stability is the engine: after the tens pass, numbers with equal tens retain the ones order from the previous pass — so after the last digit, the whole number is ordered.</p><p><b>Example.</b> <code>[170,45,75,90,802,24,45,66]</code>: ones pass → tens pass → hundreds pass → sorted, with the two 45s in original order.</p><p><b>Recognize it:</b> fixed-width integers/strings, huge n with bounded key length, suffix-array construction. Each pass is counting sort with k=10.</p><p><b>Complexity:</b> best/average/worst O(d·(n+b)) for d digits and base b=10; O(n+b) space. <b>Stable</b> (if each digit pass is), <b>not in-place</b>.</p>`},
shell:{t:'Shell Sort',tag:'Sorting · Medium',body:`<p><b>Problem.</b> Insertion sort, but first compare elements a <b>gap</b> apart: run gapped insertion passes with gap halving (n/2, n/4, …, 1). Big gaps move elements long distances early, so by the final gap-1 pass the array is nearly sorted — exactly where insertion sort is fast.</p><p><b>Example.</b> <code>[8,3,7,1,9,2,6,4]</code>: gap 4 sorts the subsequences [8,9], [3,2], [7,6], [1,4]; gap 2, then gap 1 finishes with few shifts.</p><p><b>Recognize it:</b> simple in-place sort much faster than insertion on medium arrays, embedded systems, "improve insertion sort" interview prompts. Gap sequence choice is the research question.</p><p><b>Complexity:</b> halving gaps: worst O(n²), average roughly O(n^1.3) in practice (better sequences prove ~O(n^1.5) worst). <b>Not stable</b>, <b>in-place</b>.</p>`},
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
    if(i+1===word.length){found=true;
      snap(`All ${word.length} letters matched — "${word}" traced through ${path.map(p=>`(${p[0]},${p[1]})`).join(' → ')}.`,2,{cur:[r,c]});
      return true;}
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

/* ---------- hashing & tries modules ---------- */
function bucketsHtml(buckets,hotB,hotKey){return'<div class="buckets">'+buckets.map((chain,i)=>
  `<div class="bucket${i===hotB?' hot':''}"><span class="bidx">${i}</span>`+
  (chain.length?chain.map(k=>`<span class="bkey${k===hotKey?' cur':''}">${esc(k)}</span>`).join('<span class="arrow">→</span>')
    :'<span class="aux-empty">·</span>')+'</div>').join('')+'</div>';}
function hashmapModule(){return{inputs:()=>[
  {id:'keys',label:'Keys to insert',val:'cat,dog,bird,fish,lion,bear,wolf'},
  {id:'lookup',label:'Then look up',val:'bird'},
  {id:'rand',label:'',type:'button',val:'🎲 Random keys'}],
 auxTitle:'Table state',
 randomize(){const pool=['ant','bee','cat','dog','elk','fox','gnu','hen','ibis','jay','kiwi','lion','mole','newt','owl','pig','rat','seal','toad','vole','wolf','yak'];
   const el=$('#in-keys');if(el)el.value=shuffle(pool).slice(0,rnd(6,9)).join(',');
   const lk=$('#in-lookup');if(lk)lk.value=pool[rnd(0,pool.length-1)];rebuild();},
 code:['put(key): b = hash(key) % capacity','  buckets[b].push(key)   // chain on collision',
  '  if (size/capacity > 0.75) resize()','resize(): capacity *= 2; rehash every key',
  'get(key): walk chain at hash(key) % capacity'],
 build(inp){const keys=[...new Set(inp.keys.split(',').map(s=>s.trim()).filter(Boolean))].slice(0,12);
  const lookup=(inp.lookup||'').trim();const steps=[];
  let cap=4,size=0,buckets=Array.from({length:cap},()=>[]);
  const aux=()=>tableHtml(['',''],[[{v:'size'},{v:size}],[{v:'capacity'},{v:cap}],
    [{v:'load factor'},{v:(size/cap).toFixed(2)}],[{v:'resize at'},{v:'> 0.75'}]]);
  const snap=(hotB,hotKey,explain,line,out)=>steps.push({
    view:bucketsHtml(buckets.map(c=>[...c]),hotB,hotKey),aux:aux(),out:out||[],explain,line});
  snap(-1,null,`Empty table, capacity ${cap}. Each key hashes to a bucket: hash(key) % ${cap}. Collisions chain in the bucket's list.`,0);
  keys.forEach(k=>{const h=hashKey(k),b=h%cap,collision=buckets[b].length>0;
    buckets[b].push(k);size++;
    snap(b,k,`Insert "${k}": hash=${h}, ${h} % ${cap} = bucket ${b}.${collision?` Collision — bucket already holds ${buckets[b].slice(0,-1).join(', ')}; "${k}" chains onto the end.`:' Empty bucket, no collision.'} Load factor ${size}/${cap} = ${(size/cap).toFixed(2)}.`,1);
    if(size/cap>0.75){const oldCap=cap,all=buckets.flat();cap*=2;
      snap(b,k,`Load factor ${(size/oldCap).toFixed(2)} > 0.75 — chains are getting long. Resize: capacity ${oldCap} → ${cap}, rehash every key.`,2);
      buckets=Array.from({length:cap},()=>[]);
      all.forEach(x=>{const nb=hashKey(x)%cap;buckets[nb].push(x);
        snap(nb,x,`Rehash "${x}": hash ${hashKey(x)} % ${cap} = bucket ${nb}. Same hash, new modulus, new home.`,3);});
      snap(-1,null,`Resize done. Load factor back to ${(size/cap).toFixed(2)}; chains are short again. This O(n) pause is why inserts are amortized O(1), not worst-case O(1).`,3);}});
  if(lookup){const h=hashKey(lookup),b=h%cap,chain=buckets[b];
    snap(b,null,`Look up "${lookup}": hash=${h}, bucket ${h} % ${cap} = ${b}. Only this chain gets walked — the other ${cap-1} buckets are never touched.`,4);
    let found=false;
    for(const k of chain){if(k===lookup){found=true;
        snap(b,k,`"${k}" = "${lookup}" — found. Total work: one hash + ${chain.indexOf(k)+1} comparison(s).`,4,[`"${lookup}" ✓ bucket ${b}`]);break;}
      snap(b,k,`"${k}" ≠ "${lookup}" — keep walking the chain.`,4);}
    if(!found)snap(b,null,chain.length?`Walked the whole chain in bucket ${b} — "${lookup}" is not in the map.`:`Bucket ${b} is empty — "${lookup}" is definitely not in the map.`,4,[`"${lookup}" ✗ absent`]);}
  return steps;}};}
function trieLayout(root){let x=0,maxD=0;const pos=new Map();
  (function f(n,d){maxD=Math.max(maxD,d);const kids=Object.keys(n.children).sort();
    if(!kids.length){pos.set(n,{x:x++,d});return;}
    kids.forEach(c=>f(n.children[c],d+1));
    const xs=kids.map(c=>pos.get(n.children[c]).x);
    pos.set(n,{x:(xs[0]+xs[xs.length-1])/2,d});})(root,0);
  return{pos,w:Math.max(x,1),h:maxD+1};}
function svgTrie(root,st={}){const{pos,w,h}=trieLayout(root),W=Math.max(w*64,320),H=h*78+26;
  const X=n=>36+pos.get(n).x*(W-72)/Math.max(w-1,1)+(w===1?(W-72)/2:0);
  const Y=n=>38+pos.get(n).d*78;let s=`<svg viewBox="0 0 ${W} ${H}" role="img">`;
  (function edges(n){Object.keys(n.children).sort().forEach(c=>{const k=n.children[c];
    const hot=st.hot&&st.hot.has(k);
    s+=`<line class="edge${hot?' hot':''}" x1="${X(n)}" y1="${Y(n)}" x2="${X(k)}" y2="${Y(k)}"/>`;edges(k);});})(root);
  (function nodes(n){const cls=n===st.cur?'cur':st.done&&st.done.has(n)?'done':st.frontier&&st.frontier.has(n)?'frontier':'';
    s+=`<g class="node ${cls}"><circle cx="${X(n)}" cy="${Y(n)}" r="21" ${n.end?'stroke-width="4"':''}/><text x="${X(n)}" y="${Y(n)}">${esc(n.ch||'•')}${n.end?'★':''}</text></g>`;
    Object.keys(n.children).sort().forEach(c=>nodes(n.children[c]));})(root);
  return s+'</svg>';}
function trieModule(){return{inputs:()=>[
  {id:'words',label:'Words to insert',val:'cat,car,card,care,dog'},
  {id:'search',label:'Search word',val:'card'},
  {id:'prefix',label:'Autocomplete prefix',val:'car'},
  {id:'rand',label:'',type:'button',val:'🎲 Random words'}],
 auxTitle:'Trie state',
 randomize(){const pool=['app','apple','apply','apt','bat','bath','batch','car','card','care','cart','cat','dog','door','dot','go','gone','goo'];
   const el=$('#in-words');if(el)el.value=shuffle(pool).slice(0,6).join(',');rebuild();},
 code:['insert(word): walk/create a node per char; mark end ★',
  'search(word): walk chars; found iff node exists AND ★',
  'autocomplete(prefix): walk to prefix node,',
  '  DFS its subtree collecting ★ words'],
 build(inp){const words=[...new Set(inp.words.split(',').map(s=>s.trim().toLowerCase()).filter(Boolean))].slice(0,8);
  const search=(inp.search||'').trim().toLowerCase(),prefix=(inp.prefix||'').trim().toLowerCase();
  const root=trieNode(''),steps=[],inserted=[];
  const aux=extra=>tableHtml(['',''],[[{v:'words'},{v:inserted.length}],
    [{v:'inserted'},{v:inserted.join(', ')||'—'}]])+(extra||'');
  const snap=(st,explain,line,out,extra)=>steps.push({view:svgTrie(root,st),aux:aux(extra),
    out:out||[],explain,line});
  snap({},'Empty trie: just the root (•). Each edge adds one character; ★ marks end-of-word. Shared prefixes share nodes — that is the whole point.',0);
  words.forEach(w=>{let n=root;const path=new Set([root]);let created=0;
    for(const c of w){if(!n.children[c]){n.children[c]=trieNode(c);created++;}
      n=n.children[c];path.add(n);}
    n.end=true;inserted.push(w);
    snap({cur:n,frontier:path},`Insert "${w}": ${created===0?'path already existed':created===w.length?'all '+created+' nodes created':'reused '+(w.length-created)+' node(s), created '+created}. Mark the final "${w[w.length-1]}" with ★ so search knows a word ends here.`,0);});
  if(search){let n=root;const path=new Set([root]);let ok=true;
    for(const c of search){if(!n.children[c]){ok=false;
        snap({cur:n,frontier:path},`Search "${search}": no "${c}" edge from here — the word cannot be in the trie. Fail fast, no scanning other words.`,1,[`"${search}" ✗`]);break;}
      n=n.children[c];path.add(n);
      snap({cur:n,frontier:path},`Search "${search}": follow "${c}". ${n.end&&search.endsWith(c)?'This node has ★.':''}`,1);}
    if(ok)snap({cur:n,frontier:path},n.end?`"${search}" found — path exists and ends at a ★ node. O(${search.length}), regardless of dictionary size.`
      :`Path for "${search}" exists but no ★ — it is only a prefix of stored words, not a word itself.`,1,[`"${search}" ${n.end?'✓':'✗ (prefix only)'}`]);}
  if(prefix){const start=trieWalk(root,prefix);
    if(!start)snap({},`Autocomplete "${prefix}": no such prefix in the trie — zero completions.`,2,[`${prefix}… → none`]);
    else{const found=triePrefixWords(root,prefix),subtree=new Set();
      (function f(n){subtree.add(n);Object.values(n.children).forEach(f);})(start);
      snap({cur:start,done:subtree},`Autocomplete "${prefix}": walk to the "${prefix[prefix.length-1]||'•'}" node, then DFS its subtree collecting ★ words: ${found.join(', ')||'none'}. Cost depends on the subtree, not the whole dictionary.`,3,
        found.map(w=>w));}}
  return steps;}};}
function forestHtml(parent,st={}){const n=parent.length,kids=Array.from({length:n},()=>[]),roots=[];
  parent.forEach((p,i)=>{if(p===i)roots.push(i);else kids[p].push(i);});
  let x=0,maxD=0;const pos=new Map();
  const layout=(node,d)=>{maxD=Math.max(maxD,d);
    if(!kids[node].length){pos.set(node,{x:x++,d});return;}
    kids[node].forEach(k=>layout(k,d+1));
    const xs=kids[node].map(k=>pos.get(k).x);
    pos.set(node,{x:(xs[0]+xs[xs.length-1])/2,d});};
  roots.forEach(r=>layout(r,0));
  const W=Math.max(x*66,320),H=(maxD+1)*80+26;
  const X=i=>36+pos.get(i).x*(W-72)/Math.max(x-1,1)+(x===1?(W-72)/2:0);
  const Y=i=>38+pos.get(i).d*80;let s=`<svg viewBox="0 0 ${W} ${H}" role="img">`;
  parent.forEach((p,i)=>{if(p!==i){const hot=st.hotEdge&&st.hotEdge[0]===i&&st.hotEdge[1]===p;
    s+=`<line class="edge${hot?' hot':''}" x1="${X(i)}" y1="${Y(i)}" x2="${X(p)}" y2="${Y(p)}"/>`;}});
  for(let i=0;i<n;i++){const cls=i===st.cur?'cur':st.done&&st.done.has(i)?'done':st.frontier&&st.frontier.has(i)?'frontier':'';
    s+=`<g class="node ${cls}"><circle cx="${X(i)}" cy="${Y(i)}" r="22"/><text x="${X(i)}" y="${Y(i)}">${i}</text></g>`;
    if(parent[i]===i)s+=`<text class="ptr-lbl" x="${X(i)}" y="${Y(i)-30}">root</text>`;}
  return s+'</svg>';}
function unionFindModule(){return{inputs:()=>[
  {id:'n',label:'Elements (0..n-1)',val:'8'},
  {id:'unions',label:'Unions',val:'0-1,2-3,1-2,4-5,6-7,5-6,0-4'},
  {id:'rand',label:'',type:'button',val:'🎲 Random unions'}],
 auxTitle:'parent[] / rank[]',
 randomize(){const n=8,pairs=[];for(let i=0;i<7;i++){const a=rnd(0,n-1);let b=rnd(0,n-1);
     if(a!==b)pairs.push(a+'-'+b);}
   const el=$('#in-unions');if(el)el.value=pairs.join(',');rebuild();},
 code:['find(x): while parent[x]!=x: parent[x]=parent[parent[x]]; x=parent[x]',
  'union(a,b): ra,rb = find(a), find(b)',
  '  if ra==rb: already connected',
  '  attach lower-rank root under higher-rank root',
  '  components--'],
 build(inp){const n=Math.max(2,Math.min(+inp.n||8,12));
  const pairs=inp.unions.split(',').map(s=>s.trim().split('-').map(Number))
    .filter(p=>p.length===2&&p.every(v=>v>=0&&v<n)).slice(0,14);
  const parent=Array.from({length:n},(_,i)=>i),rank=Array(n).fill(0);
  let components=n;const steps=[];
  const findPath=x=>{const path=[];while(parent[x]!==x){path.push(x);x=parent[x];}path.push(x);return path;};
  const aux=cur=>tableHtml(['i','parent','rank'],parent.map((p,i)=>[{v:i},{v:p,cls:i===cur?'cur':''},{v:rank[i]}]))+
    `<p class="aux-empty">Components: ${components}</p>`;
  const snap=(st,explain,line,out)=>steps.push({view:forestHtml([...parent],st),aux:aux(st.cur),
    out:out||[`${components} component(s)`],explain,line});
  snap({},`${n} elements, each its own root — ${components} components. Arrows point child → parent; roots represent groups.`,4);
  pairs.forEach(([a,b])=>{const pa=findPath(a),pb=findPath(b),ra=pa[pa.length-1],rb=pb[pb.length-1];
    if(ra===rb){snap({cur:a,frontier:new Set([...pa,...pb])},
      `union(${a},${b}): find(${a})=${ra} and find(${b})=${rb} — same root, already connected. Nothing changes; in Kruskal this edge would form a cycle and be skipped.`,2);return;}
    snap({cur:a,frontier:new Set([...pa,...pb])},
      `union(${a},${b}): find(${a}) climbs ${pa.join('→')} to root ${ra}; find(${b}) climbs ${pb.join('→')} to root ${rb}. Different groups — merge them.`,1);
    let hi=ra,lo=rb;if(rank[ra]<rank[rb]){hi=rb;lo=ra;}
    parent[lo]=hi;const bumped=rank[ra]===rank[rb];if(bumped)rank[hi]++;
    components--;
    snap({cur:hi,hotEdge:[lo,hi],done:new Set([lo])},
      `Union by rank: rank[${ra}]=${rank[ra]}, rank[${rb}]=${rank[rb]} — attach root ${lo} under root ${hi}${bumped?`, ranks were equal so rank[${hi}] rises to ${rank[hi]}`:''}. Components: ${components}. Keeping trees shallow is what makes find fast.`,3);});
  // path compression demo: deepest node
  let deep=0,deepLen=0;for(let i=0;i<n;i++){const l=findPath(i).length;if(l>deepLen){deepLen=l;deep=i;}}
  if(deepLen>2){const before=[...parent],path=findPath(deep),root=path[path.length-1];
    path.slice(0,-1).forEach(x=>parent[x]=root);
    snap({cur:deep,frontier:new Set(path)},
      `Path compression: find(${deep}) climbed ${path.join('→')}. Now every node on that path points straight at root ${root} — the next find is one hop. Parent array before: [${before.join(',')}], after: [${parent.join(',')}].`,0);}
  snap({},`Done: ${components} component(s). With union by rank + path compression, each operation is effectively O(1) — inverse Ackermann, the slowest-growing function you will ever meet.`,4);
  return steps;}};}
const ISLAND_COLORS=['#3fb950','#58a6ff','#f0b429','#bc8cff','#ff7b72','#2dd4bf','#e3b341','#79c0ff'];
function islandsModule(){return{inputs:()=>[
  {id:'grid',label:'Grid (rows split by /)',val:'11000/11000/00100/00011'},
  {id:'rand',label:'',type:'button',val:'🎲 Random grid'}],
 auxTitle:'Scan state',
 randomize(){const rows=[];for(let r=0;r<5;r++){let row='';
     for(let c=0;c<6;c++)row+=Math.random()<0.38?'1':'0';rows.push(row);}
   const el=$('#in-grid');if(el)el.value=rows.join('/');rebuild();},
 code:['for each cell:','  if land and not visited:',
  '    count++; floodFill(cell)  // DFS/BFS',
  'floodFill marks the whole island visited'],
 build(inp){const grid=inp.grid.split('/').map(r=>r.trim()).filter(Boolean).slice(0,7)
    .map(r=>r.split('').slice(0,9));
  const R=grid.length,C=Math.max(...grid.map(r=>r.length),1);
  grid.forEach(r=>{while(r.length<C)r.push('0');});
  const owner=new Map(),steps=[];let count=0;
  const view=(cur)=>{let s=`<div class="board" style="grid-template-columns:repeat(${C},min-content)">`;
    for(let r=0;r<R;r++)for(let c=0;c<C;c++){const k=r+','+c,land=grid[r][c]==='1';
      const own=owner.get(k);
      const style=own!=null?`background:${ISLAND_COLORS[own%ISLAND_COLORS.length]}33;border-color:${ISLAND_COLORS[own%ISLAND_COLORS.length]}`:'';
      s+=`<div class="bcell letter${cur===k?' cur':''}" style="${style}">${land?'1':'~'}</div>`;}
    return s+'</div>';};
  const aux=()=>tableHtml(['',''],[[{v:'islands found'},{v:count}],
    [{v:'cells visited'},{v:owner.size+' / '+grid.flat().filter(v=>v==='1').length+' land'}]]);
  const snap=(cur,explain,line)=>steps.push({view:view(cur),aux:aux(),
    out:[`${count} island(s)`],explain,line});
  snap(null,'Scan left to right, top to bottom. Water (~) is skipped. The first unvisited land cell found must belong to a brand-new island — flood-fill it so its cells never trigger a second count.',0);
  for(let r=0;r<R;r++)for(let c=0;c<C;c++){const k=r+','+c;
    if(grid[r][c]!=='1'||owner.has(k))continue;
    const id=count;count++;
    snap(k,`Unvisited land at (${r},${c}) — island #${count}. Flood-fill from here, coloring every connected land cell.`,2);
    const stack=[[r,c]];owner.set(k,id);
    while(stack.length){const[cr,cc]=stack.pop();
      const fresh=[];
      [[1,0],[-1,0],[0,1],[0,-1]].forEach(([dr,dc])=>{const nr=cr+dr,nc=cc+dc,nk=nr+','+nc;
        if(nr>=0&&nc>=0&&nr<R&&nc<C&&grid[nr][nc]==='1'&&!owner.has(nk)){
          owner.set(nk,id);stack.push([nr,nc]);fresh.push(`(${nr},${nc})`);}});
      snap(cr+','+cc,`DFS at (${cr},${cc}) on island #${count}.${fresh.length?` Claim neighbor(s) ${fresh.join(', ')}.`:' No unclaimed land neighbors — backtrack.'}`,3);}
    snap(null,`Island #${count} fully colored. Resume scanning for the next unvisited land cell.`,1);}
  snap(null,`Scan complete: ${count} island(s). Every land cell was claimed exactly once, so total work is O(R·C) = O(${R}·${C}).`,0);
  return steps;}};}
/* ---------- arrays/strings/trees/sorting modules ---------- */
function timelineHtml(rows,st={}){const all=rows.flat();if(!all.length)return'';
  const lo=Math.min(...all.map(x=>x[0])),hi=Math.max(...all.map(x=>x[1])),span=Math.max(hi-lo,1);
  return'<div class="timeline">'+rows.map((row,ri)=>
    `<div class="tl-row"><span class="tl-lbl">${ri===0?'input':ri===1?'sorted':'merged'}</span><div class="tl-track">`+
    row.map(([s,e],i)=>`<div class="tl-bar${st.curRow===ri&&st.cur===i?' cur':st.doneRow===ri?' done':''}" style="left:${(s-lo)/span*100}%;width:${Math.max((e-s)/span*100,3)}%">[${s},${e}]</div>`).join('')+
    '</div></div>').join('')+'</div>';}
function mergeIntervalsModule(){return{inputs:()=>[
  {id:'iv',label:'Intervals',val:'8-10,1-3,15-18,2-6'},
  {id:'rand',label:'',type:'button',val:'🎲 Random'}],
 auxTitle:'Merged so far',
 randomize(){const ivs=[];for(let i=0;i<5;i++){const s=rnd(0,14);ivs.push(s+'-'+(s+rnd(1,6)));}
   const el=$('#in-iv');if(el)el.value=ivs.join(',');rebuild();},
 code:['sort intervals by start','merged = [first interval]',
  'for each next [s,e]:','  if s <= last.end: last.end = max(last.end, e)',
  '  else: merged.push([s,e])'],
 build(inp){const iv=inp.iv.split(',').map(s=>s.trim().split('-').map(Number))
    .filter(p=>p.length===2&&p.every(v=>!isNaN(v))).map(([s,e])=>s<=e?[s,e]:[e,s]).slice(0,8);
  const steps=[],sorted=[...iv].sort((a,b)=>a[0]-b[0]),merged=[];
  const snap=(rows,st,explain,line)=>steps.push({view:timelineHtml(rows,st),
    aux:merged.length?stackHtml(merged.map(([s,e])=>`[${s}, ${e}]`),'merged'):'<p class="aux-empty">(nothing merged yet)</p>',
    out:merged.map(([s,e])=>`[${s},${e}]`),explain,line});
  snap([iv],{},'Intervals as given, unsorted. Overlaps are hard to spot like this — sorting by start is the entire insight.',0);
  snap([iv,sorted],{doneRow:1},`Sorted by start: ${sorted.map(([s,e])=>`[${s},${e}]`).join(' ')}. Now any interval that overlaps the running merged one must be the very next in line.`,0);
  sorted.forEach(([s,e],i)=>{const last=merged[merged.length-1];
    if(last&&s<=last[1]){const oldEnd=last[1];last[1]=Math.max(last[1],e);
      snap([iv,sorted,merged],{curRow:1,cur:i},`[${s},${e}] starts at ${s} ≤ current end ${oldEnd} — overlap. Extend merged interval to [${last[0]}, ${last[1]}]${e<=oldEnd?' (it was fully contained)':''}.`,3);}
    else{merged.push([s,e]);
      snap([iv,sorted,merged],{curRow:1,cur:i},last?`[${s},${e}] starts at ${s} > current end ${last[1]} — a real gap. Close the previous interval and start a new merged one.`
        :`Start with [${s},${e}] as the first merged interval.`,last?4:1);}});
  snap([iv,sorted,merged],{doneRow:2},`Done: ${merged.map(([s,e])=>`[${s},${e}]`).join(', ')}. One sweep after the sort — O(n log n) total, dominated by sorting.`,4);
  return steps;}};}
function kadaneModule(){return{inputs:()=>[
  {id:'arr',label:'Array',val:'-2,1,-3,4,-1,2,1,-5,4'},
  {id:'rand',label:'',type:'button',val:'🎲 Random'}],
 auxTitle:'Running state',
 randomize(){const el=$('#in-arr');
   if(el)el.value=Array.from({length:9},()=>rnd(-5,6)).join(',');rebuild();},
 code:['cur = best = a[0]','for i in 1..n-1:',
  '  cur = max(a[i], cur + a[i])  // restart or extend',
  '  best = max(best, cur)'],
 build(inp){const a=parseNums(inp.arr,[-2,1,-3,4,-1,2,1,-5,4]),steps=[];
  let cur=a[0],best=a[0],cs=0,bs=0,be=0;
  const snap=(i,explain,line)=>{const win=new Set(),done=new Set();
    for(let j=cs;j<=i;j++)win.add(j);for(let j=bs;j<=be;j++)done.add(j);
    steps.push({view:arrHtml(a,{cur:i,win,done}),
      aux:tableHtml(['',''],[[{v:'cur (ending here)'},{v:cur}],[{v:'cur window'},{v:`[${cs}..${i}]`}],
        [{v:'best'},{v:best}],[{v:'best window'},{v:`[${bs}..${be}]`}]]),
      out:[`best ${best}`],explain,line});};
  snap(0,`Start: cur = best = a[0] = ${a[0]}. cur means "best subarray sum ending exactly here" — that restriction is what makes the recurrence work.`,0);
  for(let i=1;i<a.length;i++){const extended=cur+a[i];
    if(a[i]>extended){const old=cur;cur=a[i];cs=i;
      snap(i,`a[${i}]=${a[i]}: extending gives ${old}+${a[i]}=${extended}, restarting gives ${a[i]}. Restart wins — the previous run was a net drag, drop it. cur=${cur}.`,2);}
    else{const old=cur;cur=extended;
      snap(i,`a[${i}]=${a[i]}: extending gives ${old}+${a[i]}=${extended} ≥ restarting at ${a[i]}. Extend. cur=${cur}.`,2);}
    if(cur>best){best=cur;bs=cs;be=i;
      snap(i,`cur=${cur} beats best — new best subarray [${bs}..${be}] = [${a.slice(bs,be+1).join(', ')}] summing to ${best}.`,3);}}
  snap(a.length-1,`Maximum subarray sum is ${best}: [${a.slice(bs,be+1).join(', ')}] at indices ${bs}..${be}. One pass, O(1) space — DP compressed to a single variable.`,3);
  return steps;}};}
function prefixModule(){return{inputs:()=>[
  {id:'arr',label:'Array',val:'3,1,4,1,5,9,2'},
  {id:'q',label:'Query range l..r',val:'1..4'},
  {id:'rand',label:'',type:'button',val:'🎲 Random'}],
 auxTitle:'Query math',
 randomize(){const a=Array.from({length:7},()=>rnd(0,9));
   const l=rnd(0,4),r=rnd(l,6);
   const el=$('#in-arr');if(el)el.value=a.join(',');
   const q=$('#in-q');if(q)q.value=l+'..'+r;rebuild();},
 code:['P[0]=0; for i: P[i+1]=P[i]+a[i]',
  'sum(l..r) = P[r+1] - P[l]   // O(1) per query'],
 build(inp){const a=parseNums(inp.arr,[3,1,4,1,5,9,2]),steps=[];
  const m=(inp.q||'').match(/(\d+)\s*\.\.\s*(\d+)/);
  let l=m?+m[1]:1,r=m?+m[2]:4;l=Math.max(0,Math.min(l,a.length-1));
  r=Math.max(l,Math.min(r,a.length-1));
  const P=[0];const built=[0];
  const view=(stA,stP)=>'<p class="aux-empty">a (values)</p>'+arrHtml(a,stA)+
    '<p class="aux-empty">P (prefix sums, P[i] = sum of first i)</p>'+arrHtml(built,stP);
  const snap=(stA,stP,explain,line,out,aux)=>steps.push({view:view(stA,stP),
    aux:aux||'<p class="aux-empty">Building P…</p>',out:out||[],explain,line});
  snap({},{cur:0},'P starts at [0] — the empty prefix. That leading zero is what makes the subtraction formula work for ranges starting at 0.',0);
  a.forEach((v,i)=>{P.push(P[i]+v);built.push(P[i+1]);
    snap({cur:i},{cur:i+1},`P[${i+1}] = P[${i}] + a[${i}] = ${P[i]} + ${v} = ${P[i+1]}.`,0);});
  const win=new Set();for(let i=l;i<=r;i++)win.add(i);
  snap({win,done:win},{cur:r+1,win:new Set([l,r+1])},
    `Query sum(${l}..${r}) = P[${r+1}] − P[${l}] = ${P[r+1]} − ${P[l]} = ${P[r+1]-P[l]}. Check by hand: ${a.slice(l,r+1).join('+')} = ${P[r+1]-P[l]}. One subtraction, no matter how wide the range.`,1,
    [`sum(${l}..${r}) = ${P[r+1]-P[l]}`],
    tableHtml(['',''],[[{v:`P[${r+1}]`},{v:P[r+1]}],[{v:`P[${l}]`},{v:P[l]}],
      [{v:'difference'},{v:P[r+1]-P[l]}]]));
  snap({win,done:win},{win:new Set([l,r+1])},
    'Build once O(n), answer forever O(1). With a hash map of prefix values this becomes "subarray sum equals K" — same idea, one level up.',1,
    [`sum(${l}..${r}) = ${P[r+1]-P[l]}`]);
  return steps;}};}
function kmpModule(){return{inputs:()=>[
  {id:'text',label:'Text',val:'ABABDABACDABABCABAB'},
  {id:'pat',label:'Pattern',val:'ABABCABAB'},
  {id:'rand',label:'',type:'button',val:'🎲 Random preset'}],
 auxTitle:'LPS table',
 randomize(){const presets=[['ABABDABACDABABCABAB','ABABCABAB'],
     ['AAAAABAAABA','AAAB'],['ABCABCABCABD','ABCABD'],['MISSISSIPPI','ISSIP']];
   const[t,p]=presets[rnd(0,presets.length-1)];
   const el=$('#in-text');if(el)el.value=t;
   const ep=$('#in-pat');if(ep)ep.value=p;rebuild();},
 code:['build lps[]: longest proper prefix = suffix, per prefix',
  'i over text, j over pattern (i never moves back)',
  '  if text[i]==pat[j]: i++, j++',
  '  else if j>0: j = lps[j-1]   // fallback, keep i',
  '  else i++',
  '  if j==m: match at i-m'],
 build(inp){const text=(inp.text||'').toUpperCase().replace(/[^A-Z]/g,'').slice(0,26)||'ABABDABACDABABCABAB';
  const pat=(inp.pat||'').toUpperCase().replace(/[^A-Z]/g,'').slice(0,14)||'ABABCABAB';
  const steps=[],lps=Array(pat.length).fill(0);
  const row=(s,cur,win,offset)=>'<div class="kmp-row">'+
    (offset?`<span class="kmp-cell spacer" style="width:${offset*30}px"></span>`:'')+
    s.split('').map((c,i)=>`<span class="kmp-cell${i===cur?' cur':win&&win.has(i)?' win':''}">${c}</span>`).join('')+'</div>';
  const aux=cur=>tableHtml(['j',...pat.split('')],[[{v:'lps'},
    ...lps.map((v,i)=>({v,cls:i===cur?'cur':''}))]]);
  const snap=(view,explain,line,auxCur,out)=>steps.push({view,aux:aux(auxCur),
    out:out||[],explain,line});
  snap(row(pat,null,null,0),
    `Phase 1: build the LPS table for pattern "${pat}". lps[j] = length of the longest proper prefix of pat[0..j] that is also a suffix. It is the pattern matched against itself.`,0,null);
  let len=0;
  for(let i=1;i<pat.length;){
    if(pat[i]===pat[len]){lps[i]=++len;
      snap(row(pat,i,new Set(Array.from({length:len},(_,k)=>i-len+1+k)),0),
        `pat[${i}]="${pat[i]}" extends the current border: lps[${i}] = ${len}. Prefix "${pat.slice(0,len)}" is also the suffix ending at ${i}.`,0,i);
      i++;}
    else if(len>0){const nl=lps[len-1];
      snap(row(pat,i,null,0),
        `pat[${i}]="${pat[i]}" ≠ pat[${len}]="${pat[len]}". Fall back: len = lps[${len-1}] = ${nl} and retry the same i — no restart.`,0,i);
      len=nl;}
    else{lps[i]=0;
      snap(row(pat,i,null,0),`pat[${i}]="${pat[i]}" starts no border: lps[${i}] = 0.`,0,i);i++;}}
  snap(row(text,null,null,0)+row(pat,null,null,0),
    `LPS complete: [${lps.join(', ')}]. Phase 2: scan the text. The text pointer i only moves forward — that is the O(n+m) guarantee.`,1,null);
  let j=0,found=-1;
  for(let i=0;i<text.length;i++){
    while(j>0&&text[i]!==pat[j]){const nj=lps[j-1];
      snap(row(text,i,new Set(Array.from({length:j},(_,k)=>i-j+k)),0)+row(pat,j,null,i-j),
        `Mismatch: text[${i}]="${text[i]}" ≠ pat[${j}]="${pat[j]}" after matching ${j} char(s). Naive search would back i up; KMP sets j = lps[${j-1}] = ${nj} — the prefix "${pat.slice(0,nj)}" is already matched. i stays at ${i}.`,3,j-1);
      j=nj;}
    if(text[i]===pat[j]){j++;
      snap(row(text,i,new Set(Array.from({length:j},(_,k)=>i-j+1+k)),0)+row(pat,j-1,null,i-j+1),
        `Match text[${i}]="${text[i]}" = pat[${j-1}]. Matched ${j}/${pat.length}.`,2,j-1);
      if(j===pat.length){found=i-j+1;break;}}
    else snap(row(text,i,null,0)+row(pat,0,null,i),
      `text[${i}]="${text[i]}" ≠ pat[0]="${pat[0]}" and j=0 — nothing to fall back to, just advance i.`,4,0);}
  snap(row(text,null,found>=0?new Set(Array.from({length:pat.length},(_,k)=>found+k)):null,0)+
    (found>=0?row(pat,null,null,found):''),
    found>=0?`Full match at index ${found}. The text pointer never moved backward — total comparisons are O(n+m), even on adversarial inputs like AAAA…B.`
      :`Reached end of text — "${pat}" does not occur in "${text}". Still O(n+m): every fallback strictly shrinks j, and j only grows with i.`,5,
    null,found>=0?[`match at ${found}`]:['no match']);
  return steps;}};}
function lcaModule(){return{inputs:()=>treeInputs().map(f=>f.id==='tree'?{...f,val:'6,2,8,0,4,7,9,_,_,3,5'}:f).concat([
  {id:'p',label:'Node p',val:'3'},{id:'q',label:'Node q',val:'5'},
  {id:'mode',label:'Mode: bst or tree',val:'bst'}]),
 auxTitle:'Search path',
 code:['// BST: walk down from root',
  'if p,q both < node: go left',
  'if p,q both > node: go right',
  'else: node is the LCA (split point)',
  '// general tree: recurse; node reporting',
  '// one target from each side is the LCA'],
 build(inp){const root=parseTree(inp.tree),p=+inp.p,q=+inp.q;
  const mode=(inp.mode||'bst').trim().toLowerCase()==='tree'?'tree':'bst';
  const steps=[],path=[];
  const findNode=(n,v)=>!n?null:n.v===v?n:findNode(n.l,v)||findNode(n.r,v);
  const pNode=findNode(root,p),qNode=findNode(root,q);
  const snap=(cur,explain,line,out)=>steps.push({
    view:svgTree(root,{cur,done:new Set(path),
      frontier:new Set([pNode,qNode].filter(Boolean)),
      labels:new Map([[pNode,'p'],[qNode,'q']].filter(([n])=>n))}),
    aux:path.length?stackHtml(path.map(n=>`visited ${n.v}`),'path'):'<p class="aux-empty">No nodes visited yet</p>',
    out:out||[],explain,line});
  if(!root||!pNode||!qNode){snap(null,'Both p and q must exist in the tree. Check the values and try again.',0);return steps;}
  if(mode==='bst'){let n=root;
    snap(null,`BST mode: find LCA(${p}, ${q}). At each node, compare both targets — the first node where they split (or one equals the node) is the answer.`,0);
    while(n){path.push(n);
      if(p<n.v&&q<n.v){snap(n,`Both ${p} and ${q} are < ${n.v} — LCA is in the left subtree. Go left; right side is irrelevant.`,1);n=n.l;}
      else if(p>n.v&&q>n.v){snap(n,`Both ${p} and ${q} are > ${n.v} — go right.`,2);n=n.r;}
      else{snap(n,`${n.v} is the split point: ${p} and ${q} diverge here (or one of them is this node). LCA(${p}, ${q}) = ${n.v}, found in ${path.length} step(s) — O(h), no need to visit the whole tree.`,3,[`LCA = ${n.v}`]);break;}}}
  else{snap(null,`General-tree mode: recurse everywhere. A node that hears "found one" from its left subtree and "found the other" from its right is the LCA.`,4);
    const reports=new Set();let answer=null;
    (function f(n){if(!n)return null;
      if(n.v===p||n.v===q){reports.add(n);
        snap(n,`Node ${n.v} is one of the targets — report "${n.v} found below" to the parent. (If the other target is in its subtree, this node is still the LCA.)`,4);
        return n;}
      const L=f(n.l),R=f(n.r);
      if(L&&R){path.push(n);answer=n.v;
        snap(n,`Node ${n.v} heard ${L.v} from the left and ${R.v} from the right — first node where the targets meet. LCA(${p}, ${q}) = ${n.v}.`,5,[`LCA = ${n.v}`]);
        return n;}
      if(L||R)snap(n,`Node ${n.v}: only one side reported (${(L||R).v}) — pass it up unchanged.`,5);
      return L||R;})(root);
    snap(null,`Done — LCA(${p}, ${q}) = ${answer}. The general-tree version visits every node (O(n)); the BST version uses ordering to walk one path (O(h)). Switch Mode to "bst" to compare.`,5,[`LCA = ${answer}`]);}
  return steps;}};}
function validateBstModule(){return{inputs:()=>[
  {id:'tree',label:'Tree (level-order, _ = none)',val:'5,1,4,_,_,3,6'},
  {id:'rand',label:'',type:'button',val:'🎲 Toggle valid/invalid'}],
 auxTitle:'Bounds stack',
 randomize(){const el=$('#in-tree');if(!el)return;
   el.value=el.value.startsWith('5,1,4')?'5,1,7,_,_,6,8':'5,1,4,_,_,3,6';rebuild();},
 code:['function valid(node, lo, hi) {',
  '  if (!node) return true;',
  '  if (node.val <= lo || node.val >= hi) return false;',
  '  return valid(node.left, lo, node.val)',
  '      && valid(node.right, node.val, hi); }'],
 build(inp){const root=parseTree(inp.tree),steps=[],done=new Set(),stack=[];
  const fmt=v=>v===-Infinity?'-∞':v===Infinity?'∞':v;
  const snap=(cur,explain,line,out)=>steps.push({
    view:svgTree(root,{cur,done:new Set(done)}),
    aux:stack.length?stackHtml([...stack],'bounds'):'<p class="aux-empty">(empty)</p>',
    out:out||[],explain,line});
  snap(null,'Every node must lie inside a (low, high) window inherited from ALL its ancestors. Parent-only checks are the classic bug — watch for it.',0);
  let valid=true;
  (function f(n,lo,hi){if(!n||!valid)return;
    stack.push(`${n.v} ∈ (${fmt(lo)}, ${fmt(hi)})`);
    if(n.v<=lo||n.v>=hi){valid=false;
      snap(n,`Node ${n.v} must satisfy ${fmt(lo)} < ${n.v} < ${fmt(hi)} — violated! ${hi!==Infinity&&n.v>=hi?`An ancestor capped this subtree below ${hi}.`:''}${lo!==-Infinity&&n.v<=lo?`An ancestor floored this subtree above ${lo}.`:''} A parent-only check might have passed this node; the inherited bound catches it. NOT a valid BST.`,2,['invalid ✗']);
      stack.pop();return;}
    snap(n,`Node ${n.v}: ${fmt(lo)} < ${n.v} < ${fmt(hi)} ✓. Recurse left with high=${n.v}, right with low=${n.v} — bounds only ever narrow.`,3);
    done.add(n);f(n.l,lo,n.v);if(valid)f(n.r,n.v,hi);stack.pop();
  })(root,-Infinity,Infinity);
  if(valid)snap(null,'Every node respected its inherited bounds — valid BST. Equivalently, in-order traversal would be strictly increasing.',1,['valid ✓']);
  return steps;}};}
function rotatedModule(){return{inputs:()=>[
  {id:'arr',label:'Rotated sorted array',val:'4,5,6,7,0,1,2'},
  {id:'target',label:'Target',val:'0'},
  {id:'rand',label:'',type:'button',val:'🎲 Random rotation'}],
 auxTitle:'Search range',
 randomize(){const base=shuffle([0,1,2,3,4,5,6,7,8,9]).slice(0,8).sort((x,y)=>x-y);
   const k=rnd(1,7),rot=base.slice(k).concat(base.slice(0,k));
   const el=$('#in-arr');if(el)el.value=rot.join(',');
   const t=$('#in-target');if(t)t.value=base[rnd(0,base.length-1)];rebuild();},
 code:['while (l<=r) { m=(l+r)>>1;',
  '  if (a[m]===target) return m;',
  '  if (a[l]<=a[m])  // left half sorted',
  '    target in [a[l],a[m]) ? r=m-1 : l=m+1;',
  '  else             // right half sorted',
  '    target in (a[m],a[r]] ? l=m+1 : r=m-1; }'],
 build(inp){const a=parseNums(inp.arr,[4,5,6,7,0,1,2]),t=+inp.target||0,steps=[];
  let l=0,r=a.length-1;
  const snap=(m,explain,line,done)=>{const out=new Set();
    for(let i=0;i<a.length;i++)if(i<l||i>r)out.add(i);
    steps.push({view:arrHtml(a,{cur:m,out,done,
      ptrs:{[l]:'L▼',[r]:'R▼',...(m!=null?{[m]:'M▼'}:{})}}),
      aux:tableHtml(['',''],[[{v:'range'},{v:`[${l}..${r}]`}],[{v:'target'},{v:t}]]),
      out:done?[`index ${m}`]:[],explain,line});};
  snap(null,`Searching ${t} in a rotated sorted array. The rotation breaks global sortedness, but at any mid, at least one half is perfectly sorted — that half can be range-checked.`,0);
  while(l<=r){const m=(l+r)>>1;
    if(a[m]===t){snap(m,`a[${m}] = ${t} — found. Still O(log n): every step discarded half the range.`,1,new Set([m]));return steps;}
    if(a[l]<=a[m]){const inside=t>=a[l]&&t<a[m];
      snap(m,`Left half [${l}..${m}] is sorted (${a[l]}..${a[m]}). Target ${t} ${inside?`lies in [${a[l]}, ${a[m]}) — keep left, r=${m-1}.`:`is outside [${a[l]}, ${a[m]}) — it must be in the rotated right part, l=${m+1}.`}`,inside?3:3);
      if(inside)r=m-1;else l=m+1;}
    else{const inside=t>a[m]&&t<=a[r];
      snap(m,`Right half [${m}..${r}] is sorted (${a[m]}..${a[r]}); the rotation point is in the left half. Target ${t} ${inside?`lies in (${a[m]}, ${a[r]}] — keep right, l=${m+1}.`:`is outside (${a[m]}, ${a[r]}] — go left, r=${m-1}.`}`,5);
      if(inside)l=m+1;else r=m-1;}}
  snap(null,`Range empty — ${t} is not present.`,0,[]);
  steps[steps.length-1].out=['not found'];
  return steps;}};}
function barsHtml(a,st={}){const max=Math.max(...a.filter(v=>v!=null),1);
  return'<div class="bars">'+a.map((v,i)=>{
    const cls=i===st.cur||(st.curSet&&st.curSet.has(i))?'cur':st.done&&st.done.has(i)?'done':st.win&&st.win.has(i)?'win':st.out&&st.out.has(i)?'out':'';
    return`<div class="barcol"><span class="barval">${v==null?'·':v}</span><div class="bar ${cls}" style="height:${v==null?8:Math.max(v/max*150,8)}px"></div><span class="baridx">${i}</span></div>`;}).join('')+'</div>';}
const parseSort=(s,def,lo,hi)=>parseNums(s,def).slice(0,9)
  .map(v=>Math.max(lo,Math.min(hi,Math.round(v))));
const sortInputs=(def,label)=>()=>[
  {id:'arr',label:label||'Array',val:def},
  {id:'rand',label:'',type:'button',val:'🎲 Random'}];
const sortRandomize=gen=>function(){const el=$('#in-arr');
  if(el)el.value=gen().join(',');rebuild();};
const randDup=(n,lo,hi)=>()=>Array.from({length:n},()=>rnd(lo,hi));
const counterAux=pairs=>tableHtml(['',''],pairs.map(([k,v])=>[{v:k},{v}]));
const idxRange=(a,b)=>{const s=new Set();for(let i=a;i<=b;i++)s.add(i);return s;};
function quicksortModule(){return{inputs:()=>[
  {id:'arr',label:'Array',val:'7,2,9,4,1,8,3,6'},
  {id:'rand',label:'',type:'button',val:'🎲 Random'}],
 auxTitle:'Partition state',
 randomize(){const el=$('#in-arr');
   if(el)el.value=shuffle([1,2,3,4,5,6,7,8,9]).slice(0,8).join(',');rebuild();},
 code:['quicksort(lo, hi):',
  '  pivot = a[hi]; i = lo  // boundary: a[lo..i) < pivot',
  '  for j in lo..hi-1:',
  '    if a[j] < pivot: swap(a[i],a[j]); i++',
  '  swap(a[i], a[hi])  // pivot lands home',
  '  quicksort(lo, i-1); quicksort(i+1, hi)'],
 build(inp){const a=parseNums(inp.arr,[7,2,9,4,1,8,3,6]).slice(0,10),steps=[],done=new Set();
  let cmp=0,swp=0;
  const snap=(st,explain,line,aux)=>steps.push({view:barsHtml(a,{done:new Set(done),...st}),
    aux:(aux||'')+counterAux([['comparisons',cmp],['swaps',swp]]),out:done.size?[...done].sort((x,y)=>x-y).map(i=>a[i]):[],explain,line});
  snap({},'Quicksort: partition around a pivot so it lands in its final position, then recurse on each side independently. Green = already home forever.',0);
  (function qs(lo,hi){if(lo>hi)return;
    if(lo===hi){done.add(lo);snap({cur:lo},`Single element ${a[lo]} at index ${lo} — trivially sorted, it is home.`,5);return;}
    const pivot=a[hi];let i=lo;
    const win=new Set();for(let k=lo;k<=hi;k++)win.add(k);
    snap({cur:hi,win},`Partition [${lo}..${hi}] around pivot ${pivot} (last element). Boundary i=${i}: everything in [${lo}..i) is < ${pivot}. Scan j from ${lo} to ${hi-1}.`,1,
      tableHtml(['',''],[[{v:'pivot'},{v:pivot}],[{v:'boundary i'},{v:i}],[{v:'range'},{v:`[${lo}..${hi}]`}]]));
    for(let j=lo;j<hi;j++){cmp++;
      if(a[j]<pivot){if(i!==j){[a[i],a[j]]=[a[j],a[i]];swp++;}
        snap({cur:j,win},`a[${j}]=${a[i]} < pivot ${pivot} — swap it across the boundary to index ${i}, advance i to ${i+1}.`,3,
          tableHtml(['',''],[[{v:'pivot'},{v:pivot}],[{v:'boundary i'},{v:i+1}]]));i++;}
      else snap({cur:j,win},`a[${j}]=${a[j]} ≥ pivot ${pivot} — leave it on the right side, boundary stays at ${i}.`,3,
        tableHtml(['',''],[[{v:'pivot'},{v:pivot}],[{v:'boundary i'},{v:i}]]));}
    if(i!==hi)swp++;[a[i],a[hi]]=[a[hi],a[i]];done.add(i);
    snap({cur:i},`Swap pivot into index ${i}. ${pivot} is now in its final sorted position — everything left is smaller, everything right is larger. Recurse on [${lo}..${i-1}] and [${i+1}..${hi}]; they never interact again.`,4);
    qs(lo,i-1);qs(i+1,hi);
  })(0,a.length-1);
  snap({},`Sorted: [${a.join(', ')}]. Average O(n log n); worst O(n²) when pivots are extreme — random or median-of-three pivots guard against it.`,5);
  steps[steps.length-1].out=[...a];
  return steps;}};}
function mergesortModule(){return{inputs:()=>[
  {id:'arr',label:'Array',val:'7,2,9,4,1,8,3,6'},
  {id:'rand',label:'',type:'button',val:'🎲 Random'}],
 auxTitle:'Merge state',
 randomize(){const el=$('#in-arr');
   if(el)el.value=shuffle([1,2,3,4,5,6,7,8,9]).slice(0,8).join(',');rebuild();},
 code:['mergesort(a): if len<2 return a',
  '  L = mergesort(left half); R = mergesort(right half)',
  '  merge: repeatedly take smaller front of L, R',
  '  append whichever half remains'],
 build(inp){const orig=parseNums(inp.arr,[7,2,9,4,1,8,3,6]).slice(0,10),steps=[];
  let a=[...orig],cmp=0,writes=0;
  const snap=(st,explain,line,aux,out)=>steps.push({view:barsHtml(a,st),
    aux:(aux||'')+counterAux([['comparisons',cmp],['writes',writes]]),out:out||[],explain,line});
  snap({},'Mergesort: split until single elements (trivially sorted), then merge pairs of sorted runs. The split is free; merging is the work. Watch segments turn green as they become sorted runs.',0);
  const sortedSegs=[];
  (function ms(lo,hi){ // sorts a[lo..hi] inclusive
    if(lo>=hi){snap({cur:lo},`Segment [${lo}..${hi}] has one element (${a[lo]}) — already sorted.`,0);return;}
    const mid=(lo+hi)>>1;
    const win=new Set();for(let k=lo;k<=hi;k++)win.add(k);
    snap({win},`Split [${lo}..${hi}] into [${lo}..${mid}] and [${mid+1}..${hi}]. Sort each half first.`,1);
    ms(lo,mid);ms(mid+1,hi);
    const L=a.slice(lo,mid+1),R=a.slice(mid+1,hi+1),merged=[];
    let i=0,j=0;
    snap({win},`Merge sorted halves L=[${L.join(', ')}] and R=[${R.join(', ')}]: repeatedly take the smaller front element.`,2,
      tableHtml(['L','R','merged'],[[{v:L.join(' ')||'—'},{v:R.join(' ')||'—'},{v:'—'}]]));
    while(i<L.length&&j<R.length){cmp++;
      const takeL=L[i]<=R[j];const v=takeL?L[i++]:R[j++];merged.push(v);writes++;
      a.splice(lo,merged.length,...merged);
      snap({cur:lo+merged.length-1,win},
        `Fronts: L=${i<=L.length?L[i- (takeL?1:0)]:'—'} vs R=${R[j-(takeL?0:1)]} — take ${v} from ${takeL?'L':'R'}${takeL&&L[i-1]===R[j]?' (tie goes left: that is what makes mergesort stable)':''}. Merged so far: [${merged.join(', ')}].`,2,
        tableHtml(['L left','R left','merged'],[[{v:L.slice(i).join(' ')||'—'},{v:R.slice(j).join(' ')||'—'},{v:merged.join(' ')}]]));}
    const rest=L.slice(i).concat(R.slice(j));
    rest.forEach(v=>{merged.push(v);writes++;});
    a.splice(lo,hi-lo+1,...merged);
    const done=new Set();for(let k=lo;k<=hi;k++)done.add(k);
    snap({done},rest.length?`One half exhausted — append the rest [${rest.join(', ')}] wholesale. Segment [${lo}..${hi}] is now sorted: [${merged.join(', ')}].`
      :`Segment [${lo}..${hi}] merged and sorted: [${merged.join(', ')}].`,3);
  })(0,a.length-1);
  const all=new Set(a.map((_,i)=>i));
  snap({done:all},`Sorted: [${a.join(', ')}]. Guaranteed O(n log n) — log n levels, O(n) merge work per level — at the cost of O(n) extra space.`,2,null,[...a]);
  return steps;}};}

function bubbleModule(){return{inputs:sortInputs('5,2,4,2,8,1,6'),
 auxTitle:'Bubble state',
 randomize:sortRandomize(randDup(8,1,9)),
 code:['for end = n-1 down to 1:',
  '  swapped = false',
  '  for j in 0..end-1:',
  '    if a[j] > a[j+1]: swap; swapped = true',
  '  if !swapped: break  // early exit'],
 build(inp){const a=parseSort(inp.arr,[5,2,4,2,8,1,6],1,99),steps=[],done=new Set();
  let cmp=0,swp=0,pass=0;
  const snap=(st,explain,line,out)=>steps.push({view:barsHtml(a,{done:new Set(done),...st}),
    aux:counterAux([['pass',pass||'—'],['comparisons',cmp],['swaps',swp]]),
    out:out||[...done].sort((x,y)=>x-y).map(i=>a[i]),explain,line});
  snap({},'Bubble sort: sweep left to right swapping out-of-order neighbors. Each pass bubbles the largest remaining value into the green suffix. Equal neighbors never swap — that is what makes it stable.',0);
  outer:
  for(let end=a.length-1;end>0;end--){pass++;let swapped=false;
    snap({win:idxRange(0,end)},`Pass ${pass}: compare adjacent pairs in [0..${end}]. Whatever is largest in this range will end the pass at index ${end}.`,1);
    for(let j=0;j<end;j++){cmp++;
      if(a[j]>a[j+1]){const x=a[j],y=a[j+1];[a[j],a[j+1]]=[y,x];swp++;swapped=true;
        snap({curSet:new Set([j,j+1])},`${x} > ${y} — out of order, swap them. The larger value keeps bubbling right.`,3);}
      else snap({curSet:new Set([j,j+1])},`${a[j]} ≤ ${a[j+1]} — already in order${a[j]===a[j+1]?' (equal: no swap, stability preserved)':''}, move on.`,3);}
    done.add(end);
    if(!swapped){for(let i=0;i<end;i++)done.add(i);
      snap({},`Pass ${pass} made zero swaps — every adjacent pair is in order, so the whole array is sorted. Early exit: no need for the remaining ${end-1} pass${end-1===1?'':'es'}. This is bubble sort's O(n) best case.`,4);
      break outer;}
    snap({cur:end},`Pass ${pass} done: ${a[end]} is home at index ${end} and never moves again. Sorted suffix is green.`,0);}
  for(let i=0;i<a.length;i++)done.add(i);
  snap({},`Sorted: [${a.join(', ')}] in ${pass} pass${pass===1?'':'es'}, ${cmp} comparisons, ${swp} swaps.`,4,[...a]);
  return steps;}};}
function insertionModule(){return{inputs:sortInputs('5,2,4,6,1,3,3'),
 auxTitle:'Insertion state',
 randomize:sortRandomize(randDup(8,1,9)),
 code:['for i in 1..n-1:',
  '  key = a[i]; j = i-1',
  '  while j>=0 and a[j] > key:',
  '    a[j+1] = a[j]; j--   // shift right',
  '  a[j+1] = key'],
 build(inp){const a=parseSort(inp.arr,[5,2,4,6,1,3,3],1,99),steps=[];
  let cmp=0,shifts=0;
  const snap=(st,explain,line,out)=>steps.push({view:barsHtml(a,st),
    aux:counterAux([['comparisons',cmp],['shifts',shifts]]),
    out:out||[],explain,line});
  snap({done:new Set([0])},'Insertion sort: the green prefix is always sorted. Lift the next value out as a key, shift larger prefix elements right, drop the key in the gap. A single element is trivially sorted.',0);
  for(let i=1;i<a.length;i++){const key=a[i];let j=i-1;
    a[i]=null;
    snap({cur:i,done:idxRange(0,i-1)},`Lift key ${key} out of index ${i} (the · is the hole). Now shift every prefix element larger than ${key} one slot right.`,1);
    while(j>=0){cmp++;
      if(a[j]>key){a[j+1]=a[j];a[j]=null;shifts++;
        snap({cur:j,done:idxRange(0,i-1)},`${a[j+1]} > key ${key} — shift ${a[j+1]} right into the hole. Hole moves to index ${j}.`,3);j--;}
      else{snap({cur:j,done:idxRange(0,i-1)},`${a[j]} ≤ key ${key} — stop here. Everything left of index ${j+1} is ≤ ${key}, everything shifted is > ${key}.`,2);break;}}
    a[j+1]=key;
    snap({cur:j+1,done:idxRange(0,i)},`Drop key ${key} into index ${j+1}. Sorted prefix is now [${a.slice(0,i+1).join(', ')}]${j+1===i?' — it was already in place, zero shifts: nearly-sorted input is where insertion sort shines':''}.`,4);}
  snap({done:idxRange(0,a.length-1)},`Sorted: [${a.join(', ')}] with ${cmp} comparisons and ${shifts} shifts. On nearly-sorted data both counts collapse toward n — that is why hybrid sorts finish small runs with insertion sort.`,4,[...a]);
  return steps;}};}
function selectionModule(){return{inputs:sortInputs('7,2,9,4,1,8,3'),
 auxTitle:'Selection state',
 randomize:sortRandomize(()=>shuffle([1,2,3,4,5,6,7,8,9]).slice(0,8)),
 code:['for i in 0..n-2:',
  '  m = argmin(a[i..n-1])  // scan for minimum',
  '  swap(a[i], a[m])       // at most one swap'],
 build(inp){const a=parseSort(inp.arr,[7,2,9,4,1,8,3],1,99),steps=[],done=new Set();
  let cmp=0,swp=0;
  const snap=(st,explain,line,out)=>steps.push({view:barsHtml(a,{done:new Set(done),...st}),
    aux:counterAux([['comparisons',cmp],['swaps',swp]]),
    out:out||[...done].sort((x,y)=>x-y).map(i=>a[i]),explain,line});
  snap({},'Selection sort: scan the unsorted remainder for its minimum, swap it into the next green slot. One swap per pass at most — but the scan never gets shorter than the remainder, sorted or not.',0);
  for(let i=0;i<a.length-1;i++){let m=i;
    snap({cur:i,win:idxRange(i,a.length-1)},`Pass ${i+1}: find the minimum of [${a.slice(i).join(', ')}] to fill index ${i}. Current candidate: ${a[m]} at index ${m}.`,1);
    for(let j=i+1;j<a.length;j++){cmp++;
      if(a[j]<a[m]){const old=m;m=j;
        snap({cur:m,win:new Set([old])},`a[${j}]=${a[j]} beats candidate ${a[old]} — new minimum candidate at index ${m}.`,1);}
      else snap({cur:j,win:new Set([m])},`a[${j}]=${a[j]} ≥ candidate ${a[m]} — candidate stands.`,1);}
    if(m!==i){[a[i],a[m]]=[a[m],a[i]];swp++;done.add(i);
      snap({cur:i},`Minimum is ${a[i]} — swap it into index ${i} (the displaced ${a[m]} goes back into the remainder). That is the pass's only swap.`,2);}
    else{done.add(i);
      snap({cur:i},`Minimum ${a[i]} is already at index ${i} — no swap needed this pass.`,2);}}
  done.add(a.length-1);
  snap({},`Sorted: [${a.join(', ')}] with ${cmp} comparisons but only ${swp} swaps — writes are minimal, comparisons are not. Sorted input would cost the exact same ${a.length*(a.length-1)/2} comparisons.`,2,[...a]);
  return steps;}};}
function heapsortModule(){return{inputs:sortInputs('7,2,9,4,1,8,3'),
 auxTitle:'Heapsort state',
 randomize:sortRandomize(()=>shuffle([1,2,3,4,5,6,7,8,9]).slice(0,8)),
 code:['build max-heap: bubbleDown from last parent',
  'for end = n-1 down to 1:',
  '  swap(a[0], a[end])  // max goes home',
  '  bubbleDown(0) within a[0..end-1]'],
 build(inp){const a=parseSort(inp.arr,[7,2,9,4,1,8,3],1,99),steps=[],done=new Set();
  let cmp=0,swp=0,heapSize=a.length;
  const snap=(st,explain,line,out)=>steps.push({
    view:barsHtml(a,{done:new Set(done),...st})+heapView(a.slice(0,heapSize),{cur:st.cur,frontier:st.frontier||[]}),
    aux:counterAux([['heap size',heapSize],['comparisons',cmp],['swaps',swp]]),
    out:out||[...done].sort((x,y)=>x-y).map(i=>a[i]),explain,line});
  const down=(i,size,line)=>{for(;;){let m=i;const l=2*i+1,r=l+1;
    if(l<size){cmp++;if(a[l]>a[m])m=l;}
    if(r<size){cmp++;if(a[r]>a[m])m=r;}
    if(m===i){snap({cur:i,frontier:[l,r].filter(x=>x<size)},`${a[i]} ≥ its children within the heap — heap property holds at index ${i}.`,line);break;}
    snap({cur:i,frontier:[l,r].filter(x=>x<size)},`Larger child is ${a[m]} at index ${m}, bigger than parent ${a[i]} — swap them so the parent is the max of the three.`,line);
    [a[i],a[m]]=[a[m],a[i]];swp++;i=m;}};
  snap({},'Heapsort: first rearrange the array into a max-heap (every parent ≥ its children, maximum at index 0), then repeatedly move the root into the green suffix. Bars and tree below are the same array.',0);
  for(let i=(a.length>>1)-1;i>=0;i--){
    snap({cur:i,frontier:[2*i+1,2*i+2].filter(x=>x<a.length)},`Build phase: bubble down from index ${i} (value ${a[i]}). Leaves need nothing; start at the last parent.`,0);
    down(i,a.length,0);}
  snap({cur:0},`Max-heap built: [${a.join(', ')}]. Maximum ${a[0]} sits at the root. Now extract it, again and again.`,0);
  for(let end=a.length-1;end>0;end--){
    [a[0],a[end]]=[a[end],a[0]];swp++;heapSize=end;done.add(end);
    snap({cur:end},`Swap root ${a[end]} into index ${end} — it is home forever. The heap shrinks to the first ${end} elements; displaced ${a[0]} at the root probably violates heap order.`,2);
    down(0,end,3);}
  done.add(0);heapSize=0;
  snap({},`Sorted: [${a.join(', ')}] with ${cmp} comparisons and ${swp} swaps, O(1) extra space — the heap and the sorted output share one array.`,1,[...a]);
  return steps;}};}
function countingModule(){return{inputs:sortInputs('4,2,2,0,3,3,1,4','Array (values 0–9)'),
 auxTitle:'Counting state',
 randomize:sortRandomize(randDup(8,0,6)),
 code:['count[v]++ for each v        // tally',
  'count = prefix sums of count // end positions',
  'for v in reversed(a):        // right-to-left = stable',
  '  out[--count[v]] = v'],
 build(inp){const a=parseSort(inp.arr,[4,2,2,0,3,3,1,4],0,9),steps=[];
  const k=Math.max(...a)+1,count=Array(k).fill(0),out=Array(a.length).fill(null);
  let writes=0;
  const view=(cur,countCur,outDone)=>barsHtml(a,{cur})+
    '<p class="sort-label">count[value]</p>'+arrHtml(count,{cur:countCur})+
    '<p class="sort-label">output</p>'+arrHtml(out.map(v=>v==null?'·':v),{done:outDone});
  const snap=(v,explain,line,outChips)=>steps.push({view:v,
    aux:counterAux([['comparisons',0],['range k',k],['placements',writes]]),
    out:outChips||[],explain,line});
  snap(view(null,null,new Set()),`Counting sort never compares two elements. Values live in 0..${k-1}, so each value is its own address in a count array of size k=${k}. Three phases: tally, prefix sums, placement.`,0);
  a.forEach((v,i)=>{count[v]++;
    snap(view(i,v,new Set()),`Tally a[${i}]=${v}: count[${v}] becomes ${count[v]}.`,0);});
  snap(view(null,null,new Set()),`Counts: [${count.join(', ')}] — ${count.map((c,v)=>`${c}×${v}`).join(', ')}. Now prefix sums turn counts into ending positions.`,1);
  for(let v=1;v<k;v++){count[v]+=count[v-1];
    snap(view(null,v,new Set()),`count[${v}] += count[${v-1}] → ${count[v]}. Meaning: values ≤ ${v} fill the first ${count[v]} output slots, so ${v}s end at index ${count[v]-1}.`,1);}
  const placed=new Set();
  for(let i=a.length-1;i>=0;i--){const v=a[i];count[v]--;out[count[v]]=v;writes++;placed.add(count[v]);
    snap(view(i,v,new Set(placed)),`Place a[${i}]=${v}: decrement count[${v}] to ${count[v]}, write ${v} at output[${count[v]}]. Scanning right-to-left means the later ${v} lands in the later slot — equal values keep their order (stable).`,3);}
  steps.push({view:barsHtml(out,{done:idxRange(0,out.length-1)}),
    aux:counterAux([['comparisons',0],['range k',k],['placements',writes]]),
    out:[...out],
    explain:`Sorted: [${out.join(', ')}] with zero comparisons — O(n+k) total. The catch: k must stay small. Values spanning millions would need a count array of millions, mostly zeros.`,line:3});
  return steps;}};}
function radixModule(){return{inputs:sortInputs('170,45,75,90,802,24,45,66','Array (values 0–999)'),
 auxTitle:'Radix state',
 randomize:sortRandomize(randDup(8,10,99)),
 code:['for digit in ones, tens, hundreds…:',
  '  buckets = 10 empty queues',
  '  for v in a: buckets[digitOf(v)].push(v)',
  '  a = concat(buckets)  // stable collect'],
 build(inp){let a=parseSort(inp.arr,[170,45,75,90,802,24,45,66],0,999),steps=[];
  const max=Math.max(...a);let writes=0,pass=0;
  const digitName=['ones','tens','hundreds','thousands'];
  const bucketsHtml=(buckets,hot)=>'<div class="buckets radix">'+buckets.map((b,d)=>
    `<div class="bucket${d===hot?' hot':''}"><span class="bidx">${d}</span>${b.length?b.map(v=>`<span class="bkey">${v}</span>`).join('<span class="arrow">→</span>'):'<span class="aux-empty">empty</span>'}</div>`).join('')+'</div>';
  const snap=(view,explain,line,out)=>steps.push({view,
    aux:counterAux([['comparisons',0],['digit pass',pass||'—'],['placements',writes]]),
    out:out||[],explain,line});
  snap(barsHtml(a,{}),`Radix sort (LSD): sort by the ones digit, then tens, then hundreds — each pass a stable bucket sort. Stability carries the previous digit's order forward, so the last pass leaves the full numbers sorted. Max is ${max}, so ${String(max).length} pass${String(max).length===1?'':'es'}.`,0);
  for(let exp=1,p=0;Math.floor(max/exp)>0;exp*=10,p++){pass++;
    const buckets=Array.from({length:10},()=>[]);
    snap(barsHtml(a,{})+bucketsHtml(buckets,null),`Pass ${pass}: bucket by the ${digitName[p]||'next'} digit. Each number joins the queue for its digit — first in, first out, which is what makes the pass stable.`,1);
    a.forEach((v,i)=>{const d=Math.floor(v/exp)%10;buckets[d].push(v);writes++;
      snap(barsHtml(a,{cur:i})+bucketsHtml(buckets,d),`${v}: ${digitName[p]||''} digit is ${d} — enqueue ${v} in bucket ${d}, behind ${buckets[d].length>1?buckets[d][buckets[d].length-2]:'nothing'}.`,2);});
    a=buckets.flat();
    snap(barsHtml(a,{win:idxRange(0,a.length-1)}),`Collect buckets 0→9 in order: [${a.join(', ')}]. Now sorted by the last ${p+1} digit${p?'s':''}${Math.floor(max/(exp*10))>0?` — and within equal ${digitName[p]} digits, the previous order survived intact`:''}.`,3);}
  snap(barsHtml(a,{done:idxRange(0,a.length-1)}),`Sorted: [${a.join(', ')}] with zero comparisons and ${writes} placements. Cost is O(d·(n+10)) — it wins when d (digits) is small and n is huge.`,3,[...a]);
  return steps;}};}
function shellModule(){return{inputs:sortInputs('8,3,7,1,9,2,6,4'),
 auxTitle:'Shell state',
 randomize:sortRandomize(()=>shuffle([1,2,3,4,5,6,7,8,9]).slice(0,8)),
 code:['for gap = n/2; gap > 0; gap /= 2:',
  '  for i in gap..n-1:        // gapped insertion',
  '    key = a[i]; j = i-gap',
  '    while j>=0 and a[j] > key:',
  '      a[j+gap] = a[j]; j -= gap',
  '    a[j+gap] = key'],
 build(inp){const a=parseSort(inp.arr,[8,3,7,1,9,2,6,4],1,99),steps=[];
  let cmp=0,shifts=0;
  const snap=(st,explain,line,out)=>steps.push({view:barsHtml(a,st),
    aux:counterAux([['gap',st.gap||'—'],['comparisons',cmp],['shifts',shifts]]),
    out:out||[],explain,line});
  snap({},'Shell sort: insertion sort with a head start. First sort subsequences of elements a gap apart, halving the gap each pass, until gap 1 — plain insertion sort on an array that is already nearly sorted.',0);
  for(let gap=a.length>>1;gap>0;gap>>=1){
    const subs=[];for(let r=0;r<gap;r++){const s=[];for(let i=r;i<a.length;i+=gap)s.push(a[i]);subs.push('['+s.join(', ')+']');}
    snap({gap,win:idxRange(0,a.length-1)},`Gap ${gap}: insertion-sort each subsequence ${subs.join(' ')} — elements can jump ${gap} slots at a time instead of creeping one by one.`,0);
    for(let i=gap;i<a.length;i++){const key=a[i];let j=i-gap;
      const sub=new Set();for(let x=i%gap;x<a.length;x+=gap)sub.add(x);
      a[i]=null;
      snap({gap,cur:i,win:sub},`Lift key ${key} from index ${i}; its subsequence is indices ${[...sub].join(', ')}. Shift larger subsequence elements ${gap} slots right.`,2);
      while(j>=0){cmp++;
        if(a[j]>key){a[j+gap]=a[j];a[j]=null;shifts++;
          snap({gap,cur:j,win:sub},`${a[j+gap]} > key ${key} — shift ${a[j+gap]} right by gap ${gap} to index ${j+gap}.`,4);j-=gap;}
        else{snap({gap,cur:j,win:sub},`${a[j]} ≤ key ${key} — stop; the key belongs at index ${j+gap}.`,3);break;}}
      a[j+gap]=key;
      snap({gap,cur:j+gap,win:sub},`Drop key ${key} at index ${j+gap}. Subsequence now: [${[...sub].map(x=>a[x]).join(', ')}].`,5);}
    snap({gap,win:idxRange(0,a.length-1)},gap>1
      ?`Gap ${gap} pass done: [${a.join(', ')}]. Every element is within ${gap} slots of home — halve the gap and refine.`
      :`Gap 1 pass done — that was plain insertion sort, but on a nearly-sorted array it needed only a few shifts.`,0);}
  snap({done:idxRange(0,a.length-1)},`Sorted: [${a.join(', ')}] with ${cmp} comparisons and ${shifts} shifts. Compare plain insertion sort on the same input — the big gaps did the long-distance work cheaply.`,0,[...a]);
  return steps;}};}


/* ---------- teaching template (pilot: Heap + Linked List) ----------
   A module opts in by providing:
     teach: { concept: html, langNote: html,
              trick: {title, body}            // OPTIONAL "neat trick" aside:
                                              // a real math shortcut (formula,
                                              // why it works, complexity gain).
                                              // Omit when none genuinely applies.
              problems: [{title, diff, statement, examples, constraints,
                          brute, optimized, complexity,
                          trick: {title, body} // optional, per problem
                         }] }
     langs:  ['js','py']  // languages offered; add e.g. 'java' later and
                          // supply codeLangs.java + step lines.java — the
                          // toggle buttons are generated from this list.
     code:   JavaScript lines   codePy: Python lines
     codeLangs: {js:[...], py:[...]}  // preferred shape for new modules;
                                      // engine falls back to code/codePy.
   and each step snapshot additionally carries:
     lines: {js: i, py: j, ...}  // executing line per language
            (legacy line/linePy still accepted)
     vars: [[name, valueString], ...]
   The engine renders concept + problems above the stage, a Python/JS
   toggle beside the code, and a debugger-style variables panel that
   highlights values changed since the previous step. */
function teachSection(t){
  const probs=t.problems.map((p,i)=>`<details class="prob"${i===0?' open':''}>
    <summary>${esc(p.title)} <span class="tag-pill">${esc(p.diff)}</span></summary>
    <p><b>Problem.</b> ${p.statement}</p>
    <p><b>Examples.</b></p><ul>${p.examples.map(e=>`<li><code>${esc(e)}</code></li>`).join('')}</ul>
    <p><b>Constraints.</b> ${p.constraints}</p>
    <p><b>Brute force.</b> ${p.brute}</p>
    <p><b>Optimized.</b> ${p.optimized}</p>
    <p><b>Complexity.</b> ${p.complexity}</p>${p.trick?trickAside(p.trick):''}</details>`).join('');
  return `<div class="teach"><h3>1 · Learn the concept</h3>${t.concept}
    <div class="lang-note"><b>In your language.</b> ${t.langNote}</div>
    ${t.trick?trickAside(t.trick):''}
    <h3>2 · Problems that use it</h3>${probs}
    <h3>3 · Step through the solution like a debugger</h3>
    <p>Use <b>→</b> to step one line at a time (or ▶ Play). The highlighted line is executing;
    the <b>Variables</b> panel shows every variable's value at that moment, with changed
    values lit up. Toggle Python / JavaScript beside the code.</p></div>`;
}
function trickAside(trick){return `<aside class="trick"><b>✦ Neat trick — ${esc(trick.title)}.</b> ${trick.body}</aside>`;}
const LANG_LABELS={js:'JavaScript',py:'Python',java:'Java',cpp:'C++',ts:'TypeScript',go:'Go',rust:'Rust'};
function moduleLangs(mod){return mod.langs||(mod.codePy?['js','py']:['js']);}
function moduleCode(mod,lang){if(mod.codeLangs&&mod.codeLangs[lang])return mod.codeLangs[lang];
  return lang==='py'?mod.codePy:mod.code;}
function stepLine(s,lang){if(s.lines&&s.lines[lang]!=null)return s.lines[lang];
  return lang==='py'?s.linePy:s.line;}
function varsHtml(vars,prevVars){
  if(!vars||!vars.length)return '<p class="aux-empty">—</p>';
  const prev={};(prevVars||[]).forEach(([n,v])=>prev[n]=v);
  return vars.map(([n,v])=>
    `<span class="var-chip${prev[n]!==undefined&&prev[n]!==v?' changed':''}"><b>${esc(n)}</b>${esc(v)}</span>`).join('');
}
/* Keep the executing line visible inside the code panel on every step:
   scroll only the panel's own container (never jump the page), centering
   the highlighted line. */
function scrollHotLine(){
  const codeEl=$('#code');if(!codeEl)return;
  const hot=codeEl.querySelector('.ln.hot');if(!hot)return;
  const target=hot.offsetTop-codeEl.clientHeight/2+hot.offsetHeight/2;
  codeEl.scrollTo({top:Math.max(0,target),behavior:'smooth'});
}
const fmtArr=a=>'['+a.join(', ')+']';

/* ---------- pilot: Heap ---------- */
ST.heaplearn={t:'Heap — Learn It, Then Solve With It',tag:'Heap · Teaching pilot',
 body:`<p>A heap answers one question over and over: <b>what's the smallest (or largest) thing right now?</b> — while items keep arriving and leaving. Learn the structure, recognize the patterns, then debug a real solution line by line below.</p>`};
function heapLearnModule(){return{
 langs:['js','py'],
 inputs:()=>[{id:'nums',label:'nums (Kth Largest demo)',val:'3,2,1,5,6,4'},
             {id:'k',label:'k',val:'2'}],
 auxTitle:'Top-k so far (largest first)',
 teach:{
  concept:`
   <p><b>What is a heap?</b> A <b>complete binary tree</b> (every level full except maybe the last, filled left to right) with one rule, the <b>heap property</b>: in a <b>min-heap</b> every parent is ≤ its children, so the minimum is always at the root. A max-heap flips it. That's all — a heap is <i>not</i> sorted; siblings have no order between them.</p>
   ${heapView([2,5,3,9,7,4],{cur:0})}
   <p><b>What it looks like:</b> the tree and the array above are the <i>same data</i>. Because the tree is complete, it packs into an array with no gaps and no pointers: children of index <code>i</code> live at <code>2i+1</code> and <code>2i+2</code>, parent at <code>(i−1)/2</code>. The root — the min — is <code>heap[0]</code>.</p>
   <div class="teach-table-wrap"><table class="aux-t">
    <tr><th>Operation</th><th>How</th><th>Cost</th></tr>
    <tr><td>peek min</td><td>read heap[0]</td><td>O(1)</td></tr>
    <tr><td>insert</td><td>append at end, bubble up</td><td>O(log n)</td></tr>
    <tr><td>extract min</td><td>move last to root, bubble down</td><td>O(log n)</td></tr>
    <tr><td>build from array</td><td>bubble down from last parent</td><td>O(n)</td></tr>
    <tr><td>search arbitrary value</td><td>no shortcut — scan</td><td>O(n)</td></tr></table></div>
   <p><b>Recognize it — phrases that should make you think "heap":</b></p>
   <ul>
    <li><b>"Top K" / "kth largest"</b> — keep a min-heap of size k; its root is the kth largest so far. (Kth <i>smallest</i> → max-heap of size k.)</li>
    <li><b>"Merge K sorted lists/streams"</b> — heap holds each list's current head; pop the min, push its successor.</li>
    <li><b>"Running median"</b> — two heaps back to back: max-heap for the low half, min-heap for the high half.</li>
    <li><b>"Next event / earliest deadline / scheduling"</b> — a priority queue <i>is</i> a heap. Dijkstra's algorithm runs on one.</li>
    <li><b>"Repeatedly take the smallest/largest, then add more"</b> — streaming data where sorting everything up front is impossible or wasteful.</li>
   </ul>
   <p><b>Heap vs sorting:</b> sorting is O(n log n) once and gives full order. A size-k heap is O(n log k) and O(k) space, works on a stream, and never holds more than k items. If k ≪ n, the heap wins; if you need everything ordered, sort.</p>`,
  trick:{title:'building a heap is O(n), not O(n log n)',
   body:`Inserting n items one at a time costs O(n log n), but <b>heapify</b> — bubble down from the last parent to the root — is only <b>O(n)</b>. Why: a node at height h can sink at most h levels, and most nodes sit near the leaves where h is tiny. Half the nodes are leaves (h=0, no work), a quarter have h=1, an eighth h=2… Total work ≈ n · (0/2 + 1/4 + 2/8 + 3/16 + …) = n · Σ h/2<sup>h+1</sup> = n · 1 = <b>O(n)</b>. The geometric series converges, so the expensive root-level sinks are too few to matter. Practical upshot: when you already have all the data, heapify it in linear time instead of pushing one by one. (The Heapify module in this group animates it.)`},
  langNote:`<b>Python has a heap built in</b> — the <code>heapq</code> module (<code>heappush</code>, <code>heappop</code>, <code>heapify</code>) works directly on a plain list, min-heap only (negate values for a max-heap). <b>JavaScript has no built-in heap or priority queue</b> — you write a small heap class yourself, as the JavaScript tab below shows in full. That's real interview friction: the same solution is ~6 lines in Python and ~25 in JS, so in a JS interview, budget time to write (and test) the heap class, or say up front "I'll implement a min-heap" so the interviewer knows where the minutes are going.`,
  problems:[
   {title:'Kth Largest Element in an Array',diff:'Medium · stepped below',
    statement:'Given an integer array <code>nums</code> and an integer <code>k</code>, return the kth largest element in sorted order (duplicates count individually — it is not the kth <i>distinct</i> value).',
    examples:['nums = [3,2,1,5,6,4], k = 2 → 5','nums = [3,2,3,1,2,4,5,5,6], k = 4 → 4'],
    constraints:'1 ≤ k ≤ nums.length ≤ 10⁵; values fit in a 32-bit int.',
    brute:'Sort descending and take index k−1: O(n log n) time, O(n) or O(1) extra space depending on the sort. Simple, and fine when n is small or you need the full order anyway.',
    optimized:'Keep a <b>min-heap of the k largest seen so far</b>. Push each number; whenever the heap exceeds k, pop the minimum — it can no longer be in the top k. At the end the root is the kth largest. This is the run stepped below.',
    complexity:'O(n log k) time, O(k) space. Wins when k ≪ n or nums arrives as a stream. (Quickselect averages O(n) but is worst-case O(n²) and needs the whole array.)'},
   {title:'Top K Frequent Elements',diff:'Medium',
    statement:'Given an integer array and k, return the k values that appear most often, in any order. The answer is guaranteed unique.',
    examples:['nums = [1,1,1,2,2,3], k = 2 → [1,2]','nums = [1], k = 1 → [1]'],
    constraints:'1 ≤ k ≤ number of distinct values ≤ nums.length ≤ 10⁵.',
    brute:'Count frequencies in a hash map, then sort the distinct values by count: O(n + m log m) for m distinct values.',
    optimized:'Count with a hash map, then run a <b>size-k min-heap keyed by frequency</b> over the m distinct values — same top-k skeleton as above, just with (count, value) pairs.',
    complexity:'O(n + m log k) time, O(n) space for the counts. Bucket sort by frequency reaches O(n) since counts are bounded by n — a good follow-up to mention.'},
   {title:'Merge K Sorted Lists',diff:'Hard',
    statement:'Given k linked lists, each sorted ascending, merge them into one sorted list.',
    examples:['lists = [1→4→5, 1→3→4, 2→6] → 1→1→2→3→4→4→5→6','lists = [] → empty list'],
    constraints:'k up to 10⁴ lists; total nodes up to 10⁴ in the classic version (treat N = total nodes).',
    brute:'Collect every value into an array, sort, rebuild: O(N log N). Or merge lists pairwise one at a time: O(kN) worst case.',
    optimized:'Push each list\'s head into a <b>min-heap</b> (value, list index). Pop the smallest node, append it to the answer, push its successor. The heap never holds more than k nodes — one candidate per list.',
    complexity:'O(N log k) time, O(k) heap space. The pattern generalizes to merging k sorted streams/files where you cannot load everything into memory.'}]},
 code:[
  'class MinHeap {',
  '  constructor() {',
  '    this.h = [];',
  '  }',
  '  push(v) {',
  '    this.h.push(v);',
  '    this.#up(this.h.length - 1);',
  '  }',
  '  pop() {',
  '    const top = this.h[0];',
  '    const last = this.h.pop();',
  '    if (this.h.length) {',
  '      this.h[0] = last;',
  '      this.#down(0);',
  '    }',
  '    return top;',
  '  }',
  '  #up(i) {',
  '    while (i > 0) {',
  '      const p = (i - 1) >> 1;',
  '      if (this.h[p] <= this.h[i])',
  '        break;',
  '      [this.h[p], this.h[i]] =',
  '        [this.h[i], this.h[p]];',
  '      i = p;',
  '    }',
  '  }',
  '  #down(i) {',
  '    for (;;) {',
  '      let m = i;',
  '      const l = 2 * i + 1;',
  '      const r = l + 1;',
  '      if (l < this.h.length &&',
  '          this.h[l] < this.h[m])',
  '        m = l;',
  '      if (r < this.h.length &&',
  '          this.h[r] < this.h[m])',
  '        m = r;',
  '      if (m === i) break;',
  '      [this.h[i], this.h[m]] =',
  '        [this.h[m], this.h[i]];',
  '      i = m;',
  '    }',
  '  }',
  '  get size() {',
  '    return this.h.length;',
  '  }',
  '  peek() {',
  '    return this.h[0];',
  '  }',
  '}',
  'function kthLargest(nums, k) {',
  '  const heap = new MinHeap();',
  '  for (const num of nums) {',
  '    heap.push(num);',
  '    if (heap.size > k)',
  '      heap.pop();',
  '  }',
  '  return heap.peek();',
  '}'],
 codePy:[
  'import heapq',
  '',
  'def kth_largest(nums, k):',
  '    heap = []  # min-heap, size <= k',
  '    for num in nums:',
  '        heapq.heappush(heap, num)',
  '        if len(heap) > k:',
  '            heapq.heappop(heap)',
  '    return heap[0]  # kth largest'],
 build(inp){
  const nums=parseNums(inp.nums,[3,2,1,5,6,4]).slice(0,10);
  const k=Math.max(1,Math.min(+inp.k||2,nums.length));
  const heap=[],steps=[];let num=null,curI=-1;
  const vars=extra=>[['nums',fmtArr(nums)],['k',String(k)],
    ['num',num==null?'—':String(num)],['heap',fmtArr(heap)],
    ['heap.size',String(heap.length)],
    ['heap.peek()',heap.length?String(heap[0]):'—'],...(extra||[])];
  const snap=(explain,line,linePy,cur,extra)=>steps.push({
    view:arrHtml(nums,{cur:curI,done:new Set(nums.map((_,j)=>j).filter(j=>j<curI))})
      +'<p class="sort-label">min-heap (top-'+k+' so far)</p>'+heapView(heap,{cur}),
    aux:heap.length?chips([...heap].sort((a,b)=>b-a)):'<p class="aux-empty">(empty)</p>',
    out:[],explain,line,linePy,lines:{js:line,py:linePy},vars:vars(extra)});
  snap(`Goal: the ${k===1?'largest':k+'th largest'} of ${fmtArr(nums)}, without sorting everything. Keep a min-heap holding only the top ${k} seen so far — its root will be the answer.`,52,3,null);
  nums.forEach((n,i)=>{num=n;curI=i;
    snap(`num = ${n}. Push it into the heap.`,54,5,null);
    heap.push(n);let j=heap.length-1;
    snap(`Appended ${n} at index ${j} (the only spot keeping the tree complete). Now bubble up: compare with parent index ${(j-1)>>1}.`,6,5,j);
    while(j>0){const p=(j-1)>>1;
      if(heap[p]<=heap[j]){snap(`Parent ${heap[p]} ≤ ${heap[j]} — heap property holds. Push done.`,20,5,j);break;}
      [heap[p],heap[j]]=[heap[j],heap[p]];
      snap(`Parent was bigger — swap. ${n} rises to index ${p}.`,22,5,p,[['i (bubbling)',String(p)],['parent',String((p-1)>>1)]]);
      j=p;
      if(j===0)snap(`${n} reached the root — it is now the minimum of the heap.`,18,5,0);}
    if(heap.length>k){
      snap(`Heap size ${heap.length} > k=${k}: one element too many. Pop the minimum (${heap[0]}) — it just fell out of the top ${k}.`,55,7,0);
      const top=heap[0],last=heap.pop();
      if(heap.length){heap[0]=last;
        snap(`Removed ${top}; last element ${last} moves to the root. Bubble down to restore order.`,12,7,0,[['popped',String(top)]]);
        let d=0;for(;;){let m=d;const l=2*d+1,r=l+1;
          if(l<heap.length&&heap[l]<heap[m])m=l;
          if(r<heap.length&&heap[r]<heap[m])m=r;
          if(m===d){snap(`${heap[d]} ≤ its children — heap property restored. Root ${heap[0]} is the current ${k}th largest.`,38,7,d);break;}
          snap(`Smaller child is ${heap[m]} at index ${m} — swap ${heap[d]} down with it.`,39,7,d,[['i (bubbling)',String(d)],['smaller child',String(m)]]);
          [heap[d],heap[m]]=[heap[m],heap[d]];d=m;}}
    } else {
      snap(`Heap size ${heap.length} ≤ k=${k} — keep everything so far. Root ${heap[0]} is the current ${k}th largest.`,55,6,0);
    }});
  num=null;curI=nums.length;
  snap(`Done. The heap holds the top ${k}: ${fmtArr([...heap].sort((a,b)=>b-a))}. Its root, ${heap[0]}, is the ${k}th largest — answer ${heap[0]}. We never sorted ${fmtArr(nums)} and never held more than ${k+1} values.`,58,8,0,[['answer',String(heap[0])]]);
  steps[steps.length-1].out=[heap[0]];
  return steps;}};}

/* ---------- pilot: Linked List ---------- */
ST.listlearn={t:'Linked List — Learn It, Then Solve With It',tag:'Linked List · Teaching pilot',
 body:`<p>A linked list trades random access for cheap surgery: no shifting, just rewiring pointers. Learn the structure, recognize the patterns, then debug pointer-by-pointer below.</p>`};
function listLearnModule(){return{
 langs:['js','py'],
 inputs:()=>[{id:'arr',label:'List values (Reverse demo)',val:'1,2,3,4,5'}],
 auxTitle:'The two chains',
 teach:{
  concept:`
   <p><b>What is a linked list?</b> A chain of <b>nodes</b>, each holding a value and a <code>next</code> pointer to the following node; the last points at <code>null</code>. You only get a handle on the first node — the <b>head</b> — and reach everything else by walking.</p>
   ${listHtml([1,2,3,4],{ptrs:{0:'head▼'}})}
   <p><b>What it looks like vs an array:</b> array elements sit side by side in memory, so index i is one jump away — but inserting in the middle shifts everything after it. List nodes are scattered; each knows only its successor. Inserting or deleting <i>at a node you already hold</i> is just rewiring two pointers.</p>
   <div class="teach-table-wrap"><table class="aux-t">
    <tr><th>Operation</th><th>Array</th><th>Linked list</th></tr>
    <tr><td>access by index</td><td>O(1)</td><td>O(n) walk</td></tr>
    <tr><td>search by value</td><td>O(n)</td><td>O(n)</td></tr>
    <tr><td>insert/delete at head</td><td>O(n) shift</td><td>O(1)</td></tr>
    <tr><td>insert/delete at known node</td><td>O(n) shift</td><td>O(1) rewire</td></tr>
    <tr><td>extra memory</td><td>none</td><td>a pointer per node</td></tr></table></div>
   <p><b>Recognize it — patterns that signal linked-list technique:</b></p>
   <ul>
    <li><b>"Reverse the list"</b> (whole, in groups of k, between positions) — the prev/curr/next dance stepped below.</li>
    <li><b>"Cycle / loop"</b> — fast &amp; slow pointers (Floyd): if fast laps slow, there's a cycle, O(1) space.</li>
    <li><b>"Nth from the end"</b> — two pointers kept n apart; when the leader hits null, the follower is on target. One pass.</li>
    <li><b>"Middle of the list"</b> — slow moves 1, fast moves 2; fast finishing means slow is centered.</li>
    <li><b>"Merge two sorted lists"</b> — a dummy head node plus a tail pointer; always attach the smaller head.</li>
    <li><b>"In place, O(1) extra space"</b> — the constraint that forbids copying values into an array and forces pointer work.</li>
   </ul>
   <p><b>The dummy-head trick:</b> when the head itself might change (deletions, merges), start with a throwaway node pointing at the real head. Every node then has a predecessor, the edge cases vanish, and you return <code>dummy.next</code>.</p>`,
  langNote:`<b>Neither language gives you an interview linked list.</b> Python's <code>collections.deque</code> is a doubly-linked deque — great for queues, but it hides its nodes, so it cannot do pointer problems (reverse, cycle, merge). JavaScript arrays are the usual stand-in and likewise hide the pointers. In both languages you <b>define the node class yourself</b> (shown at the top of each code tab) — interviewers usually provide it or accept a one-line definition. The real difference is syntax, not support: Python <code>None</code> vs JS <code>null</code>, and Python lets you write <code>prev, curr = curr, nxt</code> in one line.`,
  problems:[
   {title:'Reverse Linked List',diff:'Easy · stepped below',
    statement:'Given the head of a singly linked list, reverse the list in place and return the new head. Follow-up interviewers love: do it iteratively <i>and</i> recursively, and state the space cost of each.',
    examples:['head = 1→2→3→4→5 → 5→4→3→2→1','head = 1→2 → 2→1','head = (empty) → (empty)'],
    constraints:'0 ≤ number of nodes ≤ 5000; node values fit in a 32-bit int.',
    brute:'Copy values into an array, then write them back in reverse (or build a new list): O(n) time but O(n) extra space — and it fails the "in place" spirit; with node identity checks it fails outright.',
    optimized:'Three pointers — <b>prev, curr, next</b>. Save <code>next</code> before overwriting <code>curr.next</code>, flip the arrow to prev, advance both. That ordering is the whole trick, and it is the run stepped below.',
    complexity:'O(n) time, O(1) extra space iterative. Recursive version is O(n) time but O(n) call-stack space — say so before they ask.'},
   {title:'Linked List Cycle',diff:'Easy',
    statement:'Given the head of a linked list, determine whether following <code>next</code> pointers ever loops back to a node already visited.',
    examples:['3→2→0→-4, tail points back to node 2 → true','1→2, tail points back to node 1 → true','1 → null → false'],
    constraints:'0 ≤ number of nodes ≤ 10⁴.',
    brute:'Walk the list storing visited nodes in a hash set; a repeat means a cycle. O(n) time, O(n) space.',
    optimized:'<b>Floyd\'s tortoise and hare:</b> slow advances 1 step, fast advances 2. No cycle → fast reaches null. Cycle → fast gains one step per round inside the loop and must collide with slow. (The Fast &amp; Slow module in this group animates it.)',
    complexity:'O(n) time, O(1) space. Extension: reset one pointer to head and move both by 1 — they meet at the cycle entrance.'},
   {title:'Merge Two Sorted Lists',diff:'Easy',
    statement:'Given the heads of two sorted linked lists, splice them into one sorted list by reusing the existing nodes, and return its head.',
    examples:['1→2→4 and 1→3→4 → 1→1→2→3→4→4','(empty) and 0 → 0'],
    constraints:'0 ≤ nodes per list ≤ 50 in the classic version; values sorted ascending.',
    brute:'Collect all values, sort, rebuild a fresh list: O((n+m) log(n+m)) and it ignores that both inputs were already sorted.',
    optimized:'<b>Dummy head + tail pointer:</b> repeatedly attach whichever head is smaller, advance that list. When one list runs out, attach the rest of the other whole. Return <code>dummy.next</code>.',
    complexity:'O(n+m) time, O(1) extra space. This merge step is also the engine inside Merge K Sorted Lists (Heap pilot) and mergesort on lists.'}]},
 code:[
  'class ListNode {',
  '  constructor(val) {',
  '    this.val = val;',
  '    this.next = null;',
  '  }',
  '}',
  'function reverseList(head) {',
  '  let prev = null, curr = head;',
  '  while (curr) {',
  '    const next = curr.next; // save',
  '    curr.next = prev; // flip arrow',
  '    prev = curr; // advance prev',
  '    curr = next; // advance curr',
  '  }',
  '  return prev; // new head',
  '}'],
 codePy:[
  'class ListNode:',
  '    def __init__(self, val=0, next=None):',
  '        self.val = val',
  '        self.next = next',
  '',
  'def reverse_list(head):',
  '    prev, curr = None, head',
  '    while curr:',
  '        nxt = curr.next  # save it',
  '        curr.next = prev  # flip',
  '        prev = curr  # advance prev',
  '        curr = nxt  # advance curr',
  '    return prev  # new head'],
 build(inp){
  const a=parseNums(inp.arr,[1,2,3,4,5]).slice(0,8);
  const nxt=a.map((_,i)=>i+1<a.length?i+1:-1);
  let prev=-1,curr=a.length?0:-1,next=-1;
  const steps=[];
  const name=i=>i<0?'null':`node(${a[i]})`;
  const chain=start=>{const out=[];let i=start,g=0;
    while(i>=0&&g++<20){out.push(a[i]);i=nxt[i];}return out.length?out.join(' → ')+' → null':'(empty)';};
  const view=()=>{let s='<div class="listrow">';
    a.forEach((v,i)=>{const labels=[];
      if(i===prev)labels.push('prev');if(i===curr)labels.push('curr');if(i===next)labels.push('next');
      const cls=i===curr?'cur':(prev>=0&&i<=prev?'done':'');
      s+=`<div class="lnode ${cls}">${labels.length?`<span class="ptr">${labels.join('/') }▼</span>`:''}${v}</div>`;
      if(i<a.length-1){const g=nxt[i]===i+1?'→':nxt[i+1]===i?'←':'·';
        s+=`<span class="arrow${g==='←'?' hot':''}">${g}</span>`;}});
    return s+'</div>';};
  const snap=(explain,line,linePy)=>steps.push({view:view(),
    aux:`<p class="aux-empty">reversed so far (from prev)</p><p>${esc(chain(prev))}</p><p class="aux-empty">still to do (from curr)</p><p>${esc(chain(curr))}</p>`,
    out:[],explain,line,linePy,lines:{js:line,py:linePy},
    vars:[['head',name(a.length?0:-1)],['prev',name(prev)],['curr',name(curr)],['next',name(next)]]});
  snap(`Reverse ${a.join(' → ')} in place. prev starts null (the reversed part is empty), curr at the head. Watch the arrows between nodes flip one at a time.`,7,6);
  while(curr>=0){
    next=nxt[curr];
    snap(`Save next = ${name(next)} BEFORE touching curr.next — overwrite it first and the rest of the list is unreachable forever.`,9,8);
    nxt[curr]=prev;
    snap(`Flip: node(${a[curr]}).next now points to ${name(prev)}. ${a[curr]} joins the reversed chain: ${chain(curr)}.`,10,9);
    prev=curr;
    snap(`Advance prev onto node(${a[prev]}). It is the head of the reversed part now.`,11,10);
    curr=next;next=-1;
    snap(curr>=0?`Advance curr to node(${a[curr]}). Loop: save, flip, advance.`:'Advance curr to null — nothing left to flip. The loop ends.',12,11);
  }
  snap(`curr is null; prev (${name(prev)}) is the new head. Reversed: ${chain(prev)}. O(n) time, O(1) extra space — no new nodes were created.`,14,12);
  steps[steps.length-1].out=chain(prev).replace(' → null','').split(' → ').map(Number);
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
 {id:'listlearn',group:'Lists',label:'★ Learn: Linked List',make:listLearnModule},
 {id:'reverse',group:'Lists',label:'Reverse list',make:reverseModule},
 {id:'fastslow',group:'Lists',label:'Fast & slow',make:fastSlowModule},
 {id:'parens',group:'Stack & Queue',label:'Valid parentheses',make:parensModule},
 {id:'monotonic',group:'Stack & Queue',label:'Monotonic stack',make:monotonicModule},
 {id:'qstacks',group:'Stack & Queue',label:'Queue from stacks',make:qstacksModule},
 {id:'heaplearn',group:'Heap',label:'★ Learn: Heap',make:heapLearnModule},
 {id:'heap',group:'Heap',label:'Insert & extract',make:heapModule},
 {id:'heapify',group:'Heap',label:'Heapify',make:heapifyModule},
 {id:'subsets',group:'Backtracking',label:'Subsets',make:subsetsModule},
 {id:'permutations',group:'Backtracking',label:'Permutations',make:permutationsModule},
 {id:'combsum',group:'Backtracking',label:'Combination sum',make:combSumModule},
 {id:'nqueens',group:'Backtracking',label:'N-Queens',make:nQueensModule},
 {id:'wordsearch',group:'Backtracking',label:'Word search',make:wordSearchModule},
 {id:'genparens',group:'Backtracking',label:'Generate parentheses',make:genParensModule},
 {id:'hashmap',group:'Hashing & Tries',label:'Hash map internals',make:hashmapModule},
 {id:'trie',group:'Hashing & Tries',label:'Trie',make:trieModule},
 {id:'unionfind',group:'Graphs',label:'Union-Find',make:unionFindModule},
 {id:'islands',group:'Graphs',label:'Number of islands',make:islandsModule},
 {id:'mergeintervals',group:'Arrays',label:'Merge intervals',make:mergeIntervalsModule},
 {id:'kadane',group:'Arrays',label:"Kadane's max subarray",make:kadaneModule},
 {id:'prefixsums',group:'Arrays',label:'Prefix sums',make:prefixModule},
 {id:'rotated',group:'Arrays',label:'Rotated array search',make:rotatedModule},
 {id:'kmp',group:'Strings',label:'KMP matching',make:kmpModule},
 {id:'lca',group:'Trees',label:'Lowest common ancestor',make:lcaModule},
 {id:'validatebst',group:'Trees',label:'Validate BST',make:validateBstModule},
 {id:'bubble',group:'Sorting',label:'Bubble sort',make:bubbleModule},
 {id:'insertion',group:'Sorting',label:'Insertion sort',make:insertionModule},
 {id:'selection',group:'Sorting',label:'Selection sort',make:selectionModule},
 {id:'shell',group:'Sorting',label:'Shell sort',make:shellModule},
 {id:'mergesort',group:'Sorting',label:'Mergesort',make:mergesortModule},
 {id:'quicksort',group:'Sorting',label:'Quicksort partition',make:quicksortModule},
 {id:'heapsort',group:'Sorting',label:'Heapsort',make:heapsortModule},
 {id:'counting',group:'Sorting',label:'Counting sort',make:countingModule},
 {id:'radix',group:'Sorting',label:'Radix sort',make:radixModule}];
let cur=null,mod=null,steps=[],idx=0,timer=null,curGroup='Trees',lang='js';
function stopPlay(){if(timer){clearInterval(timer);timer=null;$('#btn-play').textContent='▶ Play';}}
function render(){const s=steps[idx];if(!s)return;
  $('#stage').innerHTML=typeof s.view==='function'?s.view():s.view;$('#aux').innerHTML=s.aux;
  $('#aux-title').textContent=mod.auxTitle||'Bookkeeping';
  $('#output').innerHTML=s.out&&s.out.length?chips(s.out):'<span class="aux-empty">—</span>';
  $('#explain').textContent=s.explain;
  $('#counter').textContent=`Step ${idx+1} / ${steps.length}`;
  $('#progress-fill').style.width=(steps.length>1?idx/(steps.length-1)*100:100)+'%';
  const codeLines=moduleCode(mod,lang)||mod.code;
  const hotLine=stepLine(s,lang);
  $('#code').innerHTML=codeLines.map((ln,i)=>`<span class="ln${i===hotLine?' hot':''}">${esc(ln)||' '}</span>`).join('');
  const vw=$('#vars-wrap');if(vw){vw.hidden=!s.vars;
    if(s.vars)$('#vars').innerHTML=varsHtml(s.vars,idx>0?steps[idx-1].vars:null);}
  const lt=$('#lang-toggle');if(lt)lt.hidden=moduleLangs(mod).length<2;
  if(typeof requestAnimationFrame!=='undefined')requestAnimationFrame(scrollHotLine);
  else scrollHotLine();}
function rebuild(){stopPlay();const inp={};
  mod.inputs().forEach(f=>{if(f.type!=='button'){const el=$('#in-'+f.id);inp[f.id]=el?el.value:f.val;}});
  try{steps=mod.build(inp);}catch(e){steps=[{view:'',aux:'',out:[],explain:'Could not build with those inputs — check the format.',line:0}];}
  idx=0;render();}
function selectModule(m){cur=m;mod=m.make();stopPlay();
  const st=ST[m.id];$('#st-title').textContent=st.t;
  $('#st-tags').innerHTML=`<span class="tag-pill">${esc(st.tag)}</span>`;
  $('#st-body').innerHTML=st.body+(mod.teach?teachSection(mod.teach):'');
  if(!moduleLangs(mod).includes(lang))lang=moduleLangs(mod)[0];
  const ltEl=$('#lang-toggle');
  if(ltEl){ltEl.innerHTML=moduleLangs(mod).map(l=>
    `<button type="button" data-lang="${l}" class="lang-btn${l===lang?' active':''}">${LANG_LABELS[l]||l}</button>`).join('');
    ltEl.querySelectorAll('button').forEach(b=>b.addEventListener('click',()=>{lang=b.dataset.lang;
      ltEl.querySelectorAll('button').forEach(x=>x.classList.toggle('active',x===b));render();}));}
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
