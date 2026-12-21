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
reversefn:{t:'Reverse a Linked List — Functional (prepend / unprepend)',tag:'Linked List · Easy · variant',body:`<p><b>Problem.</b> Given the head of a singly linked list, return a <b>new</b> list with the same values in reverse order. This variant never flips a pointer in place. It builds the answer from two primitives: <b>prepend(val, lst)</b> puts a value on the front in O(1), and <b>unprepend(lst)</b> takes a list apart into its first value and the rest.</p><p><b>The idea in one sentence:</b> reverse(lst) = append(first, reverse(rest)). Take the first element off, reverse everything after it, then put that first element at the end. Append is built from the same primitives: walk to the end, drop the value there, rebuild on the way back.</p><p><b>Example.</b> <code>1→2→3→4→5</code> becomes <code>5→4→3→2→1</code>, and the original list is untouched — every node in the answer is new.</p><p><b>Why learn it this way:</b> there is no prev/curr/next bookkeeping to lose track of. A list is either empty, or a first element plus the rest, and every operation here is those two moves composed. Understand this first; optimize second.</p><p><b>Complexity, honestly:</b> append walks the whole list, so append is O(n), and reverse calls it once per element: <b>O(n²) time</b>, O(n) new nodes plus O(n) call stack. The pointer-flipping module next door is O(n) time and O(1) space. The bridge between them is an <b>accumulator</b>: prepend each element onto a growing answer as you walk forward — prepending is O(1), so that version is O(n), and it is the same walk the iterative flip performs.</p>`},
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
insertion:{t:'Insertion Sort',tag:'Sorting · Easy',body:`<p><b>Problem.</b> Grow a <b>sorted prefix</b> one element at a time: lift the next value out as a key, shift larger prefix elements one slot right, and drop the key into the gap. Like sorting a hand of cards.</p><p><b>Example.</b> <code>[5,2,4,6,1,3]</code>: key 1 shifts 6, 4, 5, 2 right before landing at the front.</p><p><b>Recognize it:</b> nearly-sorted input (few shifts needed), tiny arrays, online sorting as data arrives, the finishing pass inside hybrid sorts like Timsort/introsort.</p><p><b>Complexity:</b> best O(n) (sorted/nearly), average/worst O(n²). <b>Stable</b> (shift only strictly larger), <b>in-place</b>.</p>`},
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
function reverseFnModule(){return{langs:['js','py'],
 inputs:()=>[{id:'arr',label:'List values',val:'1,2,3,4,5'}],
 auxTitle:'Call stack — frames waiting to append',
 code:['const EMPTY = null;',
  'function prepend(val, lst) {',
  '  return {val, next: lst};',
  '}',
  'function unprepend(lst) {',
  '  return [lst.val, lst.next];',
  '}',
  'function append(value, lst) {',
  '  if (!lst)',
  '    return prepend(value, EMPTY);',
  '  const [first, rest] =',
  '    unprepend(lst);',
  '  return prepend(first,',
  '    append(value, rest));',
  '}',
  'function reverse(lst) {',
  '  if (!lst) return EMPTY;',
  '  const [first, rest] =',
  '    unprepend(lst);',
  '  return append(first,',
  '    reverse(rest));',
  '}'],
 codePy:['EMPTY = None',
  '',
  'class Node:',
  '    def __init__(self, val,',
  '                 nxt=None):',
  '        self.val = val',
  '        self.next = nxt',
  '',
  'def prepend(val, lst):',
  '    return Node(val, lst)',
  '',
  'def unprepend(lst):',
  '    return lst.val, lst.next',
  '',
  'def append(value, lst):',
  '    if lst is EMPTY:',
  '        return prepend(value,',
  '                       EMPTY)',
  '    first, rest = unprepend(lst)',
  '    return prepend(first,',
  '        append(value, rest))',
  '',
  'def reverse(lst):',
  '    if lst is EMPTY:',
  '        return EMPTY',
  '    first, rest = unprepend(lst)',
  '    return append(first,',
  '                  reverse(rest))'],
 build(inp){const a=parseNums(inp.arr,[1,2,3,4,5]).slice(0,7);
  const steps=[];let walks=0;
  const fmt=xs=>xs.length?xs.join(' → ')+' → null':'(empty)';
  const snap=(viewVals,frames,explain,line,linePy,vars,out)=>{
    steps.push({view:listHtml(viewVals,{done:new Set(viewVals.map((_,i)=>i))}),
      aux:stackHtml(frames,'call stack')+
        `<p class="aux-empty">append walks so far: ${walks}</p>`,
      out:out||[],explain,line,linePy,lines:{js:line,py:linePy},vars});};
  snap(a,[],`Reverse ${fmt(a)} by taking it apart, not by flipping pointers. Two primitives do all the work: prepend puts a value on the front in O(1); unprepend splits a list into first + rest. The original list is never mutated.`,
    15,22,[['lst',fmt(a)],['first','—'],['rest','—'],['append walks','0']]);
  const frames=[];
  for(let i=0;i<a.length;i++){
    frames.push(`append(${a[i]}, reverse(rest))`);
    snap(a.slice(i),[...frames],
      `unprepend: first = ${a[i]}, rest = ${fmt(a.slice(i+1))}. This frame now waits: reverse the rest first, then append ${a[i]} at the end.`,
      17,25,[['lst',fmt(a.slice(i))],['first',String(a[i])],
        ['rest',fmt(a.slice(i+1))],['append walks',String(walks)]]);
  }
  snap([], [...frames],
    'Base case: reverse(empty) returns EMPTY. Now the stack unwinds, and each waiting frame appends its first element to the end of the reversed rest.',
    16,23,[['lst','(empty)'],['first','—'],['rest','—'],
      ['append walks',String(walks)]]);
  let result=[];
  for(let i=a.length-1;i>=0;i--){
    const before=[...result];walks+=before.length;
    result=[...result,a[i]];frames.pop();
    snap(result,[...frames],
      before.length===0
        ?`append(${a[i]}, empty): nothing to walk, prepend onto EMPTY. Reversed so far: ${fmt(result)}.`
        :`append(${a[i]}, ${fmt(before)}): append must walk all ${before.length} node(s) to reach the end, then rebuild. That walk is the O(n) inside every level. Reversed so far: ${fmt(result)}.`,
      19,26,[['appending',String(a[i])],['onto',fmt(before)],
        ['result',fmt(result)],['append walks',String(walks)]],
      i===0?result:[]);
  }
  const n=a.length;
  snap(result,[],
    `Done: ${fmt(result)}. Total append walks: ${walks} = 0+1+…+${Math.max(n-1,0)} for n=${n} — that sum is O(n²). Correct and easy to picture, but slower than flipping pointers. Next step: prepend each element onto an accumulator while walking forward. Prepend is O(1), so that version is O(n) — the same walk, building at the front instead of the back.`,
    19,26,[['result',fmt(result)],['append walks',String(walks)],
      ['time','O(n²)'],['extra space','O(n) nodes + stack']],
    result);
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
function probCodeBlock(label,codeObj){
  if(!codeObj)return '';
  const langs=Object.keys(codeObj).filter(l=>codeObj[l]&&codeObj[l].length);
  if(!langs.length)return '';
  const btns=langs.map((l,i)=>`<button type="button" class="lang-btn prob-lang${i===0?' active':''}" data-lang="${l}">${LANG_LABELS[l]||l}</button>`).join('');
  const pres=langs.map((l,i)=>`<pre class="prob-code" data-lang="${l}"${i===0?'':' hidden'}>${codeObj[l].map(ln=>`<span class="ln">${esc(ln)||' '}</span>`).join('')}</pre>`).join('');
  return `<div class="prob-code-wrap"><div class="prob-code-head"><b>${label}</b><span class="prob-toggle">${btns}</span></div>${pres}</div>`;
}
function teachSection(t){
  const probs=t.problems.map((p,i)=>`<details class="prob"${i===0?' open':''}>
    <summary>${esc(p.title)} <span class="tag-pill">${esc(p.diff)}</span></summary>
    <p><b>Problem.</b> ${p.statement}</p>
    <p><b>Examples.</b></p><ul>${p.examples.map(e=>`<li><code>${esc(e)}</code></li>`).join('')}</ul>
    <p><b>Constraints.</b> ${p.constraints}</p>
    <p><b>Brute force.</b> ${p.brute}</p>${probCodeBlock('Brute-force solution',p.bruteCode)}
    <p><b>Optimized.</b> ${p.optimized}</p>${probCodeBlock('Optimized solution',p.optCode)}
    <p><b>Complexity &amp; trade-offs.</b> ${p.complexity}</p>${p.trick?trickAside(p.trick):''}</details>`).join('');
  return `<div class="teach"><h3>1 · Learn the concept</h3>${t.concept}
    <div class="lang-note"><b>In your language.</b> ${t.langNote}</div>
    ${t.trick?trickAside(t.trick):''}
    <h3>2 · Problems that use it (easy → hard)</h3>${probs}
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
   <p><b>Recognize it — trigger phrase → problem wording → move:</b></p>
   <ul>
    <li><b>"Kth largest" / "top k"</b><br>
     <i>"Given an integer array nums and an integer k, return the kth largest element in the array."</i><br>
     <b>Why heap:</b> only k values can still matter, so the rest can be discarded as you scan. <b>Move:</b> min-heap of size k holding the k largest seen; its root is the kth largest. (Kth <i>smallest</i> flips it: max-heap of size k, or negate values in Python.)</li>
    <li><b>"Merge k sorted lists / streams"</b><br>
     <i>"You are given an array of k linked lists, each sorted in ascending order; merge all the lists into one sorted list."</i><br>
     <b>Why heap:</b> the next output is the smallest among the k current heads — only k candidates at a time. <b>Move:</b> min-heap of the heads; pop the smallest, append it, push its successor.</li>
    <li><b>"Running median" / median of a stream</b><br>
     <i>"Design a class that receives integers one at a time and, after each insertion, returns the median of all values seen so far."</i><br>
     <b>Why heap:</b> you repeatedly need the largest of the low half and the smallest of the high half. <b>Move:</b> two heaps back to back — max-heap for the low half, min-heap for the high half, sizes differing by at most one.</li>
    <li><b>"Earliest arrival" / "shortest travel time" in a weighted graph</b><br>
     <i>"Given cities connected by roads with travel times, return the shortest travel time from city 0 to every other city."</i><br>
     <b>Why heap:</b> Dijkstra repeatedly settles whichever unsettled city has the smallest tentative distance. <b>Move:</b> min-heap as a priority queue of (distance, city); pop the smallest, relax its roads, skip stale entries.</li>
    <li><b>"Repeatedly take the two smallest/largest and put the result back"</b><br>
     <i>"Given rope lengths, repeatedly join the two shortest ropes at a cost equal to their sum; return the minimum total cost to join all the ropes."</i><br>
     <b>Why heap:</b> the set changes after every extraction, so sorting once goes stale immediately. <b>Move:</b> min-heap — pop the two smallest, add the cost, push the sum back, repeat.</li>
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
    bruteCode:{js:[
     'function kthLargest(nums, k) {',
     '  const s = [...nums].sort(',
     '    (a, b) => b - a);',
     '  return s[k - 1];',
     '}'
    ],py:[
     'def kth_largest(nums, k):',
     '    return sorted(nums,',
     '        reverse=True)[k - 1]'
    ]},
    optimized:'Keep a <b>min-heap of the k largest seen so far</b>. Push each number; whenever the heap exceeds k, pop the minimum — it can no longer be in the top k. At the end the root is the kth largest. This is the run stepped below.',
    optCode:{js:[
     '// MinHeap: class from debugger',
     'function kthLargest(nums, k) {',
     '  const heap = new MinHeap();',
     '  for (const num of nums) {',
     '    heap.push(num);',
     '    if (heap.size > k) heap.pop();',
     '  }',
     '  return heap.peek();',
     '}'
    ],py:[
     'import heapq',
     '',
     'def kth_largest(nums, k):',
     '    heap = []  # size <= k',
     '    for num in nums:',
     '        heapq.heappush(heap, num)',
     '        if len(heap) > k:',
     '            heapq.heappop(heap)',
     '    return heap[0]'
    ]},
    complexity:'O(n log k) time, O(k) space. Wins when k ≪ n or nums arrives as a stream. (Quickselect averages O(n) but is worst-case O(n²) and needs the whole array.)'},
   {title:'Top K Frequent Elements',diff:'Medium',
    statement:'Given an integer array and k, return the k values that appear most often, in any order. The answer is guaranteed unique.',
    examples:['nums = [1,1,1,2,2,3], k = 2 → [1,2]','nums = [1], k = 1 → [1]'],
    constraints:'1 ≤ k ≤ number of distinct values ≤ nums.length ≤ 10⁵.',
    brute:'Count frequencies in a hash map, then sort the distinct values by count: O(n + m log m) for m distinct values.',
    bruteCode:{js:[
     'function topKFrequent(nums, k) {',
     '  const freq = new Map();',
     '  for (const n of nums)',
     '    freq.set(n,',
     '      (freq.get(n) || 0) + 1);',
     '  return [...freq.entries()]',
     '    .sort((a, b) => b[1] - a[1])',
     '    .slice(0, k)',
     '    .map(e => e[0]);',
     '}'
    ],py:[
     'from collections import Counter',
     '',
     'def top_k_frequent(nums, k):',
     '    freq = Counter(nums)',
     '    ranked = sorted(freq,',
     '        key=freq.get,',
     '        reverse=True)',
     '    return ranked[:k]'
    ]},
    optimized:'Count with a hash map, then run a <b>size-k min-heap keyed by frequency</b> over the m distinct values — same top-k skeleton as above, just with (count, value) pairs.',
    optCode:{js:[
     '// MinHeap: class from debugger',
     '// (numeric: pack count + index)',
     'function topKFrequent(nums, k) {',
     '  const freq = new Map();',
     '  for (const n of nums)',
     '    freq.set(n,',
     '      (freq.get(n) || 0) + 1);',
     '  const entries =',
     '    [...freq.entries()];',
     '  const base = entries.length;',
     '  const heap = new MinHeap();',
     '  entries.forEach((e, i) => {',
     '    heap.push(e[1] * base + i);',
     '    if (heap.size > k) heap.pop();',
     '  });',
     '  const out = [];',
     '  while (heap.size)',
     '    out.push(',
     '      entries[heap.pop() % base][0]);',
     '  return out;',
     '}'
    ],py:[
     'import heapq',
     'from collections import Counter',
     '',
     'def top_k_frequent(nums, k):',
     '    freq = Counter(nums)',
     '    heap = []  # (count, value)',
     '    for val, count in freq.items():',
     '        heapq.heappush(heap,',
     '            (count, val))',
     '        if len(heap) > k:',
     '            heapq.heappop(heap)',
     '    return [v for _, v in heap]'
    ]},
    complexity:'O(n + m log k) time, O(n) space for the counts. Bucket sort by frequency reaches O(n) since counts are bounded by n — a good follow-up to mention.'},
   {title:'Merge K Sorted Lists',diff:'Hard',
    statement:'Given k linked lists, each sorted ascending, merge them into one sorted list.',
    examples:['lists = [1→4→5, 1→3→4, 2→6] → 1→1→2→3→4→4→5→6','lists = [] → empty list'],
    constraints:'k up to 10⁴ lists; total nodes up to 10⁴ in the classic version (treat N = total nodes).',
    brute:'Collect every value into an array, sort, rebuild: O(N log N). Or merge lists pairwise one at a time: O(kN) worst case.',
    bruteCode:{js:[
     '// ListNode: given by problem',
     'function mergeKLists(lists) {',
     '  const vals = [];',
     '  for (const head of lists)',
     '    for (let c = head; c;',
     '         c = c.next)',
     '      vals.push(c.val);',
     '  vals.sort((a, b) => a - b);',
     '  const dummy = new ListNode(0);',
     '  let tail = dummy;',
     '  for (const v of vals) {',
     '    tail.next = new ListNode(v);',
     '    tail = tail.next;',
     '  }',
     '  return dummy.next;',
     '}'
    ],py:[
     '# ListNode: given by problem',
     'def merge_k_lists(lists):',
     '    vals = []',
     '    for head in lists:',
     '        while head:',
     '            vals.append(head.val)',
     '            head = head.next',
     '    dummy = ListNode(0)',
     '    tail = dummy',
     '    for v in sorted(vals):',
     '        tail.next = ListNode(v)',
     '        tail = tail.next',
     '    return dummy.next'
    ]},
    optimized:'Push each list\'s head into a <b>min-heap</b> (value, list index). Pop the smallest node, append it to the answer, push its successor. The heap never holds more than k nodes — one candidate per list.',
    optCode:{js:[
     '// MinHeap: class from debugger',
     '// ListNode: given by problem',
     'function mergeKLists(lists) {',
     '  const heap = new MinHeap();',
     '  const waiting = new Map();',
     '  const offer = node => {',
     '    if (!node) return;',
     '    heap.push(node.val);',
     '    if (!waiting.has(node.val))',
     '      waiting.set(node.val,',
     '        {nodes: [], at: 0});',
     '    waiting.get(node.val)',
     '      .nodes.push(node);',
     '  };',
     '  lists.forEach(offer);',
     '  const dummy = new ListNode(0);',
     '  let tail = dummy;',
     '  while (heap.size) {',
     '    const q =',
     '      waiting.get(heap.pop());',
     '    const node = q.nodes[q.at++];',
     '    tail.next = node;',
     '    tail = node;',
     '    offer(node.next);',
     '  }',
     '  return dummy.next;',
     '}'
    ],py:[
     'import heapq',
     '',
     '# ListNode: given by problem',
     'def merge_k_lists(lists):',
     '    heap = []',
     '    for i, head in enumerate(lists):',
     '        if head:',
     '            heapq.heappush(heap,',
     '                (head.val, i, head))',
     '    dummy = ListNode(0)',
     '    tail = dummy',
     '    while heap:',
     '        _, i, node = heapq.heappop(heap)',
     '        tail.next = node',
     '        tail = node',
     '        if node.next:',
     '            heapq.heappush(heap,',
     '                (node.next.val, i,',
     '                 node.next))',
     '    return dummy.next'
    ]},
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
   <p><b>Recognize it — trigger phrase → problem wording → move:</b></p>
   <ul>
    <li><b>"Reverse the list"</b> (whole list, between positions, or in groups of k)<br>
     <i>"Given the head of a singly linked list, reverse the list and return the reversed list."</i><br>
     <b>Why list technique:</b> there is no index and no back-pointer — the only thing you can change is each <code>next</code> arrow. <b>Move:</b> prev / curr / next; save <code>next</code> before flipping <code>curr.next</code> to prev, then advance both.</li>
    <li><b>"Cycle" / "loops back"</b><br>
     <i>"Given the head of a linked list, determine whether the list has a cycle — some node that can be reached again by continuously following next pointers."</i><br>
     <b>Why list technique:</b> following <code>next</code> may never reach null, and you need to detect a revisit without storing every node. <b>Move:</b> Floyd's fast &amp; slow pointers — slow steps 1, fast steps 2; they meet only if there is a cycle, and fast reaching null means there is none.</li>
    <li><b>"Nth node from the end"</b><br>
     <i>"Given the head of a linked list, remove the nth node from the end of the list and return its head."</i><br>
     <b>Why list technique:</b> the length is unknown and you cannot walk backwards from the tail. <b>Move:</b> send a leader pointer n steps ahead, then move leader and follower together; when the leader is on the last node, the follower sits just before the target.</li>
    <li><b>"Middle of the list"</b><br>
     <i>"Given the head of a linked list, return the middle node; if there are two middle nodes, return the second one."</i><br>
     <b>Why list technique:</b> with no length and no indexing, counting then re-walking is two passes. <b>Move:</b> slow steps 1, fast steps 2 in one pass — when fast runs out, slow is centered.</li>
    <li><b>"Merge two sorted lists"</b><br>
     <i>"Given the heads of two sorted linked lists, merge them into one sorted list by splicing the nodes together and return its head."</i><br>
     <b>Why list technique:</b> the smaller head is always the next node, and everything behind it is already sorted. <b>Move:</b> dummy head plus a tail pointer; repeatedly attach the smaller head and advance that list.</li>
    <li><b>"In place, O(1) extra space" / the head itself may change</b><br>
     <i>"Given the head of a linked list and an integer val, remove all nodes with value val and return the new head, using O(1) extra space."</i><br>
     <b>Why list technique:</b> copying values into an array is forbidden, and the head itself may be deleted. <b>Move:</b> a dummy node before the head plus a prev pointer that rewires <code>prev.next</code> past each match; return <code>dummy.next</code>.</li>
   </ul>
   <p><b>The dummy-head trick:</b> when the head itself might change (deletions, merges), start with a throwaway node pointing at the real head. Every node then has a predecessor, the edge cases vanish, and you return <code>dummy.next</code>.</p>`,
  langNote:`<b>Neither language gives you an interview linked list.</b> Python's <code>collections.deque</code> is a doubly-linked deque — great for queues, but it hides its nodes, so it cannot do pointer problems (reverse, cycle, merge). JavaScript arrays are the usual stand-in and likewise hide the pointers. In both languages you <b>define the node class yourself</b> (shown at the top of each code tab) — interviewers usually provide it or accept a one-line definition. The real difference is syntax, not support: Python <code>None</code> vs JS <code>null</code>, and Python lets you write <code>prev, curr = curr, nxt</code> in one line.`,
  problems:[
   {title:'Reverse Linked List',diff:'Easy · stepped below',
    statement:'Given the head of a singly linked list, reverse the list in place and return the new head. Follow-up interviewers love: do it iteratively <i>and</i> recursively, and state the space cost of each.',
    examples:['head = 1→2→3→4→5 → 5→4→3→2→1','head = 1→2 → 2→1','head = (empty) → (empty)'],
    constraints:'0 ≤ number of nodes ≤ 5000; node values fit in a 32-bit int.',
    brute:'Copy values into an array, then write them back in reverse (or build a new list): O(n) time but O(n) extra space — and it fails the "in place" spirit; with node identity checks it fails outright.',
    bruteCode:{js:[
     'function reverseList(head) {',
     '  const vals = [];',
     '  for (let c = head; c;',
     '       c = c.next)',
     '    vals.push(c.val);',
     '  let i = vals.length - 1;',
     '  for (let c = head; c;',
     '       c = c.next)',
     '    c.val = vals[i--];',
     '  return head;',
     '}'
    ],py:[
     'def reverse_list(head):',
     '    vals = []',
     '    curr = head',
     '    while curr:',
     '        vals.append(curr.val)',
     '        curr = curr.next',
     '    curr = head',
     '    for v in reversed(vals):',
     '        curr.val = v',
     '        curr = curr.next',
     '    return head'
    ]},
    optimized:'Three pointers — <b>prev, curr, next</b>. Save <code>next</code> before overwriting <code>curr.next</code>, flip the arrow to prev, advance both. That ordering is the whole trick, and it is the run stepped below.',
    optCode:{js:[
     'function reverseList(head) {',
     '  let prev = null, curr = head;',
     '  while (curr) {',
     '    const next = curr.next;',
     '    curr.next = prev;',
     '    prev = curr;',
     '    curr = next;',
     '  }',
     '  return prev;',
     '}'
    ],py:[
     'def reverse_list(head):',
     '    prev, curr = None, head',
     '    while curr:',
     '        nxt = curr.next',
     '        curr.next = prev',
     '        prev = curr',
     '        curr = nxt',
     '    return prev'
    ]},
    complexity:'O(n) time, O(1) extra space iterative. Recursive version is O(n) time but O(n) call-stack space — say so before they ask. If pointer bookkeeping is what trips you up, learn the functional prepend/unprepend variant first (Lists group, "Reverse list (functional)"): easier to picture, builds a new list, O(n²) because append walks — then optimize from understanding.'},
   {title:'Linked List Cycle',diff:'Easy',
    statement:'Given the head of a linked list, determine whether following <code>next</code> pointers ever loops back to a node already visited.',
    examples:['3→2→0→-4, tail points back to node 2 → true','1→2, tail points back to node 1 → true','1 → null → false'],
    constraints:'0 ≤ number of nodes ≤ 10⁴.',
    brute:'Walk the list storing visited nodes in a hash set; a repeat means a cycle. O(n) time, O(n) space.',
    bruteCode:{js:[
     'function hasCycle(head) {',
     '  const seen = new Set();',
     '  for (let c = head; c;',
     '       c = c.next) {',
     '    if (seen.has(c)) return true;',
     '    seen.add(c);',
     '  }',
     '  return false;',
     '}'
    ],py:[
     'def has_cycle(head):',
     '    seen = set()',
     '    curr = head',
     '    while curr:',
     '        if id(curr) in seen:',
     '            return True',
     '        seen.add(id(curr))',
     '        curr = curr.next',
     '    return False'
    ]},
    optimized:'<b>Floyd\'s tortoise and hare:</b> slow advances 1 step, fast advances 2. No cycle → fast reaches null. Cycle → fast gains one step per round inside the loop and must collide with slow. (The Fast &amp; Slow module in this group animates it.)',
    optCode:{js:[
     'function hasCycle(head) {',
     '  let slow = head, fast = head;',
     '  while (fast && fast.next) {',
     '    slow = slow.next;',
     '    fast = fast.next.next;',
     '    if (slow === fast)',
     '      return true;',
     '  }',
     '  return false;',
     '}'
    ],py:[
     'def has_cycle(head):',
     '    slow = fast = head',
     '    while fast and fast.next:',
     '        slow = slow.next',
     '        fast = fast.next.next',
     '        if slow is fast:',
     '            return True',
     '    return False'
    ]},
    complexity:'O(n) time, O(1) space. Extension: reset one pointer to head and move both by 1 — they meet at the cycle entrance.'},
   {title:'Merge Two Sorted Lists',diff:'Easy',
    statement:'Given the heads of two sorted linked lists, splice them into one sorted list by reusing the existing nodes, and return its head.',
    examples:['1→2→4 and 1→3→4 → 1→1→2→3→4→4','(empty) and 0 → 0'],
    constraints:'0 ≤ nodes per list ≤ 50 in the classic version; values sorted ascending.',
    brute:'Collect all values, sort, rebuild a fresh list: O((n+m) log(n+m)) and it ignores that both inputs were already sorted.',
    bruteCode:{js:[
     '// ListNode: class from debugger',
     'function mergeTwoLists(a, b) {',
     '  const vals = [];',
     '  for (const head of [a, b])',
     '    for (let c = head; c;',
     '         c = c.next)',
     '      vals.push(c.val);',
     '  vals.sort((x, y) => x - y);',
     '  const dummy = new ListNode(0);',
     '  let tail = dummy;',
     '  for (const v of vals) {',
     '    tail.next = new ListNode(v);',
     '    tail = tail.next;',
     '  }',
     '  return dummy.next;',
     '}'
    ],py:[
     '# ListNode: class from debugger',
     'def merge_two_lists(a, b):',
     '    vals = []',
     '    for head in (a, b):',
     '        while head:',
     '            vals.append(head.val)',
     '            head = head.next',
     '    dummy = ListNode(0)',
     '    tail = dummy',
     '    for v in sorted(vals):',
     '        tail.next = ListNode(v)',
     '        tail = tail.next',
     '    return dummy.next'
    ]},
    optimized:'<b>Dummy head + tail pointer:</b> repeatedly attach whichever head is smaller, advance that list. When one list runs out, attach the rest of the other whole. Return <code>dummy.next</code>.',
    optCode:{js:[
     '// ListNode: class from debugger',
     'function mergeTwoLists(a, b) {',
     '  const dummy = new ListNode(0);',
     '  let tail = dummy;',
     '  while (a && b) {',
     '    if (a.val <= b.val) {',
     '      tail.next = a;',
     '      a = a.next;',
     '    } else {',
     '      tail.next = b;',
     '      b = b.next;',
     '    }',
     '    tail = tail.next;',
     '  }',
     '  tail.next = a || b;',
     '  return dummy.next;',
     '}'
    ],py:[
     '# ListNode: class from debugger',
     'def merge_two_lists(a, b):',
     '    dummy = ListNode(0)',
     '    tail = dummy',
     '    while a and b:',
     '        if a.val <= b.val:',
     '            tail.next = a',
     '            a = a.next',
     '        else:',
     '            tail.next = b',
     '            b = b.next',
     '        tail = tail.next',
     '    tail.next = a or b',
     '    return dummy.next'
    ]},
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

/* ---------- learn: learn-trees.js ---------- */
ST.treeslearn={t:'Trees — Learn It, Then Solve With It',tag:'Trees · Teaching',
 body:`<p>A tree is recursion made visible: every node is the root of a smaller tree. Learn the shapes and traversals, recognize which one a problem is asking for, then debug a recursive solution frame by frame below.</p>`};
function treesLearnModule(){return{
 langs:['js','py'],
 inputs:()=>[{id:'tree',label:'Tree (level-order, null = missing)',val:'3,9,20,null,null,15,7'}],
 auxTitle:'Call stack (frames waiting for children)',
 teach:{
  concept:`
   <p><b>What is a binary tree?</b> A hierarchy of <b>nodes</b> starting from one <b>root</b>. Each node holds a value plus a <code>left</code> and <code>right</code> child pointer, either of which may be <code>null</code>. A node with no children is a <b>leaf</b>. The key idea: <b>each child is itself the root of a subtree</b>, so most tree problems solve themselves recursively — answer for a node, built from answers for its children. A <b>binary search tree (BST)</b> adds an ordering rule: everything in the left subtree is smaller, everything in the right subtree is larger.</p>
   ${(()=>{const t=treeFromLevel([4,2,6,1,3,5,7]);return svgTree(t,{cur:t,frontier:new Set([t.l,t.r]),labels:new Map([[t,'root▼']])});})()}
   <p><b>What it looks like:</b> above is the BST <code>4(2(1,3),6(5,7))</code>. Its <b>height</b> (longest root-to-leaf path, counted in nodes here) is 3. Shape matters enormously: a <b>balanced</b> tree of n nodes has height about log₂n, but a <b>skewed</b> tree — every node has one child — degenerates into a linked list with height n. Almost every tree cost is really a height cost, so always ask: balanced, or worst case?</p>
   <div class="teach-table-wrap"><table class="aux-t">
    <tr><th>Operation</th><th>How</th><th>Cost</th></tr>
    <tr><td>traverse (pre/in/post-order)</td><td>DFS recursion or explicit stack</td><td>O(n) time, O(h) stack</td></tr>
    <tr><td>level-order traversal</td><td>BFS with a queue</td><td>O(n) time, O(w) queue</td></tr>
    <tr><td>BST search / insert / delete</td><td>compare, go left or right</td><td>O(h): O(log n) balanced, O(n) skewed</td></tr>
    <tr><td>height / depth / diameter</td><td>post-order: combine children</td><td>O(n) time, O(h) stack</td></tr>
    <tr><td>find arbitrary value (plain tree)</td><td>no ordering to exploit — visit all</td><td>O(n)</td></tr></table></div>
   <p><b>Recognize it — trigger phrase, concrete wording, then the move:</b></p>
   <ul>
    <li><b>Pre-order — trigger: "root-to-leaf", "copy/serialize the tree", "path from the root".</b> Problem-style wording: <i>"Given the root, return all root-to-leaf paths as strings."</i> <b>Move:</b> handle the node <i>before</i> recursing and pass accumulated state (path, prefix sum, depth) down as parameters, because a child needs its parent's context before it can answer.</li>
    <li><b>In-order — trigger: "kth smallest in a BST", "values in sorted order".</b> Problem-style wording: <i>"Given the root of a BST and k, return the kth smallest value."</i> <b>Move:</b> traverse left subtree, then node, then right subtree; on a BST that emits values in ascending order, so you can stop as soon as the counter reaches k instead of collecting everything.</li>
    <li><b>Post-order — trigger: "height", "diameter", "is it balanced", "maximum path sum".</b> Problem-style wording: <i>"Return the length of the longest path between any two nodes."</i> <b>Move:</b> recurse into both children first and combine their answers at the node (often returning one value upward while tracking a separate global best), because the node's answer is built out of the children's answers.</li>
    <li><b>Level-order (BFS) — trigger: "level by level", "right-side view", "minimum depth", "nearest leaf".</b> Problem-style wording: <i>"Return the node values level by level, left to right."</i> <b>Move:</b> BFS with a queue, snapshotting the queue size at the start of each round so you know exactly which nodes form the current level; the queue's FIFO order is what keeps depths separated.</li>
    <li><b>BST search / insert / delete — trigger: "search in a BST", "insert into a BST", "delete a node in a BST".</b> Problem-style wording: <i>"Insert val into the BST and return the root."</i> <b>Move:</b> compare val with the current node and go only left (smaller) or only right (larger) — never both — because the ordering rule lets you discard an entire subtree at each step, giving O(h) instead of O(n).</li>
    <li><b>BST validate / range / split-point — trigger: "validate a BST", "nodes with values in [low, high]", "lowest common ancestor of a BST".</b> Problem-style wording: <i>"Determine whether the tree is a valid binary search tree."</i> <b>Move:</b> pass down an allowed (low, high) interval and tighten it at each node, because checking only parent-vs-child misses an ancestor's bound (a 3 hiding in the right subtree of 5 passes its parent 6 but breaks 5's rule).</li>
    <li><b>Plain-tree LCA — trigger: "lowest common ancestor" with no BST ordering mentioned.</b> Problem-style wording: <i>"Given p and q, return their lowest common ancestor."</i> <b>Move:</b> recurse into both subtrees; the node where p and q turn up in different subtrees (or where one of them is the node itself) is the answer, since there is no ordering to steer by.</li>
    <li><b>Construct from traversals — trigger: "build the tree from preorder and inorder arrays".</b> Problem-style wording: <i>"Given preorder and inorder traversals, reconstruct the binary tree."</i> <b>Move:</b> the first preorder value is the root, its position in inorder splits left from right subtree, then recurse on each slice with a value-to-index map for O(1) splits.</li>
   </ul>
   <p><b>The base case is the algorithm:</b> nearly every recursive tree solution is <code>if (!node) return &lt;identity&gt;</code> plus one combine step. Get the identity right (0 for height, true for validation, null for search) and the rest is bookkeeping. And state your space honestly: recursion uses O(h) call-stack frames — O(log n) balanced, O(n) skewed.</p>`,
  langNote:`<b>Neither language has a built-in binary tree or BST.</b> In both <b>Python and JavaScript you define the node class yourself</b> (shown at the top of each code tab); interviewers usually provide it or accept a three-line definition. The real difference shows up in <b>level-order (BFS)</b>: Python's <code>collections.deque</code> gives O(1) <code>popleft()</code>, while a JavaScript array's <code>shift()</code> is <b>O(n)</b> because every remaining element is re-indexed — in JS, keep a head index into the array instead of shifting, or BFS quietly becomes O(n²). Recursion depth also differs: Python caps it (default limit ~1000 frames, adjustable with <code>sys.setrecursionlimit</code>) and JavaScript throws a stack-overflow <code>RangeError</code> on very deep skewed trees, so for a degenerate tree an explicit stack is the safe iterative fallback in both.`,
  problems: [
   {
    title: "Maximum Depth of Binary Tree",
    diff: "Easy · stepped below",
    statement: "Given the root of a binary tree, return its maximum depth: the number of nodes on the longest path from the root down to a leaf. An empty tree has depth 0.",
    examples: ["root = [3,9,20,null,null,15,7] → 3", "root = [1,null,2] → 2", "root = [] → 0"],
    constraints: "0 ≤ number of nodes ≤ 10⁴; node values fit in a 32-bit int. (The input list is level-order: children of index i sit at 2i+1 and 2i+2, with null for a missing node.)",
    brute: "Enumerate every root-to-node path with a DFS that carries the current depth and records the largest depth seen. It is correct and O(n), but it does bookkeeping the structure already gives you for free — the recursion itself knows the depth.",
    optimized: "One <b>post-order recursion</b>: depth of a node is <code>1 + max(depth(left), depth(right))</code>, with <code>null</code> returning 0. Each node is visited once, and the call stack in the stepped run shows exactly which frames are waiting on which children.",
    complexity: "O(n) time, O(h) call-stack space — O(log n) balanced, O(n) skewed. The BFS variant trades stack for an O(w) queue; mention both.",
    bruteCode: {
      js: [
        "function maxDepth(root) {",
        "  let best = 0;",
        "  function walk(node, d) {",
        "    if (!node) return;",
        "    best = Math.max(best, d);",
        "    walk(node.left, d + 1);",
        "    walk(node.right, d + 1);",
        "  }",
        "  walk(root, 1);",
        "  return best;",
        "}",
      ],
      py: [
        "def max_depth(root):",
        "    best = 0",
        "    def walk(node, d):",
        "        nonlocal best",
        "        if not node:",
        "            return",
        "        best = max(best, d)",
        "        walk(node.left, d + 1)",
        "        walk(node.right, d + 1)",
        "    walk(root, 1)",
        "    return best",
      ],
    },
    optCode: {
      js: [
        "function maxDepth(root) {",
        "  if (!root) return 0;",
        "  const l = maxDepth(root.left);",
        "  const r = maxDepth(root.right);",
        "  return 1 + Math.max(l, r);",
        "}",
      ],
      py: [
        "def max_depth(root):",
        "    if not root:",
        "        return 0",
        "    left = max_depth(root.left)",
        "    right = max_depth(root.right)",
        "    return 1 + max(left, right)",
      ],
    },
   },
   {
    title: "Invert Binary Tree",
    diff: "Easy",
    statement: "Given the root of a binary tree, mirror it left-to-right — every node's left and right children swap, at every level — and return the root.",
    examples: ["root = [4,2,7,1,3,6,9] → [4,7,2,9,6,3,1]", "root = [2,1,3] → [2,3,1]", "root = [] → []"],
    constraints: "0 ≤ number of nodes ≤ 100 in the classic version; node values fit in a 32-bit int.",
    brute: "Build a brand-new mirrored tree node by node: correct, O(n) time, but O(n) extra nodes when the problem expects you to rewire the existing tree in place.",
    optimized: "Recurse (or BFS/DFS with a stack/queue): at each node, <b>swap its two child pointers</b>, then invert each subtree. Order of swap vs recurse does not matter as long as both children get visited — the classic bug is recursing into the same child twice after swapping.",
    complexity: "O(n) time; O(h) recursion stack, or O(w) for the BFS version. No new nodes needed.",
    bruteCode: {
      js: [
        "function invertTree(root) {",
        "  if (!root) return null;",
        "  const copy = { val: root.val,",
        "    left: null, right: null };",
        "  copy.left = invertTree(root.right);",
        "  copy.right = invertTree(root.left);",
        "  return copy;",
        "}",
      ],
      py: [
        "def invert_tree(root):",
        "    if not root:",
        "        return None",
        "    c = TreeNode(root.val)",
        "    c.left = invert_tree(root.right)",
        "    c.right = invert_tree(root.left)",
        "    return c",
      ],
    },
    optCode: {
      js: [
        "function invertTree(root) {",
        "  if (!root) return null;",
        "  const tmp = root.left;",
        "  root.left = root.right;",
        "  root.right = tmp;",
        "  invertTree(root.left);",
        "  invertTree(root.right);",
        "  return root;",
        "}",
      ],
      py: [
        "def invert_tree(root):",
        "    if not root:",
        "        return None",
        "    root.left, root.right = (",
        "        root.right, root.left)",
        "    invert_tree(root.left)",
        "    invert_tree(root.right)",
        "    return root",
      ],
    },
   },
   {
    title: "Diameter of Binary Tree",
    diff: "Easy",
    statement: "Given the root of a binary tree, return the length of the longest path between any two nodes, measured in <b>edges</b>. The path may or may not pass through the root.",
    examples: ["root = [1,2,3,4,5] → 3 (path 4→2→1→3 or 5→2→1→3)", "root = [1,2] → 1"],
    constraints: "1 ≤ number of nodes ≤ 10⁴; node values fit in a 32-bit int.",
    brute: "For every node, compute the heights of its left and right subtrees with a separate height function and add them: each height call walks a whole subtree, so the total is O(n²) worst case (O(n log n) balanced).",
    optimized: "Reuse the stepped problem's recursion with a side channel: the depth function <b>returns height upward</b> while updating a global best with <code>leftHeight + rightHeight</code> at every node. One post-order pass computes every height exactly once. Watch the units: heights here count nodes, the diameter counts edges, so the sum of child heights is already in edges.",
    complexity: "O(n) time, O(h) stack. This \"return one thing, track another\" pattern recurs in maximum path sum and longest univalue path.",
    bruteCode: {
      js: [
        "function diameter(root) {",
        "  function height(node) {",
        "    if (!node) return 0;",
        "    const l = height(node.left);",
        "    const r = height(node.right);",
        "    return 1 + Math.max(l, r);",
        "  }",
        "  let best = 0;",
        "  function walk(node) {",
        "    if (!node) return;",
        "    const through =",
        "      height(node.left) +",
        "      height(node.right);",
        "    best = Math.max(best, through);",
        "    walk(node.left);",
        "    walk(node.right);",
        "  }",
        "  walk(root);",
        "  return best;",
        "}",
      ],
      py: [
        "def diameter(root):",
        "    def height(node):",
        "        if not node:",
        "            return 0",
        "        l = height(node.left)",
        "        r = height(node.right)",
        "        return 1 + max(l, r)",
        "    best = 0",
        "    def walk(node):",
        "        nonlocal best",
        "        if not node:",
        "            return",
        "        through = height(node.left) \\",
        "            + height(node.right)",
        "        best = max(best, through)",
        "        walk(node.left)",
        "        walk(node.right)",
        "    walk(root)",
        "    return best",
      ],
    },
    optCode: {
      js: [
        "function diameter(root) {",
        "  let best = 0;",
        "  function height(node) {",
        "    if (!node) return 0;",
        "    const l = height(node.left);",
        "    const r = height(node.right);",
        "    best = Math.max(best, l + r);",
        "    return 1 + Math.max(l, r);",
        "  }",
        "  height(root);",
        "  return best;",
        "}",
      ],
      py: [
        "def diameter(root):",
        "    best = 0",
        "    def height(node):",
        "        nonlocal best",
        "        if not node:",
        "            return 0",
        "        l = height(node.left)",
        "        r = height(node.right)",
        "        best = max(best, l + r)",
        "        return 1 + max(l, r)",
        "    height(root)",
        "    return best",
      ],
    },
   },
   {
    title: "Validate Binary Search Tree",
    diff: "Medium",
    statement: "Given the root of a binary tree, return true if it is a valid binary search tree: every value in a node's left subtree is strictly smaller than the node, every value in its right subtree is strictly larger, and both subtrees are themselves valid BSTs.",
    examples: ["root = [2,1,3] → true", "root = [5,1,4,null,null,3,6] → false", "root = [5,4,6,null,null,3,7] → false (3 sits in 5's right subtree)"],
    constraints: "1 ≤ number of nodes ≤ 10⁴; node values fit in a 32-bit int. A TreeNode type with val/left/right is provided.",
    brute: "Do an in-order traversal, collect every value into a list, then check the list is strictly increasing. Correct — in-order of a BST is sorted — but it stores all n values and cannot stop early on the first violation deep in the tree.",
    optimized: "Pass down an allowed <b>(low, high) interval</b>: each node must lie strictly inside it, then the left child inherits (low, node.val) and the right child (node.val, high). This catches the case parent-vs-child checks miss, where a node obeys its parent but breaks a grandparent's bound.",
    complexity: "O(n) time, O(h) stack, no value list. The in-order version is O(n) extra space; mention it as the quick correctness argument, then give the bounds version.",
    bruteCode: {
      js: [
        "function isValidBST(root) {",
        "  const a = [];",
        "  function walk(node) {",
        "    if (!node) return;",
        "    walk(node.left);",
        "    a.push(node.val);",
        "    walk(node.right);",
        "  }",
        "  walk(root);",
        "  for (let i = 1; i < a.length; i++)",
        "    if (a[i] <= a[i - 1])",
        "      return false;",
        "  return true;",
        "}",
      ],
      py: [
        "def is_valid_bst(root):",
        "    vals = []",
        "    def walk(node):",
        "        if not node:",
        "            return",
        "        walk(node.left)",
        "        vals.append(node.val)",
        "        walk(node.right)",
        "    walk(root)",
        "    pairs = zip(vals, vals[1:])",
        "    return all(a < b for a, b in pairs)",
      ],
    },
    optCode: {
      js: [
        "function isValidBST(root) {",
        "  function ok(node, lo, hi) {",
        "    if (!node) return true;",
        "    if (node.val <= lo) return false;",
        "    if (node.val >= hi) return false;",
        "    return ok(node.left, lo, node.val)",
        "      && ok(node.right, node.val, hi);",
        "  }",
        "  return ok(root, -Infinity, Infinity);",
        "}",
      ],
      py: [
        "def is_valid_bst(root):",
        "    def ok(node, lo, hi):",
        "        if not node:",
        "            return True",
        "        v = node.val",
        "        if not lo < v < hi:",
        "            return False",
        "        left = ok(node.left, lo, v)",
        "        right = ok(node.right, v, hi)",
        "        return left and right",
        "    return ok(root, float('-inf'),",
        "              float('inf'))",
      ],
    },
   },
   {
    title: "Binary Tree Level Order Traversal",
    diff: "Medium",
    statement: "Given the root of a binary tree, return its node values level by level, left to right: a list of lists, one inner list per depth.",
    examples: ["root = [3,9,20,null,null,15,7] → [[3],[9,20],[15,7]]", "root = [1] → [[1]]", "root = [] → []"],
    constraints: "0 ≤ number of nodes ≤ 2000; node values fit in a 32-bit int.",
    brute: "Compute the height, then for each depth d traverse the whole tree from the root collecting only the nodes at depth d. Every level rescans every node above it: O(n·h), which is O(n²) on a skewed tree.",
    optimized: "<b>BFS with a queue</b>: snapshot the queue size at the start of each round — those nodes, and only those, form the current level — then enqueue their children for the next round. In JavaScript keep a head index instead of <code>shift()</code> (see the language note); in Python use <code>deque.popleft()</code>.",
    complexity: "O(n) time; O(w) queue space where w is the widest level, plus O(n) for the output itself.",
    bruteCode: {
      js: [
        "function levelOrder(root) {",
        "  function height(node) {",
        "    if (!node) return 0;",
        "    return 1 + Math.max(",
        "      height(node.left),",
        "      height(node.right));",
        "  }",
        "  const out = [];",
        "  const h = height(root);",
        "  for (let d = 0; d < h; d++) {",
        "    const level = [];",
        "    (function collect(node, depth) {",
        "      if (!node) return;",
        "      if (depth === d) {",
        "        level.push(node.val);",
        "        return;",
        "      }",
        "      collect(node.left, depth + 1);",
        "      collect(node.right, depth + 1);",
        "    })(root, 0);",
        "    out.push(level);",
        "  }",
        "  return out;",
        "}",
      ],
      py: [
        "def level_order(root):",
        "    def height(node):",
        "        if not node:",
        "            return 0",
        "        return 1 + max(",
        "            height(node.left),",
        "            height(node.right))",
        "    out = []",
        "    for d in range(height(root)):",
        "        level = []",
        "        def collect(n, dep):",
        "            if not n:",
        "                return",
        "            if dep == d:",
        "                level.append(n.val)",
        "                return",
        "            collect(n.left, dep + 1)",
        "            collect(n.right, dep + 1)",
        "        collect(root, 0)",
        "        out.append(level)",
        "    return out",
      ],
    },
    optCode: {
      js: [
        "function levelOrder(root) {",
        "  if (!root) return [];",
        "  const out = [], q = [root];",
        "  let head = 0;",
        "  while (head < q.length) {",
        "    const size = q.length - head;",
        "    const level = [];",
        "    for (let i = 0; i < size; i++) {",
        "      const node = q[head++];",
        "      level.push(node.val);",
        "      if (node.left) q.push(node.left);",
        "      if (node.right) q.push(node.right);",
        "    }",
        "    out.push(level);",
        "  }",
        "  return out;",
        "}",
      ],
      py: [
        "from collections import deque",
        "",
        "def level_order(root):",
        "    if not root:",
        "        return []",
        "    out, q = [], deque([root])",
        "    while q:",
        "        level = []",
        "        for _ in range(len(q)):",
        "            node = q.popleft()",
        "            level.append(node.val)",
        "            if node.left:",
        "                q.append(node.left)",
        "            if node.right:",
        "                q.append(node.right)",
        "        out.append(level)",
        "    return out",
      ],
    },
   },
   {
    title: "Binary Tree Maximum Path Sum",
    diff: "Hard",
    statement: "A path in a binary tree is a sequence of nodes where each adjacent pair is connected by an edge; a node appears at most once, and the path need not pass through the root, but it must contain at least one node. Given the root, return the maximum sum of node values along any such path.",
    examples: ["root = [1,2,3] → 6", "root = [-10,9,20,null,null,15,7] → 42 (15→20→7)", "root = [-3] → -3"],
    constraints: "1 ≤ number of nodes ≤ 3·10⁴; -1000 ≤ node values ≤ 1000. Negative values are the whole difficulty: a subtree can be worth skipping.",
    brute: "At every node, recompute the best downward gain of each child with a separate recursive function and add both gains (floored at 0) to the node's value. Each gain call rewalks a subtree, so the total is O(n²) on a skewed tree.",
    optimized: "One <b>post-order pass, return one thing and track another</b> (the diameter pattern with values): the recursion returns the best downward path starting at the node — <code>val + max(0, leftGain, rightGain)</code>, choosing at most one child because a path cannot fork upward — while a global best records <code>val + max(0,leftGain) + max(0,rightGain)</code>, the best path whose highest node is here. Flooring gains at 0 is how negative subtrees get skipped; initializing best to -Infinity is how an all-negative tree still answers with its least-bad node.",
    complexity: "O(n) time, O(h) stack. Say explicitly why the returned gain takes one child but the tracked best takes both — that asymmetry is the problem.",
    bruteCode: {
      js: [
        "function maxPathSum(root) {",
        "  function gain(node) {",
        "    if (!node) return 0;",
        "    const l = gain(node.left);",
        "    const r = gain(node.right);",
        "    const best = Math.max(l, r, 0);",
        "    return node.val + best;",
        "  }",
        "  let best = -Infinity;",
        "  function walk(node) {",
        "    if (!node) return;",
        "    const gl = gain(node.left);",
        "    const gr = gain(node.right);",
        "    const through = node.val +",
        "      Math.max(0, gl) + Math.max(0, gr);",
        "    best = Math.max(best, through);",
        "    walk(node.left);",
        "    walk(node.right);",
        "  }",
        "  walk(root);",
        "  return best;",
        "}",
      ],
      py: [
        "def max_path_sum(root):",
        "    def gain(node):",
        "        if not node:",
        "            return 0",
        "        l = gain(node.left)",
        "        r = gain(node.right)",
        "        return node.val + max(l, r, 0)",
        "    best = float('-inf')",
        "    def walk(node):",
        "        nonlocal best",
        "        if not node:",
        "            return",
        "        gl = gain(node.left)",
        "        gr = gain(node.right)",
        "        through = node.val + \\",
        "            max(0, gl) + max(0, gr)",
        "        best = max(best, through)",
        "        walk(node.left)",
        "        walk(node.right)",
        "    walk(root)",
        "    return best",
      ],
    },
    optCode: {
      js: [
        "function maxPathSum(root) {",
        "  let best = -Infinity;",
        "  function gain(node) {",
        "    if (!node) return 0;",
        "    let l = gain(node.left);",
        "    let r = gain(node.right);",
        "    l = Math.max(0, l);",
        "    r = Math.max(0, r);",
        "    const through = node.val + l + r;",
        "    best = Math.max(best, through);",
        "    return node.val + Math.max(l, r);",
        "  }",
        "  gain(root);",
        "  return best;",
        "}",
      ],
      py: [
        "def max_path_sum(root):",
        "    best = float('-inf')",
        "    def gain(node):",
        "        nonlocal best",
        "        if not node:",
        "            return 0",
        "        l = max(0, gain(node.left))",
        "        r = max(0, gain(node.right))",
        "        through = node.val + l + r",
        "        best = max(best, through)",
        "        return node.val + max(l, r)",
        "    gain(root)",
        "    return best",
      ],
    },
   }
  ]},
 code:[
  'class TreeNode {',
  '  constructor(val) {',
  '    this.val = val;',
  '    this.left = null;',
  '    this.right = null;',
  '  }',
  '}',
  'function maxDepth(root) {',
  '  if (!root) return 0;',
  '  const l = maxDepth(root.left);',
  '  const r = maxDepth(root.right);',
  '  return 1 + Math.max(l, r);',
  '}'],
 codePy:[
  'class TreeNode:',
  '    def __init__(self, val=0):',
  '        self.val = val',
  '        self.left = None',
  '        self.right = None',
  '',
  'def max_depth(root):',
  '    if not root:',
  '        return 0',
  '    left = max_depth(root.left)',
  '    right = max_depth(root.right)',
  '    return 1 + max(left, right)'],
 build(inp){
  const fallback=[3,9,20,null,null,15,7];
  const toks=String(inp.tree||'').split(',').map(s=>s.trim()).filter(s=>s!=='');
  let level=toks.slice(0,15).map(s=>/^(null|none|#|_)$/i.test(s)?null:(isNaN(+s)?null:+s));
  if(!level.length||level[0]==null)level=fallback;
  const root=treeFromLevel(level);
  const steps=[],frames=[],done=new Set();
  let curNode=root,lastReturn=null,rootFrame=null;
  const fmtNode=n=>n?`node(${n.v})`:'null';
  const fmtVal=x=>x===undefined?'…':x===null?'—':String(x);
  const snap=(explain,line,linePy)=>{
    const top=frames[frames.length-1]||rootFrame;
    const parent=frames.length>1?frames[frames.length-2].node:null;
    steps.push({
      view:svgTree(root,{cur:curNode,done,
        frontier:new Set(frames.map(f=>f.node).filter(n=>n&&n!==curNode)),
        labels:curNode?new Map([[curNode,'node▼']]):null,
        hotEdge:parent&&curNode&&parent!==curNode?[parent,curNode]:null}),
      aux:stackHtml(frames.map(f=>f.node
        ?`maxDepth(${f.node.v}) · l=${fmtVal(f.l)} r=${fmtVal(f.r)}`
        :'maxDepth(null) → 0'),'call stack')
        +`<p class="aux-empty">last value returned: ${lastReturn==null?'—':lastReturn}</p>`,
      out:[],explain,line,linePy,lines:{js:line,py:linePy},
      vars:[['root',fmtNode(root)],
        ['node',top?fmtNode(top.node):fmtNode(root)],
        ['left (l)',top?fmtVal(top.l):'…'],
        ['right (r)',top?fmtVal(top.r):'…'],
        ['call depth',String(frames.length)],
        ['last returned',lastReturn==null?'—':String(lastReturn)]]});};
  snap(`Goal: the depth of this tree — nodes on the longest root-to-leaf path. One post-order recursion: each frame asks its children for their depths, then adds 1 for itself. Watch the call stack grow and shrink.`,7,6);
  const depth=node=>{
    const frame={node,l:undefined,r:undefined};
    frames.push(frame);
    if(node===root)rootFrame=frame;
    curNode=node||(frames.length>1?frames[frames.length-2].node:root);
    if(!node){
      lastReturn=0;
      snap(`maxDepth(null) hits the base case: an empty subtree has depth 0. Return 0 to the waiting caller — no deeper recursion.`,8,8);
      frames.pop();
      return 0;}
    snap(`maxDepth(node(${node.v})): node exists, so no early return. This frame now needs both children's depths before it can answer.`,8,7);
    snap(`Recurse left first: call maxDepth(${fmtNode(node.l)}). The frame for ${node.v} waits on the stack with l still unknown.`,9,9);
    frame.l=depth(node.l);
    curNode=node;
    snap(`Left subtree of ${node.v} returned ${frame.l}. Now recurse right: call maxDepth(${fmtNode(node.r)}).`,10,10);
    frame.r=depth(node.r);
    curNode=node;
    const ans=1+Math.max(frame.l,frame.r);
    lastReturn=ans;done.add(node);
    snap(`Both children answered: l=${frame.l}, r=${frame.r}. Depth through node(${node.v}) is 1 + max(${frame.l}, ${frame.r}) = ${ans}. Return ${ans} and pop this frame.`,11,11);
    frames.pop();
    return ans;};
  const answer=depth(root);
  curNode=root;
  snap(`The root frame returned ${answer} and the stack is empty: the longest root-to-leaf path has ${answer} node${answer===1?'':'s'}. Every node was visited once — O(n) time, O(h) stack.`,11,11);
  steps[steps.length-1].out=[answer];
  return steps;}};}

/* ---------- learn: learn-graphs.js ---------- */
ST.graphslearn={t:'Graphs — Learn It, Then Solve With It',tag:'Graphs · Teaching',
 body:`<p>A graph is nodes plus connections, and almost every graph problem comes down to a traversal: flood fill, shortest path, dependency order. Learn the representations and the three big traversals, then debug BFS line by line below.</p>`};
function graphsLearnModule(){return{
 langs:['js','py'],
 inputs:()=>[{id:'start',label:'Start node (A–F)',val:'A'},
             {id:'goal',label:'Goal node (A–F)',val:'F'}],
 auxTitle:'Queue (front first) + distances',
 teach:{
  concept:`
   <p><b>What is a graph?</b> A set of <b>nodes</b> (vertices) joined by <b>edges</b>. Edges may be <b>undirected</b> (a road both ways) or <b>directed</b> (a one-way street, drawn with an arrowhead), and may carry a <b>weight</b> (distance, cost, time). Trees are just graphs with no cycles and one root; general graphs can loop back on themselves, which is why every traversal needs a <b>visited</b> record — forget it and you circle forever.</p>
   ${svgGraph(GRAPH,{cur:'A',frontier:new Set(['B','C']),sub:{A:'dist 0'}})}
   <p><b>What it looks like:</b> the weighted graph above, stored as an <b>adjacency list</b> — each node maps to its neighbors: <code>A: [B, C]</code>, <code>B: [A, C, D]</code>, and so on. That is the representation to reach for in interviews: O(V+E) space and neighbors in O(degree). The alternative, an <b>adjacency matrix</b>, costs O(V²) space but answers "is there an edge u→v?" in O(1). A grid is a graph too: each cell is a node, its up/down/left/right cells are the edges.</p>
   <div class="teach-table-wrap"><table class="aux-t">
    <tr><th>Algorithm</th><th>Tool</th><th>Cost</th><th>Answers</th></tr>
    <tr><td>BFS</td><td>queue</td><td>O(V+E)</td><td>shortest path, unweighted (fewest edges)</td></tr>
    <tr><td>DFS</td><td>stack / recursion</td><td>O(V+E)</td><td>connectivity, components, cycles, flood fill</td></tr>
    <tr><td>Dijkstra</td><td>min-heap priority queue</td><td>O(E log V)</td><td>shortest path, non-negative weights</td></tr>
    <tr><td>topological sort (Kahn)</td><td>queue of indegree-0 nodes</td><td>O(V+E)</td><td>dependency order in a DAG; leftovers ⇒ cycle</td></tr>
    <tr><td>union-find</td><td>parent pointers</td><td>≈O(α) per op</td><td>dynamic connectivity, counting components</td></tr></table></div>
   <p><b>Recognize it — trigger phrase, concrete wording, then the move:</b></p>
   <ul>
    <li><b>BFS (unweighted shortest path) — trigger: "fewest steps", "minimum moves", "shortest path" where every edge costs the same.</b> Problem-style wording: <i>"Return the minimum number of moves to transform beginWord into endWord, changing one letter at a time."</i> <b>Move:</b> BFS with a queue and a distance/parent map, because BFS expands in rings of distance, so the first time it discovers a node is via a shortest route. That is the stepped run below.</li>
    <li><b>DFS (connectivity / reachability / cycles) — trigger: "is there a path", "connected components", "does it contain a cycle".</b> Problem-style wording: <i>"Given n nodes and undirected edges, return true if a path exists from source to destination."</i> <b>Move:</b> DFS (recursion or explicit stack) with a visited set, plunging down one route at a time; you only need existence or membership, not distance, so depth-first is enough.</li>
    <li><b>Islands / grid flood fill — trigger: "number of islands", "regions", "flood fill", "enclosed areas" on a grid.</b> Problem-style wording: <i>"Count the islands in a grid of '1' (land) and '0' (water), connected horizontally or vertically."</i> <b>Move:</b> treat each cell as a node with up to four neighbors, scan for unvisited land, and flood fill (DFS/BFS) from it; each fresh flood-fill launch is exactly one new island.</li>
    <li><b>Multi-source BFS — trigger: "rotting oranges", "nearest 0", "distance to the closest gate" with many starting points.</b> Problem-style wording: <i>"Return the minutes until all oranges rot, where rotten oranges infect neighbors each minute."</i> <b>Move:</b> enqueue <i>all</i> sources at distance 0 before starting BFS, because the rings then spread from every source simultaneously and each cell's distance is to its nearest source.</li>
    <li><b>Dijkstra (weighted shortest path) — trigger: "cheapest route", "minimum cost/time" where edges have differing non-negative weights.</b> Problem-style wording: <i>"Given travel times [u, v, w], how long until every node receives the signal from k?"</i> <b>Move:</b> BFS with the queue replaced by a min-heap ordered by distance-so-far, relaxing edges as nodes are popped; plain BFS is wrong here because a route with more edges can cost less. Negative weights break Dijkstra (Bellman-Ford territory).</li>
    <li><b>Topological sort — trigger: "prerequisites", "build order", "dependencies", "alien dictionary order".</b> Problem-style wording: <i>"Each pair [a, b] means b must be taken before a; can you finish all courses?"</i> <b>Move:</b> build the directed graph b&rarr;a and run Kahn's algorithm — repeatedly take an indegree-0 node and decrement its neighbors; nodes left over at the end are trapped in a cycle, so no valid order exists.</li>
    <li><b>Union-find — trigger: "as edges arrive", "redundant connection", "are these two in the same group" asked repeatedly.</b> Problem-style wording: <i>"Return the edge that, when added, creates a cycle in what was a tree."</i> <b>Move:</b> maintain parent pointers with path compression and union the endpoints of each edge; if both endpoints already share a root, that edge closes a cycle — no traversal per query needed.</li>
    <li><b>Bipartite coloring — trigger: "possible bipartition", "split into two groups so rivals are apart", "is the graph bipartite".</b> Problem-style wording: <i>"Can the people be split into two groups so that no disliked pair is in the same group?"</i> <b>Move:</b> BFS/DFS assigning alternating colors 0/1 to neighbors; an edge joining two nodes of the same color proves it impossible.</li>
   </ul>
   <p><b>The visited rule:</b> mark a node visited when you <i>discover</i> it (enqueue/push), not when you process it. Marking late lets the same node enter the queue many times through different neighbors — correct answers, wasted work, and on dense graphs a blow-up. In the stepped BFS, <code>dist</code> doubles as the visited set: a node is in <code>dist</code> exactly when it has been discovered.</p>`,
  langNote:`<b>Both languages model a graph the same way:</b> an adjacency list in a hash map — a Python <code>dict</code> of lists (or <code>collections.defaultdict(list)</code> so missing keys create themselves) and a JavaScript object or <code>Map</code> of arrays. Neither has a built-in graph type. For <b>BFS</b>, Python's <code>collections.deque</code> gives O(1) <code>popleft()</code>; a JavaScript array's <code>shift()</code> is O(n) per call, so the JS tab below keeps a <code>head</code> index into the queue array instead — same FIFO behavior, no re-indexing. For <b>Dijkstra</b> the gap widens: Python's <code>heapq</code> is a ready-made priority queue (push <code>(dist, node)</code> tuples), while <b>JavaScript has no built-in heap</b> — you hand-write a small heap class (see the Heap teaching module) or, on small graphs only, repeatedly sort an array, which costs O(V log V) per extraction instead of O(log V).`,
  problems: [
   {
    title: "Find if Path Exists in Graph",
    diff: "Easy",
    statement: "There are n nodes labeled 0 to n-1 and a list of undirected edges. Given a source and a destination, return true if a path exists from source to destination, otherwise false.",
    examples: ["n = 3, edges = [[0,1],[1,2],[2,0]], source = 0, destination = 2 → true", "n = 6, edges = [[0,1],[0,2],[3,5],[5,4],[4,3]], source = 0, destination = 5 → false"],
    constraints: "1 ≤ n ≤ 2·10⁵; 0 ≤ edges.length ≤ 2·10⁵; no self-loops; source and destination are valid labels.",
    brute: "Enumerate every simple path from the source with backtracking — a visited set per path, removed on the way back — and stop if any path reaches the destination. Correct, but it re-explores the same nodes through countless route combinations: exponential in the worst case.",
    optimized: "Build the adjacency list once, then <b>DFS or BFS with one global visited set</b>: a node only needs to be reached once to prove everything reachable through it is reachable. Mark nodes when discovered, not when processed.",
    complexity: "O(V+E) time and space. This is the connectivity baseline every other graph problem builds on; reachability needs no distances, so DFS and BFS are interchangeable here.",
    bruteCode: {
      js: [
        "function validPath(n, edges, s, t) {",
        "  const adj = Array.from(",
        "    { length: n }, () => []);",
        "  for (const [u, v] of edges) {",
        "    adj[u].push(v);",
        "    adj[v].push(u);",
        "  }",
        "  function dfs(u, seen) {",
        "    if (u === t) return true;",
        "    seen.add(u);",
        "    for (const v of adj[u]) {",
        "      if (!seen.has(v) &&",
        "          dfs(v, seen)) return true;",
        "    }",
        "    seen.delete(u);",
        "    return false;",
        "  }",
        "  return dfs(s, new Set());",
        "}",
      ],
      py: [
        "def valid_path(n, edges, s, t):",
        "    adj = [[] for _ in range(n)]",
        "    for u, v in edges:",
        "        adj[u].append(v)",
        "        adj[v].append(u)",
        "    def dfs(u, seen):",
        "        if u == t:",
        "            return True",
        "        seen.add(u)",
        "        for v in adj[u]:",
        "            if v not in seen:",
        "                if dfs(v, seen):",
        "                    return True",
        "        seen.remove(u)",
        "        return False",
        "    return dfs(s, set())",
      ],
    },
    optCode: {
      js: [
        "function validPath(n, edges, s, t) {",
        "  const adj = Array.from(",
        "    { length: n }, () => []);",
        "  for (const [u, v] of edges) {",
        "    adj[u].push(v);",
        "    adj[v].push(u);",
        "  }",
        "  const seen = new Set([s]);",
        "  const q = [s];",
        "  let head = 0;",
        "  while (head < q.length) {",
        "    const u = q[head++];",
        "    if (u === t) return true;",
        "    for (const v of adj[u]) {",
        "      if (seen.has(v)) continue;",
        "      seen.add(v);",
        "      q.push(v);",
        "    }",
        "  }",
        "  return false;",
        "}",
      ],
      py: [
        "def valid_path(n, edges, s, t):",
        "    adj = [[] for _ in range(n)]",
        "    for u, v in edges:",
        "        adj[u].append(v)",
        "        adj[v].append(u)",
        "    seen, stack = {s}, [s]",
        "    while stack:",
        "        u = stack.pop()",
        "        if u == t:",
        "            return True",
        "        for v in adj[u]:",
        "            if v not in seen:",
        "                seen.add(v)",
        "                stack.append(v)",
        "    return False",
      ],
    },
   },
   {
    title: "Shortest Path in an Unweighted Graph (BFS)",
    diff: "Medium · stepped below",
    statement: "Given an undirected, unweighted graph as an adjacency list, a start node, and a goal node, return one shortest path from start to goal as a list of nodes (fewest edges), or an empty list if the goal is unreachable.",
    examples: ["graph A:[B,C] B:[A,C,D] C:[A,B,D,E] D:[B,C,E,F] E:[C,D,F] F:[D,E], start A, goal F → [A, B, D, F] (3 edges)", "same graph, start A, goal E → [A, C, E] (2 edges)", "start A, goal A → [A] (0 edges)"],
    constraints: "Nodes are labeled A–F in the demo graph (edge weights shown in the concept diagram are ignored here — every edge costs 1); in general 1 ≤ V, and the adjacency list may contain cycles and disconnected nodes.",
    brute: "DFS enumerating every simple path from start to goal and keeping the shortest: exponential in the worst case, because it re-explores the same nodes through countless route combinations.",
    optimized: "<b>BFS with a queue, a dist map, and a parent map.</b> Discover neighbors ring by ring; the first discovery of a node is via a shortest route, so record its parent then and never revisit it. When the goal is dequeued, walk parents backward and reverse. That is the run stepped below.",
    complexity: "O(V+E) time and space. If edges had differing positive costs, BFS would be wrong — that is Dijkstra with a min-heap, O(E log V).",
    bruteCode: {
      js: [
        "function shortestPath(adj, s, goal) {",
        "  let best = null;",
        "  function dfs(u, path, seen) {",
        "    if (u === goal) {",
        "      if (!best ||",
        "          path.length < best.length)",
        "        best = [...path];",
        "      return;",
        "    }",
        "    if (best &&",
        "        path.length >= best.length)",
        "      return;",
        "    for (const v of adj[u]) {",
        "      if (seen.has(v)) continue;",
        "      seen.add(v);",
        "      path.push(v);",
        "      dfs(v, path, seen);",
        "      path.pop();",
        "      seen.delete(v);",
        "    }",
        "  }",
        "  dfs(s, [s], new Set([s]));",
        "  return best || [];",
        "}",
      ],
      py: [
        "def shortest_path(adj, s, goal):",
        "    best = None",
        "    def dfs(u, path, seen):",
        "        nonlocal best",
        "        if u == goal:",
        "            if best is None or \\",
        "                len(path) < len(best):",
        "                best = list(path)",
        "            return",
        "        if best and len(path) >= \\",
        "                len(best):",
        "            return",
        "        for v in adj[u]:",
        "            if v in seen:",
        "                continue",
        "            seen.add(v)",
        "            path.append(v)",
        "            dfs(v, path, seen)",
        "            path.pop()",
        "            seen.remove(v)",
        "    dfs(s, [s], {s})",
        "    return best or []",
      ],
    },
    optCode: {
      js: [
        "function shortestPath(adj, s, goal) {",
        "  const dist = { [s]: 0 };",
        "  const parent = { [s]: null };",
        "  const queue = [s];",
        "  let head = 0;",
        "  while (head < queue.length) {",
        "    const u = queue[head++];",
        "    if (u === goal) break;",
        "    for (const v of adj[u]) {",
        "      if (v in dist) continue;",
        "      dist[v] = dist[u] + 1;",
        "      parent[v] = u;",
        "      queue.push(v);",
        "    }",
        "  }",
        "  if (!(goal in dist)) return [];",
        "  const path = [];",
        "  let cur = goal;",
        "  while (cur !== null) {",
        "    path.push(cur);",
        "    cur = parent[cur];",
        "  }",
        "  return path.reverse();",
        "}",
      ],
      py: [
        "from collections import deque",
        "",
        "def shortest_path(adj, s, goal):",
        "    dist = {s: 0}",
        "    parent = {s: None}",
        "    queue = deque([s])",
        "    while queue:",
        "        u = queue.popleft()",
        "        if u == goal:",
        "            break",
        "        for v in adj[u]:",
        "            if v in dist:",
        "                continue",
        "            dist[v] = dist[u] + 1",
        "            parent[v] = u",
        "            queue.append(v)",
        "    if goal not in dist:",
        "        return []",
        "    path = []",
        "    cur = goal",
        "    while cur is not None:",
        "        path.append(cur)",
        "        cur = parent[cur]",
        "    return path[::-1]",
      ],
    },
   },
   {
    title: "Number of Islands",
    diff: "Medium",
    statement: "Given a grid of characters where '1' is land and '0' is water, count the islands. An island is a maximal group of land cells connected horizontally or vertically (diagonals do not count).",
    examples: ["grid 11000 / 11000 / 00100 / 00011 → 3", "grid 11110 / 11010 / 11000 / 00000 → 1", "grid 000 / 000 → 0"],
    constraints: "1 ≤ rows, cols ≤ 300; each cell is '0' or '1'.",
    brute: "From <i>every</i> land cell, flood fill its whole island and collect the component as a set; identical sets collapse, and the number of distinct sets is the answer. Correct, but an island of size k gets flood-filled k times — O((rows·cols)²) in the worst case.",
    optimized: "Treat the grid as a graph and <b>flood fill once per island</b>: scan cells; each time you find unvisited land, increment the count and DFS/BFS through its four neighbors, marking every reached land cell visited. Each cell is processed once, and the number of flood-fill launches is the answer.",
    complexity: "O(rows·cols) time; O(rows·cols) worst-case visited/stack space. Sinking visited land to '0' in place avoids the visited set if mutating the input is allowed — ask first.",
    bruteCode: {
      js: [
        "function numIslands(grid) {",
        "  const rows = grid.length;",
        "  const cols = grid[0].length;",
        "  const islands = new Set();",
        "  function flood(r, c, cells) {",
        "    const key = r * cols + c;",
        "    if (r < 0 || r >= rows) return;",
        "    if (c < 0 || c >= cols) return;",
        "    if (grid[r][c] !== '1') return;",
        "    if (cells.has(key)) return;",
        "    cells.add(key);",
        "    flood(r + 1, c, cells);",
        "    flood(r - 1, c, cells);",
        "    flood(r, c + 1, cells);",
        "    flood(r, c - 1, cells);",
        "  }",
        "  for (let r = 0; r < rows; r++)",
        "    for (let c = 0; c < cols; c++) {",
        "      if (grid[r][c] !== '1') continue;",
        "      const cells = new Set();",
        "      flood(r, c, cells);",
        "      const key = [...cells]",
        "        .sort((a, b) => a - b).join(',');",
        "      islands.add(key);",
        "    }",
        "  return islands.size;",
        "}",
      ],
      py: [
        "def num_islands(grid):",
        "    rows, cols = len(grid), len(grid[0])",
        "    islands = set()",
        "    def flood(r, c, cells):",
        "        if not (0 <= r < rows):",
        "            return",
        "        if not (0 <= c < cols):",
        "            return",
        "        if grid[r][c] != '1':",
        "            return",
        "        if (r, c) in cells:",
        "            return",
        "        cells.add((r, c))",
        "        flood(r + 1, c, cells)",
        "        flood(r - 1, c, cells)",
        "        flood(r, c + 1, cells)",
        "        flood(r, c - 1, cells)",
        "    for r in range(rows):",
        "        for c in range(cols):",
        "            if grid[r][c] != '1':",
        "                continue",
        "            cells = set()",
        "            flood(r, c, cells)",
        "            islands.add(frozenset(cells))",
        "    return len(islands)",
      ],
    },
    optCode: {
      js: [
        "function numIslands(grid) {",
        "  const rows = grid.length;",
        "  const cols = grid[0].length;",
        "  const seen = new Set();",
        "  let count = 0;",
        "  function flood(r, c) {",
        "    const key = r * cols + c;",
        "    if (r < 0 || r >= rows) return;",
        "    if (c < 0 || c >= cols) return;",
        "    if (grid[r][c] !== '1') return;",
        "    if (seen.has(key)) return;",
        "    seen.add(key);",
        "    flood(r + 1, c);",
        "    flood(r - 1, c);",
        "    flood(r, c + 1);",
        "    flood(r, c - 1);",
        "  }",
        "  for (let r = 0; r < rows; r++)",
        "    for (let c = 0; c < cols; c++) {",
        "      if (grid[r][c] !== '1') continue;",
        "      if (seen.has(r * cols + c))",
        "        continue;",
        "      count++;",
        "      flood(r, c);",
        "    }",
        "  return count;",
        "}",
      ],
      py: [
        "def num_islands(grid):",
        "    rows, cols = len(grid), len(grid[0])",
        "    seen = set()",
        "    count = 0",
        "    def flood(r, c):",
        "        if not (0 <= r < rows):",
        "            return",
        "        if not (0 <= c < cols):",
        "            return",
        "        if grid[r][c] != '1':",
        "            return",
        "        if (r, c) in seen:",
        "            return",
        "        seen.add((r, c))",
        "        flood(r + 1, c)",
        "        flood(r - 1, c)",
        "        flood(r, c + 1)",
        "        flood(r, c - 1)",
        "    for r in range(rows):",
        "        for c in range(cols):",
        "            if grid[r][c] != '1':",
        "                continue",
        "            if (r, c) in seen:",
        "                continue",
        "            count += 1",
        "            flood(r, c)",
        "    return count",
      ],
    },
   },
   {
    title: "Course Schedule (Topological Sort)",
    diff: "Medium",
    statement: "There are <code>numCourses</code> courses labeled 0 to numCourses−1. Each pair <code>[a, b]</code> in <code>prerequisites</code> means course b must be taken before course a. Return true if it is possible to finish all courses.",
    examples: ["numCourses = 2, prerequisites = [[1,0]] → true (take 0, then 1)", "numCourses = 2, prerequisites = [[1,0],[0,1]] → false (each waits on the other)"],
    constraints: "1 ≤ numCourses ≤ 2000; 0 ≤ prerequisites.length ≤ 5000; pairs are distinct.",
    brute: "Repeatedly scan all remaining courses looking for one whose prerequisites are all done, restarting the scan after each removal: O(V·(V+E)) and fiddly to get right.",
    optimized: "Build the directed graph b→a plus an <b>indegree</b> count per course, then run <b>Kahn's algorithm</b>: queue every indegree-0 course, pop one, decrement its neighbors, enqueue any that hit 0. If you pop all numCourses, an order exists; leftover courses are trapped in a cycle.",
    complexity: "O(V+E) time and space. The same pass can also output an actual valid order (Course Schedule II) — the pop sequence is one.",
    bruteCode: {
      js: [
        "function canFinish(n, pre) {",
        "  const done = new Set();",
        "  let progress = true;",
        "  while (progress) {",
        "    progress = false;",
        "    for (let c = 0; c < n; c++) {",
        "      if (done.has(c)) continue;",
        "      const reqs = pre",
        "        .filter(([a]) => a === c)",
        "        .map(([, b]) => b);",
        "      if (reqs.every(b => done.has(b))) {",
        "        done.add(c);",
        "        progress = true;",
        "      }",
        "    }",
        "  }",
        "  return done.size === n;",
        "}",
      ],
      py: [
        "def can_finish(n, pre):",
        "    done = set()",
        "    progress = True",
        "    while progress:",
        "        progress = False",
        "        for c in range(n):",
        "            if c in done:",
        "                continue",
        "            reqs = [b for a, b in pre",
        "                    if a == c]",
        "            ok = all(b in done",
        "                     for b in reqs)",
        "            if ok:",
        "                done.add(c)",
        "                progress = True",
        "    return len(done) == n",
      ],
    },
    optCode: {
      js: [
        "function canFinish(n, pre) {",
        "  const adj = Array.from(",
        "    { length: n }, () => []);",
        "  const indeg = Array(n).fill(0);",
        "  for (const [a, b] of pre) {",
        "    adj[b].push(a);",
        "    indeg[a]++;",
        "  }",
        "  const q = [];",
        "  for (let i = 0; i < n; i++)",
        "    if (indeg[i] === 0) q.push(i);",
        "  let head = 0, taken = 0;",
        "  while (head < q.length) {",
        "    const u = q[head++];",
        "    taken++;",
        "    for (const v of adj[u]) {",
        "      if (--indeg[v] === 0) q.push(v);",
        "    }",
        "  }",
        "  return taken === n;",
        "}",
      ],
      py: [
        "from collections import deque",
        "",
        "def can_finish(n, pre):",
        "    adj = [[] for _ in range(n)]",
        "    indeg = [0] * n",
        "    for a, b in pre:",
        "        adj[b].append(a)",
        "        indeg[a] += 1",
        "    q = deque(i for i in range(n)",
        "              if indeg[i] == 0)",
        "    taken = 0",
        "    while q:",
        "        u = q.popleft()",
        "        taken += 1",
        "        for v in adj[u]:",
        "            indeg[v] -= 1",
        "            if indeg[v] == 0:",
        "                q.append(v)",
        "    return taken == n",
      ],
    },
   },
   {
    title: "Network Delay Time (Dijkstra)",
    diff: "Medium",
    statement: "A signal is sent from node k in a directed network of n nodes labeled 1 to n. Each entry <code>[u, v, w]</code> in <code>times</code> means a signal travels from u to v taking w time. Return how long until every node receives the signal, or -1 if some node never does.",
    examples: ["times = [[2,1,1],[2,3,1],[3,4,1]], n = 4, k = 2 → 2", "times = [[1,2,1]], n = 2, k = 1 → 1", "times = [[1,2,1]], n = 2, k = 2 → -1"],
    constraints: "1 ≤ k ≤ n ≤ 100; 1 ≤ times.length ≤ 6000; 0 ≤ w ≤ 100; edges are directed and weights non-negative.",
    brute: "<b>Bellman-Ford</b>: relax every edge — if going through u beats the known distance to v, update it — and repeat n-1 times, because a shortest path uses at most n-1 edges. Correct even with negative weights, but O(V·E) and it keeps re-examining edges that settled long ago.",
    optimized: "<b>Dijkstra</b>: a min-heap of (distance, node) always settles the closest unsettled node next — with non-negative weights that distance can never improve, so relax its outgoing edges once and move on. The answer is the largest settled distance. Python gets <code>heapq</code>; JavaScript has no built-in heap, so the JS tab hand-writes a small binary heap (push/pop with bubble-up/sift-down).",
    complexity: "O(E log V) time, O(V+E) space. State the non-negative-weight requirement out loud: with a negative edge, a settled node could later improve and Dijkstra silently returns wrong answers.",
    bruteCode: {
      js: [
        "function networkDelay(times, n, k) {",
        "  const dist = Array(n + 1)",
        "    .fill(Infinity);",
        "  dist[k] = 0;",
        "  for (let i = 0; i < n - 1; i++) {",
        "    let changed = false;",
        "    for (const [u, v, w] of times) {",
        "      if (dist[u] + w < dist[v]) {",
        "        dist[v] = dist[u] + w;",
        "        changed = true;",
        "      }",
        "    }",
        "    if (!changed) break;",
        "  }",
        "  const rest = dist.slice(1);",
        "  const ans = Math.max(...rest);",
        "  return ans === Infinity ? -1 : ans;",
        "}",
      ],
      py: [
        "def network_delay(times, n, k):",
        "    dist = [float('inf')] * (n + 1)",
        "    dist[k] = 0",
        "    for _ in range(n - 1):",
        "        changed = False",
        "        for u, v, w in times:",
        "            if dist[u] + w < dist[v]:",
        "                dist[v] = dist[u] + w",
        "                changed = True",
        "        if not changed:",
        "            break",
        "    ans = max(dist[1:])",
        "    if ans == float('inf'):",
        "        return -1",
        "    return ans",
      ],
    },
    optCode: {
      js: [
        "function networkDelay(times, n, k) {",
        "  const adj = Array.from(",
        "    { length: n + 1 }, () => []);",
        "  for (const [u, v, w] of times)",
        "    adj[u].push([v, w]);",
        "  const dist = Array(n + 1)",
        "    .fill(Infinity);",
        "  dist[k] = 0;",
        "  const pq = [[0, k]];",
        "  function push(item) {",
        "    pq.push(item);",
        "    let i = pq.length - 1;",
        "    while (i > 0) {",
        "      const p = (i - 1) >> 1;",
        "      if (pq[p][0] <= pq[i][0]) break;",
        "      [pq[p], pq[i]] = [pq[i], pq[p]];",
        "      i = p;",
        "    }",
        "  }",
        "  function pop() {",
        "    const top = pq[0];",
        "    const last = pq.pop();",
        "    if (pq.length) {",
        "      pq[0] = last;",
        "      let i = 0;",
        "      for (;;) {",
        "        let m = i;",
        "        const l = 2 * i + 1;",
        "        const r = l + 1;",
        "        if (l < pq.length &&",
        "            pq[l][0] < pq[m][0]) m = l;",
        "        if (r < pq.length &&",
        "            pq[r][0] < pq[m][0]) m = r;",
        "        if (m === i) break;",
        "        [pq[m], pq[i]] = [pq[i], pq[m]];",
        "        i = m;",
        "      }",
        "    }",
        "    return top;",
        "  }",
        "  while (pq.length) {",
        "    const [d, u] = pop();",
        "    if (d !== dist[u]) continue;",
        "    for (const [v, w] of adj[u]) {",
        "      if (d + w < dist[v]) {",
        "        dist[v] = d + w;",
        "        push([dist[v], v]);",
        "      }",
        "    }",
        "  }",
        "  const rest = dist.slice(1);",
        "  const ans = Math.max(...rest);",
        "  return ans === Infinity ? -1 : ans;",
        "}",
      ],
      py: [
        "import heapq",
        "",
        "def network_delay(times, n, k):",
        "    adj = [[] for _ in range(n + 1)]",
        "    for u, v, w in times:",
        "        adj[u].append((v, w))",
        "    dist = [float('inf')] * (n + 1)",
        "    dist[k] = 0",
        "    pq = [(0, k)]",
        "    while pq:",
        "        d, u = heapq.heappop(pq)",
        "        if d != dist[u]:",
        "            continue",
        "        for v, w in adj[u]:",
        "            if d + w < dist[v]:",
        "                dist[v] = d + w",
        "                heapq.heappush(pq,",
        "                    (dist[v], v))",
        "    ans = max(dist[1:])",
        "    if ans == float('inf'):",
        "        return -1",
        "    return ans",
      ],
    },
   },
   {
    title: "Redundant Connection (Union-Find)",
    diff: "Medium",
    statement: "A tree on n nodes (labeled 1 to n) has one extra undirected edge added, so the edge list has n edges and contains exactly one cycle. Return the edge that can be removed to restore a tree; if several answers exist, return the one that appears last in the input.",
    examples: ["edges = [[1,2],[1,3],[2,3]] → [2,3]", "edges = [[1,2],[2,3],[3,4],[1,4],[1,5]] → [1,4]"],
    constraints: "n = edges.length; 3 ≤ n ≤ 1000; each edge connects two distinct nodes in 1..n; no repeated edges.",
    brute: "Add edges one at a time, and before adding each edge run a DFS to check whether its endpoints are already connected through earlier edges. The first edge whose endpoints are already linked closes the cycle. Correct, but every check rewalks the graph: O(E·(V+E)).",
    optimized: "<b>Union-find</b>: each node points to a parent, <code>find</code> follows pointers to the component root (compressing the path as it goes), and processing an edge unions its endpoints. If both endpoints already share a root, this edge is the redundant one — connectivity queries become near-constant instead of a fresh traversal.",
    complexity: "Near O(E·α(V)) time, O(V) space. The incremental framing is the tell: edges arrive one by one and the question is always \"already connected?\" — that is union-find, not repeated DFS.",
    bruteCode: {
      js: [
        "function findRedundant(edges) {",
        "  const adj = new Map();",
        "  function linked(u, v, seen) {",
        "    if (u === v) return true;",
        "    seen.add(u);",
        "    for (const x of adj.get(u) || []) {",
        "      if (!seen.has(x) &&",
        "          linked(x, v, seen))",
        "        return true;",
        "    }",
        "    return false;",
        "  }",
        "  for (const [u, v] of edges) {",
        "    if (linked(u, v, new Set()))",
        "      return [u, v];",
        "    if (!adj.has(u)) adj.set(u, []);",
        "    if (!adj.has(v)) adj.set(v, []);",
        "    adj.get(u).push(v);",
        "    adj.get(v).push(u);",
        "  }",
        "  return [];",
        "}",
      ],
      py: [
        "def find_redundant(edges):",
        "    adj = {}",
        "    def linked(u, v, seen):",
        "        if u == v:",
        "            return True",
        "        seen.add(u)",
        "        for x in adj.get(u, []):",
        "            if x not in seen:",
        "                if linked(x, v, seen):",
        "                    return True",
        "        return False",
        "    for u, v in edges:",
        "        if linked(u, v, set()):",
        "            return [u, v]",
        "        adj.setdefault(u, []).append(v)",
        "        adj.setdefault(v, []).append(u)",
        "    return []",
      ],
    },
    optCode: {
      js: [
        "function findRedundant(edges) {",
        "  const parent = new Map();",
        "  function find(x) {",
        "    if (!parent.has(x))",
        "      parent.set(x, x);",
        "    if (parent.get(x) !== x)",
        "      parent.set(x,",
        "        find(parent.get(x)));",
        "    return parent.get(x);",
        "  }",
        "  for (const [u, v] of edges) {",
        "    const ru = find(u), rv = find(v);",
        "    if (ru === rv) return [u, v];",
        "    parent.set(ru, rv);",
        "  }",
        "  return [];",
        "}",
      ],
      py: [
        "def find_redundant(edges):",
        "    parent = {}",
        "    def find(x):",
        "        parent.setdefault(x, x)",
        "        if parent[x] != x:",
        "            parent[x] = find(parent[x])",
        "        return parent[x]",
        "    for u, v in edges:",
        "        ru, rv = find(u), find(v)",
        "        if ru == rv:",
        "            return [u, v]",
        "        parent[ru] = rv",
        "    return []",
      ],
    },
   },
   {
    title: "Word Ladder",
    diff: "Hard",
    statement: "A transformation sequence from beginWord to endWord is a chain of words where consecutive words differ by exactly one letter and every word after the first is in wordList. Return the number of words in the shortest such sequence, or 0 if none exists.",
    examples: ["beginWord = 'hit', endWord = 'cog', wordList = ['hot','dot','dog','lot','log','cog'] → 5 (hit→hot→dot→dog→cog)", "beginWord = 'hit', endWord = 'cog', wordList = ['hot','dot','dog','lot','log'] → 0 (cog is not in the list)"],
    constraints: "1 ≤ wordList.length ≤ 5000; all words have the same length, 1 to 10, lowercase letters; beginWord ≠ endWord; wordList words are distinct.",
    brute: "Build the whole graph up front: compare every pair of words letter by letter and connect pairs differing in exactly one position, then BFS. The BFS is optimal, but building the graph costs O(N²·L) pairwise comparisons — most pairs are nowhere near each other.",
    optimized: "BFS over words, generating neighbors on demand with <b>wildcard buckets</b>: index each word under patterns like <code>h*t</code>, <code>*ot</code>, <code>ho*</code>; two words are neighbors exactly when they share a bucket. Each word enters L buckets, so neighbor lookup touches only real candidates. BFS layering gives the shortest sequence length; checking endWord membership first is the cheap early exit.",
    complexity: "O(N·L²) time to build buckets (L patterns per word, each an L-length string) and O(N·L) space; BFS itself visits each word once. This is the unweighted-shortest-path pattern where the graph is implicit — generating neighbors smartly is the whole problem.",
    bruteCode: {
      js: [
        "function ladderLength(beg, end, list) {",
        "  const all = [beg, ...list];",
        "  const adj = all.map(() => []);",
        "  function near(a, b) {",
        "    let diff = 0;",
        "    for (let i = 0; i < a.length; i++)",
        "      if (a[i] !== b[i]) diff++;",
        "    return diff === 1;",
        "  }",
        "  for (let i = 0; i < all.length; i++)",
        "    for (let j = 0; j < all.length; j++)",
        "      if (near(all[i], all[j]))",
        "        adj[i].push(j);",
        "  const dist = Array(all.length)",
        "    .fill(-1);",
        "  dist[0] = 1;",
        "  const q = [0];",
        "  let head = 0;",
        "  while (head < q.length) {",
        "    const u = q[head++];",
        "    if (all[u] === end) return dist[u];",
        "    for (const v of adj[u]) {",
        "      if (dist[v] !== -1) continue;",
        "      dist[v] = dist[u] + 1;",
        "      q.push(v);",
        "    }",
        "  }",
        "  return 0;",
        "}",
      ],
      py: [
        "from collections import deque",
        "",
        "def ladder_length(beg, end, words):",
        "    all_w = [beg] + words",
        "    adj = [[] for _ in all_w]",
        "    def near(a, b):",
        "        diff = sum(x != y",
        "                   for x, y in zip(a, b))",
        "        return diff == 1",
        "    for i, a in enumerate(all_w):",
        "        for j, b in enumerate(all_w):",
        "            if near(a, b):",
        "                adj[i].append(j)",
        "    dist = [-1] * len(all_w)",
        "    dist[0] = 1",
        "    q = deque([0])",
        "    while q:",
        "        u = q.popleft()",
        "        if all_w[u] == end:",
        "            return dist[u]",
        "        for v in adj[u]:",
        "            if dist[v] == -1:",
        "                dist[v] = dist[u] + 1",
        "                q.append(v)",
        "    return 0",
      ],
    },
    optCode: {
      js: [
        "function ladderLength(beg, end, list) {",
        "  const words = new Set(list);",
        "  if (!words.has(end)) return 0;",
        "  const buckets = new Map();",
        "  for (const w of words) {",
        "    for (let i = 0; i < w.length; i++) {",
        "      const key = w.slice(0, i) + '*' +",
        "        w.slice(i + 1);",
        "      if (!buckets.has(key))",
        "        buckets.set(key, []);",
        "      buckets.get(key).push(w);",
        "    }",
        "  }",
        "  const seen = new Set([beg]);",
        "  const q = [[beg, 1]];",
        "  let head = 0;",
        "  while (head < q.length) {",
        "    const [w, d] = q[head++];",
        "    for (let i = 0; i < w.length; i++) {",
        "      const key = w.slice(0, i) + '*' +",
        "        w.slice(i + 1);",
        "      for (const nxt of",
        "          buckets.get(key) || []) {",
        "        if (nxt === end) return d + 1;",
        "        if (seen.has(nxt)) continue;",
        "        seen.add(nxt);",
        "        q.push([nxt, d + 1]);",
        "      }",
        "    }",
        "  }",
        "  return 0;",
        "}",
      ],
      py: [
        "from collections import deque",
        "from collections import defaultdict",
        "",
        "def ladder_length(beg, end, words):",
        "    words = set(words)",
        "    if end not in words:",
        "        return 0",
        "    buckets = defaultdict(list)",
        "    for w in words:",
        "        for i in range(len(w)):",
        "            key = w[:i] + '*' + w[i+1:]",
        "            buckets[key].append(w)",
        "    seen = {beg}",
        "    q = deque([(beg, 1)])",
        "    while q:",
        "        w, d = q.popleft()",
        "        for i in range(len(w)):",
        "            key = w[:i] + '*' + w[i+1:]",
        "            for nxt in buckets[key]:",
        "                if nxt == end:",
        "                    return d + 1",
        "                if nxt not in seen:",
        "                    seen.add(nxt)",
        "                    q.append((nxt,d+1))",
        "    return 0",
      ],
    },
   }
  ]},
 code:[
  'function shortestPath(adj, s, goal) {',
  '  const dist = { [s]: 0 };',
  '  const parent = { [s]: null };',
  '  const queue = [s];',
  '  let head = 0;',
  '  while (head < queue.length) {',
  '    const u = queue[head++];',
  '    if (u === goal) break;',
  '    for (const v of adj[u]) {',
  '      if (v in dist) continue;',
  '      dist[v] = dist[u] + 1;',
  '      parent[v] = u;',
  '      queue.push(v);',
  '    }',
  '  }',
  '  if (!(goal in dist)) return [];',
  '  const path = [];',
  '  let cur = goal;',
  '  while (cur !== null) {',
  '    path.push(cur);',
  '    cur = parent[cur];',
  '  }',
  '  return path.reverse();',
  '}'],
 codePy:[
  'from collections import deque',
  '',
  'def shortest_path(adj, s, goal):',
  '    dist = {s: 0}',
  '    parent = {s: None}',
  '    queue = deque([s])',
  '    while queue:',
  '        u = queue.popleft()',
  '        if u == goal:',
  '            break',
  '        for v in adj[u]:',
  '            if v in dist:',
  '                continue',
  '            dist[v] = dist[u] + 1',
  '            parent[v] = u',
  '            queue.append(v)',
  '    if goal not in dist:',
  '        return []',
  '    path = []',
  '    cur = goal',
  '    while cur is not None:',
  '        path.append(cur)',
  '        cur = parent[cur]',
  '    return path[::-1]'],
 build(inp){
  const start=GRAPH.nodes.includes(String(inp.start||'').trim().toUpperCase())
    ?String(inp.start).trim().toUpperCase():'A';
  const goal=GRAPH.nodes.includes(String(inp.goal||'').trim().toUpperCase())
    ?String(inp.goal).trim().toUpperCase():'F';
  const adjW=adjOf(GRAPH),adj={};
  GRAPH.nodes.forEach(n=>adj[n]=adjW[n].map(([v])=>v));
  const plain={nodes:GRAPH.nodes,edges:GRAPH.edges.map(([u,v])=>[u,v]),pos:GRAPH.pos};
  const steps=[],dist={},parent={},queue=[],done=new Set();
  let head=0,u=null,v=null,cur=null,path=[];
  const distStr=()=>GRAPH.nodes.filter(n=>n in dist).map(n=>`${n}:${dist[n]}`).join(' ')||'—';
  const parentStr=()=>GRAPH.nodes.filter(n=>n in parent)
    .map(n=>`${n}←${parent[n]==null?'null':parent[n]}`).join(' ')||'—';
  const snap=(explain,line,linePy)=>{
    const sub={};GRAPH.nodes.forEach(n=>{if(n in dist)sub[n]='d='+dist[n];});
    steps.push({
      view:svgGraph(plain,{cur:u,done,frontier:new Set(queue.slice(head)),sub,
        hotEdge:u&&v?[u,v]:null}),
      aux:queueHtml(queue.slice(head).map(n=>`${n} (d=${dist[n]})`))
        +tableHtml(['node','dist','parent'],GRAPH.nodes.map(n=>[
          {v:n},{v:n in dist?String(dist[n]):'—'},
          {v:n in parent?(parent[n]==null?'null':parent[n]):'—'}])),
      out:[],explain,line,linePy,lines:{js:line,py:linePy},
      vars:[['start',start],['goal',goal],
        ['u',u==null?'—':u],['v',v==null?'—':v],
        ['queue',fmtArr(queue.slice(head))],
        ['dist',distStr()],['parent',parentStr()],
        ['cur (path)',cur==null?'—':cur],['path',fmtArr(path)]]});};
  snap(`Goal: a shortest path (fewest edges) from ${start} to ${goal}. BFS expands in rings of distance, so first discovery means shortest route. Edge weights are ignored in this demo — every edge costs 1 hop.`,0,2);
  dist[start]=0;parent[start]=null;queue.push(start);
  snap(`Initialize: dist[${start}] = 0, parent[${start}] = null, queue = [${start}]. Being in dist means "discovered" — that map is also the visited set.`,3,5);
  while(head<queue.length){
    u=queue[head++];v=null;done.add(u);
    snap(`Dequeue u = ${u} (dist ${dist[u]}). The FIFO queue guarantees nodes leave in nondecreasing distance order — everything still queued is at distance ≥ ${dist[u]}.`,6,7);
    if(u===goal){
      snap(`u is the goal. Its distance ${dist[goal]} is final — BFS reached it by a shortest route, so stop expanding and reconstruct the path.`,7,9);
      break;}
    for(const nb of adj[u]){
      v=nb;
      if(v in dist){
        snap(`Neighbor v = ${v} is already in dist (d=${dist[v]}): it was discovered earlier via a route no longer than going through ${u}. Skip it — revisiting is how BFS stays O(V+E).`,9,11);
      }else{
        dist[v]=dist[u]+1;parent[v]=u;queue.push(v);
        snap(`Discover v = ${v} through ${u}: dist[${v}] = ${dist[u]} + 1 = ${dist[v]}, parent[${v}] = ${u}, enqueue ${v}. Marking it now, at discovery, keeps it out of the queue twice.`,12,15);
      }
    }
    v=null;
  }
  if(!(goal in dist)){
    snap(`The queue emptied and ${goal} was never discovered — no path from ${start} to ${goal} exists. Return an empty list.`,15,17);
    steps[steps.length-1].out=[];
    return steps;}
  path=[];cur=goal;
  snap(`Reconstruct: start at cur = ${goal} and follow parent pointers backward to ${start}. The path is built in reverse, then flipped at the end.`,17,19);
  while(cur!==null){
    path.push(cur);
    const prev=parent[cur];
    snap(`Push ${cur} onto path (now ${fmtArr(path)}), then cur = parent[${cur}] = ${prev==null?'null':prev}.${prev==null?' Null means we reached the start — loop ends.':''}`,20,22);
    cur=prev;}
  path.reverse();
  snap(`Reverse the path: ${path.join(' → ')} — ${dist[goal]} edge${dist[goal]===1?'':'s'}, and BFS guarantees no shorter route from ${start} to ${goal} exists.`,22,23);
  steps[steps.length-1].out=[...path];
  return steps;}};}

/* ---------- learn: learn-arrays.js ---------- */
ST.arrayslearn={t:'Arrays — Learn It, Then Solve With It',tag:'Arrays · Teaching module',
 body:`<p>An array is the simplest structure there is — and most interview patterns are just disciplined ways of walking one: two pointers, a sliding window, binary search, prefix sums. Learn the moves, recognize when each applies, then debug a sliding-window solution line by line below.</p>`};
function arraysLearnModule(){return{
 langs:['js','py'],
 inputs:()=>[{id:'s',label:'s (Longest Substring demo)',val:'abcabcbb'}],
 auxTitle:'seen: last index of each character',
 teach:{
  concept:`
   <p><b>What is an array?</b> A row of slots in contiguous memory, each reached by its <b>index</b> in O(1) — the address is just start + index × slot size. Strings behave like arrays of characters for most of these patterns. The trade: the size is fixed at the memory level (dynamic arrays over-allocate and copy when they grow), and inserting or deleting in the middle shifts everything after it.</p>
   ${arrHtml([2,7,11,15,20],{cur:2,win:new Set([1,2,3]),ptrs:{0:'l▼',4:'r▼'}})}
   <p><b>What it looks like:</b> indices 0..n−1 under the values above; <code>l</code> and <code>r</code> are just integer variables naming positions. Almost every array technique is a rule for how one or two such indices move, plus a small amount of bookkeeping (a hash map, a running sum) so each element is examined once.</p>
   <div class="teach-table-wrap"><table class="aux-t">
    <tr><th>Operation</th><th>Cost</th><th>Why</th></tr>
    <tr><td>access / update by index</td><td>O(1)</td><td>address arithmetic</td></tr>
    <tr><td>search by value (unsorted)</td><td>O(n)</td><td>must scan</td></tr>
    <tr><td>search by value (sorted)</td><td>O(log n)</td><td>binary search halves the range</td></tr>
    <tr><td>append at end (dynamic array)</td><td>amortized O(1)</td><td>occasional O(n) resize copy</td></tr>
    <tr><td>insert / delete at front or middle</td><td>O(n)</td><td>shift the tail</td></tr>
    <tr><td>copy / slice</td><td>O(k)</td><td>k elements copied</td></tr></table></div>
   <p><b>Recognize it — five patterns cover most array problems. Match the wording you are given, not just a slogan:</b></p>
   <ul>
    <li><b>Two pointers.</b><br><b>Trigger:</b> "sorted array" with "two / three numbers that sum to target", "palindrome", or "container that holds the most water".<br><b>Sounds like:</b> "Given a <b>sorted</b> array, return the two numbers that add up to target."<br><b>Why / move:</b> sorted order means one comparison rules out a whole end — sum too small, move <code>l</code> right; too big, move <code>r</code> left — so one O(n) pass replaces checking every pair. Same-direction variant: "move all zeroes to the end <b>in place</b>" → a slow write pointer trailing a fast read pointer.</li>
    <li><b>Sliding window.</b><br><b>Trigger:</b> "longest / shortest / maximum <b>subarray or substring</b>" plus a constraint — "without repeating characters", "at most k distinct", "sum at least target".<br><b>Sounds like:</b> "Return the length of the longest substring without repeating characters." (the stepped problem below)<br><b>Why / move:</b> "substring/subarray" means <b>contiguous</b>, and the constraint only breaks as the window grows, so expand <code>r</code> and shrink <code>l</code> until it holds again; each index enters and leaves once, O(n) total. Fixed-size version: "maximum sum of any <b>k consecutive</b> elements" → add the entering element, subtract the leaving one.</li>
    <li><b>Binary search.</b><br><b>Trigger:</b> "sorted" with "find the first / last position of target", or "minimum possible maximum", "smallest capacity / speed such that …".<br><b>Sounds like:</b> "Ship all packages within D days; return the <b>least ship capacity</b> that works."<br><b>Why / move:</b> feasibility is <b>monotonic</b> — if a capacity works, every larger one works too — so halve the answer range and test the middle, O(log n) checks instead of trying every value. Plain sorted search is the same halving applied to indices.</li>
    <li><b>Prefix sums.</b><br><b>Trigger:</b> "subarray sum equals k", "count the subarrays whose sum is …", or many "sum of the range l..r" queries on one array.<br><b>Sounds like:</b> "Return the <b>number of subarrays</b> whose sum equals k."<br><b>Why / move:</b> any subarray sum is a difference of two cumulative sums, sum(l..r) = P[r+1] − P[l], so the question becomes "have I seen prefix = current − k before?" — count earlier prefixes in a hash map, one pass; precomputed P also answers each range query in O(1).</li>
    <li><b>Hash map on the side.</b><br><b>Trigger:</b> an <b>unsorted</b> array with "two numbers that add up to target", "contains a duplicate", "first non-repeating", or "anagram / same frequencies".<br><b>Sounds like:</b> "Given an unsorted array, return the indices of the two numbers that add up to target."<br><b>Why / move:</b> the real question is membership — "have I already seen the complement target − x?" — and a map answers that in O(1) instead of rescanning, trading O(n) space for O(n) time; unsorted is exactly why two pointers cannot do this job.</li>
   </ul>
   <p><b>Sorting first is a move, not a surrender:</b> O(n log n) sorting buys two pointers and binary search. It costs you the original indices (store pairs if you need them) and fails when order itself is the point — subarrays and substrings must stay contiguous in the original order.</p>`,
  trick:{title:'Gauss sum and XOR cancel the missing number',
   body:`For <b>Missing Number</b> (one value absent from 0..n), you do not need a set. <b>Gauss sum:</b> 0+1+…+n = <b>n(n+1)/2</b> — pair smallest with largest (0+n, 1+(n−1), …; every pair sums to n). Subtract the actual array sum and the remainder is exactly the missing value: one pass, O(n) time, O(1) space, no hash set. <b>XOR version:</b> XOR every index 0..n together with every array value; since x XOR x = 0 and x XOR 0 = x, each present number cancels its twin and only the missing one survives. XOR also dodges any overflow worry in fixed-width languages. Same cancellation idea finds the single non-duplicated element when everything else appears twice.`},
  langNote:`<b>Python:</b> the built-in <code>list</code> is the dynamic array — <code>append</code>/<code>pop()</code> at the end are amortized O(1), <code>insert(0, x)</code> and <code>pop(0)</code> are O(n) shifts. Slicing <code>a[l:r]</code> <b>copies</b> (O(k) time and space) — handy, but slicing inside a loop quietly makes an O(n) algorithm O(n²); pass indices instead. <code>bisect</code> gives binary search on a sorted list (<code>bisect_left</code>/<code>insort</code>), and <code>collections.Counter</code> counts frequencies in one line for window/anagram problems. <code>sorted(a)</code> copies; <code>a.sort()</code> sorts in place, numerically for numbers. <b>JavaScript:</b> arrays are dynamic too (<code>push</code>/<code>pop</code> O(1) amortized, <code>shift</code>/<code>unshift</code> O(n)), and <code>slice</code> copies just like Python. The classic trap: <code>sort()</code> with no argument converts to strings and sorts <b>lexicographically</b> — <code>[10, 9, 80].sort()</code> gives <code>[10, 80, 9]</code> — so always pass a comparator, <code>sort((a, b) =&gt; a - b)</code>. Use <code>Map</code>/<code>Set</code> for last-seen indices and membership (as below); plain objects coerce keys to strings and inherit prototype keys.`,
  problems:[
   {title:'Missing Number',diff:'Easy',
    statement:'Given an array containing <code>n</code> distinct numbers taken from the range <code>0..n</code> (so exactly one value in that range is absent), return the missing number.',
    examples:['nums = [3,0,1] → 2','nums = [0,1] → 2','nums = [9,6,4,2,3,5,7,0,1] → 8'],
    constraints:'n = nums.length, 1 ≤ n ≤ 10⁴; all values distinct and within 0..n.',
    brute:'Sort and scan for the gap: O(n log n). Or pour values into a hash set and probe 0..n: O(n) time but O(n) space for a question that needs neither.',
    bruteCode:{js:[
     'function missing(nums) {',
     '  const seen = new Set(nums);',
     '  for (let i = 0; i <= nums.length; i++)',
     '    if (!seen.has(i)) return i;',
     '}'],
     py:[
     'def missing(nums):',
     '    seen = set(nums)',
     '    for i in range(len(nums) + 1):',
     '        if i not in seen:',
     '            return i']},
    optimized:'Use the arithmetic: the full range sums to <b>n(n+1)/2</b> (Gauss), so missing = that total minus the array sum. Or XOR all indices 0..n with all values and let pairs cancel. Both are one pass with O(1) space — see the neat-trick aside above for why each works.',
    optCode:{js:[
     'function missing(nums) {',
     '  const n = nums.length;',
     '  let sum = 0;',
     '  for (const x of nums) sum += x;',
     '  return n * (n + 1) / 2 - sum;',
     '}'],
     py:[
     'def missing(nums):',
     '    n = len(nums)',
     '    return n*(n+1)//2 - sum(nums)']},
    complexity:'O(n) time, O(1) space either way. Mention XOR if asked about overflow in fixed-width integer languages.'},
   {title:'Longest Substring Without Repeating Characters',diff:'Medium · stepped below',
    statement:'Given a string <code>s</code>, return the length of the longest <b>substring</b> (contiguous) that contains no repeated character.',
    examples:['s = "abcabcbb" → 3 ("abc")','s = "bbbbb" → 1 ("b")','s = "pwwkew" → 3 ("wke")'],
    constraints:'0 ≤ s.length ≤ 5×10⁴; characters may be letters, digits, symbols, spaces.',
    brute:'Check every substring and test it for duplicates with a set: O(n²) substrings, O(n) checking each — O(n³) naive, O(n²) if you extend each start until the first repeat.',
    bruteCode:{js:[
     'function longestUnique(s) {',
     '  let best = 0;',
     '  for (let i = 0; i < s.length; i++) {',
     '    const seen = new Set();',
     '    for (let j = i; j < s.length; j++) {',
     '      if (seen.has(s[j])) break;',
     '      seen.add(s[j]);',
     '      best = Math.max(best,',
     '        j - i + 1);',
     '    }',
     '  }',
     '  return best;',
     '}'],
     py:[
     'def longest_unique(s):',
     '    best = 0',
     '    for i in range(len(s)):',
     '        seen = set()',
     '        for j in range(i, len(s)):',
     '            if s[j] in seen:',
     '                break',
     '            seen.add(s[j])',
     '            best = max(best,',
     '                       j - i + 1)',
     '    return best']},
    optimized:'<b>Sliding window + last-seen map.</b> Grow the right edge one character at a time. Keep <code>seen[ch]</code> = the most recent index of each character. If the new character last appeared <i>inside</i> the current window, jump the left edge to just past that previous occurrence — the window is valid again in one move, never shrinking step by step. Track the widest window seen. This is the run stepped below; watch the stale-entry case, where a previous occurrence sits <i>before</i> the left edge and must be ignored.',
    optCode:{js:[
     'function longestUnique(s) {',
     '  const seen = new Map();',
     '  let l = 0, best = 0;',
     '  for (let r = 0; r < s.length; r++) {',
     '    const ch = s[r];',
     '    const prev = seen.get(ch);',
     '    if (prev !== undefined) {',
     '      if (prev >= l) l = prev + 1;',
     '    }',
     '    seen.set(ch, r);',
     '    best = Math.max(best,',
     '      r - l + 1);',
     '  }',
     '  return best;',
     '}'],
     py:[
     'def longest_unique(s):',
     '    seen = {}',
     '    l = 0',
     '    best = 0',
     '    for r, ch in enumerate(s):',
     '        prev = seen.get(ch)',
     '        if prev is not None:',
     '            if prev >= l:',
     '                l = prev + 1',
     '        seen[ch] = r',
     '        best = max(best, r - l + 1)',
     '    return best']},
    complexity:'O(n) time — each index is visited once and the left edge only moves forward. O(min(n, alphabet)) space for the map.'},
   {title:'Product of Array Except Self',diff:'Medium',
    statement:'Given an integer array <code>nums</code>, return an array <code>answer</code> where <code>answer[i]</code> is the product of every element except <code>nums[i]</code>. Solve it <b>without division</b>, in O(n) time.',
    examples:['nums = [1,2,3,4] → [24,12,8,6]','nums = [-1,1,0,-3,3] → [0,0,9,0,0]'],
    constraints:'2 ≤ nums.length ≤ 10⁵; products are guaranteed to fit in a 32-bit integer. Follow-up: O(1) extra space beyond the output.',
    brute:'For each i, multiply all other elements: O(n²). Or multiply everything and divide by nums[i]: O(n) but banned — and it breaks on zeroes, as the second example shows.',
    bruteCode:{js:[
     'function productExcept(a) {',
     '  const ans = [];',
     '  for (let i = 0; i < a.length; i++) {',
     '    let p = 1;',
     '    for (let j = 0; j < a.length; j++)',
     '      if (j !== i) p *= a[j];',
     '    ans.push(p);',
     '  }',
     '  return ans;',
     '}'],
     py:[
     'def product_except(a):',
     '    ans = []',
     '    for i in range(len(a)):',
     '        p = 1',
     '        for j in range(len(a)):',
     '            if j != i:',
     '                p *= a[j]',
     '        ans.append(p)',
     '    return ans']},
    optimized:'<b>Prefix and suffix products</b> — the prefix-sum pattern with multiplication. One left-to-right pass stores in <code>answer[i]</code> the product of everything before i; a right-to-left pass multiplies in the product of everything after i, tracked in a single running variable. No division, zeroes handled naturally.',
    optCode:{js:[
     'function productExcept(a) {',
     '  const ans = Array(a.length).fill(1);',
     '  let pre = 1;',
     '  for (let i = 0; i < a.length; i++) {',
     '    ans[i] = pre;',
     '    pre *= a[i];',
     '  }',
     '  let suf = 1;',
     '  for (let i = a.length-1; i >= 0; i--) {',
     '    ans[i] *= suf;',
     '    suf *= a[i];',
     '  }',
     '  return ans;',
     '}'],
     py:[
     'def product_except(a):',
     '    ans = [1] * len(a)',
     '    pre = 1',
     '    for i, x in enumerate(a):',
     '        ans[i] = pre',
     '        pre *= x',
     '    suf = 1',
     '    for i in range(len(a)-1, -1, -1):',
     '        ans[i] *= suf',
     '        suf *= a[i]',
     '    return ans']},
    complexity:'O(n) time, O(1) extra space beyond the output array. The transferable idea: "everything except i" = (aggregate before i) combined with (aggregate after i).'}]},
 code:[
  'function longestUnique(s) {',
  '  const seen = new Map();',
  '  let l = 0, best = 0;',
  '  for (let r = 0; r < s.length; r++) {',
  '    const ch = s[r];',
  '    const prev = seen.get(ch);',
  '    if (prev !== undefined) {',
  '      if (prev >= l) l = prev + 1;',
  '    }',
  '    seen.set(ch, r);',
  '    best = Math.max(best,',
  '      r - l + 1);',
  '  }',
  '  return best;',
  '}'],
 codePy:[
  'def longest_unique(s):',
  '    seen = {}',
  '    l = 0',
  '    best = 0',
  '    for r, ch in enumerate(s):',
  '        prev = seen.get(ch)',
  '        if prev is not None:',
  '            if prev >= l:',
  '                l = prev + 1',
  '        seen[ch] = r',
  '        best = max(best, r - l + 1)',
  '    return best'],
 build(inp){
  const s=String(inp.s||'').replace(/\s+/g,'').slice(0,12)||'abcabcbb';
  const chars=[...s],seen=new Map(),steps=[];
  let l=0,best=0,r=-1,ch='—',prev=null,bestL=0,bestR=-1;
  const seenStr=()=>seen.size?'{'+[...seen].map(([k,v])=>k+': '+v).join(', ')+'}':'{}';
  const vars=()=>[['s','"'+s+'"'],['l',String(l)],['r',r<0?'—':String(r)],
    ['ch',ch],['prev',prev==null?'—':String(prev)],['seen',seenStr()],
    ['window',r>=l&&r>=0?'"'+s.slice(l,r+1)+'"':'""'],['best',String(best)]];
  const snap=(explain,line,linePy,final)=>{const win=new Set(),done=new Set(),outSet=new Set(),ptrs={};
    if(final){for(let i=0;i<chars.length;i++)(i>=bestL&&i<=bestR?win:outSet).add(i);
      ptrs[bestL]='best▼';if(bestR!==bestL)ptrs[bestR]='best▼';}
    else{for(let i=0;i<l;i++)done.add(i);
      if(r>=0)for(let i=l;i<=r;i++)win.add(i);
      ptrs[l]=(l===r?'l/r▼':'l▼');if(r>=0&&r!==l)ptrs[r]='r▼';}
    steps.push({view:arrHtml(chars,{cur:final?undefined:(r>=0?r:undefined),win,done,out:outSet,ptrs}),
      aux:(seen.size?chips([...seen].map(([k,v])=>k+' → '+v)):'<p class="aux-empty">(empty)</p>')
        +'<p class="aux-empty">window s[l..r] = '+(r>=l&&r>=0?esc('"'+s.slice(l,r+1)+'"'):'""')+'</p>',
      out:[],explain,line,linePy,lines:{js:line,py:linePy},vars:vars()});};
  snap(`Goal: the longest substring of "${s}" with no repeated character. A sliding window s[l..r] stays valid at all times; seen remembers where each character last appeared.`,0,0);
  snap('Initialize: seen is empty, l = 0 (window starts at the first character), best = 0. The right edge r is about to sweep across once.',2,3);
  for(r=0;r<chars.length;r++){ch=chars[r];prev=null;
    snap(`r = ${r}, ch = '${ch}'. Try to extend the window to include s[${r}] = '${ch}'.`,4,4);
    prev=seen.has(ch)?seen.get(ch):null;
    snap(prev==null
      ?`prev = seen.get('${ch}') → no entry: '${ch}' has never appeared, so it cannot break the window.`
      :`prev = seen.get('${ch}') → ${prev}: '${ch}' last appeared at index ${prev}. Is that inside the current window [${l}..${r}]?`,5,5);
    if(prev==null){
      snap(`No previous '${ch}' — skip the shrink entirely. The window just grows.`,6,6);
    }else if(prev>=l){
      snap(`prev = ${prev} ≥ l = ${l}: the earlier '${ch}' is inside the window. Keeping both would repeat '${ch}', so the left edge must jump past index ${prev}.`,7,7);
      l=prev+1;
      snap(`l jumps to prev + 1 = ${l}. One move, no step-by-step shrinking — characters before ${l} are out, and the window s[${l}..${r}] = "${s.slice(l,r+1)}" has no repeats again.`,7,8);
    }else{
      snap(`prev = ${prev} < l = ${l}: that earlier '${ch}' is already left of the window — a stale entry. Ignore it; moving l backward would re-admit characters we already excluded.`,7,7);
    }
    seen.set(ch,r);
    snap(`Record seen['${ch}'] = ${r}, overwriting any older index. Future repeats only care about the most recent occurrence.`,9,9);
    const len=r-l+1;
    if(len>best){best=len;bestL=l;bestR=r;}
    snap(`Window s[${l}..${r}] = "${s.slice(l,r+1)}" has length ${len}. best = max(best, ${len}) = ${best}.`,10,10);
  }
  r=chars.length-1;ch='—';prev=null;
  snap(`Done. r swept the string once and l only ever moved forward, so this is O(n). The widest valid window was "${s.slice(bestL,bestR+1)}" — answer ${best}.`,13,11,true);
  steps[steps.length-1].out=[best];
  return steps;}};}

/* ---------- learn: learn-stackqueue.js ---------- */
ST.stacklearn={t:'Stack & Queue — Learn It, Then Solve With It',tag:'Stack & Queue · Teaching module',
 body:`<p>Two structures, one idea each: a stack serves the <b>most recent</b> arrival, a queue serves the <b>oldest</b>. That single choice — LIFO versus FIFO — decides everything from matching brackets to breadth-first search. Learn both, recognize the patterns, then debug a monotonic-stack solution below.</p>`};
function stackLearnModule(){return{
 langs:['js','py'],
 inputs:()=>[{id:'temps',label:'temps (Daily Temperatures demo)',val:'73,74,75,71,69,72,76,73'}],
 auxTitle:'Monotonic stack (waiting indices)',
 teach:{
  concept:`
   <p><b>What are they?</b> A <b>stack</b> is last-in, first-out (<b>LIFO</b>): you push onto the top and pop from the top, like a pile of plates — only the top is reachable. A <b>queue</b> is first-in, first-out (<b>FIFO</b>): enqueue at the back, dequeue from the front, like a line at a counter. Neither lets you reach into the middle; that restriction is the point, because it makes the order of processing predictable and the operations O(1).</p>
   <p class="sort-label">stack: push / pop at the top</p>
   ${stackHtml(['first in','second','last in — pops first'],'stack')}
   <p class="sort-label">queue: dequeue at the front, enqueue at the back</p>
   ${queueHtml(['first in — leaves first','second','last in'])}
   <div class="teach-table-wrap"><table class="aux-t">
    <tr><th>Operation</th><th>Stack</th><th>Queue</th></tr>
    <tr><td>add</td><td>push — O(1)</td><td>enqueue — O(1)</td></tr>
    <tr><td>remove</td><td>pop (top) — O(1)</td><td>dequeue (front) — O(1) with the right backing store</td></tr>
    <tr><td>peek</td><td>top — O(1)</td><td>front — O(1)</td></tr>
    <tr><td>search / reach the middle</td><td>O(n), by popping</td><td>O(n), by dequeuing</td></tr></table></div>
   <p><b>The backing store decides whether dequeue is really O(1).</b> An array serves a stack perfectly — push/pop at the end never shift anything. The same array makes a poor queue, because removing from the front shifts every remaining element. A real queue uses a linked list, a circular buffer, or a deque. (Language specifics are in the note below.)</p>
   <p><b>Recognize it — match the wording you are given, not just a slogan:</b></p>
   <ul>
    <li><b>Stack — matching / nesting.</b><br><b>Trigger:</b> "valid / correctly matched / properly nested" brackets, tags, or directory paths (".." goes up one level).<br><b>Sounds like:</b> "Given a string of <code>()[]{}</code>, return true if the brackets are closed in the correct order."<br><b>Why / move:</b> a closer must match the <b>most recent</b> unmatched opener — that is LIFO exactly — so push openers and, on a closer, require the top to be its partner.</li>
    <li><b>Monotonic stack — next greater / smaller.</b><br><b>Trigger:</b> "next greater element", "how many days until a warmer day", "for each element, the first one to its right that is larger / smaller", largest-rectangle and trapping-rain-water shapes.<br><b>Sounds like:</b> "For each day, return how many days you must wait for a <b>strictly warmer</b> temperature." (the stepped problem below)<br><b>Why / move:</b> keep waiting indices with values strictly decreasing bottom to top; a new larger element answers <b>every</b> smaller element waiting on the stack at once, and each index is pushed and popped at most once — O(n), not O(n²) rescanning.</li>
    <li><b>Stack — undo / evaluate / nest.</b><br><b>Trigger:</b> "undo the last operation", "evaluate this expression" (reverse Polish notation), "decode a nested string like 3[a2[c]]", or turning recursion into iteration (iterative DFS).<br><b>Sounds like:</b> "Evaluate the expression in reverse Polish notation: [\"2\",\"1\",\"+\",\"3\",\"*\"]."<br><b>Why / move:</b> each operator or closer applies to the <b>newest</b> unfinished pieces first, so push operands / partial results and pop them back in reverse order of arrival — the call stack itself works this way.</li>
    <li><b>Queue — arrival order / recent window.</b><br><b>Trigger:</b> "in the order they arrived", "number of calls in the last 3000 milliseconds", "first unique character in a stream".<br><b>Sounds like:</b> "Implement <code>ping(t)</code>: return how many pings occurred in the interval [t−3000, t]."<br><b>Why / move:</b> the <b>oldest</b> event expires first, so enqueue each arrival and dequeue from the front while it is too old — the queue size is the answer. Upgrade: "maximum in each window of size k" needs both ends, a monotonic <b>deque</b> of decreasing candidates whose front is the current maximum.</li>
    <li><b>Queue — BFS, shortest / level by level.</b><br><b>Trigger:</b> "shortest path / minimum steps / fewest moves" on an unweighted grid or graph, "level-order traversal", or spread wording like "every minute, each rotten orange rots its neighbors".<br><b>Sounds like:</b> "Return the minimum number of minutes until all oranges are rotten, or −1 if impossible."<br><b>Why / move:</b> FIFO processes everything at distance d before anything at distance d+1, so the first time BFS reaches a node is via a shortest path — enqueue neighbors level by level and count the levels.</li>
   </ul>
   <p><b>Stack or queue?</b> Ask what should be processed next: the newest unfinished thing (stack — depth-first, matching, undo) or the oldest waiting thing (queue — breadth-first, fairness, arrival order). Most problems announce it in those words.</p>`,
  langNote:`<b>Python:</b> a plain <code>list</code> is a fine stack — <code>append</code> and <code>pop()</code> at the end are amortized O(1). For a queue, use <code>collections.deque</code>: <code>append</code> + <code>popleft()</code> are both O(1). The trap is <code>list.pop(0)</code> as a dequeue — it shifts every remaining element, O(n) each time, silently turning BFS into O(n²). A deque also gives <code>appendleft</code>/<code>pop</code>, which is what monotonic-deque problems (sliding-window maximum) need. <b>JavaScript:</b> arrays are stacks out of the box — <code>push</code>/<code>pop</code> are O(1) amortized, and <code>stack.at(-1)</code> peeks the top. But there is <b>no built-in deque</b>, and <code>shift()</code> is O(n) for the same shifting reason. For a queue, either keep an <b>index pointer</b> into an array (advance a head index instead of shifting; compact occasionally), or build a small linked list with head/tail pointers. In interviews, saying "shift is O(n), so I will use a head index" is often the exact point being tested.`,
  problems:[
   {title:'Valid Parentheses',diff:'Easy',
    statement:'Given a string containing only <code>( ) [ ] { }</code>, decide whether the brackets are correctly matched and nested: every opener closed by the same type, in the right order.',
    examples:['s = "()[]{}" → true','s = "(]" → false','s = "([)]" → false'],
    constraints:'1 ≤ s.length ≤ 10⁴; only bracket characters.',
    brute:'Repeatedly delete adjacent matched pairs ("()", "[]", "{}") until nothing changes, then check for emptiness: correct, but each pass is O(n) and there can be O(n) passes — O(n²), with string rebuilding on top.',
    bruteCode:{js:[
     'function isValid(s) {',
     "  let prev = '';",
     '  while (s !== prev) {',
     '    prev = s;',
     "    s = s.replaceAll('()', '')",
     "      .replaceAll('[]', '')",
     "      .replaceAll('{}', '');",
     '  }',
     "  return s === '';",
     '}'],
     py:[
     'def is_valid(s):',
     '    prev = None',
     '    while s != prev:',
     '        prev = s',
     "        s = s.replace('()', '')",
     "        s = s.replace('[]', '')",
     "        s = s.replace('{}', '')",
     "    return s == ''"]},
    optimized:'One pass with a <b>stack of openers</b>. Push each opening bracket. On a closing bracket, the stack top must be its matching opener — pop it; anything else (wrong type, or empty stack) means invalid. At the end the stack must be empty, or some opener was never closed. The third example is the tell: "([)]" has equal counts of each type and still fails, because nesting order is a stack property, not a counting property.',
    optCode:{js:[
     'function isValid(s) {',
     "  const pair = {')': '(', ']': '[',",
     "    '}': '{'};",
     '  const stack = [];',
     '  for (const ch of s) {',
     '    if (pair[ch]) {',
     '      if (stack.pop() !== pair[ch])',
     '        return false;',
     '    } else {',
     '      stack.push(ch);',
     '    }',
     '  }',
     '  return stack.length === 0;',
     '}'],
     py:[
     'def is_valid(s):',
     "    pair = {')': '(', ']': '[',",
     "            '}': '{'}",
     '    stack = []',
     '    for ch in s:',
     '        if ch in pair:',
     '            if not stack:',
     '                return False',
     '            if stack.pop() != pair[ch]:',
     '                return False',
     '        else:',
     '            stack.append(ch)',
     '    return not stack']},
    complexity:'O(n) time, O(n) space worst case (all openers). Early exit on the first mismatch.'},
   {title:'Daily Temperatures',diff:'Medium · stepped below',
    statement:'Given an array <code>temps</code> of daily temperatures, return an array <code>answer</code> where <code>answer[i]</code> is how many days you must wait after day <code>i</code> for a <b>strictly warmer</b> day. If no warmer day ever comes, <code>answer[i]</code> is 0.',
    examples:['temps = [73,74,75,71,69,72,76,73] → [1,1,4,2,1,1,0,0]','temps = [30,40,50,60] → [1,1,1,0]','temps = [30,60,90] → [1,1,0]'],
    constraints:'1 ≤ temps.length ≤ 10⁵; 30 ≤ temps[i] ≤ 100.',
    brute:'For each day, scan forward until a warmer day appears: O(n²) worst case (a long cooling stretch rescans the same days again and again).',
    bruteCode:{js:[
     'function dailyTemps(t) {',
     '  const n = t.length;',
     '  const ans = Array(n).fill(0);',
     '  for (let i = 0; i < n; i++)',
     '    for (let j = i + 1; j < n; j++)',
     '      if (t[j] > t[i]) {',
     '        ans[i] = j - i;',
     '        break;',
     '      }',
     '  return ans;',
     '}'],
     py:[
     'def daily_temps(t):',
     '    ans = [0] * len(t)',
     '    for i in range(len(t)):',
     '        for j in range(i + 1, len(t)):',
     '            if t[j] > t[i]:',
     '                ans[i] = j - i',
     '                break',
     '    return ans']},
    optimized:'<b>Monotonic decreasing stack of indices.</b> Walk the days once. The stack holds days still waiting for a warmer day, with temperatures strictly decreasing from bottom to top. When today is warmer than the day on top, today is that day\'s answer — pop it and record the distance. Repeat while today beats the new top, then push today to wait its turn. Days left on the stack at the end never got a warmer day and keep the default 0. This is the run stepped below.',
    optCode:{js:[
     'function dailyTemps(t) {',
     '  const ans = Array(t.length)',
     '    .fill(0);',
     '  const stack = []; // indices',
     '  for (let i = 0; i < t.length; i++) {',
     '    while (stack.length &&',
     '        t[stack.at(-1)] < t[i]) {',
     '      const j = stack.pop();',
     '      ans[j] = i - j;',
     '    }',
     '    stack.push(i);',
     '  }',
     '  return ans;',
     '}'],
     py:[
     'def daily_temps(t):',
     '    ans = [0] * len(t)',
     '    stack = []  # indices',
     '    for i, temp in enumerate(t):',
     '        while (stack and',
     '                t[stack[-1]] < temp):',
     '            j = stack.pop()',
     '            ans[j] = i - j',
     '        stack.append(i)',
     '    return ans']},
    complexity:'O(n) time — each index is pushed once and popped at most once, so the inner while loop is O(n) total across the whole run, not O(n) per day. O(n) space for the stack and answer.'},
   {title:'Min Stack',diff:'Medium',
    statement:'Design a stack supporting <code>push</code>, <code>pop</code>, <code>top</code>, and <code>getMin</code> — retrieving the minimum element currently in the stack — each in <b>O(1)</b> time.',
    examples:['push(-2), push(0), push(-3) → getMin() = -3','then pop() → top() = 0 and getMin() = -2'],
    constraints:'Up to 3×10⁴ operations; pop/top/getMin are only called on a non-empty stack.',
    brute:'Keep one stack and scan it for the minimum on each getMin: O(n) per query. Or keep a separate sorted structure of values: O(log n) updates, and duplicates make removal fiddly.',
    bruteCode:{js:[
     'class MinStack {',
     '  constructor() { this.s = []; }',
     '  push(x) { this.s.push(x); }',
     '  pop() { this.s.pop(); }',
     '  top() { return this.s.at(-1); }',
     '  getMin() {',
     '    let m = this.s[0];',
     '    for (const x of this.s)',
     '      if (x < m) m = x;',
     '    return m;',
     '  }',
     '}'],
     py:[
     'class MinStack:',
     '    def __init__(self):',
     '        self.s = []',
     '    def push(self, x):',
     '        self.s.append(x)',
     '    def pop(self):',
     '        self.s.pop()',
     '    def top(self):',
     '        return self.s[-1]',
     '    def getMin(self):',
     '        return min(self.s)']},
    optimized:'Carry the minimum <b>alongside each element</b>: push pairs of (value, minimum of everything up to and including this element). The top pair\'s second component is always the current minimum, and popping automatically restores the previous minimum — no rescanning, because each level remembers the state when it was pushed. An auxiliary second stack holding running minima is the same idea split in two.',
    optCode:{js:[
     'class MinStack {',
     '  constructor() { this.s = []; }',
     '  push(x) {',
     '    const m = this.s.length',
     '      ? Math.min(x, this.getMin())',
     '      : x;',
     '    this.s.push([x, m]);',
     '  }',
     '  pop() { this.s.pop(); }',
     '  top() { return this.s.at(-1)[0]; }',
     '  getMin() {',
     '    return this.s.at(-1)[1];',
     '  }',
     '}'],
     py:[
     'class MinStack:',
     '    def __init__(self):',
     '        self.s = []',
     '    def push(self, x):',
     '        m = x',
     '        if self.s:',
     '            m = min(x, self.getMin())',
     '        self.s.append((x, m))',
     '    def pop(self):',
     '        self.s.pop()',
     '    def top(self):',
     '        return self.s[-1][0]',
     '    def getMin(self):',
     '        return self.s[-1][1]']},
    complexity:'O(1) for every operation, O(n) space. The general lesson: when a query asks about the whole stack, store the answer incrementally at each level.'}]},
 code:[
  'function dailyTemps(t) {',
  '  const ans = Array(t.length)',
  '    .fill(0);',
  '  const stack = []; // indices',
  '  for (let i = 0; i < t.length; i++) {',
  '    while (stack.length &&',
  '        t[stack.at(-1)] < t[i]) {',
  '      const j = stack.pop();',
  '      ans[j] = i - j;',
  '    }',
  '    stack.push(i);',
  '  }',
  '  return ans;',
  '}'],
 codePy:[
  'def daily_temps(t):',
  '    ans = [0] * len(t)',
  '    stack = []  # indices',
  '    for i, temp in enumerate(t):',
  '        while (stack and',
  '                t[stack[-1]] < temp):',
  '            j = stack.pop()',
  '            ans[j] = i - j',
  '        stack.append(i)',
  '    return ans'],
 build(inp){
  const t=parseNums(inp.temps,[73,74,75,71,69,72,76,73]).slice(0,10);
  const ans=Array(t.length).fill(0),stack=[],steps=[],answered=new Set();
  let i=-1,j=null;
  const stackStr=()=>'['+stack.join(', ')+']';
  const vars=()=>[['t',fmtArr(t)],['i',i<0?'—':String(i)],
    ['t[i]',i>=0&&i<t.length?String(t[i]):'—'],['stack (indices)',stackStr()],
    ['stack temps',fmtArr(stack.map(x=>t[x]))],
    ['j',j==null?'—':String(j)],['ans',fmtArr(ans)]];
  const snap=(explain,line,linePy,final)=>{const win=new Set(stack),ptrs={};
    if(!final&&i>=0&&i<t.length)ptrs[i]='i▼';
    steps.push({view:arrHtml(t,{cur:final?undefined:(i>=0&&i<t.length?i:undefined),
        win,done:new Set(answered),out:final?new Set(stack):new Set(),ptrs}),
      aux:(stack.length?stackHtml(stack.map(x=>x+': '+t[x]),'stack')
        :'<p class="aux-empty">(empty)</p>')
        +'<p class="aux-empty">ans so far</p>'+chips(ans),
      out:[],explain,line,linePy,lines:{js:line,py:linePy},vars:vars()});};
  snap(`Goal: for each day in ${fmtArr(t)}, how many days until a strictly warmer one? A stack will hold the indices of days still waiting, temperatures decreasing bottom to top.`,0,0);
  snap('Initialize ans to all zeroes — that is already the right answer for any day that never gets a warmer day — and start with an empty stack.',3,2);
  for(i=0;i<t.length;i++){j=null;
    snap(`i = ${i}, t[i] = ${t[i]}. Today may be the warmer day some waiting days have been hoping for.`,4,3);
    let popped=0;
    while(stack.length&&t[stack[stack.length-1]]<t[i]){
      const top=stack[stack.length-1];
      snap(`While check: top of stack is day ${top} at ${t[top]}°, and ${t[top]} < ${t[i]} — today is strictly warmer, so day ${top} gets its answer now.`,5,4);
      j=stack.pop();popped++;
      snap(`Pop j = ${j} off the stack. Day ${j} waited from day ${j} until today, day ${i}.`,7,6);
      ans[j]=i-j;answered.add(j);
      snap(`ans[${j}] = i - j = ${i} - ${j} = ${ans[j]}. Day ${j} is settled and never touched again.`,8,7);
    }
    if(stack.length){
      const top=stack[stack.length-1];
      snap(`While check: top of stack is day ${top} at ${t[top]}°, and ${t[top]} ≥ ${t[i]} — today is not warmer than day ${top}, so it (and everything below it, which is warmer still) keeps waiting.`,5,4);
    }else{
      snap(popped
        ?'While check: the stack is empty — today answered every waiting day. Nothing left to pop.'
        :'While check: the stack is empty — no earlier day is waiting, so nothing to answer yet.',5,4);
    }
    stack.push(i);
    snap(`Push i = ${i} (${t[i]}°) onto the stack: today now waits for its own warmer day. Stack temps ${fmtArr(stack.map(x=>t[x]))} stay strictly decreasing bottom to top — that is the monotonic invariant.`,10,8);
  }
  i=t.length;j=null;
  snap(`Done. Days still on the stack (${stack.length?stackStr():'none'}) never saw a warmer day, so their ans stays 0. Final answer ${fmtArr(ans)}. Each index was pushed once and popped at most once — O(n) total.`,12,9,true);
  steps[steps.length-1].out=[...ans];
  return steps;}};}

/* ---------- learn: learn-backtracking.js ---------- */
ST.backtracklearn={t:'Backtracking — Learn It, Then Solve With It',tag:'Backtracking · Teaching',
 body:`<p>Backtracking is a systematic way to try <b>every</b> possibility without trying the impossible ones: build a partial answer one choice at a time, recurse, then undo the choice and try the next. Learn to see the recursion tree, then debug a real search below — every node that appears, gets pruned, or is unchosen is drawn as it happens.</p>`};
function backtrackLearnModule(){return{
 langs:['js','py'],
 inputs:()=>[{id:'arr',label:'Candidates (Combination Sum demo)',val:'2,3,6,7'},
             {id:'target',label:'Target',val:'7'}],
 auxTitle:'Call stack + shared path',
 teach:{
  concept:`
   <p><b>What is backtracking?</b> A depth-first search over a tree of <b>partial solutions</b>. Each node is a partial answer (the <b>path</b>); each edge is one <b>choice</b> that extends it. You walk down choosing, and when a branch is finished, invalid, or complete, you <b>backtrack</b> — undo the last choice and try its sibling. Nothing is ever revisited, and no valid answer is ever skipped, because every answer is some root-to-leaf path in this tree.</p>
   <svg viewBox="0 0 640 250" role="img">
    <line class="edge" x1="320" y1="45" x2="130" y2="105"/><line class="edge" x1="320" y1="45" x2="320" y2="105"/><line class="edge" x1="320" y1="45" x2="510" y2="105"/>
    <line class="edge" x1="130" y1="135" x2="70" y2="195"/><line class="edge" x1="130" y1="135" x2="190" y2="195"/>
    <text class="edge-lbl" x="215" y="72">+2</text><text class="edge-lbl" x="338" y="72">+3</text><text class="edge-lbl" x="425" y="72">+7</text>
    <text class="edge-lbl" x="88" y="162">+2</text><text class="edge-lbl" x="172" y="162">+3</text>
    <g class="rnode path"><rect x="282" y="15" width="76" height="30" rx="15"/><text x="320" y="30">[] = 0</text></g>
    <g class="rnode cur"><rect x="88" y="105" width="84" height="30" rx="15"/><text x="130" y="120">[2] = 2</text></g>
    <g class="rnode"><rect x="278" y="105" width="84" height="30" rx="15"/><text x="320" y="120">[3] = 3</text></g>
    <g class="rnode result"><rect x="468" y="105" width="84" height="30" rx="15"/><text x="510" y="120">[7] = 7 ✓</text></g>
    <g class="rnode"><rect x="22" y="195" width="96" height="30" rx="15"/><text x="70" y="210">[2,2] = 4</text></g>
    <g class="rnode pruned"><rect x="142" y="195" width="116" height="30" rx="15"/><text x="200" y="210">[2,6] = 8 ✗</text></g>
   </svg>
   <p><b>What it looks like:</b> one node of the tree above is one <i>call</i> of the recursive function, and the chain from the root to the current node is exactly the call stack — which is why the stepped run below shows the tree, the stack, and the path side by side; they are three views of the same thing. Yellow = the call executing now, blue outline = an ancestor still on the stack, green = a recorded answer, red dashed = a branch <b>pruned</b> because it already overshoots the target.</p>
   <p><b>The template — choose → explore → unchoose.</b> Almost every backtracking solution is this skeleton with different choices and a different stopping rule:</p>
   <p><code>function dfs(state) {</code><br>
   <code>&nbsp;&nbsp;if (complete) { record a COPY of path; return; }</code><br>
   <code>&nbsp;&nbsp;for (const choice of choices(state)) {</code><br>
   <code>&nbsp;&nbsp;&nbsp;&nbsp;if (invalid) continue; // or break, if sorted</code><br>
   <code>&nbsp;&nbsp;&nbsp;&nbsp;path.push(choice); // CHOOSE</code><br>
   <code>&nbsp;&nbsp;&nbsp;&nbsp;dfs(nextState); // EXPLORE the whole subtree</code><br>
   <code>&nbsp;&nbsp;&nbsp;&nbsp;path.pop(); // UNCHOOSE — restore state exactly</code><br>
   <code>&nbsp;&nbsp;}</code><br>
   <code>}</code></p>
   <p>Three pieces of <b>state</b> travel down the tree: the <b>path</b> (choices made so far — one shared array, mutated and restored, not copied per call), a <b>position</b> marker saying which choices are still available (a <code>start</code> index for combinations, a <code>used[]</code> array for permutations, a row number for N-Queens), and any <b>running total</b> the stopping rule needs (current sum, queens placed, characters matched). If you can name those three for a problem, you can write the search.</p>
   <p><b>Pruning</b> is where the speed comes from: abandon a branch the moment it <i>cannot</i> lead to an answer, instead of exploring its whole subtree. Sorted candidates turn "this choice overshoots" into "every later choice overshoots too" — a <code>break</code> instead of a <code>continue</code>. N-Queens prunes any square under attack; Generate Parentheses prunes prefixes with more closing than opening brackets. Good pruning does not change the worst case, but it routinely turns an impossible search into a fast one.</p>
   <div class="teach-table-wrap"><table class="aux-t">
    <tr><th>Shape of the search</th><th>Tree size</th><th>Example</th></tr>
    <tr><td>include / skip each element</td><td>2ⁿ nodes</td><td>Subsets</td></tr>
    <tr><td>orderings of n elements</td><td>n! leaves</td><td>Permutations</td></tr>
    <tr><td>exact sum, reuse allowed</td><td>exponential in target ÷ smallest candidate</td><td>Combination Sum (stepped)</td></tr>
    <tr><td>one choice per row, constraints prune</td><td>far below nⁿ in practice</td><td>N-Queens</td></tr>
    <tr><td>balanced strings of length 2n</td><td>Catalan number of answers</td><td>Generate Parentheses</td></tr></table></div>
   <p><b>Costs, honestly:</b> backtracking is exponential because the <i>output</i> usually is. Returning all subsets means writing 2ⁿ answers, so Ω(n·2ⁿ) time is a floor no cleverness beats — the search is <b>output-size bound</b>. Judge a backtracking solution by whether it wastes work <i>beyond</i> the answers it must produce: pruning, avoiding duplicate branches, and copying the path only when recording. Extra space is just the recursion depth, O(n), plus the output.</p>
   <p><b>Recognize it — read the exact wording, then name the sub-type:</b></p>
   <ul>
    <li><b>Subsets.</b> Trigger wording: "Given <code>nums = [1,2,3]</code>, return all possible subsets (the power set); the solution set must not contain duplicate subsets." Why/move: every element is independently in or out, so there are 2ⁿ answers to list, not one best answer to compute — run <code>dfs(start)</code>, record a copy of the path at every node, then try adding each later element (the start index stops [1,2] and [2,1] both appearing). Example below: Subsets (Easy).</li>
    <li><b>Permutations.</b> Trigger wording: "Given an array of distinct integers, return all the possible permutations; you can return the answer in any order." Why/move: order itself is the answer, so there is no start index — a <code>used[]</code> array marks which elements are already in the path, and you record only when the path reaches length n. Example below: Permutations (Medium).</li>
    <li><b>Combination Sum.</b> Trigger wording: "Return a list of all unique combinations of candidates where the chosen numbers sum to target; the same number may be chosen an unlimited number of times." Why/move: "all unique" plus an exact total means search, and "unlimited times" is the tell to recurse with the <i>same</i> index i (use-once wording would recurse with i + 1); sort first so an overshoot lets you <code>break</code> and prune the rest of the loop. Example below: Combination Sum (Medium, stepped).</li>
    <li><b>N-Queens / place-without-conflict.</b> Trigger wording: "Place n queens on an n × n board so that no two queens attack each other, and return all distinct solutions." Why/move: a placement is built one row at a time and a partial placement that already conflicts can never be repaired by adding more queens — test column and both diagonals <i>before</i> recursing and prune the whole subtree. Same shape: Sudoku, graph coloring. Example below: N-Queens (Hard).</li>
    <li><b>Word Search on a grid.</b> Trigger wording: "Given an m × n board of characters and a string word, return true if word exists in the grid; the same letter cell may not be used more than once." Why/move: the next letter can be in any of four directions and a dead end must free its cells for another route — DFS from each matching cell, mark the cell visited on entry, recurse to neighbours, and unmark on exit; the unmark is the unchoose step. (Not a problem below — it is this same template with grid state.)</li>
    <li><b>Generate Parentheses / all valid strings.</b> Trigger wording: "Given n pairs of parentheses, write a function to generate all combinations of well-formed parentheses." Why/move: validity can be judged on a <i>prefix</i> — never place a closing bracket when closes already equal opens, never place an open beyond n — so those two counts are the state, invalid prefixes prune immediately, and length 2n records an answer. Same shape: Palindrome Partitioning, where the choice is where to cut. (Not a problem below.)</li>
    <li><b>The constraints confirm it.</b> Trigger wording: "1 ≤ nums.length ≤ 10" next to "return all…" — Why/move: a tiny n beside an enumerate-everything ask is the setter telling you exponential output is intended; if instead the wording were "count the number of ways" with large n, that is usually DP, not backtracking.</li>
   </ul>
   <p><b>Duplicates:</b> a <code>start</code> index (never look backwards) stops [1,2] and [2,1] both appearing in combination problems; when the input itself has repeats, sort first and skip a value equal to its predecessor at the same tree level. Permutations are the opposite: order matters, so there is no start index — a <code>used[]</code> array does the bookkeeping instead.</p>`,
  langNote:`<b>The classic bug, in both languages: recording the path itself instead of a copy.</b> The path is one shared array that keeps mutating, so <code>out.push(path)</code> (JS) or <code>out.append(path)</code> (Python) stores the same object every time — at the end every "answer" equals whatever the path finally holds, usually empty. Always copy at record time: <code>[...path]</code> in JavaScript, <code>list(path)</code> or <code>path[:]</code> in Python. <b>Recursion depth:</b> Python caps recursion at about 1000 frames by default (<code>sys.getrecursionlimit()</code>; raising it is possible but risks a hard crash), while JavaScript has no fixed spec limit — engines throw a stack-overflow <code>RangeError</code> after roughly ten thousand frames, varying by engine. Backtracking depth is normally the answer length, so neither limit bites until n is huge — but a Word Search or subset search on large input will meet Python's cap first. Neither language does tail-call optimization, so depth always costs real stack. Passing <code>path + [x]</code> instead of push/pop avoids the unchoose step and the copy bug, but copies the path at every node — fine for small n, and a fair trade to name out loud in an interview.`,
  problems:[
   {title:'Subsets',diff:'Easy',
    statement:'Given an integer array <code>nums</code> of <b>unique</b> elements, return all possible subsets (the power set). The solution set must not contain duplicate subsets, and the subsets may be returned in any order.',
    examples:['nums = [1,2,3] → [[],[1],[2],[1,2],[3],[1,3],[2,3],[1,2,3]] (any order)','nums = [0] → [[],[0]]'],
    constraints:'1 ≤ nums.length ≤ 10; all elements unique.',
    brute:'Count from 0 to 2ⁿ − 1 and read each counter as a bitmask: bit i set means nums[i] is in that subset. Correct and simple — every subset is exactly one mask — but it builds each answer from scratch and teaches nothing about pruning or constraints, which is where backtracking earns its keep.',
    bruteCode:{js:["function subsets(nums) {", "  const out = [], n = nums.length;", "  for (let m = 0; m < (1 << n); m++) {", "    const cur = [];", "    for (let i = 0; i < n; i++)", "      if (m & (1 << i))", "        cur.push(nums[i]);", "    out.push(cur);", "  }", "  return out;", "}"],py:["def subsets(nums):", "    out, n = [], len(nums)", "    for mask in range(1 << n):", "        cur = []", "        for i in range(n):", "            if mask & (1 << i):", "                cur.append(nums[i])", "        out.append(cur)", "    return out"]},
    optimized:'Depth-first search with a <b>start index</b>: record a copy of the path at <i>every</i> node (each node is itself a valid subset), then choose each element from start onward, recurse with i + 1 so it is never chosen twice, and unchoose on return. The start index is what stops [1,2] and [2,1] both appearing.',
    optCode:{js:["function subsets(nums) {", "  const out = [], path = [];", "  const n = nums.length;", "  function dfs(start) {", "    out.push([...path]);", "    for (let i = start; i < n; i++) {", "      path.push(nums[i]);", "      dfs(i + 1);", "      path.pop();", "    }", "  }", "  dfs(0);", "  return out;", "}"],py:["def subsets(nums):", "    out, path = [], []", "    def dfs(start):", "        out.append(list(path))", "        for i in range(start, len(nums)):", "            path.append(nums[i])", "            dfs(i + 1)", "            path.pop()", "    dfs(0)", "    return out"]},
    complexity:'O(n·2ⁿ) time — 2ⁿ subsets, each copied at up to length n — and O(n) extra space for path and call stack. The output itself is 2ⁿ, so this is output-size bound; no algorithm can list the power set faster.'},
   {title:'Combination Sum',diff:'Medium · stepped below',
    statement:'Given an array of <b>distinct</b> positive integers <code>candidates</code> and a <code>target</code>, return every unique combination whose numbers sum to the target. The same candidate may be chosen <b>an unlimited number of times</b>; combinations that differ only in order count as one.',
    examples:['candidates = [2,3,6,7], target = 7 → [[2,2,3],[7]]','candidates = [2,3,5], target = 8 → [[2,2,2,2],[2,3,3],[3,5]]','candidates = [2], target = 1 → []'],
    constraints:'1 ≤ candidates.length ≤ 30; 2 ≤ candidates[i] ≤ 40, all distinct; 1 ≤ target ≤ 40. The number of valid combinations is guaranteed to be under 150.',
    brute:'Try every sequence of candidates in any order, keep those summing to the target, and deduplicate with a set of sorted tuples. That explores [3,2,2] and [2,3,2] as separate branches from [2,2,3], then throws the duplicates away — most of the work is generating answers already found.',
    bruteCode:{js:["function combinationSum(cand, target) {", "  const out = [], seen = new Set();", "  function dfs(path, sum) {", "    if (sum > target) return;", "    if (sum === target) {", "      const a = [...path];", "      a.sort((x, y) => x - y);", "      const k = a.join(',');", "      if (!seen.has(k)) {", "        seen.add(k);", "        out.push(a);", "      }", "      return;", "    }", "    for (const c of cand) {", "      path.push(c);", "      dfs(path, sum + c);", "      path.pop();", "    }", "  }", "  dfs([], 0);", "  return out;", "}"],py:["def combination_sum(cand, target):", "    out, seen = [], set()", "    def dfs(path, total):", "        if total > target:", "            return", "        if total == target:", "            a = tuple(sorted(path))", "            if a not in seen:", "                seen.add(a)", "                out.append(list(a))", "            return", "        for c in cand:", "            path.append(c)", "            dfs(path, total + c)", "            path.pop()", "    dfs([], 0)", "    return out"]},
    optimized:'Sort the candidates, then DFS with a <b>start index</b>: try each candidate from start onward, recurse with the <b>same</b> index (reuse is allowed), unchoose on return. Sorting buys two things — the start index kills duplicate orderings, and once <code>sum + cand[i] &gt; target</code>, every later candidate overshoots too, so <code>break</code> prunes the rest of the loop at once. This is the run stepped below.',
    optCode:{js:["function combinationSum(cand, target) {", "  cand.sort((a, b) => a - b);", "  const out = [], n = cand.length;", "  function dfs(start, path, sum) {", "    if (sum === target) {", "      out.push([...path]); // copy!", "      return;", "    }", "    for (let i = start; i < n; i++) {", "      if (sum + cand[i] > target)", "        break; // prune: sorted", "      path.push(cand[i]); // choose", "      dfs(i, path, sum + cand[i]);", "      path.pop(); // unchoose", "    }", "  }", "  dfs(0, [], 0);", "  return out;", "}"],py:["def combination_sum(cand, target):", "    cand.sort()", "    out, n = [], len(cand)", "    def dfs(start, path, total):", "        if total == target:", "            out.append(list(path)) # copy", "            return", "        for i in range(start, n):", "            if total + cand[i] > target:", "                break  # prune: sorted", "            path.append(cand[i]) # choose", "            dfs(i, path, total + cand[i])", "            path.pop()  # unchoose", "    dfs(0, [], 0)", "    return out"]},
    complexity:'Exponential in target ÷ smallest candidate in the worst case, and unavoidably so — the output itself can be that large. Space O(target ÷ min candidate) for the recursion depth, plus the output. Pruning is what makes it fast on real inputs.'},
   {title:'Permutations',diff:'Medium',
    statement:'Given an array of distinct integers, return every possible ordering of its elements, in any order.',
    examples:['nums = [1,2,3] → [[1,2,3],[1,3,2],[2,1,3],[2,3,1],[3,1,2],[3,2,1]]','nums = [0,1] → [[0,1],[1,0]]','nums = [1] → [[1]]'],
    constraints:'1 ≤ nums.length ≤ 6; all values distinct.',
    brute:'Generate all nⁿ sequences of length n (repetition allowed) and keep only those with n distinct values. For n = 6 that is 46,656 sequences to find 720 permutations — almost every branch repeats an element and is discarded only at the leaf.',
    bruteCode:{js:["function permute(nums) {", "  const out = [], n = nums.length;", "  function dfs(path) {", "    if (path.length === n) {", "      if (new Set(path).size === n)", "        out.push([...path]);", "      return;", "    }", "    for (const x of nums) {", "      path.push(x);", "      dfs(path);", "      path.pop();", "    }", "  }", "  dfs([]);", "  return out;", "}"],py:["def permute(nums):", "    out, n = [], len(nums)", "    def dfs(path):", "        if len(path) == n:", "            if len(set(path)) == n:", "                out.append(list(path))", "            return", "        for x in nums:", "            path.append(x)", "            dfs(path)", "            path.pop()", "    dfs([])", "    return out"]},
    optimized:'The same choose → explore → unchoose skeleton, but order matters, so replace the start index with a <b>used[]</b> boolean array: at each node, try every element not yet in the path, mark it used, recurse, unmark. Record a copy of the path when it reaches length n. (Swapping elements in place — swap a[i] into position depth, recurse, swap back — is the O(1)-extra-space variant.)',
    optCode:{js:["function permute(nums) {", "  const out = [], path = [];", "  const used = nums.map(() => false);", "  const n = nums.length;", "  function dfs() {", "    if (path.length === n) {", "      out.push([...path]);", "      return;", "    }", "    for (let i = 0; i < n; i++) {", "      if (used[i]) continue;", "      used[i] = true;", "      path.push(nums[i]);", "      dfs();", "      path.pop();", "      used[i] = false;", "    }", "  }", "  dfs();", "  return out;", "}"],py:["def permute(nums):", "    out, path = [], []", "    used = [False] * len(nums)", "    def dfs():", "        if len(path) == len(nums):", "            out.append(list(path))", "            return", "        for i, x in enumerate(nums):", "            if used[i]:", "                continue", "            used[i] = True", "            path.append(x)", "            dfs()", "            path.pop()", "            used[i] = False", "    dfs()", "    return out"]},
    complexity:'O(n·n!) time — n! leaves, each copying an n-length path — and O(n) extra space for path, used[], and the call stack. The Permutations module in this group animates the tree.'},
   {title:'N-Queens',diff:'Hard',
    statement:'Place n queens on an n×n chessboard so that no two attack each other — no shared row, column, or diagonal. Return every distinct solution as an array <code>cols</code>, where <code>cols[row]</code> is the column of the queen in that row.',
    examples:['n = 4 → [[1,3,0,2],[2,0,3,1]]','n = 1 → [[0]]','n = 2 → []'],
    constraints:'1 ≤ n ≤ 9. The answer count grows fast (n = 8 has 92 solutions) but the search space is the real constraint.',
    brute:'Place one queen per row in every possible column — nⁿ full boards — and only test for attacks once a board is complete: 8⁸ ≈ 16.7 million boards for n = 8, nearly all invalid, and the invalidity was usually decided by the second queen.',
    bruteCode:{js:["function solveNQueens(n) {", "  const out = [], cols = [];", "  function valid() {", "    const d1 = new Set(), d2 = new Set();", "    for (let r = 0; r < n; r++) {", "      d1.add(r - cols[r]);", "      d2.add(r + cols[r]);", "    }", "    return new Set(cols).size === n &&", "      d1.size === n && d2.size === n;", "  }", "  function dfs(row) {", "    if (row === n) {", "      if (valid()) out.push([...cols]);", "      return;", "    }", "    for (let c = 0; c < n; c++) {", "      cols.push(c);", "      dfs(row + 1);", "      cols.pop();", "    }", "  }", "  dfs(0);", "  return out;", "}"],py:["def solve_n_queens(n):", "    out, cols = [], []", "    def valid():", "        d1, d2 = set(), set()", "        for r, c in enumerate(cols):", "            d1.add(r - c)", "            d2.add(r + c)", "        return (len(set(cols)) == n", "                and len(d1) == n", "                and len(d2) == n)", "    def dfs(row):", "        if row == n:", "            if valid():", "                out.append(list(cols))", "            return", "        for c in range(n):", "            cols.append(c)", "            dfs(row + 1)", "            cols.pop()", "    dfs(0)", "    return out"]},
    optimized:'Place queens <b>one row at a time</b> — that alone guarantees no row conflicts. Before recursing, test the candidate column against three hash sets: used columns, <code>row − col</code> diagonals, and <code>row + col</code> diagonals; a hit in any set prunes this branch immediately, in O(1). Most partial placements die within a few rows, so the explored tree is a tiny fraction of nⁿ.',
    optCode:{js:["function solveNQueens(n) {", "  const out = [], cols = [];", "  const usedC = new Set();", "  const d1 = new Set(), d2 = new Set();", "  function dfs(row) {", "    if (row === n) {", "      out.push([...cols]);", "      return;", "    }", "    for (let c = 0; c < n; c++) {", "      if (usedC.has(c)) continue;", "      if (d1.has(row - c)) continue;", "      if (d2.has(row + c)) continue;", "      usedC.add(c);", "      d1.add(row - c);", "      d2.add(row + c);", "      cols.push(c);", "      dfs(row + 1);", "      cols.pop();", "      usedC.delete(c);", "      d1.delete(row - c);", "      d2.delete(row + c);", "    }", "  }", "  dfs(0);", "  return out;", "}"],py:["def solve_n_queens(n):", "    out, cols = [], []", "    used_c, d1, d2 = set(), set(), set()", "    def dfs(row):", "        if row == n:", "            out.append(list(cols))", "            return", "        for c in range(n):", "            if c in used_c:", "                continue", "            if row - c in d1:", "                continue", "            if row + c in d2:", "                continue", "            used_c.add(c)", "            d1.add(row - c)", "            d2.add(row + c)", "            cols.append(c)", "            dfs(row + 1)", "            cols.pop()", "            used_c.remove(c)", "            d1.remove(row - c)", "            d2.remove(row + c)", "    dfs(0)", "    return out"]},
    complexity:'Worst case still exponential (bounded by n! column orderings), but pruning makes n = 8 finish in milliseconds and n = 9 comfortably. Space O(n) besides the output. The N-Queens module in this group shows attacked squares lighting up as queens land.'}]},
 code:[
  'function combinationSum(cand, target) {',
  '  cand.sort((a, b) => a - b);',
  '  const out = [], n = cand.length;',
  '  function dfs(start, path, sum) {',
  '    if (sum === target) {',
  '      out.push([...path]); // copy!',
  '      return;',
  '    }',
  '    for (let i = start; i < n; i++) {',
  '      if (sum + cand[i] > target)',
  '        break; // prune: sorted',
  '      path.push(cand[i]); // choose',
  '      dfs(i, path, sum + cand[i]);',
  '      path.pop(); // unchoose',
  '    }',
  '  }',
  '  dfs(0, [], 0);',
  '  return out;',
  '}'],
 codePy:[
  'def combination_sum(cand, target):',
  '    cand.sort()',
  '    out, n = [], len(cand)',
  '    def dfs(start, path, total):',
  '        if total == target:',
  '            out.append(list(path)) # copy',
  '            return',
  '        for i in range(start, n):',
  '            if total + cand[i] > target:',
  '                break  # prune: sorted',
  '            path.append(cand[i]) # choose',
  '            dfs(i, path, total + cand[i])',
  '            path.pop()  # unchoose',
  '    dfs(0, [], 0)',
  '    return out'],
 build(inp){
  let cand=[...new Set(parseNums(inp.arr,[2,3,6,7]).filter(x=>x>0))].sort((x,y)=>x-y).slice(0,4);
  if(!cand.length)cand=[2,3,6,7];
  const tRaw=parseFloat(inp.target);
  let target=isNaN(tRaw)?7:Math.round(tRaw);
  target=Math.min(Math.max(target,1),cand[0]===1?6:10);
  const rec=btRecorder(),steps=[],results=[],frames=[];
  const snap=(o)=>steps.push({view:rec.view(),
    aux:stackHtml([...frames],'call stack')
      +pathAux([...o.path],'shared path (one array, mutated)')
      +tableHtml(['path sum','target','still needed'],
        [[{v:o.pathSum},{v:target},
          {v:target-o.pathSum,cls:o.pathSum===target?'done':'cur'}]]),
    out:results.map(fmtPath),explain:o.explain,
    line:o.line,linePy:o.linePy,lines:{js:o.line,py:o.linePy},
    vars:[['cand',fmtArr(cand)],['target',String(target)],
      ['start',o.start==null?'—':String(o.start)],
      ['path',fmtArr(o.path)],['sum (this frame)',String(o.sum)],
      ['i',o.i==null?'—':String(o.i)],
      ['choices left',o.choices],
      ['results so far',String(results.length)]]});
  const root=rec.mk('[] = 0','',null);rec.mark(root,'path');
  snap({path:[],pathSum:0,sum:0,start:null,i:null,choices:fmtArr(cand),
    explain:`Sort the candidates first: [${cand.join(', ')}], target ${target}. Sorting is what makes pruning legal — once a candidate overshoots, every later one does too. The tree starts as just the root: empty path, sum 0.`,
    line:1,linePy:1});
  (function dfs(start,path,sum,node,how){
    rec.enter(node);frames.push(`dfs(start=${start}, sum=${sum})`);
    if(sum===target){results.push([...path]);
      snap({path:[...path],pathSum:sum,sum,start,i:null,choices:'— (returning)',
        explain:how+` Sum is exactly ${target} — record a COPY of the path, ${fmtPath(path)}. Copying matters: the shared path array is about to be popped back to empty, and a stored reference would empty with it. Return to the caller.`,
        line:5,linePy:5});
      frames.pop();rec.leave(node,'result');return;}
    snap({path:[...path],pathSum:sum,sum,start,i:start,
      choices:fmtArr(cand.slice(start)),
      explain:how+` Explore: this call owns the loop from index ${start}, so its choices are ${cand.slice(start).join(', ')||'none'} — never anything before ${start}, which is what stops [3,2,2] duplicating [2,2,3]. It needs ${target-sum} more.`,
      line:8,linePy:7});
    for(let i=start;i<cand.length;i++){
      if(sum+cand[i]>target){
        const dead=rec.mk(`${fmtPath([...path,cand[i]])} = ${sum+cand[i]} ✗`,'+'+cand[i],node);
        rec.mark(dead,'pruned');
        snap({path:[...path],pathSum:sum,sum,start,i,
          choices:fmtArr(cand.slice(i)),
          explain:`Prune: ${sum} + ${cand[i]} = ${sum+cand[i]} overshoots ${target}. Because candidates are sorted, ${cand.slice(i).join(', ')} would all overshoot — break out of the loop entirely instead of testing each one. That whole subtree is never built.`,
          line:10,linePy:9});
        break;}
      const child=rec.mk(`${fmtPath([...path,cand[i]])} = ${sum+cand[i]}`,'+'+cand[i],node);
      path.push(cand[i]);rec.mark(child,'path');
      snap({path:[...path],pathSum:sum+cand[i],sum,start,i,
        choices:fmtArr(cand.slice(i)),
        explain:`Choose ${cand[i]}: push it onto the shared path, now ${fmtPath(path)} (path sum ${sum+cand[i]}). This frame's own sum is still ${sum} — the new total travels as the argument of the recursive call, which is about to explore everything reachable from here.`,
        line:11,linePy:10});
      dfs(i,path,sum+cand[i],child,
        `Explore with start=${i} — the SAME index, not ${i+1}, because ${cand[i]} may be reused.`);
      path.pop();
      snap({path:[...path],pathSum:sum,sum,start,i,
        choices:fmtArr(cand.slice(i+1)),
        explain:`Unchoose ${cand[i]}: pop it off, path restored to ${fmtPath(path)}, sum back to ${sum} — exactly as this frame found it. ${i+1<cand.length?`The loop moves on to try ${cand[i+1]} in its place.`:'No candidates remain at this level, so this call returns to its caller.'} Forgetting this pop is the bug that leaks one branch's choices into its siblings.`,
        line:13,linePy:12});}
    frames.pop();rec.leave(node,'done');
  })(0,[],0,root,'Enter the root call dfs(start=0, sum=0).');
  snap({path:[],pathSum:0,sum:0,start:null,i:null,choices:'[]',
    explain:results.length
      ?`Done: ${results.length} combination(s) — ${results.map(fmtPath).join(' and ')}. Read the finished tree: green nodes are answers, red dashed nodes are pruned overshoots, and every root-to-node chain was one call stack. The path is empty again because every choose was matched by an unchoose.`
      :`Done: no combination of [${cand.join(', ')}] sums to ${target}. Every branch either overshot (red dashed) or ran out of candidates — the empty result is proven, not just unfound, because the tree covered every possibility.`,
    line:17,linePy:14});
  return steps;}};}

/* ---------- learn: learn-hashing.js ---------- */
ST.hashlearn={t:'Hashing & Tries — Learn It, Then Solve With It',tag:'Hashing & Tries · Teaching',
 body:`<p>A hash map trades memory for time: instead of searching for a value, it <b>computes where the value lives</b>. Learn how buckets, collisions, and resizing make that average O(1), meet the trie, the structure for prefix questions, then debug Two Sum below, watching the map grow one entry at a time.</p>`};
function hashLearnModule(){return{
 langs:['js','py'],
 inputs:()=>[{id:'nums',label:'nums (Two Sum demo)',val:'3,2,4,5,1'},
             {id:'target',label:'target',val:'9'}],
 auxTitle:'seen map (value → index)',
 teach:{
  concept:`
   <p><b>What is hashing?</b> A <b>hash function</b> turns a key into a number, deterministically — the same key always hashes the same way — and that number, taken modulo the table size, picks a <b>bucket</b>. Lookup repeats the computation and goes straight to the bucket, instead of scanning. The whole trick is that finding is replaced by arithmetic.</p>
   <div class="buckets">
    <div class="bucket"><span class="bidx">0</span><span class="bkey">bird</span></div>
    <div class="bucket"><span class="bidx">1</span><span class="bkey">dog</span></div>
    <div class="bucket"><span class="bidx">2</span><span class="aux-empty">·</span></div>
    <div class="bucket hot"><span class="bidx">3</span><span class="bkey">cat</span><span class="arrow">→</span><span class="bkey cur">fish</span></div>
   </div>
   <p><b>What it looks like:</b> an array of buckets, each holding a small chain of entries. Above, a 4-bucket table: <code>hash("bird") % 4 = 0</code>, <code>hash("dog") % 4 = 1</code>, and both <code>"cat"</code> and <code>"fish"</code> land in bucket 3. Two keys sharing a bucket is a <b>collision</b> — unavoidable, since there are more possible keys than buckets — and <b>chaining</b> handles it by keeping a short list per bucket and comparing keys for equality within it. (The other classic strategy, open addressing, probes neighbouring slots instead of chaining.) A good hash function spreads keys evenly, so chains stay near length 1 and the equality walk is trivial.</p>
   <p><b>Load factor and rehashing.</b> The <b>load factor</b> is size ÷ capacity. As it grows, chains lengthen and lookups slow toward a scan, so when it passes a threshold (commonly 0.75) the table <b>doubles</b> and every key is <b>rehashed</b> into the bigger array — same hash, new modulus, new bucket. That resize costs O(n), but it happens rarely enough that inserts stay <b>amortized</b> O(1): each element pays for its own future moves. The Hash Map Internals module in this group animates collisions and a resize.</p>
   <div class="teach-table-wrap"><table class="aux-t">
    <tr><th>Operation</th><th>Average</th><th>Worst case</th></tr>
    <tr><td>lookup / insert / delete</td><td>O(1)</td><td>O(n) — everything in one chain</td></tr>
    <tr><td>resize (rehash all)</td><td>O(n), amortized into inserts</td><td>O(n) in one pause</td></tr>
    <tr><td>iterate all entries</td><td>O(n + capacity)</td><td>—</td></tr>
    <tr><td>find min / max / successor</td><td>O(n) — no order kept</td><td>O(n)</td></tr></table></div>
   <p><b>Average vs worst, honestly:</b> O(1) is an average over well-spread keys, not a promise. If many keys collide — by bad luck, a weak hash function, or an attacker crafting colliding keys (hash-flooding) — chains grow and operations degrade toward O(n). Production maps defend themselves with randomized hash seeds and, in some languages, converting long chains into balanced trees. In interviews, say "average O(1), worst O(n)" and you have said the true thing.</p>
   <p><b>The trie: the structure for prefix questions.</b> A hash map answers "is this exact key present?" and nothing about near-misses. A <b>trie</b> (prefix tree) stores strings character by character: each node is a character, each root-to-node path spells a prefix, and a ★ marks where a complete word ends. Words sharing a prefix share nodes — <code>cat</code>, <code>car</code>, and <code>card</code> share the <code>c → a</code> spine — so "all words starting with <code>car</code>" is one walk down plus a subtree scan, and lookup costs O(word length) regardless of dictionary size. The price is memory: a node per character position. Rule of thumb: exact-match questions → hash map; prefix questions → trie.</p>
   <svg viewBox="0 0 640 230" role="img">
    <line class="edge" x1="320" y1="40" x2="320" y2="95"/><line class="edge" x1="320" y1="95" x2="320" y2="150"/>
    <line class="edge" x1="320" y1="150" x2="200" y2="205"/><line class="edge" x1="320" y1="150" x2="440" y2="205"/>
    <g class="node"><circle cx="320" cy="40" r="21"/><text x="320" y="40">•</text></g>
    <g class="node"><circle cx="320" cy="95" r="21"/><text x="320" y="95">c</text></g>
    <g class="node frontier"><circle cx="320" cy="150" r="21"/><text x="320" y="150">a</text></g>
    <g class="node done"><circle cx="200" cy="205" r="21"/><text x="200" y="205">t★</text></g>
    <g class="node done"><circle cx="440" cy="205" r="21"/><text x="440" y="205">r★</text></g>
   </svg>
   <p><b>Recognize it — read the exact wording, then pick map, set, Counter, or trie:</b></p>
   <ul>
    <li><b>Map (key → stored value).</b> Trigger wording: "Given <code>nums = [2,7,11,15]</code> and <code>target = 9</code>, return indices of the two numbers such that they add up to target." Why/move: you need not just "was the complement seen?" but <i>where</i> — so store value → index in a map, look up <code>target − num</code> before inserting the current element, and the pair is found in one pass. Same move when wording says "group the anagrams together": the sorted letters become the key and the group list becomes the value. Example below: Two Sum (Easy, stepped).</li>
    <li><b>Set (membership only).</b> Trigger wording: "Given an unsorted array, return the length of the longest consecutive elements sequence; you must write an algorithm that runs in O(n) time." Why/move: the only question is "is x − 1 / x + 1 present?", and a set answers presence in average O(1) without paying to sort — start a run only where x − 1 is absent so each run is walked once. Same move for "return true if any value appears at least twice" (Contains Duplicate): insert into a set, a failed insert is the answer. Example below: Longest Consecutive Sequence (Medium).</li>
    <li><b>Counter (frequency map).</b> Trigger wording: "Given two strings s and t, return true if t is an anagram of s" — or, harder, "return the minimum window substring of s such that every character in t, including duplicates, is included in the window." Why/move: duplicates matter, so presence is not enough; you need <i>how many</i> of each character — count t once with a Counter (Python <code>collections.Counter</code>, a hand-rolled map in JavaScript), then compare or slide a window against those counts. Same move for "return the k most frequent elements". Example below: Minimum Window Substring (Hard).</li>
    <li><b>Trie (prefix tree, not a hash map).</b> Trigger wording: "Implement the Trie class: <code>insert(word)</code>, <code>search(word)</code> returns true if the word was inserted, and <code>startsWith(prefix)</code> returns true if any inserted word starts with the prefix." Why/move: a hash set can answer the exact-word half but has forgotten how words begin, so a prefix question forces shared character-by-character nodes — walk one node per character, and an end-of-word flag separates "app is a prefix of apple" from "app is a word". Same move for autocomplete wording: "return all words in the dictionary that start with this prefix". Example below: Implement Trie (Medium).</li>
    <li><b>Map for prefix sums.</b> Trigger wording: "Given an array and an integer k, return the total number of subarrays whose sum equals k." Why/move: a subarray sums to k exactly when two prefix sums differ by k, so counting earlier occurrences of <code>prefix − k</code> in a map turns an O(n²) pair scan into one pass — the complement trick from Two Sum, with counts as the value. (Not a problem below.)</li>
   </ul>
   <p><b>Hashing vs sorting:</b> sorting costs O(n log n) once and then answers order questions (min, median, ranges, neighbours) that a hash map cannot. If the problem only asks about membership, pairs, or counts, hashing's O(n) wins; the moment it asks "closest", "kth", or "in order", reach for a sort, a heap, or a balanced tree instead.</p>`,
  trick:{title:'XOR cancels pairs — Single Number in O(1) space',
   body:`When every value appears <b>exactly twice except one</b>, you do not need a hash set of counts at all: fold the array with XOR. XOR is its own inverse — <code>a ^ a = 0</code> and <code>a ^ 0 = a</code> — and it is commutative and associative, so each pair cancels to 0 wherever it sits, leaving only the unpaired value: <code>4 ^ 1 ^ 2 ^ 1 ^ 2 = 4 ^ (1^1) ^ (2^2) = 4</code>. That is O(n) time and <b>O(1) extra space</b>, beating the hash-set solution's O(n) space. The catch is the exact promise: it works only when counts are precisely two-and-one (a three-times variant needs bit counting modulo 3). Naming both the trick and its precondition is the interview move.`},
  langNote:`<b>Python</b> builds hashing into the language: <code>dict</code> (key → value), <code>set</code> (keys only), <code>collections.Counter</code> for frequencies, and <code>collections.defaultdict(list)</code> for grouping without existence checks. Dicts remember <b>insertion order</b> when iterated; sets do not promise any order. Keys must be <b>hashable</b> — strings, numbers, and tuples yes; lists and dicts no (convert to a tuple first). One trap: <code>hash()</code> of a string is randomized per run, so never persist or compare raw hash values across processes. <b>JavaScript</b> has <code>Map</code> and <code>Set</code>, which iterate in insertion order and accept keys of any type — but no <code>Counter</code> or <code>defaultdict</code>, so frequency counting is hand-rolled: <code>map.set(k, (map.get(k) || 0) + 1)</code>. The classic JS trap is using a plain object as a map: object keys are <b>coerced to strings</b>, so <code>{1: 'a'}</code> and <code>{'1': 'b'}</code> are the same entry, and keys like <code>'toString'</code> collide with inherited properties. A <code>Map</code> keeps <code>1</code> and <code>'1'</code> distinct. In both languages, object/array keys compare by <b>identity</b>, not contents — two equal-looking arrays are two different keys.`,
  problems:[
   {title:'Two Sum',diff:'Easy · stepped below',
    statement:'Given an array of integers <code>nums</code> and an integer <code>target</code>, return the indices of the two numbers that add up to the target. Exactly one solution exists, and the same element may not be used twice.',
    examples:['nums = [2,7,11,15], target = 9 → [0,1]','nums = [3,2,4], target = 6 → [1,2]','nums = [3,3], target = 6 → [0,1]'],
    constraints:'2 ≤ nums.length ≤ 10⁴; values and target fit in a 32-bit int; exactly one valid answer.',
    brute:'Check every pair (i, j) with i &lt; j and test whether they sum to the target: O(n²) time, O(1) space. For n = 10⁴ that is roughly fifty million pair checks — the waste is re-asking "is the complement in here?" by scanning, every single time.',
    bruteCode:{js:["function twoSum(nums, target) {", "  const n = nums.length;", "  for (let i = 0; i < n; i++)", "    for (let j = i + 1; j < n; j++)", "      if (nums[i] + nums[j] === target)", "        return [i, j];", "  return [];", "}"],py:["def two_sum(nums, target):", "    for i in range(len(nums)):", "        for j in range(i + 1, len(nums)):", "            if nums[i]+nums[j] == target:", "                return [i, j]", "    return []"]},
    optimized:'One pass with a <b>hash map from value to index</b>. For each number, compute <code>need = target − num</code> and ask the map whether need was already seen — an average O(1) question. Only if not, store the current number and move on. Checking <i>before</i> storing is what prevents an element pairing with itself, and storing the index (not just the value) is what lets you return positions. This is the run stepped below.',
    optCode:{js:["function twoSum(nums, target) {", "  const seen = new Map();", "  for (let i = 0; i < nums.length; i++) {", "    const need = target - nums[i];", "    if (seen.has(need)) {", "      return [seen.get(need), i];", "    }", "    seen.set(nums[i], i);", "  }", "  return [];", "}"],py:["def two_sum(nums, target):", "    seen = {}  # value -> index", "    for i, num in enumerate(nums):", "        need = target - num", "        if need in seen:", "            return [seen[need], i]", "        seen[num] = i", "    return []"]},
    complexity:'O(n) average time, O(n) space for the map. Sorting plus two pointers reaches O(n log n) with O(1) extra space but loses the original indices unless you carry them along.'},
   {title:'Longest Consecutive Sequence',diff:'Medium',
    statement:'Given an unsorted array of integers, return the length of the longest run of consecutive values (each exactly one more than the previous) present in the array. Duplicates do not extend a run.',
    examples:['nums = [100,4,200,1,3,2] → 4 (the run 1,2,3,4)','nums = [0,3,7,2,5,8,4,6,0,1] → 9 (the run 0 through 8)','nums = [] → 0'],
    constraints:'0 ≤ nums.length ≤ 10⁵; values fit in a 32-bit int. The follow-up demand is O(n) time.',
    brute:'Sort the array, then scan for runs, skipping duplicates: O(n log n) time. Correct and simple — it just fails the O(n) requirement, because sorting pays to fully order values when the question only cares about neighbours.',
    bruteCode:{js:["function longestConsecutive(nums) {", "  if (!nums.length) return 0;", "  const a = [...nums];", "  a.sort((x, y) => x - y);", "  let best = 1, cur = 1;", "  for (let i = 1; i < a.length; i++) {", "    if (a[i] === a[i - 1]) continue;", "    if (a[i] === a[i - 1] + 1) cur++;", "    else cur = 1;", "    best = Math.max(best, cur);", "  }", "  return best;", "}"],py:["def longest_consecutive(nums):", "    if not nums:", "        return 0", "    a = sorted(nums)", "    best = cur = 1", "    for i in range(1, len(a)):", "        if a[i] == a[i - 1]:", "            continue", "        if a[i] == a[i - 1] + 1:", "            cur += 1", "        else:", "            cur = 1", "        best = max(best, cur)", "    return best"]},
    optimized:'Put every value in a <b>hash set</b>. A value <code>x</code> starts a run only if <code>x − 1</code> is <b>absent</b> — that one O(1) check means each run is walked exactly once, from its true beginning, extending while <code>x + 1, x + 2, …</code> are present. Without the start check, walking upward from every element degrades to O(n²) on one long run.',
    optCode:{js:["function longestConsecutive(nums) {", "  const set = new Set(nums);", "  let best = 0;", "  for (const x of set) {", "    if (set.has(x - 1)) continue;", "    let y = x;", "    while (set.has(y + 1)) y++;", "    best = Math.max(best, y - x + 1);", "  }", "  return best;", "}"],py:["def longest_consecutive(nums):", "    values = set(nums)", "    best = 0", "    for x in values:", "        if x - 1 in values:", "            continue", "        y = x", "        while y + 1 in values:", "            y += 1", "        best = max(best, y - x + 1)", "    return best"]},
    complexity:'O(n) average time — each value is visited by a run-walk at most once — and O(n) space for the set. This is the canonical "hashing beats sorting when only membership matters" example.'},
   {title:'Implement Trie (Prefix Tree)',diff:'Medium',
    statement:'Implement a trie supporting three operations: <code>insert(word)</code> adds a word; <code>search(word)</code> reports whether the exact word was inserted; <code>startsWith(prefix)</code> reports whether any inserted word begins with the prefix. (Python spells the last one <code>starts_with</code>.)',
    examples:['insert("apple"); search("apple") → true; search("app") → false; startsWith("app") → true','insert("app"); search("app") → true (now a word ends there)'],
    constraints:'Words and prefixes are lowercase English letters, length 1–2000; up to 3×10⁴ operations.',
    brute:'Keep inserted words in a list and answer startsWith by scanning every word for the prefix: O(total stored characters) per query. Even a hash set only fixes exact search to O(word length) — it cannot answer prefix questions at all, because it has forgotten how words begin.',
    bruteCode:{js:["class Trie {", "  constructor() { this.words = []; }", "  insert(word) { this.words.push(word); }", "  search(word) {", "    return this.words.includes(word);", "  }", "  startsWith(prefix) {", "    return this.words.some(", "      w => w.startsWith(prefix));", "  }", "}"],py:["class Trie:", "    def __init__(self):", "        self.words = []", "    def insert(self, word):", "        self.words.append(word)", "    def search(self, word):", "        return word in self.words", "    def starts_with(self, prefix):", "        for w in self.words:", "            if w.startswith(prefix):", "                return True", "        return False"]},
    optimized:'Each node holds a map of child nodes by character, plus an <b>end-of-word flag</b>. Insert walks/creates one node per character and sets the flag at the end. Search walks the characters and requires the flag; startsWith walks and does not. The flag is the whole difference between "app is a prefix of apple" and "app is a word". The Trie module in this group animates insert, search, and autocomplete.',
    optCode:{js:["class Trie {", "  constructor() {", "    this.kids = new Map();", "    this.end = false;", "  }", "  insert(word) {", "    let node = this;", "    for (const ch of word) {", "      if (!node.kids.has(ch))", "        node.kids.set(ch, new Trie());", "      node = node.kids.get(ch);", "    }", "    node.end = true;", "  }", "  walk(s) {", "    let node = this;", "    for (const ch of s) {", "      if (!node.kids.has(ch))", "        return null;", "      node = node.kids.get(ch);", "    }", "    return node;", "  }", "  search(word) {", "    const node = this.walk(word);", "    return !!node && node.end;", "  }", "  startsWith(prefix) {", "    return !!this.walk(prefix);", "  }", "}"],py:["class Trie:", "    def __init__(self):", "        self.kids = {}", "        self.end = False", "    def insert(self, word):", "        node = self", "        for ch in word:", "            if ch not in node.kids:", "                node.kids[ch] = Trie()", "            node = node.kids[ch]", "        node.end = True", "    def _walk(self, s):", "        node = self", "        for ch in s:", "            if ch not in node.kids:", "                return None", "            node = node.kids[ch]", "        return node", "    def search(self, word):", "        node = self._walk(word)", "        return bool(node and node.end)", "    def starts_with(self, prefix):", "        node = self._walk(prefix)", "        return node is not None"]},
    complexity:'O(L) per operation for a word of length L, independent of how many words are stored. Space O(total characters inserted) in the worst case, less when prefixes are shared. Extension: Design Add and Search Words adds a "." wildcard, answered by branching the walk at wildcard positions.'},
   {title:'Minimum Window Substring',diff:'Hard',
    statement:'Given strings <code>s</code> and <code>t</code>, return the smallest substring of <code>s</code> that contains every character of <code>t</code>, <b>including duplicates</b> — if <code>t</code> has two copies of a letter, the window needs two. Return the empty string if no such window exists.',
    examples:['s = "ADOBECODEBANC", t = "ABC" → "BANC"','s = "a", t = "a" → "a"','s = "a", t = "aa" → ""'],
    constraints:'1 ≤ s.length, t.length ≤ 10⁵; letters are uppercase and lowercase English. The follow-up demand is O(s.length + t.length) time.',
    brute:'Enumerate every substring of s and test it against a Counter of t: O(n²) substrings, each recounted from scratch. It is correct — the duplicate requirement is exactly why the test compares counts, not set membership — but it re-answers the same counting question for nearly identical windows.',
    bruteCode:{js:["function minWindow(s, t) {", "  const need = {};", "  for (const ch of t)", "    need[ch] = (need[ch] || 0) + 1;", "  let best = '';", "  for (let i = 0; i < s.length; i++) {", "    for (let j = i; j < s.length; j++) {", "      const sub = s.slice(i, j + 1);", "      if (best && j-i+1 >= best.length)", "        continue;", "      const have = {};", "      for (const ch of sub)", "        have[ch] = (have[ch] || 0) + 1;", "      let ok = true;", "      for (const ch in need)", "        if ((have[ch] || 0) < need[ch])", "          ok = false;", "      if (ok) best = sub;", "    }", "  }", "  return best;", "}"],py:["from collections import Counter", "", "def min_window(s, t):", "    need, best = Counter(t), ''", "    for i in range(len(s)):", "        for j in range(i, len(s)):", "            sub = s[i:j + 1]", "            if best:", "                if len(sub) >= len(best):", "                    continue", "            have = Counter(sub)", "            if all(have[ch] >= need[ch]", "                   for ch in need):", "                best = sub", "    return best"]},
    optimized:'Count <code>t</code> once into a <b>Counter</b> (<code>need</code>), then slide a window over s maintaining a second Counter (<code>have</code>) of what is currently inside. Track how many distinct characters have reached their required count (<code>formed</code>); when all are formed, record the window and shrink from the left until one character drops below its requirement. Each index enters and leaves the window once, and every count update is an average O(1) hash operation.',
    optCode:{js:["function minWindow(s, t) {", "  const need = {}, have = {};", "  let kinds = 0, formed = 0;", "  for (const ch of t) {", "    if (!need[ch]) kinds++;", "    need[ch] = (need[ch] || 0) + 1;", "  }", "  let left = 0, best = '';", "  for (let r = 0; r < s.length; r++) {", "    const ch = s[r];", "    have[ch] = (have[ch] || 0) + 1;", "    if (have[ch] === need[ch]) formed++;", "    while (formed === kinds) {", "      const len = r - left + 1;", "      if (!best || len < best.length)", "        best = s.slice(left, r + 1);", "      const out = s[left++];", "      if (have[out] === need[out])", "        formed--;", "      have[out]--;", "    }", "  }", "  return best;", "}"],py:["from collections import Counter", "", "def min_window(s, t):", "    need, have = Counter(t), Counter()", "    kinds, formed = len(need), 0", "    left, best = 0, ''", "    for r, ch in enumerate(s):", "        have[ch] += 1", "        if have[ch] == need[ch]:", "            formed += 1", "        while formed == kinds:", "            length = r - left + 1", "            if not best:", "                best = s[left:r + 1]", "            elif length < len(best):", "                best = s[left:r + 1]", "            out = s[left]", "            left += 1", "            if have[out] == need[out]:", "                formed -= 1", "            have[out] -= 1", "    return best"]},
    complexity:'O(|s| + |t|) average time — one pass to count t, each character of s added to and removed from the window at most once — and O(|t|) space for the counters (bounded by the alphabet in practice).'}]},
 code:[
  'function twoSum(nums, target) {',
  '  const seen = new Map();',
  '  for (let i = 0; i < nums.length; i++) {',
  '    const need = target - nums[i];',
  '    if (seen.has(need)) {',
  '      return [seen.get(need), i];',
  '    }',
  '    seen.set(nums[i], i);',
  '  }',
  '  return [];',
  '}'],
 codePy:[
  'def two_sum(nums, target):',
  '    seen = {}  # value -> index',
  '    for i, num in enumerate(nums):',
  '        need = target - num',
  '        if need in seen:',
  '            return [seen[need], i]',
  '        seen[num] = i',
  '    return []'],
 build(inp){
  const nums=parseNums(inp.nums,[3,2,4,5,1]).slice(0,8);
  const tRaw=parseFloat(inp.target);
  const target=isNaN(tRaw)?9:tRaw;
  const seen=new Map(),steps=[];
  let answer=null;
  const seenStr=()=>seen.size
    ?'{'+[...seen].map(([v,j])=>`${v}: ${j}`).join(', ')+'}':'{}';
  const snap=(o)=>steps.push({
    view:arrHtml(nums,{cur:o.i>=0?o.i:null,
        done:new Set(nums.map((_,j)=>j).filter(j=>j<o.i)),
        win:o.win?new Set(o.win):undefined})
      +'<p class="sort-label">seen map: value → index</p>'
      +(seen.size
        ?tableHtml(['value','index'],
            [...seen].map(([v,j])=>[{v,cls:v===o.hot?'cur':''},
              {v:j,cls:v===o.hot?'cur':''}]))
        :'<p class="aux-empty">(empty map)</p>'),
    aux:seen.size
      ?tableHtml(['value','index'],
          [...seen].map(([v,j])=>[{v,cls:v===o.hot?'cur':''},
            {v:j,cls:v===o.hot?'cur':''}]))
      :'<p class="aux-empty">(empty map)</p>',
    out:answer?[...answer]:[],explain:o.explain,
    line:o.line,linePy:o.linePy,lines:{js:o.line,py:o.linePy},
    vars:[['nums',fmtArr(nums)],['target',String(target)],
      ['i',o.i>=0&&o.i<nums.length?String(o.i):'—'],
      ['num',o.i>=0&&o.i<nums.length?String(nums[o.i]):'—'],
      ['need',o.need==null?'—':String(o.need)],
      ['seen',seenStr()],['seen.size',String(seen.size)],
      ['answer',answer?fmtArr(answer):'—']]});
  snap({i:-1,need:null,hot:null,
    explain:`Find two indices summing to ${target} in ${fmtArr(nums)}, in one pass. The map "seen" will remember every value already passed, with its index, so the question "have I seen the complement?" costs average O(1) instead of a rescan.`,
    line:1,linePy:1});
  for(let i=0;i<nums.length;i++){
    const num=nums[i],need=target-num;
    snap({i,need,hot:null,
      explain:`i = ${i}, num = ${num}. Its partner would have to be need = ${target} − ${num} = ${need}. Ask the map: is ${need} already in seen?`,
      line:3,linePy:3});
    if(seen.has(need)){
      answer=[seen.get(need),i];
      snap({i,need,hot:need,win:answer,
        explain:`Yes — seen[${need}] = ${seen.get(need)}, so nums[${seen.get(need)}] + nums[${i}] = ${need} + ${num} = ${target}. Return [${answer.join(', ')}]. One hash lookup found the partner; no pair was ever scanned twice.`,
        line:5,linePy:5});
      break;}
    snap({i,need,hot:null,
      explain:`No — ${need} is not in seen yet${seen.size?` (it holds ${[...seen.keys()].join(', ')})`:''}. Checking before storing matters: ${num} cannot pair with itself, so it only becomes available to later elements.`,
      line:4,linePy:4});
    seen.set(num,i);
    snap({i,need,hot:num,
      explain:`Store seen[${num}] = ${i}. From now on, any element equal to ${target-num} will find ${num} waiting in the map. Map size is now ${seen.size}.`,
      line:7,linePy:6});}
  if(answer){
    snap({i:answer[1],need:target-nums[answer[1]],hot:nums[answer[0]],win:answer,
      explain:`Done: answer [${answer.join(', ')}] — ${nums[answer[0]]} + ${nums[answer[1]]} = ${target}. The map held ${seen.size} entr${seen.size===1?'y':'ies'}; each element was hashed once and looked up once, O(n) average time and O(n) space, versus O(n²) pair-checking.`,
      line:5,linePy:5});}
  else{
    answer=[];
    snap({i:nums.length,need:null,hot:null,
      explain:`Done: no pair in ${fmtArr(nums)} sums to ${target}. Every complement was checked against the map in average O(1), so the whole proof took one pass — return [].`,
      line:9,linePy:7});
    steps[steps.length-1].out=[];}
  return steps;}};}

/* ---------- learn: learn-strings.js ---------- */
ST.stringslearn={t:'Strings — Learn It, Then Solve With It',tag:'Strings · Teaching pilot',
 body:`<p>Most string problems are array problems: a string is a <b>sequence of characters</b> you can index, window, and count — but not edit in place. Learn the four patterns (two pointers, sliding window, frequency counts, KMP), then debug a sliding-window solution line by line below.</p>`};
function stringsLearnModule(){return{
 langs:['js','py'],
 inputs:()=>[{id:'s',label:'s (Longest Substring demo)',val:'abcbad'}],
 auxTitle:'Last-seen map & best window',
 teach:{
  concept:`
   <p><b>What is a string?</b> An ordered sequence of characters with O(1) indexing, exactly like an array — <code>s[0]</code> is the first character, <code>s.length</code> / <code>len(s)</code> the count. The one big difference from an array: in both Python and JavaScript strings are <b>immutable</b>. There is no <code>s[0] = 'W'</code>; every "edit" builds a brand-new string and copies the characters, which costs O(n). That single fact drives most string technique: you <i>read</i> with indices and pointers, and when you must <i>build</i>, you collect pieces in a list/array and join once at the end.</p>
   ${arrHtml('window'.split(''),{win:new Set([1,2,3,4]),cur:4,ptrs:{1:'L▼',4:'R▼'}})}
   <p><b>What it looks like:</b> the cells above are <code>"window"</code> as a character array. The highlighted span <code>s[1..4] = "indo"</code> is a <b>substring</b> — contiguous, defined by two indices. (A <i>subsequence</i> keeps order but may skip characters; confusing the two is a classic interview slip.) Almost every string algorithm is a disciplined way of moving L and R over cells like these.</p>
   <div class="teach-table-wrap"><table class="aux-t">
    <tr><th>Operation</th><th>How</th><th>Cost</th></tr>
    <tr><td>index s[i], length</td><td>direct access</td><td>O(1)</td></tr>
    <tr><td>slice s[l..r]</td><td>copies the characters</td><td>O(k) for k chars</td></tr>
    <tr><td>build by += in a loop</td><td>new string + copy each time</td><td>O(n²) worst case</td></tr>
    <tr><td>build pieces, join once</td><td>list/array append + join</td><td>O(n) total</td></tr>
    <tr><td>compare two strings</td><td>scan until first difference</td><td>O(n) worst case</td></tr>
    <tr><td>frequency count</td><td>one pass into a map/array</td><td>O(n)</td></tr>
    <tr><td>find pattern, naive</td><td>try every alignment</td><td>O(n·m)</td></tr>
    <tr><td>find pattern, KMP</td><td>precomputed fallback table</td><td>O(n+m)</td></tr></table></div>
   <p><b>Recognize it — trigger wording, then the move it calls for:</b></p>
   <ul>
    <li><b>Two pointers from both ends.</b> <i>Trigger:</i> the problem asks about the string versus its mirror image — &#8220;is <code>s</code> a palindrome after ignoring case and punctuation?&#8221; (as in <code>"A man, a plan, a canal: Panama"</code>), &#8220;reverse only the vowels of <code>s</code>&#8221;, or &#8220;can you delete at most one character to make it a palindrome?&#8221; <i>Why/move:</i> whatever must match sits symmetrically, so put L at the start and R at the end, skip characters the problem says to ignore, compare <code>s[L]</code> with <code>s[R]</code>, and step both inward. Each character is examined once: O(n) time, O(1) extra space, and no reversed copy is ever built.</li>
    <li><b>Sliding window.</b> <i>Trigger:</i> &#8220;longest / shortest <b>substring</b> such that &#8230;&#8221; — for example &#8220;longest substring without repeating characters&#8221;, &#8220;longest substring with at most K distinct characters&#8221;, or &#8220;shortest substring of <code>s</code> containing every character of <code>t</code>&#8221;. The word <i>substring</i> (contiguous) plus a constraint that only gets harder as the window grows is the tell. <i>Why/move:</i> R expands the window one character at a time; the moment the constraint breaks, L shrinks it (or jumps past the offending repeat) until it holds again. L never moves backward, so both pointers cross the string once: O(n) instead of checking all O(n²) substrings. This is the run stepped below.</li>
    <li><b>Frequency counting.</b> <i>Trigger:</i> order stops mattering and only the multiset of characters counts — &#8220;are <code>s</code> and <code>t</code> anagrams?&#8221; (<code>"anagram"</code> vs <code>"nagaram"</code>), &#8220;group these words so anagrams sit together&#8221;, or &#8220;can these letters be rearranged into a palindrome?&#8221; <i>Why/move:</i> tally each character once in a map (or the 26-slot array in the trick below), then compare, subtract, or hash the tallies. That replaces an O(n log n) sort of the letters with one O(n) pass, and the tally itself becomes a signature you can bucket words by.</li>
    <li><b>KMP pattern matching.</b> <i>Trigger:</i> &#8220;return the index of the first occurrence of <code>needle</code> in <code>haystack</code>&#8221;, especially when the text is long and the pattern is self-repetitive — searching for <code>"aaaaab"</code> inside <code>"aaaaaaaaaa&#8230;b"</code> makes the naive try-every-alignment scan recheck the same a&#8217;s at every shift, O(n·m). <i>Why/move:</i> precompute the pattern&#8217;s <b>LPS table</b> (for each position, the longest proper prefix that is also a suffix); on a mismatch, fall back within the pattern to the longest prefix already matched instead of restarting, so the text pointer <i>never moves backward</i> and the whole search is O(n+m). The KMP module in this group animates the table and the scan.</li>
    <li><b>Expand around center</b> (two pointers applied to palindromes). <i>Trigger:</i> &#8220;longest palindromic substring&#8221; or &#8220;count the palindromic substrings of <code>s</code>&#8221;. <i>Why/move:</i> every palindrome has a center, and there are only 2n−1 of them (each character, and each gap between characters); grow L and R outward from each center while characters match. O(n²) time, O(1) extra space — no table of substrings needed.</li>
   </ul>
   <p><b>Substring vs subsequence, once more, with examples:</b> &#8220;longest <i>substring</i> without repeats&#8221; is contiguous, so it is a sliding window. &#8220;Is <code>t</code> a <i>subsequence</i> of <code>s</code>?&#8221; may skip characters, so it is two pointers advancing through both strings (and &#8220;longest common subsequence&#8221; is dynamic programming). Reading that one word correctly picks the algorithm.</p>`,
  trick:{title:'a 26-slot array beats a hash map when the alphabet is known',
   body:`Frequency counting usually reaches for a hash map, but when the problem promises lowercase English letters, an array of 26 counters is strictly better: index it with <code>ch.charCodeAt(0) - 97</code> in JS or <code>ord(ch) - 97</code> in Python. No hashing, no key objects, and the space is <b>truly O(1)</b> — 26 slots no matter how long the string gets, where a map grows with the alphabet, O(alphabet) entries. It also doubles as an <b>anagram signature</b>: join the 26 counts into a string (or a Python tuple) and use it as a hash-map key, so grouping anagrams costs O(n·k) instead of sorting each word in O(n·k log k). The caveat is the promise itself: mixed case needs 52 slots, digits more, and full Unicode breaks the idea entirely — then the map (or Python's <code>Counter</code>) is the honest tool. Say which alphabet you're assuming out loud; interviewers love hearing the assumption named.`},
  langNote:`<b>Python:</b> <code>str</code> is immutable — build with a list of pieces and <code>''.join(pieces)</code>, never <code>+=</code> in a loop. <code>collections.Counter(s)</code> tallies characters in one call and compares directly with <code>==</code> for anagram checks. <code>ord(ch)</code> gives a character's code point for array indexing. <b>JavaScript:</b> strings are immutable too; build with an array and <code>join('')</code>. Indexing <code>s[i]</code> and <code>s.charCodeAt(i)</code> work on <b>UTF-16 code units</b>, not characters — and <code>s.split('')</code> tears surrogate pairs apart, splitting most emoji into two broken halves. Use <code>[...s]</code> or <code>Array.from(s)</code> to iterate by code point (combining marks and ZWJ emoji sequences can still split — that's grapheme-cluster territory). For counts, use a <code>Map</code>: a plain object coerces keys to strings and inherits prototype keys like <code>"constructor"</code>, both of which bite in counting code.`,
  problems:[
   {title:'Valid Palindrome',diff:'Easy',
    statement:'Given a string <code>s</code>, return <code>true</code> if it reads the same forward and backward after converting letters to lowercase and removing every non-alphanumeric character.',
    examples:['s = "A man, a plan, a canal: Panama" → true','s = "race a car" → false','s = " " → true'],
    constraints:'1 ≤ s.length ≤ 2·10⁵; printable ASCII characters.',
    brute:'Build the cleaned string (lowercase letters and digits only), reverse it, and compare the two strings. Simple and correct, but it allocates O(n) extra space for the cleaned copy and the reversed copy to answer a question that needs neither.',
    bruteCode:{js:[
     "function isPalindrome(s) {",
     "  const t = s.toLowerCase()",
     "    .replace(/[^a-z0-9]/g, '');",
     "  return t ===",
     "    [...t].reverse().join('');",
     "}"],
     py:[
     "def is_palindrome(s):",
     "    t = ''.join(c.lower()",
     "        for c in s if c.isalnum())",
     "    return t == t[::-1]"]},
    optimized:'<b>Two pointers from both ends.</b> L starts at the first character, R at the last; each skips over non-alphanumeric characters, then the two characters must match case-insensitively or the answer is false. Step both inward and repeat until they meet. This is the two-pointer recognition pattern above in its purest form.',
    optCode:{js:[
     "function isPalindrome(s) {",
     "  let l = 0, r = s.length - 1;",
     "  const ok = c => /[a-z0-9]/i",
     "    .test(c);",
     "  while (l < r) {",
     "    while (l < r && !ok(s[l])) l++;",
     "    while (l < r && !ok(s[r])) r--;",
     "    if (s[l].toLowerCase() !==",
     "        s[r].toLowerCase())",
     "      return false;",
     "    l++; r--;",
     "  }",
     "  return true;",
     "}"],
     py:[
     "def is_palindrome(s):",
     "    l, r = 0, len(s) - 1",
     "    while l < r:",
     "        while l < r and \\",
     "                not s[l].isalnum():",
     "            l += 1",
     "        while l < r and \\",
     "                not s[r].isalnum():",
     "            r -= 1",
     "        if s[l].lower() != \\",
     "                s[r].lower():",
     "            return False",
     "        l += 1",
     "        r -= 1",
     "    return True"]},
    complexity:'O(n) time — each pointer crosses the string once. O(1) extra space, versus O(n) for the build-and-reverse version.'},
   {title:'Longest Substring Without Repeating Characters',diff:'Medium · stepped below',
    statement:'Given a string <code>s</code>, return the length of the longest <b>substring</b> (contiguous) that contains no repeated character.',
    examples:['s = "abcabcbb" → 3  ("abc")','s = "bbbbb" → 1  ("b")','s = "pwwkew" → 3  ("wke")'],
    constraints:'0 ≤ s.length ≤ 5·10⁴; letters, digits, symbols, and spaces.',
    brute:'Check every substring for duplicates with a set: O(n²) substrings, each check up to O(n) — O(n³) naive, O(n²) if you extend each start until the first repeat. Either way, most of the work re-examines characters you already know about.',
    bruteCode:{js:[
     "function longestUnique(s) {",
     "  let best = 0;",
     "  for (let i = 0; i < s.length; i++) {",
     "    const seen = new Set();",
     "    for (let j = i; j < s.length; j++) {",
     "      if (seen.has(s[j])) break;",
     "      seen.add(s[j]);",
     "      best = Math.max(best,",
     "        j - i + 1);",
     "    }",
     "  }",
     "  return best;",
     "}"],
     py:[
     "def longest_unique(s):",
     "    best = 0",
     "    for i in range(len(s)):",
     "        seen = set()",
     "        for j in range(i, len(s)):",
     "            if s[j] in seen:",
     "                break",
     "            seen.add(s[j])",
     "            best = max(best, j - i + 1)",
     "    return best"]},
    optimized:'<b>Sliding window + last-seen map.</b> R scans once; the window <code>s[left..r]</code> is always repeat-free. When <code>s[r]</code> was seen before <i>inside</i> the window, jump <code>left</code> to just past that previous occurrence — one jump, no character-by-character shrink. The guard <code>last[ch] &gt;= left</code> matters: a stale occurrence already left of the window must not drag <code>left</code> backward. This is the run stepped below.',
    optCode:{js:[
     "function longestUnique(s) {",
     "  const last = new Map();",
     "  let left = 0, best = 0;",
     "  for (let r = 0; r < s.length; r++) {",
     "    const ch = s[r];",
     "    if (last.has(ch) &&",
     "        last.get(ch) >= left)",
     "      left = last.get(ch) + 1;",
     "    last.set(ch, r);",
     "    best = Math.max(best,",
     "      r - left + 1);",
     "  }",
     "  return best;",
     "}"],
     py:[
     "def longest_unique(s):",
     "    last = {}",
     "    left = best = 0",
     "    for r, ch in enumerate(s):",
     "        if ch in last and \\",
     "                last[ch] >= left:",
     "            left = last[ch] + 1",
     "        last[ch] = r",
     "        best = max(best,",
     "                   r - left + 1)",
     "    return best"]},
    complexity:'O(n) time — each index enters and leaves the window at most once. O(min(n, alphabet)) space for the map; with a known alphabet, a fixed array makes it O(1).'},
   {title:'Group Anagrams',diff:'Medium',
    statement:'Given an array of strings, group together the ones that are anagrams of each other (same letters, same counts, any order). Return the groups in any order.',
    examples:['["eat","tea","tan","ate","nat","bat"] → [["eat","tea","ate"],["tan","nat"],["bat"]]','[""] → [[""]]','["a"] → [["a"]]'],
    constraints:'1 ≤ number of words ≤ 10⁴; each word up to 100 lowercase letters in the classic version.',
    brute:'Compare every pair of words for anagram-ness (sort both, or count both): O(n²) pairs at O(k log k) or O(k) each. The pairwise structure is the waste — anagram-ness is an equivalence relation, so words should be bucketed, not compared.',
    bruteCode:{js:[
     "function groupAnagrams(ws) {",
     "  const used = ws.map(() => false);",
     "  const groups = [];",
     "  const key = w => [...w]",
     "    .sort().join('');",
     "  for (let i = 0; i < ws.length; i++) {",
     "    if (used[i]) continue;",
     "    const g = [ws[i]];",
     "    used[i] = true;",
     "    for (let j = i + 1;",
     "         j < ws.length; j++) {",
     "      if (!used[j] &&",
     "          key(ws[j]) === key(ws[i])) {",
     "        g.push(ws[j]);",
     "        used[j] = true;",
     "      }",
     "    }",
     "    groups.push(g);",
     "  }",
     "  return groups;",
     "}"],
     py:[
     "def group_anagrams(ws):",
     "    used = [False] * len(ws)",
     "    groups = []",
     "    for i, w in enumerate(ws):",
     "        if used[i]:",
     "            continue",
     "        g = [w]",
     "        used[i] = True",
     "        for j in range(i + 1, len(ws)):",
     "            if not used[j] and \\",
     "                    sorted(ws[j]) == \\",
     "                    sorted(w):",
     "                g.append(ws[j])",
     "                used[j] = True",
     "        groups.append(g)",
     "    return groups"]},
    optimized:'Compute a <b>signature</b> per word and use it as a hash-map key: either the sorted letters (<code>"eat" → "aet"</code>) or the 26-slot count array from the trick above, joined into a string/tuple. Append each word to its signature\'s list; the map\'s values are the answer.',
    optCode:{js:[
     "function groupAnagrams(ws) {",
     "  const map = new Map();",
     "  for (const w of ws) {",
     "    const cnt = Array(26).fill(0);",
     "    for (const ch of w)",
     "      cnt[ch.charCodeAt(0) - 97]++;",
     "    const key = cnt.join(',');",
     "    if (!map.has(key))",
     "      map.set(key, []);",
     "    map.get(key).push(w);",
     "  }",
     "  return [...map.values()];",
     "}"],
     py:[
     "def group_anagrams(ws):",
     "    groups = {}",
     "    for w in ws:",
     "        cnt = [0] * 26",
     "        for ch in w:",
     "            cnt[ord(ch) - 97] += 1",
     "        key = tuple(cnt)",
     "        groups.setdefault(",
     "            key, []).append(w)",
     "    return list(groups.values())"]},
    complexity:'O(n·k log k) time with sorted signatures, O(n·k) with count signatures (k = word length); O(n·k) space for the groups. Mentioning the count signature unprompted is the senior signal.'},
   {title:'Minimum Window Substring',diff:'Hard',
    statement:'Given strings <code>s</code> and <code>t</code>, return the shortest substring of <code>s</code> that contains every character of <code>t</code>, <b>including multiplicities</b> (if <code>t</code> has two <code>a</code>s, the window needs two). Return <code>""</code> if no such window exists.',
    examples:['s = "ADOBECODEBANC", t = "ABC" → "BANC"','s = "a", t = "a" → "a"','s = "a", t = "aa" → ""'],
    constraints:'1 ≤ s.length, t.length ≤ 10⁵; uppercase and lowercase letters.',
    brute:'Enumerate all O(n²) substrings and test each against t\'s counts: O(n³) naive, O(n²) with incremental counts. Correct, and hopeless at n = 10⁵.',
    bruteCode:{js:[
     "function minWindow(s, t) {",
     "  let best = '';",
     "  const need = {};",
     "  for (const c of t)",
     "    need[c] = (need[c] || 0) + 1;",
     "  for (let i = 0; i < s.length; i++) {",
     "    const have = {};",
     "    for (let j = i; j < s.length; j++) {",
     "      const c = s[j];",
     "      have[c] = (have[c] || 0) + 1;",
     "      const ok = Object.keys(need)",
     "        .every(k =>",
     "          (have[k] || 0) >= need[k]);",
     "      if (ok) {",
     "        const w = s.slice(i, j + 1);",
     "        if (!best ||",
     "            w.length < best.length)",
     "          best = w;",
     "        break;",
     "      }",
     "    }",
     "  }",
     "  return best;",
     "}"],
     py:[
     "def min_window(s, t):",
     "    from collections import Counter",
     "    need = Counter(t)",
     "    best = ''",
     "    for i in range(len(s)):",
     "        have = Counter()",
     "        for j in range(i, len(s)):",
     "            have[s[j]] += 1",
     "            if all(have[k] >= v",
     "                   for k, v in",
     "                   need.items()):",
     "                w = s[i:j + 1]",
     "                if (not best or",
     "                        len(w) <",
     "                        len(best)):",
     "                    best = w",
     "                break",
     "    return best"]},
    optimized:'<b>Sliding window with a "formed" counter.</b> Tally what <code>t</code> needs. Expand R, adding characters to the window tally; when a character\'s window count first reaches its needed count, increment <code>formed</code>. Once <code>formed</code> equals the number of distinct needed characters, the window is valid — record it if it\'s the smallest, then shrink from L until it stops being valid, and resume expanding. Each index moves once in each direction.',
    optCode:{js:[
     "function minWindow(s, t) {",
     "  const need = new Map();",
     "  for (const c of t)",
     "    need.set(c,",
     "      (need.get(c) || 0) + 1);",
     "  const have = new Map();",
     "  let formed = 0, left = 0;",
     "  let best = '';",
     "  for (let r = 0; r < s.length; r++) {",
     "    const c = s[r];",
     "    have.set(c,",
     "      (have.get(c) || 0) + 1);",
     "    if (need.has(c) &&",
     "        have.get(c) === need.get(c))",
     "      formed++;",
     "    while (formed === need.size) {",
     "      const w = s.slice(left, r + 1);",
     "      if (!best ||",
     "          w.length < best.length)",
     "        best = w;",
     "      const d = s[left++];",
     "      if (need.has(d) &&",
     "          have.get(d) === need.get(d))",
     "        formed--;",
     "      have.set(d, have.get(d) - 1);",
     "    }",
     "  }",
     "  return best;",
     "}"],
     py:[
     "def min_window(s, t):",
     "    from collections import Counter",
     "    need = Counter(t)",
     "    have = Counter()",
     "    formed = left = 0",
     "    best = ''",
     "    for r, c in enumerate(s):",
     "        have[c] += 1",
     "        if c in need and \\",
     "                have[c] == need[c]:",
     "            formed += 1",
     "        while formed == len(need):",
     "            w = s[left:r + 1]",
     "            if not best or \\",
     "                    len(w) < len(best):",
     "                best = w",
     "            d = s[left]",
     "            left += 1",
     "            if d in need and \\",
     "                    have[d] == need[d]:",
     "                formed -= 1",
     "            have[d] -= 1",
     "    return best"]},
    complexity:'O(n + m) time, O(alphabet) space for the two tallies. The formed-counter is the detail that keeps validity checks O(1) instead of rescanning the alphabet at every step.'}]},
 code:[
  'function longestUnique(s) {',
  '  const last = new Map();',
  '  let left = 0, best = 0;',
  '  let bestStart = 0;',
  '  for (let r = 0; r < s.length; r++) {',
  '    const ch = s[r];',
  '    if (last.has(ch) &&',
  '        last.get(ch) >= left)',
  '      left = last.get(ch) + 1;',
  '    last.set(ch, r);',
  '    if (r - left + 1 > best) {',
  '      best = r - left + 1;',
  '      bestStart = left;',
  '    }',
  '  }',
  '  return best; // best substring is',
  '  // s.slice(bestStart,',
  '  //   bestStart + best)',
  '}'],
 codePy:[
  'def longest_unique(s):',
  '    last = {}',
  '    left = best = 0',
  '    best_start = 0',
  '    for r, ch in enumerate(s):',
  '        if (ch in last and',
  '                last[ch] >= left):',
  '            left = last[ch] + 1',
  '        last[ch] = r',
  '        if r - left + 1 > best:',
  '            best = r - left + 1',
  '            best_start = left',
  '    return best  # s[best_start:',
  '    # best_start + best] is it'],
 build(inp){
  const chars=[...String(inp.s||'').replace(/\s/g,'')].slice(0,14);
  const s=chars.length?chars.join(''):'abcbad';
  const a=[...s],steps=[],last=new Map();
  let left=0,best=0,bestStart=0,r=-1,ch='—';
  const winStr=()=>r<0?'""':'"'+a.slice(left,r+1).join('')+'"';
  const bestStr=()=>best?'"'+a.slice(bestStart,bestStart+best).join('')+'"':'""';
  const lastStr=()=>last.size?'{'+[...last].map(([c,i])=>c+':'+i).join(', ')+'}':'{}';
  const snap=(explain,line,linePy,viewSt)=>steps.push({
    view:arrHtml(a,viewSt||{cur:r,
      win:new Set(a.map((_,i)=>i).filter(i=>i>=left&&i<=r)),
      ptrs:r<0?{0:'L▼'}:(left===r?{[left]:'L/R▼'}:{[left]:'L▼',[r]:'R▼'})}),
    aux:(last.size?tableHtml(['char','last index'],
        [...last].map(([c,i])=>[{v:c},{v:i}]))
      :'<p class="aux-empty">(last-seen map empty)</p>')
      +`<p>best so far: <b>${best}</b> ${esc(bestStr())}</p>`,
    out:[],explain,line,linePy,lines:{js:line,py:linePy},
    vars:[['s','"'+s+'"'],['left',String(left)],
      ['r',r<0?'—':String(r)],['ch',ch==='—'?'—':'"'+ch+'"'],
      ['last',lastStr()],['window',winStr()],
      ['best',String(best)],['best substring',bestStr()]]});
  snap(`Goal: the longest repeat-free substring of "${s}". R will scan once; the window s[left..r] stays repeat-free at all times, and last remembers where each character was most recently seen.`,2,2);
  for(r=0;r<a.length;r++){ch=a[r];
    const prev=last.has(ch)?last.get(ch):null;
    snap(prev===null
      ?`r=${r}, ch="${ch}" — never seen before. No repeat to fix; the window can simply grow to include it.`
      :prev>=left
      ?`r=${r}, ch="${ch}" — last seen at index ${prev}, which is inside the current window [${left}..${r-1}]. Including it as-is would repeat "${ch}", so left must jump past index ${prev}.`
      :`r=${r}, ch="${ch}" — last seen at index ${prev}, but that is already left of the window (left=${left}). A stale entry: it must NOT drag left backward. The >= left guard is what saves us here.`,5,4);
    if(prev!==null&&prev>=left){left=prev+1;
      snap(`Jump: left = last["${ch}"] + 1 = ${left}. Everything before that is discarded in one move — no shrinking one character at a time. The window is repeat-free again.`,8,7);}
    last.set(ch,r);
    snap(`Record last["${ch}"] = ${r}. Window is now s[${left}..${r}] = ${winStr()}, length ${r-left+1}, with no repeats.`,9,8);
    if(r-left+1>best){best=r-left+1;bestStart=left;
      snap(`Window length ${best} beats the previous best — best = ${best}, bestStart = ${bestStart} (${bestStr()}).`,11,10);}
    else snap(`Window length ${r-left+1} does not beat best = ${best} (${bestStr()}). Keep scanning; R only moves forward.`,10,9);
  }
  r=a.length-1;ch='—';
  snap(`Done. The longest repeat-free substring of "${s}" is ${bestStr()}, length ${best} — answer ${best}. R visited each index once and left never moved backward, so the scan is O(n).`,
    15,12,{done:new Set(a.map((_,i)=>i)
      .filter(i=>i>=bestStart&&i<bestStart+best)),
      ptrs:{[bestStart]:'best▼'}});
  steps[steps.length-1].out=[best];
  return steps;}};}

/* ---------- learn: learn-sorting.js ---------- */
ST.sortlearn={t:'Sorting — Learn It, Then Solve With It',tag:'Sorting · Teaching pilot',
 body:`<p>Sorting is the most reused subroutine in programming: sort first, and searching, deduplication, interval merging, and two-pointer scans all get easier. Learn what the guarantees actually are — the <b>n log n lower bound</b>, <b>stability</b>, <b>in-place</b> — which sort earns which, then debug a quicksort partition line by line below.</p>`};
function sortLearnModule(){return{
 langs:['js','py'],
 inputs:()=>[{id:'arr',label:'Array (Quicksort demo)',val:'7,2,9,4,1,8,3,6'}],
 auxTitle:'Partition state',
 teach:{
  concept:`
   <p><b>What is sorting?</b> Rearranging a collection so its elements are in order by some <b>key</b>, where order is decided by <b>comparisons</b>: "is a &lt; b?" Every classic sort is a strategy for asking as few of those questions as possible while moving elements into place. The bars below are the array <code>[5, 2, 8, 1, 7]</code> — sorting means making the bar heights rise left to right.</p>
   ${barsHtml([5,2,8,1,7],{cur:2})}
   <p><b>The lower bound: comparison sorts cannot beat O(n log n).</b> A comparison sort is a decision tree: each comparison branches left or right, and each leaf is one final ordering. There are n! possible orderings of n distinct elements, so the tree needs at least n! leaves — and a binary tree with n! leaves has height at least log<sub>2</sub>(n!), which grows as Θ(n log n). No cleverness with comparisons escapes this; merge sort, quicksort, and heapsort are all optimal up to constant factors. (The trick below shows the one loophole: stop comparing.)</p>
   <p><b>Stability:</b> a sort is <b>stable</b> if elements with equal keys keep their original relative order. Sorting records <code>(2,a), (1,b), (2,c)</code> by number stably gives <code>(1,b), (2,a), (2,c)</code> — a stays before c. This matters when you sort by one key, then another: sort by name, then stably by grade, and names stay alphabetical inside each grade. Merge sort and insertion sort are stable; quicksort, heapsort, and selection sort are not.</p>
   <p><b>In-place:</b> a sort is <b>in-place</b> if it needs only O(1) extra memory beyond the input. Heapsort and selection sort qualify outright; quicksort partitions in place but its recursion stack costs O(log n) on average. Merge sort on arrays needs an O(n) auxiliary buffer — the price of its guarantee and stability.</p>
   <div class="teach-table-wrap"><table class="aux-t">
    <tr><th>Sort</th><th>Best</th><th>Average</th><th>Worst</th><th>Extra space</th><th>Stable</th><th>Recognize it / use it when (example)</th></tr>
    <tr><td>Bubble</td><td>O(n)</td><td>O(n²)</td><td>O(n²)</td><td>O(1)</td><td>yes</td><td>Tiny or nearly sorted input, mainly teaching: <code>[1,2,3,5,4]</code> needs one swap of the adjacent inverted pair, and an early-exit pass with no swaps proves sortedness in O(n). Rarely the right production choice.</td></tr>
    <tr><td>Insertion</td><td>O(n)</td><td>O(n²)</td><td>O(n²)</td><td>O(1)</td><td>yes</td><td>Nearly sorted data, tiny runs, or items arriving one at a time: inserting <code>4</code> into the sorted hand <code>[1,3,5,7]</code> shifts only 5 and 7. Hybrid sorts (Timsort included) finish small runs with it for exactly this reason.</td></tr>
    <tr><td>Selection</td><td>O(n²)</td><td>O(n²)</td><td>O(n²)</td><td>O(1)</td><td>no</td><td>When <i>writes</i> are expensive but comparisons are cheap: it makes at most n−1 swaps (e.g. sorting records stored in flash memory), and stopping after k passes gives the k smallest, as in &#8220;the 3 cheapest items&#8221; from <code>[29,10,14,37,13]</code>.</td></tr>
    <tr><td>Shell</td><td>O(n log n)</td><td>gap-dependent</td><td>O(n²)</td><td>O(1)</td><td>no</td><td>Medium-size arrays when you want in-place, simple code that beats insertion sort: sorting <code>[8,1,7,2,6,3,5,4]</code> with gaps 4, 2, 1 first moves small values far left in a few insertion passes, so the final gap-1 pass has little left to shift. A classic embedded-systems choice.</td></tr>
    <tr><td>Merge</td><td>O(n log n)</td><td>O(n log n)</td><td>O(n log n)</td><td>O(n)</td><td>yes</td><td>Stability required, linked lists, or data too big for memory: sort students by name, then stably by grade, and names stay alphabetical inside each grade; merging two sorted files on disk is the same merge step with no random access.</td></tr>
    <tr><td>Quick</td><td>O(n log n)</td><td>O(n log n)</td><td>O(n²)</td><td>O(log n) stack</td><td>no</td><td>General-purpose in-place sorting where average speed matters: partition <code>[7,2,9,4,1,8,3,6]</code> around a pivot so it lands in its final slot, then recurse on each side — the run stepped below. The same partition powers quickselect (&#8220;kth largest&#8221; in average O(n)).</td></tr>
    <tr><td>Heap</td><td>O(n log n)</td><td>O(n log n)</td><td>O(n log n)</td><td>O(1)</td><td>no</td><td>Guaranteed O(n log n) with O(1) extra space, or repeated &#8220;give me the current maximum&#8221;: build a max-heap once, then each extraction (largest remaining job, next deadline) costs O(log n). Its jumps around the array are cache-hostile, so quicksort usually beats it in practice.</td></tr>
    <tr><td>Counting</td><td>O(n+k)</td><td>O(n+k)</td><td>O(n+k)</td><td>O(n+k)</td><td>yes</td><td>Keys from a small integer range: sorting a million exam scores that all lie in 0–100, or ages in 0–120 — tally how many of each value exist and write them back out, no comparisons at all.</td></tr>
    <tr><td>Radix</td><td>O(d·(n+b))</td><td>O(d·(n+b))</td><td>O(d·(n+b))</td><td>O(n+b)</td><td>yes</td><td>Many fixed-width keys: sorting a million 10-digit phone numbers or 5-digit ZIP codes one digit at a time (least significant first, each pass a stable counting sort) beats n log n comparisons when d is small.</td></tr></table></div>
   <p><b>When to use which — trigger first, then the move:</b></p>
   <ul>
    <li><b>Default, general-purpose</b> (&#8220;sort these 10,000 records by date&#8221;): your language&#8217;s built-in sort (Timsort in Python, TimSort-style in JS engines) — a hybrid tuned far beyond anything you will write by hand. Hand-write a sort only when the problem forbids the built-in or needs a twist it cannot express.</li>
    <li><b>Nearly sorted or tiny input</b> (a leaderboard that changes by one score, a run of under ~30 elements): insertion sort, because its best case is O(n), it is stable and in-place, and each new element shifts only past the few larger ones before it.</li>
    <li><b>Stability, linked lists, or external (disk) data</b> (sort by grade but keep alphabetical order inside a grade; merge sorted log files too big for RAM): merge sort — guaranteed O(n log n), stable, and on linked lists O(1) extra space since merging is just pointer rewiring.</li>
    <li><b>In-place and fast on average</b> (&#8220;sort this array, O(1) extra space, no built-in&#8221;): quicksort. The partition step stepped below is also the core step of <b>quickselect</b> (&#8220;find the kth largest&#8221; in average O(n): partition, then recurse into only the side containing k) and of Dutch-flag partitioning (Sort Colors, below).</li>
    <li><b>Guaranteed O(n log n) with O(1) space</b> (a hard real-time deadline where quicksort&#8217;s O(n²) worst case is unacceptable): heapsort — accepting that its cache-hostile jumps usually make it slower than quicksort when the worst case is merely unlikely.</li>
    <li><b>Small integer range or fixed-width keys</b> (scores 0–100; 10-digit phone numbers): counting sort (range size k) or radix sort (d digits, base b) — see the trick below. Bubble and selection sort survive mainly as teaching tools, selection keeping one real virtue: at most n−1 swaps when writes are expensive.</li>
   </ul>
   <p><b>Recognize it — &#8220;sort first&#8221; is itself the pattern:</b> when the problem says &#8220;merge the overlapping intervals <code>[[1,3],[2,6],[8,10]]</code>&#8221;, &#8220;find three numbers that sum to zero&#8221; (3Sum), or &#8220;can one person attend all these meetings?&#8221;, the move is to sort by the right key (start time; value) so the answer becomes one linear sweep with two pointers or a running interval — sorting converts a global question into a local one about neighbors. When the ordering rule itself is the puzzle (&#8220;arrange <code>[3,30,34]</code> to form the largest number&#8221;), the move is a custom comparator redefining &#8220;&lt;&#8221;. And when the problem asks only for the &#8220;kth largest&#8221;, ask whether you need full order at all — quickselect or a size-k heap is usually the cheaper tool.</p>`,
  trick:{title:'counting and radix sort beat n log n by refusing to compare',
   body:`The Ω(n log n) lower bound has a hidden assumption: the algorithm learns about the input <b>only by comparing pairs</b>. Counting sort breaks the assumption — it uses each value <i>as an address</i>. If values lie in a range of size k, tally how many of each value exist, prefix-sum the tallies into ending positions, and place every element directly where it belongs: <b>O(n+k)</b>, no comparisons at all. Radix sort extends the idea to wide keys by running a stable counting pass per digit, least significant first: <b>O(d·(n+b))</b> for d digits in base b. The catch is in the parameters: counting sort dies when k dwarfs n (sorting three phone numbers needs a billion slots), and radix sort needs fixed-width, digit-decomposable keys. So the lower bound stands — for comparison sorts. When the keys themselves carry usable structure, you are playing a different game, and linear time is on the table.`},
  langNote:`<b>Python:</b> <code>sorted(a)</code> returns a <i>new</i> list; <code>a.sort()</code> sorts in place and returns <code>None</code>. Both use <b>Timsort</b> — stable, and O(n) on already- or nearly-sorted data because it detects existing runs. The <code>key=</code> parameter takes a function computing each element's sort key once (<code>key=len</code>, or tuples like <code>key=lambda x: (x.grade, x.name)</code> for multi-key sorts); prefer it over comparators, which need <code>functools.cmp_to_key</code> and are slower. <b>JavaScript:</b> <code>Array.prototype.sort</code> <b>mutates in place</b> (copy first with <code>[...a].sort(...)</code> if the original must survive) and — the famous trap — its <b>default order is lexicographic</b>, converting elements to strings: <code>[10, 2, 1].sort()</code> gives <code>[1, 10, 2]</code> because <code>"10" &lt; "2"</code>. Always pass a comparator for numbers: <code>(a, b) =&gt; a - b</code> ascending, <code>(a, b) =&gt; b - a</code> descending. Modern JS (ES2019+) guarantees sort is <b>stable</b>, so equal elements keep their order just like Python.`,
  problems:[
   {title:'Sort Array By Parity',diff:'Easy',
    statement:'Given an integer array <code>nums</code>, move all the even integers to the front of the array followed by all the odd integers. Return any array that satisfies this condition.',
    examples:['nums = [3,1,2,4] → [2,4,3,1] (any even-first order)','nums = [0] → [0]'],
    constraints:'1 ≤ nums.length ≤ 5000; 0 ≤ nums[i] ≤ 5000.',
    brute:'Collect the evens into a new array, collect the odds into another, and concatenate them. O(n) time and obviously correct, but it spends O(n) extra space and two passes on a problem whose whole point is partitioning in place.',
    bruteCode:{js:[
     "function sortArrayByParity(nums) {",
     "  const evens = nums.filter(",
     "    x => x % 2 === 0);",
     "  const odds = nums.filter(",
     "    x => x % 2 !== 0);",
     "  return evens.concat(odds);",
     "}"],
     py:[
     "def sort_array_by_parity(nums):",
     "    evens = [x for x in nums",
     "             if x % 2 == 0]",
     "    odds = [x for x in nums",
     "            if x % 2 != 0]",
     "    return evens + odds"]},
    optimized:'<b>Two-pointer partition — quicksort&#8217;s idea with parity as the pivot rule.</b> <code>lo</code> scans from the left for an odd number that does not belong in front, <code>hi</code> scans from the right for an even number that does; swap them and both regions grow. When the pointers meet, every even sits before every odd.',
    optCode:{js:[
     "function sortArrayByParity(nums) {",
     "  let lo = 0;",
     "  let hi = nums.length - 1;",
     "  while (lo < hi) {",
     "    if (nums[lo] % 2 === 0) {",
     "      lo++;",
     "    } else if (nums[hi] % 2 !== 0) {",
     "      hi--;",
     "    } else {",
     "      [nums[lo], nums[hi]] =",
     "        [nums[hi], nums[lo]];",
     "      lo++;",
     "      hi--;",
     "    }",
     "  }",
     "  return nums;",
     "}"],
     py:[
     "def sort_array_by_parity(nums):",
     "    lo, hi = 0, len(nums) - 1",
     "    while lo < hi:",
     "        if nums[lo] % 2 == 0:",
     "            lo += 1",
     "        elif nums[hi] % 2 != 0:",
     "            hi -= 1",
     "        else:",
     "            nums[lo], nums[hi] = \\",
     "                nums[hi], nums[lo]",
     "            lo += 1",
     "            hi -= 1",
     "    return nums"]},
    complexity:'O(n) time, O(1) extra space (the optimized code rearranges the input array; copy it first if the caller needs the original). Recognizing &#8220;group by a yes/no property&#8221; as a partition is the transferable skill.'},
   {title:'Sort an Array',diff:'Medium · stepped below',
    statement:'Given an array of integers <code>nums</code>, sort it in ascending order and return it. Solve it <b>without</b> any built-in sort function, in O(n log n) time with the smallest extra space you can manage.',
    examples:['nums = [5,2,3,1] → [1,2,3,5]','nums = [5,1,1,2,0,0] → [0,0,1,1,2,5]'],
    constraints:'1 ≤ nums.length ≤ 5·10⁴; −5·10⁴ ≤ nums[i] ≤ 5·10⁴.',
    brute:'Bubble sort: repeatedly sweep through the array swapping each adjacent out-of-order pair, so the largest remaining value bubbles to the end each pass. Correct, in place, and O(n²) — at n = 5·10⁴ that is roughly a billion comparisons, far too slow.',
    bruteCode:{js:[
     "function sortArray(nums) {",
     "  const a = [...nums];",
     "  for (let i = 0; i < a.length; i++) {",
     "    for (let j = 0;",
     "         j + 1 < a.length - i; j++) {",
     "      if (a[j] > a[j + 1]) {",
     "        [a[j], a[j + 1]] =",
     "          [a[j + 1], a[j]];",
     "      }",
     "    }",
     "  }",
     "  return a;",
     "}"],
     py:[
     "def sort_array(nums):",
     "    a = list(nums)",
     "    for i in range(len(a)):",
     "        for j in range(",
     "                len(a) - 1 - i):",
     "            if a[j] > a[j + 1]:",
     "                a[j], a[j + 1] = \\",
     "                    a[j + 1], a[j]",
     "    return a"]},
    optimized:'<b>Quicksort.</b> Pick a pivot (the last element of the range in the stepped run below), partition the range so everything smaller than the pivot sits left of a boundary <code>i</code> and everything else right of it, swap the pivot into index <code>i</code> — its final sorted position — then recurse on the two sides, which never interact again. This is the run stepped below. One production caveat: a fixed last-element pivot degrades to O(n²) on already-sorted input, so real implementations choose the pivot randomly or by median-of-three; the code here matches the stepped version so you can trace it.',
    optCode:{js:[
     "function sortArray(nums) {",
     "  const a = [...nums];",
     "  function qs(lo, hi) {",
     "    if (lo >= hi) return;",
     "    const pivot = a[hi];",
     "    let i = lo;",
     "    for (let j = lo; j < hi; j++) {",
     "      if (a[j] < pivot) {",
     "        [a[i], a[j]] = [a[j], a[i]];",
     "        i++;",
     "      }",
     "    }",
     "    [a[i], a[hi]] = [a[hi], a[i]];",
     "    qs(lo, i - 1);",
     "    qs(i + 1, hi);",
     "  }",
     "  qs(0, a.length - 1);",
     "  return a;",
     "}"],
     py:[
     "def sort_array(nums):",
     "    a = list(nums)",
     "    def qs(lo, hi):",
     "        if lo >= hi:",
     "            return",
     "        pivot = a[hi]",
     "        i = lo",
     "        for j in range(lo, hi):",
     "            if a[j] < pivot:",
     "                a[i], a[j] = a[j], a[i]",
     "                i += 1",
     "        a[i], a[hi] = a[hi], a[i]",
     "        qs(lo, i - 1)",
     "        qs(i + 1, hi)",
     "    qs(0, len(a) - 1)",
     "    return a"]},
    complexity:'Average O(n log n) time, O(n²) worst case with consistently bad pivots; O(log n) average recursion stack, O(1) other extra space because partitioning is in place.'},
   {title:'Sort Colors (Dutch National Flag)',diff:'Medium',
    statement:'Given an array containing only the values <code>0</code>, <code>1</code>, and <code>2</code> (think red, white, blue), sort it <b>in place</b> so all 0s come first, then 1s, then 2s. Follow-up interviewers insist on: one pass, O(1) extra space, no built-in sort.',
    examples:['[2,0,2,1,1,0] → [0,0,1,1,2,2]','[2,0,1] → [0,1,2]'],
    constraints:'1 ≤ n ≤ 300 in the classic version (design for n up to 10⁵); every value is 0, 1, or 2.',
    brute:'Count the 0s, 1s, and 2s, then overwrite the array in order: O(n) time, O(1) space — but two passes, and it only works because the values are known in advance. A built-in sort is O(n log n) and ignores the structure entirely.',
    bruteCode:{js:[
     "function sortColors(nums) {",
     "  const cnt = [0, 0, 0];",
     "  for (const x of nums) cnt[x]++;",
     "  let i = 0;",
     "  for (let v = 0; v < 3; v++) {",
     "    while (cnt[v]-- > 0)",
     "      nums[i++] = v;",
     "  }",
     "  return nums;",
     "}"],
     py:[
     "def sort_colors(nums):",
     "    cnt = [0, 0, 0]",
     "    for x in nums:",
     "        cnt[x] += 1",
     "    i = 0",
     "    for v in range(3):",
     "        for _ in range(cnt[v]):",
     "            nums[i] = v",
     "            i += 1",
     "    return nums"]},
    optimized:'<b>Three-way partition (Dutch national flag):</b> pointers <code>lo</code>, <code>mid</code>, <code>hi</code> maintain four regions — <code>[0..lo)</code> all 0s, <code>[lo..mid)</code> all 1s, <code>(hi..n)</code> all 2s, and <code>[mid..hi]</code> unexamined. Examine <code>a[mid]</code>: a 0 swaps to <code>lo</code> (both advance), a 1 just advances <code>mid</code>, a 2 swaps to <code>hi</code> (<code>hi</code> retreats). It is quicksort\'s partition idea with two pivots instead of one.',
    optCode:{js:[
     "function sortColors(nums) {",
     "  let lo = 0, mid = 0;",
     "  let hi = nums.length - 1;",
     "  while (mid <= hi) {",
     "    if (nums[mid] === 0) {",
     "      [nums[lo], nums[mid]] =",
     "        [nums[mid], nums[lo]];",
     "      lo++;",
     "      mid++;",
     "    } else if (nums[mid] === 1) {",
     "      mid++;",
     "    } else {",
     "      [nums[mid], nums[hi]] =",
     "        [nums[hi], nums[mid]];",
     "      hi--;",
     "    }",
     "  }",
     "  return nums;",
     "}"],
     py:[
     "def sort_colors(nums):",
     "    lo = mid = 0",
     "    hi = len(nums) - 1",
     "    while mid <= hi:",
     "        if nums[mid] == 0:",
     "            nums[lo], nums[mid] = \\",
     "                nums[mid], nums[lo]",
     "            lo += 1",
     "            mid += 1",
     "        elif nums[mid] == 1:",
     "            mid += 1",
     "        else:",
     "            nums[mid], nums[hi] = \\",
     "                nums[hi], nums[mid]",
     "            hi -= 1",
     "    return nums"]},
    complexity:'O(n) time in a single pass, O(1) extra space. The region invariant is the whole proof — state it before coding and the edge cases take care of themselves.',
    trick:{title:'after swapping with hi, do not advance mid',
     body:`The classic Dutch-flag bug: when <code>a[mid]</code> is 2, you swap it with <code>a[hi]</code> and retreat <code>hi</code> — but the element that just arrived at <code>mid</code> came from the <b>unexamined</b> region, so <code>mid</code> must stay put and examine it next. Advancing anyway can strand a 0 in the 1s region. The asymmetry with the 0 case is the point: swapping with <code>lo</code> brings back an element already known to be a 1 (it sat in <code>[lo..mid)</code>), so advancing both is safe there. One direction swaps with known territory, the other with unknown — that is why the pointer rules differ.`}},
   {title:'Merge Intervals',diff:'Medium',
    statement:'Given a list of intervals <code>[start, end]</code> that may overlap, merge them into the smallest set of non-overlapping intervals covering exactly the same ranges.',
    examples:['[[1,3],[2,6],[8,10],[15,18]] → [[1,6],[8,10],[15,18]]','[[1,4],[4,5]] → [[1,5]]'],
    constraints:'1 ≤ number of intervals ≤ 10⁴; start ≤ end for each.',
    brute:'Repeatedly scan for any overlapping pair and merge them until none overlap: O(n²) pair checks in the worst case, and fiddly bookkeeping about which intervals are still alive.',
    bruteCode:{js:[
     "function merge(intervals) {",
     "  const a = intervals.map(",
     "    x => [...x]);",
     "  let changed = true;",
     "  while (changed) {",
     "    changed = false;",
     "    outer:",
     "    for (let i = 0; i < a.length; i++) {",
     "      for (let j = i + 1;",
     "           j < a.length; j++) {",
     "        const [s1, e1] = a[i];",
     "        const [s2, e2] = a[j];",
     "        if (s1 <= e2 && s2 <= e1) {",
     "          a[i] = [Math.min(s1, s2),",
     "                  Math.max(e1, e2)];",
     "          a.splice(j, 1);",
     "          changed = true;",
     "          break outer;",
     "        }",
     "      }",
     "    }",
     "  }",
     "  return a.sort((x, y) => x[0] - y[0]);",
     "}"],
     py:[
     "def merge(intervals):",
     "    a = [list(x) for x in intervals]",
     "    changed = True",
     "    while changed:",
     "        changed = False",
     "        for i in range(len(a)):",
     "            hit = False",
     "            for j in range(i + 1,",
     "                           len(a)):",
     "                s1, e1 = a[i]",
     "                s2, e2 = a[j]",
     "                if s1 <= e2 and \\",
     "                        s2 <= e1:",
     "                    a[i] = [min(s1, s2),",
     "                            max(e1, e2)]",
     "                    del a[j]",
     "                    changed = True",
     "                    hit = True",
     "                    break",
     "            if hit:",
     "                break",
     "    return sorted(a)"]},
    optimized:'<b>Sort by start, then sweep once.</b> After sorting, any interval that overlaps the running merged interval must be the very next one — there is nowhere else for it to hide. If its start is ≤ the current end, extend the end to the max of the two; otherwise close the current interval and start a new one. Sorting is the insight; the sweep is bookkeeping.',
    optCode:{js:[
     "function merge(intervals) {",
     "  const a = intervals.map(",
     "    x => [...x]);",
     "  a.sort((x, y) => x[0] - y[0]);",
     "  const out = [];",
     "  for (const [s, e] of a) {",
     "    const last = out[out.length - 1];",
     "    if (last && s <= last[1]) {",
     "      last[1] = Math.max(last[1], e);",
     "    } else {",
     "      out.push([s, e]);",
     "    }",
     "  }",
     "  return out;",
     "}"],
     py:[
     "def merge(intervals):",
     "    a = sorted(intervals)",
     "    out = []",
     "    for s, e in a:",
     "        if out and s <= out[-1][1]:",
     "            out[-1][1] = max(",
     "                out[-1][1], e)",
     "        else:",
     "            out.append([s, e])",
     "    return out"]},
    complexity:'O(n log n) time, dominated by the sort; O(n) space for the output (O(log n) to O(n) for the sort itself). The same sort-then-sweep skeleton solves insert-interval and meeting-rooms variants.'},
   {title:'Largest Number',diff:'Medium',
    statement:'Given a list of non-negative integers, arrange them in some order and concatenate their decimal strings to form the <b>largest possible number</b>. Return it as a string (it can be far too big for any numeric type).',
    examples:['[10,2] → "210"','[3,30,34,5,9] → "9534330"','[0,0] → "0"'],
    constraints:'1 ≤ number of integers ≤ 100; each value up to 10⁹ in the classic version.',
    brute:'Try every permutation, concatenate, keep the maximum: n! orderings — dead by n = 11. Even smarter brute force has nothing to grab onto; the structure has to come from the ordering rule itself.',
    bruteCode:{js:[
     "function largestNumber(nums) {",
     "  const a = nums.map(String);",
     "  let best = '0';",
     "  function go(i) {",
     "    if (i === a.length) {",
     "      const cur = a.join('');",
     "      if (cur.length > best.length ||",
     "          (cur.length === best.length &&",
     "           cur > best))",
     "        best = cur;",
     "      return;",
     "    }",
     "    for (let j = i; j < a.length; j++) {",
     "      [a[i], a[j]] = [a[j], a[i]];",
     "      go(i + 1);",
     "      [a[i], a[j]] = [a[j], a[i]];",
     "    }",
     "  }",
     "  go(0);",
     "  return best.replace(",
     "    /^0+(?=\\d)/, '');",
     "}"],
     py:[
     "def largest_number(nums):",
     "    from itertools import permutations",
     "    a = [str(x) for x in nums]",
     "    best = max(''.join(p)",
     "               for p in permutations(a))",
     "    return best.lstrip('0') or '0'"]},
    optimized:'<b>Sort with a custom comparator:</b> <code>a</code> should come before <code>b</code> exactly when the concatenation <code>"a"+"b"</code> is larger than <code>"b"+"a"</code> (compare as strings — equal length, so lexicographic works). Sorting descending by that rule and joining gives the answer; if the result starts with <code>0</code>, everything was zero, so return <code>"0"</code>. The exchange argument is the proof sketch: in an optimal arrangement every adjacent pair must already satisfy the rule, or swapping that pair improves it.',
    optCode:{js:[
     "function largestNumber(nums) {",
     "  const a = nums.map(String);",
     "  a.sort((x, y) =>",
     "    (y + x) > (x + y) ? 1 :",
     "    (y + x) < (x + y) ? -1 : 0);",
     "  const out = a.join('');",
     "  return out[0] === '0' ? '0' : out;",
     "}"],
     py:[
     "def largest_number(nums):",
     "    from functools import cmp_to_key",
     "    a = [str(x) for x in nums]",
     "    def cmp(x, y):",
     "        if x + y > y + x:",
     "            return -1",
     "        if x + y < y + x:",
     "            return 1",
     "        return 0",
     "    a.sort(key=cmp_to_key(cmp))",
     "    out = ''.join(a)",
     "    return '0' if out[0] == '0' \\",
     "        else out"]},
    complexity:'O(n log n) comparisons, each comparing concatenations of length up to 2L (L = digits per number), so O(L·n log n) time and O(n·L) space for the strings. In Python this is the rare case that genuinely needs <code>functools.cmp_to_key</code>; in JS it is a comparator like <code>(x, y) =&gt; (y+x) &gt; (x+y) ? 1 : -1</code> on the string forms.'},
   {title:'Count of Smaller Numbers After Self',diff:'Hard',
    statement:'Given an integer array <code>nums</code>, return an array <code>counts</code> where <code>counts[i]</code> is the number of smaller elements to the <b>right</b> of <code>nums[i]</code> (indices j &gt; i with nums[j] &lt; nums[i]).',
    examples:['nums = [5,2,6,1] → [2,1,1,0]','nums = [-1] → [0]','nums = [-1,-1] → [0,0]'],
    constraints:'1 ≤ nums.length ≤ 10⁵; −10⁴ ≤ nums[i] ≤ 10⁴.',
    brute:'For each index i, scan everything to its right and count how many values are smaller: O(n²) comparisons. At n = 10⁵ that is about 5·10⁹ checks — the structure of the question (smaller, and to the right) has to be exploited, not just scanned.',
    bruteCode:{js:[
     "function countSmaller(nums) {",
     "  const ans = [];",
     "  for (let i = 0; i < nums.length; i++) {",
     "    let cnt = 0;",
     "    for (let j = i + 1;",
     "         j < nums.length; j++) {",
     "      if (nums[j] < nums[i]) cnt++;",
     "    }",
     "    ans.push(cnt);",
     "  }",
     "  return ans;",
     "}"],
     py:[
     "def count_smaller(nums):",
     "    ans = []",
     "    for i, x in enumerate(nums):",
     "        cnt = 0",
     "        for y in nums[i + 1:]:",
     "            if y < x:",
     "                cnt += 1",
     "        ans.append(cnt)",
     "    return ans"]},
    optimized:'<b>Merge sort carrying original indices.</b> Sort pairs <code>(value, index)</code> by value. During a merge, the left half all sit at earlier positions than the right half, so whenever an element is taken from the right half (it is smaller than the current left element), it is a smaller element to the right of <i>every</i> left element still waiting. Keep a running <code>taken</code> count of right elements merged so far and add it to each left element&#8217;s answer as that element is merged. The merge does the counting as a side effect of sorting.',
    optCode:{js:[
     "function countSmaller(nums) {",
     "  const ans = nums.map(() => 0);",
     "  const a = nums.map(",
     "    (v, i) => [v, i]);",
     "  function sort(arr) {",
     "    if (arr.length < 2) return arr;",
     "    const mid = arr.length >> 1;",
     "    const L = sort(arr.slice(0, mid));",
     "    const R = sort(arr.slice(mid));",
     "    const out = [];",
     "    let i = 0, j = 0, taken = 0;",
     "    while (i < L.length &&",
     "           j < R.length) {",
     "      if (R[j][0] < L[i][0]) {",
     "        taken++;",
     "        out.push(R[j++]);",
     "      } else {",
     "        ans[L[i][1]] += taken;",
     "        out.push(L[i++]);",
     "      }",
     "    }",
     "    while (i < L.length) {",
     "      ans[L[i][1]] += taken;",
     "      out.push(L[i++]);",
     "    }",
     "    while (j < R.length)",
     "      out.push(R[j++]);",
     "    return out;",
     "  }",
     "  sort(a);",
     "  return ans;",
     "}"],
     py:[
     "def count_smaller(nums):",
     "    ans = [0] * len(nums)",
     "    a = [(v, i)",
     "         for i, v in enumerate(nums)]",
     "    def sort(arr):",
     "        if len(arr) < 2:",
     "            return arr",
     "        mid = len(arr) // 2",
     "        left = sort(arr[:mid])",
     "        right = sort(arr[mid:])",
     "        out = []",
     "        i = j = taken = 0",
     "        while i < len(left) and \\",
     "                j < len(right):",
     "            if right[j][0] < \\",
     "                    left[i][0]:",
     "                taken += 1",
     "                out.append(right[j])",
     "                j += 1",
     "            else:",
     "                ans[left[i][1]] += taken",
     "                out.append(left[i])",
     "                i += 1",
     "        while i < len(left):",
     "            ans[left[i][1]] += taken",
     "            out.append(left[i])",
     "            i += 1",
     "        out.extend(right[j:])",
     "        return out",
     "    sort(a)",
     "    return ans"]},
    complexity:'O(n log n) time, O(n) extra space for the pairs and merge output. The same skeleton counts inversions and solves Reverse Pairs — &#8220;count pairs (i, j), i &lt; j, with a value condition&#8221; is a merge-sort recognition trigger.'}]},
 code:[
  'function quicksort(a, lo, hi) {',
  '  if (lo >= hi) return a;',
  '  const pivot = a[hi];',
  '  let i = lo; // a[lo..i) < pivot',
  '  for (let j = lo; j < hi; j++) {',
  '    if (a[j] < pivot) {',
  '      [a[i], a[j]] = [a[j], a[i]];',
  '      i++;',
  '    }',
  '  }',
  '  [a[i], a[hi]] = [a[hi], a[i]];',
  '  quicksort(a, lo, i - 1);',
  '  quicksort(a, i + 1, hi);',
  '  return a;',
  '}'],
 codePy:[
  'def quicksort(a, lo, hi):',
  '    if lo >= hi:',
  '        return a',
  '    pivot = a[hi]',
  '    i = lo  # a[lo:i] < pivot',
  '    for j in range(lo, hi):',
  '        if a[j] < pivot:',
  '            a[i], a[j] = a[j], a[i]',
  '            i += 1',
  '    a[i], a[hi] = a[hi], a[i]',
  '    quicksort(a, lo, i - 1)',
  '    quicksort(a, i + 1, hi)',
  '    return a'],
 build(inp){
  const a=parseNums(inp.arr||'',[7,2,9,4,1,8,3,6]).slice(0,9)
    .map(v=>Math.max(1,Math.min(99,Math.round(v))));
  const steps=[],done=new Set();
  let cmp=0,swp=0;
  let frame={lo:0,hi:a.length-1,pivot:null,i:null,j:null};
  const snap=(explain,line,linePy,cur)=>steps.push({
    view:barsHtml(a,{cur:cur==null?-1:cur,
      curSet:frame.pivot==null?null:new Set([frame.hi]),
      done:new Set(done),
      win:new Set(a.map((_,k)=>k)
        .filter(k=>k>=frame.lo&&k<=frame.hi))}),
    aux:tableHtml(['',''],[
      [{v:'range'},{v:`[${frame.lo}..${frame.hi}]`}],
      [{v:'pivot'},{v:frame.pivot==null?'—':
        frame.pivot+' (at index '+frame.hi+')'}],
      [{v:'boundary i'},{v:frame.i==null?'—':frame.i}],
      [{v:'comparisons'},{v:cmp}],[{v:'swaps'},{v:swp}]]),
    out:[],explain,line,linePy,lines:{js:line,py:linePy},
    vars:[['a',fmtArr(a)],['lo',String(frame.lo)],
      ['hi',String(frame.hi)],
      ['pivot',frame.pivot==null?'—':String(frame.pivot)],
      ['i',frame.i==null?'—':String(frame.i)],
      ['j',frame.j==null?'—':String(frame.j)],
      ['comparisons',String(cmp)],['swaps',String(swp)]]});
  snap(`Quicksort ${fmtArr(a)}: partition around a pivot so it lands in its final position, then recurse on each side independently. Green bars are home forever; the highlighted range is the one being partitioned.`,0,0);
  (function qs(lo,hi){
    if(lo>hi)return;
    if(lo===hi){frame={lo,hi,pivot:null,i:null,j:null};
      done.add(lo);
      snap(`Range [${lo}..${hi}] has a single element, ${a[lo]} — trivially sorted, it is home. Return.`,1,1,lo);
      return;}
    const pivot=a[hi];let i=lo;
    frame={lo,hi,pivot,i,j:null};
    snap(`Partition [${lo}..${hi}] around pivot ${pivot} (the last element, highlighted). Boundary i=${i}: everything in a[${lo}..i) is < ${pivot}, everything in a[i..j) is ≥ ${pivot}. Scan j from ${lo} to ${hi-1}.`,3,4,hi);
    for(let j=lo;j<hi;j++){cmp++;frame={lo,hi,pivot,i,j};
      if(a[j]<pivot){const self=i===j;
        if(!self){[a[i],a[j]]=[a[j],a[i]];swp++;}
        const oldI=i;i++;frame={lo,hi,pivot,i,j};
        snap(self
          ?`a[${j}]=${a[j]} < pivot ${pivot}, and it is already at the boundary (i=j=${j}) — the swap is with itself, a no-op. Advance i to ${i}; the < ${pivot} region grows.`
          :`a[${j}]=${a[oldI]} < pivot ${pivot} — swap it across the boundary to index ${oldI}, advance i to ${i}. Now a[${lo}..${i}) are all < ${pivot}.`,6,7,j);}
      else snap(`a[${j}]=${a[j]} ≥ pivot ${pivot} — leave it on the right side. Boundary i stays at ${i}.`,5,6,j);}
    if(i!==hi){[a[i],a[hi]]=[a[hi],a[i]];swp++;}
    done.add(i);frame={lo,hi,pivot,i,j:null};
    snap(i===hi
      ?`Boundary i reached hi=${hi}: every element in [${lo}..${hi-1}] was < ${pivot}, so the pivot is already home at index ${i}. Recurse on [${lo}..${i-1}] only — this is the lopsided split behind quicksort's O(n²) worst case.`
      :`Swap the pivot into index ${i}. ${pivot} is now in its final sorted position — everything left of it is smaller, everything right is larger, and the two sides never interact again. Recurse on [${lo}..${i-1}] and [${i+1}..${hi}].`,10,9,i);
    qs(lo,i-1);qs(i+1,hi);
  })(0,a.length-1);
  frame={lo:0,hi:a.length-1,pivot:null,i:null,j:null};
  snap(`Sorted: ${fmtArr(a)} with ${cmp} comparisons and ${swp} swaps, in place. Average O(n log n); the O(n²) worst case strikes when pivots keep landing at an extreme — randomized or median-of-three pivot choice guards against it.`,13,12);
  steps[steps.length-1].out=[...a];
  return steps;}};}

/* ---------- registry & engine ---------- */
const MODULES=[
 {id:'treeslearn',group:'Trees',label:'★ Learn: Trees',make:treesLearnModule},
 {id:'pre',group:'Trees',label:'Pre-order',make:()=>dfsModule('pre')},
 {id:'inn',group:'Trees',label:'In-order',make:()=>dfsModule('inn')},
 {id:'post',group:'Trees',label:'Post-order',make:()=>dfsModule('post')},
 {id:'level',group:'Trees',label:'Level-order',make:levelModule},
 {id:'bst',group:'Trees',label:'BST search/insert',make:bstModule},
 {id:'graphslearn',group:'Graphs',label:'★ Learn: Graphs',make:graphsLearnModule},
 {id:'bfs',group:'Graphs',label:'BFS',make:bfsModule},
 {id:'dfs',group:'Graphs',label:'DFS',make:dfsGraphModule},
 {id:'dijkstra',group:'Graphs',label:'Dijkstra',make:dijkstraModule},
 {id:'topo',group:'Graphs',label:'Topological sort',make:topoModule},
 {id:'arrayslearn',group:'Arrays',label:'★ Learn: Arrays',make:arraysLearnModule},
 {id:'twopointer',group:'Arrays',label:'Two pointers',make:twoPointerModule},
 {id:'sliding',group:'Arrays',label:'Sliding window',make:slidingModule},
 {id:'binsearch',group:'Arrays',label:'Binary search',make:binSearchModule},
 {id:'listlearn',group:'Lists',label:'★ Learn: Linked List',make:listLearnModule},
 {id:'reverse',group:'Lists',label:'Reverse list',make:reverseModule},
 {id:'reversefn',group:'Lists',label:'Reverse list (functional)',make:reverseFnModule},
 {id:'fastslow',group:'Lists',label:'Fast & slow',make:fastSlowModule},
 {id:'stacklearn',group:'Stack & Queue',label:'★ Learn: Stack & Queue',make:stackLearnModule},
 {id:'parens',group:'Stack & Queue',label:'Valid parentheses',make:parensModule},
 {id:'monotonic',group:'Stack & Queue',label:'Monotonic stack',make:monotonicModule},
 {id:'qstacks',group:'Stack & Queue',label:'Queue from stacks',make:qstacksModule},
 {id:'heaplearn',group:'Heap',label:'★ Learn: Heap',make:heapLearnModule},
 {id:'heap',group:'Heap',label:'Insert & extract',make:heapModule},
 {id:'heapify',group:'Heap',label:'Heapify',make:heapifyModule},
 {id:'backtracklearn',group:'Backtracking',label:'★ Learn: Backtracking',make:backtrackLearnModule},
 {id:'subsets',group:'Backtracking',label:'Subsets',make:subsetsModule},
 {id:'permutations',group:'Backtracking',label:'Permutations',make:permutationsModule},
 {id:'combsum',group:'Backtracking',label:'Combination sum',make:combSumModule},
 {id:'nqueens',group:'Backtracking',label:'N-Queens',make:nQueensModule},
 {id:'wordsearch',group:'Backtracking',label:'Word search',make:wordSearchModule},
 {id:'genparens',group:'Backtracking',label:'Generate parentheses',make:genParensModule},
 {id:'hashlearn',group:'Hashing & Tries',label:'★ Learn: Hashing & Tries',make:hashLearnModule},
 {id:'hashmap',group:'Hashing & Tries',label:'Hash map internals',make:hashmapModule},
 {id:'trie',group:'Hashing & Tries',label:'Trie',make:trieModule},
 {id:'unionfind',group:'Graphs',label:'Union-Find',make:unionFindModule},
 {id:'islands',group:'Graphs',label:'Number of islands',make:islandsModule},
 {id:'mergeintervals',group:'Arrays',label:'Merge intervals',make:mergeIntervalsModule},
 {id:'kadane',group:'Arrays',label:"Kadane's max subarray",make:kadaneModule},
 {id:'prefixsums',group:'Arrays',label:'Prefix sums',make:prefixModule},
 {id:'rotated',group:'Arrays',label:'Rotated array search',make:rotatedModule},
 {id:'stringslearn',group:'Strings',label:'★ Learn: Strings',make:stringsLearnModule},
 {id:'kmp',group:'Strings',label:'KMP matching',make:kmpModule},
 {id:'lca',group:'Trees',label:'Lowest common ancestor',make:lcaModule},
 {id:'validatebst',group:'Trees',label:'Validate BST',make:validateBstModule},
 {id:'sortlearn',group:'Sorting',label:'★ Learn: Sorting',make:sortLearnModule},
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
  $('#st-body').querySelectorAll('.prob-code-wrap').forEach(w=>{
    w.querySelectorAll('.prob-lang').forEach(b=>b.addEventListener('click',()=>{
      w.querySelectorAll('.prob-lang').forEach(x=>x.classList.toggle('active',x===b));
      w.querySelectorAll('.prob-code').forEach(pre=>pre.hidden=pre.dataset.lang!==b.dataset.lang);
    }));});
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
