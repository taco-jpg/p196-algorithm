function investigateExactSourceFibres(tables,carry,config) {
"use strict";
const begun=Date.now(),P=tables.image481,m=481,live=11,done=live+P.physical.length*m,N=done+m*11;
const start=[0,3,live,live+m],offsets=[],targets=[];
let edgeCount=0;
function first(s,a){return s!==0?s:a===9?0:a<9?1:2;}
const letters=Array.from({length:19},(_,i)=>i);
for(const a of letters){
 const count=new Uint32Array(N+1),es=[];
 function add(u,v){if(u<0||u>=N||v<0||v>=N)throw Error("NFA state bound");count[u+1]++;es.push(u,v);}
 for(let s=0;s<3;s++)add(s,first(s,a));
 for(let s=0;s<8;s++)add(3+s,3+carry.table[s][a<9?0:a===9?1:2]);
 for(let p=0;p<P.physical.length;p++)for(let c=0;c<m;c++){
  const u=live+p*m+c;
  for(const e of P.arcs[p])if(e.output===a)add(u,live+e.target*m+P.table[c][e.input]);
  for(const e of P.ends[p])if(e.extra===a)add(u,done+c*11+(e.inputCenter===null?0:e.inputCenter/2+1));
 }
 for(let i=1;i<=N;i++)count[i]+=count[i-1];
 const next=new Uint32Array(count),dest=new Uint32Array(es.length/2);
 for(let i=0;i<es.length;i+=2)dest[next[es[i]]++]=es[i+1];
 offsets.push(count);targets.push(dest);edgeCount+=dest.length;
}
const reaches=[start.slice().sort((a,b)=>a-b)],reachSets=[new Set(start)],profileCache=new Map();
function stepSet(S,a){const mark=new Uint8Array(N),out=[],off=offsets[a],to=targets[a];for(const u of S)for(let j=off[u];j<off[u+1];j++){const v=to[j];if(!mark[v]){mark[v]=1;out.push(v);}}return out.sort((x,y)=>x-y);}
function reach(n){
 while(reaches.length<=n){
  const k=reaches.length,prev=reaches[k-1],mark=new Uint8Array(N),out=[];
  for(const a of letters)if(k!==1||a>0){const off=offsets[a],to=targets[a];for(const u of prev)for(let j=off[u];j<off[u+1];j++){const v=to[j];if(!mark[v]){mark[v]=1;out.push(v);}}}
  out.sort((x,y)=>x-y);reaches.push(out);reachSets.push(new Set(out));
 }
 return reaches[n];
}
function profile(w){if(profileCache.has(w))return profileCache.get(w);let S=start;for(const ch of w.slice(0,-1))S=stepSet(S,ch.charCodeAt(0)-97);profileCache.set(w,S);return S;}
function wordKey(w){return (w.length-1)+"/"+(w.charCodeAt(w.length-1)-65)+"/"+profile(w).join(",");}
function nextWord(w){
 const xs=[...w.slice(0,-1)].map(c=>c.charCodeAt(0)-97),z=w.charCodeAt(w.length-1)-65,q=xs.concat(z?[2*(z-1)]:[],[...xs].reverse()),d=[];let carry=0;
 for(const x of q){const t=x+carry;d.push(t%10);carry=Math.floor(t/10);}if(carry)d.push(carry);
 let out="";for(let i=0;i<Math.floor(d.length/2);i++)out+=String.fromCharCode(97+d[i]+d[d.length-1-i]);
 return out+String.fromCharCode(d.length%2?66+d[Math.floor(d.length/2)]:65);
}
function bad(w){const pairs=[...w.slice(0,-1)].map(c=>c.charCodeAt(0)-97),z=w.charCodeAt(w.length-1)-65,cs=z?[2*(z-1)]:[];return pairs.concat(cs).every(x=>x<=9)||(pairs[0]===11&&pairs.concat(cs).every(x=>x===0||x===11));}
let nodes=0,branches=0,emptyClauses=0,memoHits=0,keyChars=0;
function guard(){if(Date.now()-begun>config.milliseconds)throw Error("TIME_LIMIT");if(nodes>=config.constraintNodeLimit)throw Error("CONSTRAINT_NODE_LIMIT");}
function simplify(qs){
 const arr=qs.map(s=>[...s].sort((a,b)=>a-b)).sort((a,b)=>a.length-b.length||a.join(",").localeCompare(b.join(","))),out=[];
 for(const q of arr){if(!q.length){emptyClauses++;return null;}const set=new Set(q);if(out.some(p=>p.every(x=>set.has(x))))continue;out.push(q);}
 return out;
}
function predecessor(C,qs,a,r){
 const allowed=new Set(),positive=qs.map(()=>new Set()),qsets=qs.map(q=>new Set(q)),off=offsets[a],to=targets[a];
 for(const u of reach(r)){
  let ok=true;for(let j=off[u];j<off[u+1];j++)if(!C.has(to[j])){ok=false;break;}
  if(!ok)continue;allowed.add(u);
  for(let i=0;i<qs.length;i++){for(let j=off[u];j<off[u+1];j++)if(qsets[i].has(to[j])){positive[i].add(u);break;}}
 }
 const clauses=simplify(positive);return clauses===null?null:{allowed,clauses};
}
function exactFibre(w){
 const n=w.length-1,slot=w.charAt(w.length-1),T=profile(w),memo=new Map();reach(n);
 function solve(r,C,qs){
  guard();
  if(r===0)return start.every(u=>C.has(u))&&qs.every(q=>q.some(u=>start.includes(u)))?[""]:[];
  const key=r+"/"+[...C].sort((a,b)=>a-b).join(",")+"|"+qs.map(q=>q.join(",")).join(";");
  if(memo.has(key)){memoHits++;return memo.get(key);}
  nodes++;keyChars+=key.length;if(keyChars>config.constraintKeyCharacters)throw Error("CONSTRAINT_STORAGE_LIMIT");
  const words=[];
  for(const a of letters){if(r===1&&a===0)continue;branches++;const pre=predecessor(C,qs,a,r-1);if(!pre)continue;
   for(const prefix of solve(r-1,pre.allowed,pre.clauses)){words.push(prefix+String.fromCharCode(97+a));if(words.length>config.fibreWordLimit)throw Error("FIBRE_WORD_LIMIT");}
  }
  memo.set(key,words);return words;
 }
 const words=solve(n,new Set(T),T.map(t=>[t])).map(v=>v+slot);
 if(!words.includes(w)||words.some(v=>wordKey(v)!==wordKey(w)))throw Error("Exact fibre consistency");
 return {representative:w,count:n,slot:w.charCodeAt(w.length-1)-65,target:T,words,complete:true,constraint_states:memo.size};
}
const queue=["hK"],forced=new Map([[wordKey("hK"),{word:"hK",previous:null,row:null}]]),fibres=[],rows=[],growthFrontier=[];
let processed=0,witness=null,stop=null;
try{
 for(let qi=0;qi<queue.length;qi++){
  guard();if(fibres.length>=config.forcedCellLimit)throw Error("FORCED_CELL_LIMIT");
  const w=queue[qi],k=wordKey(w),f=exactFibre(w);fibres.push(f);
  for(const v of f.words){
   if(bad(v)){witness={cell:k,terminal:v};break;}
   const z=nextWord(v);if(z.length<v.length||z.length>v.length+1)throw Error("Nonbinary pair growth");
   const dst=wordKey(z),row={input:v,output:z,inputCount:v.length-1,outputCount:z.length-1,source:k,target:dst};rows.push(row);
   if(!forced.has(dst)){forced.set(dst,{word:z,previous:k,row});if(z.length-1<=config.maxCount)queue.push(z);else growthFrontier.push(z);}
  }
  processed=qi+1;if(witness)break;
 }
}catch(e){stop=String(e.message||e);}
if(witness){
 const path=[];let k=witness.cell;
 while(forced.get(k).previous!==null){const h=forced.get(k);path.push(h.row);k=h.previous;}
 path.reverse();let last="hK";const aliases=[];
 for(const row of path){if(last!==row.input)aliases.push({left:last,right:row.input,count:last.length-1,target:profile(last)});last=row.output;}
 if(last!==witness.terminal)aliases.push({left:last,right:witness.terminal,count:last.length-1,target:profile(last)});
 witness={...witness,start:"hK",path,aliases};
}
return {schema:"ROOT361_EXACT_NFA_TARGET_FIBRE_EXPLORATION_V1",status:witness?"EXACT_COUNTED_CONFLICT":stop?"INCOMPLETE_TARGET_FIBRE_EXPLORATION":"FINITE_COUNT_BAND_FIBRES_EXHAUSTED",candidate:"observer(firstNonNine3,Image481) times carry8, exact center and pair count",nfa:{states:N,edges:edgeCount,initial:start,echo_states:11,live_states:P.physical.length*m,done_states:m*11},config,processed,queued:queue.length,forced_cells:forced.size,fibres,rows,growthFrontier,witness,stop,statistics:{constraint_nodes:nodes,branches,empty_clause_prunes:emptyClauses,memo_hits:memoHits,key_characters:keyChars,reach_layer_sizes:reaches.map(x=>x.length),elapsed_ms:Date.now()-begun},qualification:"Original underlying NFA only; no determinized-global observer graph or old graph is rerun. Every reported complete fibre includes all valid words at that exact pair count and full prefix mask. This is computational evidence, not a Lean acceptance or all-time P196 claim."};
}