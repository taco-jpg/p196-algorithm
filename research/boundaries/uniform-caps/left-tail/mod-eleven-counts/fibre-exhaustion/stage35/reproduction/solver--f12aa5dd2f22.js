function investigateStrongEchoFibres(tables,carry,weightedFactory,config,previous) {
"use strict";
const initialWord=config.initialWord===undefined?"hK":config.initialWord;
if(typeof initialWord!=="string"||!(/^(?:[b-s][a-s]*[A-K]|[C-K])$/.test(initialWord)))throw Error("INVALID_INITIAL_WORD");
if(previous.continuation&&(previous.config?.initialWord??"hK")!==initialWord)throw Error("INITIAL_WORD_CONTINUATION_MISMATCH");
const begun=Date.now(),P=tables.image481,m=481,live=11,done=live+P.physical.length*m,oldN=done+m*11;
const rad=[523,30,481,9,11],echo=[];let N=oldN;for(const r of rad){echo.push(N);N+=r;}
const start=[0,3,live,live+m,...echo],offsets=[],targets=[];
const W=weightedFactory(tables,2,config.fullObserverStateLimit,config.transitionCacheLimit),fullCache=new Map(),baseCache=new Map();
const oldWeakCache=new Map((previous.weak_fibres||[]).map(f=>[f.count+"/"+f.slot+"/"+f.target.filter(x=>x<oldN).join(","),f]));
const weakFibreCache=new Map((previous.strong_fibres||[]).map(f=>[f.count+"/"+f.slot+"/"+f.target.join(","),f]));
let reusedFibres=0,projectionChecks=0,resumedMemoEntries=0,partialFibre=null,activeMemo=null,activeWord=null;
if(previous.proof_trace&&(previous.proof_trace.schema!=="B537_EXACT_STAGE33_INVERSE_PROOF_TREE_V1"||previous.proof_trace.target!==initialWord))throw Error("TRACE_CONTINUATION_MISMATCH");
const proofTrace=previous.proof_trace?{schema:previous.proof_trace.schema,target:initialWord,clause_encoding:previous.proof_trace.clause_encoding,allowed_encoding:previous.proof_trace.allowed_encoding,clauses:previous.proof_trace.clauses,nodes:previous.proof_trace.nodes,families:previous.proof_trace.families}:{schema:"B537_EXACT_STAGE33_INVERSE_PROOF_TREE_V1",target:initialWord,clause_encoding:"BASE36_CONSECUTIVE_RANGES_V1",allowed_encoding:"REACH_BITS6_RANGE36_V1",clauses:[],nodes:[],families:[]};
const traceClauseIndex=new Map(proofTrace.clauses.map((x,i)=>[x,i])),traceNodeIndex=new Map(proofTrace.nodes.map(x=>[x.key,x.id]));let lastPullbackTrace=null,lastTerminalTrace=null;
function traceClause(q){const key=encodeSet(q);if(traceClauseIndex.has(key))return traceClauseIndex.get(key);const id=proofTrace.clauses.length;traceClauseIndex.set(key,id);proofTrace.clauses.push(key);return id;}
function traceNode(key,r,C,qs){if(traceNodeIndex.has(key))return proofTrace.nodes[traceNodeIndex.get(key)];const slash=key.indexOf("/"),bar=key.indexOf("|"),id=proofTrace.nodes.length;const n={id,key,remaining:r,allowed_bits:key.slice(slash+1,bar),allowed_cardinality:C.size,clause_ids:qs.map(traceClause),solved:false};traceNodeIndex.set(key,id);proofTrace.nodes.push(n);return n;}
if(previous.full_observer){
 for(let d=1;d<=2;d++){W.banks[d].length=0;W.indices[d].clear();for(const s of previous.full_observer.banks[d]){W.indices[d].set(s.key,W.banks[d].length);W.banks[d].push(s);}}
 for(const a of previous.full_observer.observed_words){fullCache.set(a.word,a.state);baseCache.set(a.word,a.base);}
}
function rawRun(word,d=2){let id=0;for(const c of word.slice(0,-1))id=W.step(d,id,c.charCodeAt(0)-97);return{id,state:d?W.banks[d][id]:{base:id}};}
let edgeCount=0;
function first(s,a){return s!==0?s:a===9?0:a<9?1:2;}
const letters=Array.from({length:19},(_,i)=>i);
for(const a of letters){
 const count=new Uint32Array(N+1),es=[];
 function add(u,v){if(u<0||u>=N||v<0||v>=N)throw Error("NFA state bound");count[u+1]++;es.push(u,v);}
 for(let s=0;s<3;s++)add(s,first(s,a));
 for(let s=0;s<8;s++)add(3+s,3+carry.table[s][a<9?0:a===9?1:2]);
 for(let j=0;j<5;j++)for(let s=0;s<rad[j];s++){
  const t=j===0?tables.safe3.table[s][a]:j===1?tables.guard30.table[s][a]:j===2?P.table[s][a]:j===3?(s+a)%9:(10*s+a)%11;
  add(echo[j]+s,echo[j]+t);
 }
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
const terminalFamilies=new Map();let terminalCalls=0,terminalWordsTested=0;
const terminalMaskMarks=new Uint32Array(N);let terminalMaskEpoch=0;
function terminalFamily(r){
 if(terminalFamilies.has(r))return terminalFamilies.get(r);
 const words=[],masks=[];
 function extend(prefix,S,n){if(n===0){words.push(prefix);masks.push(S);return;}for(const a of letters)if(prefix.length!==0||a>0)extend(prefix+String.fromCharCode(97+a),stepSet(S,a),n-1);}
 extend("",start,r);
 const width=Math.ceil(words.length/32),incidence=new Set();
 for(const mask of masks)for(const u of mask)incidence.add(u);
 const echoBuckets=new Map();
 for(let i=0;i<masks.length;i++){
  const a=masks[i].filter(u=>u>=echo[3]&&u<echo[3]+9),b=masks[i].filter(u=>u>=echo[4]&&u<echo[4]+11);
  if(a.length!==1||b.length!==1)throw Error("TERMINAL_DETERMINISTIC_ECHO_CARDINALITY");
  const k=(a[0]-echo[3])*11+(b[0]-echo[4]);
  if(!echoBuckets.has(k))echoBuckets.set(k,[]);echoBuckets.get(k).push(i);
 }
 const family={words,masks,width,incidence,echoBuckets};if(!proofTrace.families.some(f=>f.remaining===r))proofTrace.families.push({remaining:r,words,word_count:words.length,incidence_states:[...incidence].sort((a,b)=>a-b),echo_bucket_sizes:[...echoBuckets].map(([key,ids])=>({key,count:ids.length})),order:"Depth-first lexicographic letters0..18, first letter strictly positive; zero-based index.",mask_recipe:"Exact NFA stepSet from initial set on this word."});terminalFamilies.set(r,family);return family;
}
function terminalSolve(r,C,qs){
 terminalCalls++;const F=terminalFamily(r),out=[],mass=[],residue=[],acceptedIDs=[];
 for(let a=0;a<9;a++)if(C.has(echo[3]+a))mass.push(a);
 for(let b=0;b<11;b++)if(C.has(echo[4]+b))residue.push(b);
 for(const a of mass)for(const b of residue)for(const i of F.echoBuckets.get(a*11+b)||[]){
  const mask=F.masks[i];if(!mask.every(u=>C.has(u)))continue;
  if(terminalMaskEpoch===0xffffffff){terminalMaskMarks.fill(0);terminalMaskEpoch=0;}
  terminalMaskEpoch++;
  for(const u of mask)terminalMaskMarks[u]=terminalMaskEpoch;
  if(!qs.every(q=>q.some(u=>terminalMaskMarks[u]===terminalMaskEpoch)))continue;
  out.push(F.words[i]);acceptedIDs.push(i);terminalWordsTested++;
 }
 lastTerminalTrace={family_remaining:r,allowed_mass9:mass,allowed_residue11:residue,accepted_prefix_ids:acceptedIDs};
 return out;
}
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
function weakKey(w){return (w.length-1)+"/"+(w.charCodeAt(w.length-1)-65)+"/"+profile(w).join(",");}
function carryOf(w){return profile(w).find(x=>x>=3&&x<11)-3;}
function baseKey(w){if(!baseCache.has(w))baseCache.set(w,rawRun(w,0).id);return baseCache.get(w);}
function full(w){
 if(fullCache.has(w))return fullCache.get(w);
 const r=rawRun(w,2),s=r.state,ids=[W.unpack(s.base)[5],3+carryOf(w)];
 for(const[p,c]of s.pairs)ids.push(live+p*m+W.unpack(W.banks[1][c].base)[2]);
 for(const[c,z]of s.extras)ids.push(done+W.unpack(W.banks[1][c].base)[2]*11+z);
 const v=W.unpack(s.base);for(let j=0;j<5;j++)ids.push(echo[j]+v[j]);
 const projected=[...new Set(ids)].sort((a,b)=>a-b);
 if(JSON.stringify(projected)!==JSON.stringify(profile(w)))throw Error("FULL_TO_WEAK_PROJECTION_MISMATCH:"+w);
 projectionChecks++;fullCache.set(w,r.id);return r.id;
}
function wordKey(w){return (w.length-1)+"/"+(w.charCodeAt(w.length-1)-65)+"/"+carryOf(w)+"/"+full(w);}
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
 const allowed=new Set(),positive=qs.map(()=>new Set()),membership=new Map(),off=offsets[a],to=targets[a];
 for(let i=0;i<qs.length;i++)for(const v of qs[i]){if(!membership.has(v))membership.set(v,[]);membership.get(v).push(i);}
 for(const u of reach(r)){
  let ok=true;for(let j=off[u];j<off[u+1];j++)if(!C.has(to[j])){ok=false;break;}
  if(!ok)continue;allowed.add(u);
  for(let j=off[u];j<off[u+1];j++)for(const i of membership.get(to[j])||[])positive[i].add(u);
 }
 const clauses=simplify(positive);
 const raw=positive.map(s=>[...s].sort((x,y)=>x-y));
 const sourceClauseIndex=clauses===null?[]:clauses.map(q=>raw.findIndex(p=>p.length===q.length&&p.every((x,i)=>x===q[i])));
 const coverBy=clauses===null?[]:positive.map(p=>clauses.findIndex(q=>q.every(u=>p.has(u))));
 const emptySourceClauseIndex=clauses===null?raw.findIndex(q=>q.length===0):null;
 if(clauses===null?emptySourceClauseIndex<0:sourceClauseIndex.some(i=>i<0)||coverBy.some(i=>i<0))throw Error("TRACE_NORMALIZATION_WITNESS");
 lastPullbackTrace={remaining:r,letter:a,allowed_bits:allowedKey(r,allowed),allowed_cardinality:allowed.size,raw_clause_ids:raw.map(traceClause),normalized_clause_ids:clauses===null?null:clauses.map(traceClause),sourceClauseIndex,coverBy,emptySourceClauseIndex};
 return clauses===null?null:{allowed,clauses};
}
function encodeSet(xs){const out=[];for(let i=0;i<xs.length;){let j=i+1;while(j<xs.length&&xs[j]===xs[j-1]+1)j++;out.push(xs[i].toString(36)+(j>i+1?":"+(j-i).toString(36):""));i=j;}return out.join(",");}
function migrateMemoKey(key){const slash=key.indexOf("/"),bar=key.indexOf("|"),parse=s=>s? s.split(",").map(Number):[];return key.slice(0,slash+1)+encodeSet(parse(key.slice(slash+1,bar)))+"|"+(key.slice(bar+1)?key.slice(bar+1).split(";").map(s=>encodeSet(parse(s))).join(";"):"");}
const bitAlphabet="0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-.";
function allowedKey(r,C){const R=reach(r);let s="",seen=0;for(let i=0;i<R.length;i+=6){let bits=0;for(let j=0;j<6&&i+j<R.length;j++)if(C.has(R[i+j])){bits|=1<<j;seen++;}s+=bitAlphabet[bits];}if(seen!==C.size)throw Error("ALLOWED_OUTSIDE_REACH");return s;}
function decodeRanges(s){const out=[];for(const term of s?s.split(","):[]){const [a,b]=term.split(":"),start=parseInt(a,36),length=b?parseInt(b,36):1;for(let j=0;j<length;j++)out.push(start+j);}return out;}
function migrateAllowedKey(key,encoding){if(encoding==="REACH_BITS6_RANGE36_V1")return key;const k=encoding==="RANGE36_V1"?key:migrateMemoKey(key),slash=k.indexOf("/"),bar=k.indexOf("|"),r=Number(k.slice(0,slash)),C=new Set(decodeRanges(k.slice(slash+1,bar)));return r+"/"+allowedKey(r,C)+k.slice(bar);}
function exactFibre(w){
 const wk=weakKey(w);if(weakFibreCache.has(wk)){reusedFibres++;return weakFibreCache.get(wk);}
 const n=w.length-1,slot=w.charAt(w.length-1),T=profile(w),oldKey=n+"/"+(w.charCodeAt(w.length-1)-65)+"/"+T.filter(x=>x<oldN).join(",");
 if(oldWeakCache.has(oldKey)){
  const old=oldWeakCache.get(oldKey),b=baseKey(w),words=old.words.filter(v=>baseKey(v)===b);
  if(!words.includes(w)||words.some(v=>weakKey(v)!==wk))throw Error("STRONG_ECHO_CACHE_PROJECTION");
  const f={representative:w,count:n,slot:w.charCodeAt(w.length-1)-65,target:T,words,complete:true,constraint_states:0,reused_complete_weak_fibre:old.representative};
  weakFibreCache.set(wk,f);reusedFibres++;return f;
 }
 const prior=previous.continuation?.partialFibre;
 const memo=new Map(prior&&prior.word===w?prior.memo.map(([k,v])=>[migrateAllowedKey(k,prior.memo_encoding),v]):[]);resumedMemoEntries+=memo.size;activeMemo=memo;activeWord=w;reach(n);
 function solve(r,C,qs){
  guard();
  const key=r+"/"+allowedKey(r,C)+"|"+qs.map(encodeSet).join(";"),tn=traceNode(key,r,C,qs);
  if(r===0){const words=start.every(u=>C.has(u))&&qs.every(q=>q.some(u=>start.includes(u)))?[""]:[];tn.kind="initial";tn.output_prefixes=words;tn.solved=true;return words;}
  if(memo.has(key)){memoHits++;if(!tn.solved)tn.kind="cached_untraced";return memo.get(key);}
  if(r<=4){const words=terminalSolve(r,C,qs);tn.kind="terminal";tn.terminal=lastTerminalTrace;tn.output_prefixes=words;tn.solved=true;memo.set(key,words);return words;}
  nodes++;keyChars+=key.length;if(keyChars>config.constraintKeyCharacters)throw Error("CONSTRAINT_STORAGE_LIMIT");
  const words=[];tn.kind="branch";tn.branches=[];
  for(const a of letters){if(r===1&&a===0)continue;branches++;const pre=predecessor(C,qs,a,r-1),pullback=lastPullbackTrace;
   if(!pre){tn.branches.push({letter:a,kind:"empty_clause",pullback});continue;}
   const child_key=(r-1)+"/"+allowedKey(r-1,pre.allowed)+"|"+pre.clauses.map(encodeSet).join(";");
   tn.branches.push({letter:a,kind:"child",child_key,pullback});
   for(const prefix of solve(r-1,pre.allowed,pre.clauses)){words.push(prefix+String.fromCharCode(97+a));if(words.length>config.fibreWordLimit)throw Error("FIBRE_WORD_LIMIT");}
  }
  tn.output_prefixes=words;tn.solved=true;memo.set(key,words);return words;
 }
 const words=solve(n,new Set(T),T.map(t=>[t])).map(v=>v+slot);
 if(!words.includes(w)||words.some(v=>weakKey(v)!==weakKey(w)))throw Error("Exact fibre consistency");
 const f={representative:w,count:n,slot:w.charCodeAt(w.length-1)-65,target:T,words,complete:true,constraint_states:memo.size};
 weakFibreCache.set(wk,f);activeMemo=null;activeWord=null;return f;
}
const queue=previous.continuation?[...previous.continuation.queue]:[initialWord];
const forced=previous.continuation?new Map(previous.continuation.forced):new Map([[wordKey(initialWord),{word:initialWord,previous:null,row:null}]]);
const fibres=[...(previous.fibres||[])],rows=[...(previous.rows||[])],growthFrontier=[...(previous.growthFrontier||[])];
if(!previous.continuation)for(const row of rows)if(!forced.has(row.target)){forced.set(row.target,{word:row.output,previous:row.source,row});if(row.outputCount<=config.maxCount)queue.push(row.output);}
let processed=previous.processed||0,witness=null,stop=null,snapshot=null;
try{
 for(let qi=processed;qi<queue.length;qi++){
  guard();if(fibres.length>=config.forcedCellLimit)throw Error("FORCED_CELL_LIMIT");
  snapshot={fibres:fibres.length,rows:rows.length,queue:queue.length,growth:growthFrontier.length,forced:new Set(forced.keys())};
  const w=queue[qi],k=wordKey(w),weak=exactFibre(w),bk=baseKey(w);
  const layer1=rawRun(w,1).id;
  const words=weak.words.filter(v=>baseKey(v)===bk&&rawRun(v,1).id===layer1&&wordKey(v)===k);
  if(!words.includes(w))throw Error("FULL_FIBRE_LOST_REPRESENTATIVE");
  const f={...weak,representative:w,words,weak_word_count:weak.words.length,full_observer_state:full(w)};fibres.push(f);
  for(const v of f.words){
   if(bad(v)){witness={cell:k,terminal:v};break;}
   const z=nextWord(v);if(z.length<v.length||z.length>v.length+1)throw Error("Nonbinary pair growth");
   const dst=wordKey(z),row={input:v,output:z,inputCount:v.length-1,outputCount:z.length-1,source:k,target:dst};rows.push(row);
   if(!forced.has(dst)){forced.set(dst,{word:z,previous:k,row});if(z.length-1<=config.maxCount)queue.push(z);else growthFrontier.push(z);}
  }
  processed=qi+1;snapshot=null;if(witness)break;
 }
}catch(e){
 stop=String(e.message||e);
 if(activeMemo)partialFibre={word:activeWord,memo_encoding:"REACH_BITS6_RANGE36_V1",memo:[...activeMemo]};
 if(snapshot){fibres.length=snapshot.fibres;rows.length=snapshot.rows;queue.length=snapshot.queue;growthFrontier.length=snapshot.growth;for(const k of forced.keys())if(!snapshot.forced.has(k))forced.delete(k);}
}
if(witness){
 const path=[];let k=witness.cell;
 while(forced.get(k).previous!==null){const h=forced.get(k);path.push(h.row);k=h.previous;}
 path.reverse();let last=initialWord;const aliases=[];
 for(const row of path){if(last!==row.input)aliases.push({left:last,right:row.input,count:last.length-1,target:profile(last)});last=row.output;}
 if(last!==witness.terminal)aliases.push({left:last,right:witness.terminal,count:last.length-1,target:profile(last)});
 witness={...witness,start:initialWord,path,aliases};
}
return {schema:"ROOT361_EXACT_FULL_DEPTH2_STRONG_ECHO_TARGET_FIBRE_V1",proof_trace:{...proofTrace,complete:processed===1&&proofTrace.nodes.every(n=>n.solved&&n.kind!=="cached_untraced"),root_node:0,reach_layers:reaches.map(x=>x.slice()),nfa_spec:{states:N,initial:start.slice(),physical:P.physical,arcs:P.arcs,ends:P.ends,image_table:P.table,safe_table:tables.safe3.table,guard_table:tables.guard30.table,carry_table:carry.table,live_offset:live,done_offset:done,parent_states:m,echo_offsets:echo,echo_radices:rad,bit_alphabet:bitAlphabet},qualification:"Exact trace of the unchanged stage33 inverse-fibre computation. All branch and terminal decisions retain their original meanings. This finite data is not native proof acceptance."},status:witness?"EXACT_COUNTED_CONFLICT":stop?"INCOMPLETE_TARGET_FIBRE_EXPLORATION":"FINITE_COUNT_BAND_FIBRES_EXHAUSTED",candidate:"Full six-coordinate depth-two weighted raw-prefix observer times carry8, exact center and pair count",nfa:{states:N,edges:edgeCount,initial:start,echo_states:11+rad.reduce((a,b)=>a+b,0),live_states:P.physical.length*m,done_states:m*11},config,processed,queued:queue.length,forced_cells:forced.size,fibres,weak_fibres:[...oldWeakCache.values()],strong_fibres:[...weakFibreCache.values()],rows,growthFrontier,witness,stop,continuation:{next_index:processed,queue,forced:[...forced],partialFibre},full_observer:{banks:W.banks,observed_words:[...fullCache.entries()].map(([word,state])=>({word,state,base:baseKey(word)})),projection_checks:projectionChecks,state_counts:W.banks.map(x=>x.length)},statistics:{terminal_calls:terminalCalls,terminal_words_returned:terminalWordsTested,terminal_family_sizes:[...terminalFamilies].map(([r,f])=>({length:r,words:f.words.length,incidence_states:f.incidence.size})),reused_weak_fibres:reusedFibres,resumed_memo_entries:resumedMemoEntries,constraint_nodes:nodes,branches,empty_clause_prunes:emptyClauses,memo_hits:memoHits,key_characters:keyChars,reach_layer_sizes:reaches.map(x=>x.length),elapsed_ms:Date.now()-begun},qualification:"All six base coordinates are independent deterministic echoes in the underlying NFA. Existing completed fibres and observed full-state banks are resumed without a census replay. Exact NFA source fibres remain a superset of full depth-two equality and are filtered by exact full raw state, carry8, center and count. New observed projection cases are checked. Residual constraint memos are preserved. General Lean projection and fibre algorithm proofs remain pending; no CountEscape or all-time P196 claim."};
}