function classifyNewTargetH10(tables,words,previous,h3,depth=10,extensions=[]) {
 const P=tables.image481,cache=new Map(previous.parent_dag.map(x=>[x.word,x.parents]));
 const initialKeys=new Set(cache.keys()),started=Date.now(),known=new Map(),memo=new Map(),used=[],newDecisions=[];
  function nextWord(w){
  const xs=[...w.slice(0,-1)].map(c=>c.charCodeAt(0)-97),z=w.charCodeAt(w.length-1)-65,q=xs.concat(z?[2*(z-1)]:[],[...xs].reverse()),d=[];let carry=0;
  for(const x of q){const t=x+carry;d.push(t%10);carry=Math.floor(t/10);}if(carry)d.push(carry);
  let out="";for(let i=0;i<Math.floor(d.length/2);i++)out+=String.fromCharCode(97+d[i]+d[d.length-1-i]);
  return out+String.fromCharCode(d.length%2?66+d[Math.floor(d.length/2)]:65);
 }
 function slot(c){return c===null?"A":String.fromCharCode(66+c/2);}
 function parents(word){
  if(cache.has(word))return cache.get(word);
  let live=[{p:0,word:""},{p:1,word:""}],done=[];
  for(const a of word.slice(0,-1)){
   const x=a.charCodeAt(0)-97,n=[];done=[];
   for(const v of live){
    for(const e of P.arcs[v.p])if(e.output===x)n.push({p:e.target,word:v.word+String.fromCharCode(97+e.input)});
    for(const e of P.ends[v.p])if(e.extra===x)done.push(v.word+slot(e.inputCenter));
   }
   live=n;if(live.length>250000)throw Error("INCOMPLETE_PARENT_PATH_CAP:"+word);
  }
  const z=word.charCodeAt(word.length-1)-65,c=z?2*(z-1):null,out=new Set(c===null?done:[]);
  for(const v of live)for(const e of P.ends[v.p])if(e.extra===null&&e.center===c)out.add(v.word+slot(e.inputCenter));
  const arr=[...out].sort();for(const v of arr)if(nextWord(v)!==word)throw Error("PHYSICAL_FORWARD_MISMATCH:"+v+"->"+word);
  cache.set(word,arr);return arr;
 }
 function mod11(w){const xs=[...w.slice(0,-1)].map(c=>c.charCodeAt(0)-97),z=w.charCodeAt(w.length-1)-65,q=xs.concat(z?[2*(z-1)]:[],[...xs].reverse());return q.reduce((a,x)=>(10*a+x)%11,0);}
 for(const r of previous.records)for(const l of r.layers)if(l.complete===true)known.set(l.depth+"/"+r.word,{member:l.valid_count>0,kind:"SAVED_DEPTH24_LAYER",word:r.word,depth:l.depth,valid_count:l.valid_count,valid_words:l.valid_words});
 for(const r of h3.records)for(const l of r.layers)if(!known.has(l.depth+"/"+r.word))known.set(l.depth+"/"+r.word,{member:l.valid_count>0,kind:"SAVED_H3_LAYER",word:r.word,depth:l.depth,valid_count:l.valid_count,valid_words:l.valid_words});
 for(const ex of extensions){
  for(const p of ex.new_parent_dag){
   if(cache.has(p.word)&&JSON.stringify(cache.get(p.word))!==JSON.stringify(p.parents))throw Error("SAVED_PARENT_DISAGREEMENT:"+p.word);
   cache.set(p.word,p.parents);initialKeys.add(p.word);
  }
  for(const r of ex.membership_nodes){
   const key=r.depth+"/"+r.word,old=known.get(key);
   if(old&&old.member!==r.member)throw Error("SAVED_MEMBERSHIP_DISAGREEMENT:"+key);
   known.set(key,{member:r.member,kind:"SAVED_TARGET_H10_NODE",word:r.word,depth:r.depth,source_words:ex.words,derivation:r.derivation});
  }
 }
 function query(word,n){
  if(Date.now()-started>15000||cache.size>30000)throw Error("BOUNDED_NEW_TARGET_HISTORY_CAP");
  const key=n+"/"+word;if(memo.has(key))return memo.get(key);
  let saved=known.get(key);
  if(!saved)for(let k=1;k<=n;k++){const q=known.get(k+"/"+word);if(q&&q.member===false){saved={...q,kind:"SAVED_EMPTY_LAYER_MONOTONIC",requested_depth:n};break;}}
  if(saved){used.push(saved);const ans={word,depth:n,member:saved.member,derivation:saved};memo.set(key,ans);return ans;}
  if(n===0){const ans={word,depth:0,member:mod11(word)===0,derivation:{kind:"FULL_VALUE_MOD11",residue:mod11(word)}};memo.set(key,ans);return ans;}
  const all=parents(word),valid=all.filter(w=>mod11(w)===0),children=[];
  for(const p of valid){const c=query(p,n-1);children.push({word:p,depth:n-1,member:c.member});if(c.member){
   const ans={word,depth:n,member:true,derivation:{kind:"ONE_ORIGINAL_PARENT",parent:p,parent_depth:n-1,all_original_parents:all,valid_original_parents:valid,children}};
   memo.set(key,ans);newDecisions.push(ans);return ans;
  }}
  const ans={word,depth:n,member:false,derivation:{kind:"ALL_ORIGINAL_PARENTS_EXCLUDED",all_original_parents:all,valid_original_parents:valid,children}};
  memo.set(key,ans);newDecisions.push(ans);return ans;
 }
 const records=words.map(w=>query(w,depth));
 const added=[...cache].filter(([w])=>!initialKeys.has(w)).map(([word,parents])=>({word,parents}));
 return {schema:"B537_NEW_COMPLETE_FIBRE_H10_CACHE_EXTENSION_V1",status:"COMPLETE_FINITE_COMPUTATIONAL",depth,words,records,retained:records.filter(x=>x.member).map(x=>x.word),excluded:records.filter(x=>!x.member).map(x=>x.word),reused_membership_records:used,membership_nodes:[...memo.values()],new_decisions:newDecisions,new_parent_dag:added,prior_parent_sets:initialKeys.size,total_parent_sets:cache.size,new_parent_edges:added.reduce((n,x)=>n+x.parents.length,0),elapsed_ms:Date.now()-started,first39_membership_recomputed:false,global_observer_census:0,qualification:"Only the newly completed target fibre is queried. Existing H3/depth24 memberships and every cached original parent set are reused. Empty saved frontiers are monotone at larger depth under the same mod11-valid-layer semantics. Any new inverse sets use the literal original physical-table enumerator and exact forward arithmetic. Lean attachment remains pending."};
}