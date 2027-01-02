function checkSafeHistoryPair(I,H) {
 const topics={},checks=[];function ck(topic,name,value){topics[topic]=(topics[topic]||0)+1;checks.push({topic,name,pass:!!value});if(!value)throw Error(topic+": "+name);}
 const key=w=>JSON.stringify(w),F=w=>w.pairs.concat(w.center===null?[]:[w.center],w.pairs.slice().reverse());
 const V=w=>F(w).reduceRight((a,x)=>10n*a+BigInt(x),0n);
 const bad=w=>{const q=F(w);return q.every(x=>x<=9)||(q[0]===11&&q.every(x=>x===0||x===11));};
 const ready=w=>{const q=F(w);return q.length>0&&q[0]>0&&q.every(x=>Number.isInteger(x)&&x>=0&&x<=18)&&(w.center===null||w.center%2===0);};
 function step(w){let c=0,ds=[];for(const x of F(w)){const v=x+c;ds.push(v%10);c=Math.floor(v/10);}if(c)ds.push(c);const q=ds.map((x,i)=>x+ds[ds.length-1-i]);return{pairs:q.slice(0,Math.floor(q.length/2)),center:q.length%2?q[Math.floor(q.length/2)]:null};}
 function rawParents(w) {
  const out=[],centers=[null,0,2,4,6,8,10,12,14,16,18];
  function walk(overflow,lo,hi,delay,started,pos,prefix){
   for(const c of centers){
    const nonempty=started||(c!==null&&c>0);
    const terminal=c===null?lo===hi:c<=18&&c%2===0&&Math.floor((c+lo)/10)===hi;
    const ex=overflow===0||c===null?null:(c+lo)%10+Math.max(0,delay);
    const oc=overflow===0?(c===null?null:2*((c+lo)%10)):(c===null?2*Math.max(0,delay):null);
    if(nonempty&&terminal&&oc===w.center&&((ex===null&&pos===w.pairs.length)||(ex!==null&&pos+1===w.pairs.length&&ex===w.pairs[pos])))
      out.push({pairs:prefix,center:c});
   }
   if(pos===w.pairs.length)return;
   for(let x=0;x<=18;x++)for(let nextHi=0;nextHi<=1;nextHi++){
    if(!started&&x===0)continue;
    if(Math.floor((x+nextHi)/10)!==hi)continue;
    const y=overflow===0?(x+lo)%10+(x+nextHi)%10:(x+lo)%10+Math.max(0,delay);
    if(y!==w.pairs[pos])continue;
    walk(overflow,Math.floor((x+lo)/10),nextHi,overflow===0?-1:(x+nextHi)%10,true,pos+1,prefix.concat(x));
   }
  }
  walk(0,0,0,-1,false,0,[]);walk(1,0,1,1,false,0,[]);return out;
 }
 const W=w=>"⟨["+w.pairs.join(", ")+"], "+(w.center===null?"none":"some "+w.center)+"⟩";
 const tag=n=>String(n).padStart(3,"0");
 for(const[k,a]of Object.entries(I.artifacts))ck("identities",k,JSON.stringify(H.ident(a.text))===JSON.stringify(a.identity));
 const core=I.artifacts.core.text,attach=I.artifacts.firsthit.text,D=I.data;
 ck("shape","74 nodes",D.rows.length===74);ck("shape","root73",D.root===73);
 ck("shape","exact fixed target",key(D.target)===key({pairs:[4,4,4,4,4,4,4,4],center:0}));
 let rawTotal=0,validTotal=0,safeTotal=0,maxDepth=[];
 for(const r of D.rows){
  const i=r.index,raw=rawParents(r.word),valid=raw.filter(p=>ready(p)&&V(p)%11n===0n&&key(step(p))===key(r.word)),safe=valid.filter(p=>!bad(p));
  rawTotal+=raw.length;validTotal+=valid.length;safeTotal+=safe.length;
  ck("one_layer_inverse","raw "+i,key(raw)===key(r.rawParents));
  ck("one_layer_inverse","valid "+i,key(valid)===key(r.allParents));
  ck("one_layer_inverse","safe cover length "+i,safe.length===r.children.length);
  ck("source_rows","literal "+i,core.includes("private def word_"+tag(i)+" : Word := "+W(r.word)));
  const list="(["+r.children.map(j=>"word_"+tag(j)).join(", ")+"] : List Word)";
  ck("source_rows","complete conditional cover "+i,core.includes("(predecessors word_"+tag(i)+").all\n      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ "+list+")) = true := by\n  decide +kernel"));
  ck("source_rows","typed excluded "+i,core.includes("private theorem excluded_"+tag(i)+" : ¬ SafePredecessors "+r.horizon+" word_"+tag(i)));
  ck("source_rows","same helper arguments "+i,core.includes("apply exclude_from_parent_cover "+(r.horizon-1)+" word_"+tag(i)+" "+list+" cover_"+tag(i)));
  for(let j=0;j<raw.length;j++)ck("literal_original_rows",i+"/"+j,ready(raw[j])&&key(step(raw[j]))===key(r.word));
  for(let j=0;j<r.children.length;j++){
   const c=D.rows[r.children[j]];
   ck("earlier_same_children",i+"/"+j,c.index<i&&c.horizon+1===r.horizon&&key(c.word)===key(safe[j]));
  }
  maxDepth[i]=r.children.length?1+Math.max(...r.children.map(j=>maxDepth[j])):0;
 }
 ck("totals","89 raw",rawTotal===89);ck("totals","81 valid",validTotal===81);ck("totals","73 safe",safeTotal===73);
 ck("totals","maximum4",maxDepth[D.root]===4&&D.maximumSafePredecessorDepth===4);
 const rp=D.rows[D.root];ck("growth","35 immediate",rp.allParents.length===35);ck("growth","34 safe",rp.children.length===34);
 ck("growth","all safe immediate width16",rp.children.every(j=>F(D.rows[j].word).length===16));
 ck("growth","target width17",F(D.target).length===17);
 const P=D.positiveSafePath;
 ck("sharpness","five words",P.length===5);
 for(let i=0;i<4;i++){
  const p=P[i].word,q=P[i+1].word;
  ck("sharpness","original edge "+i,ready(p)&&V(p)%11n===0n&&!bad(p)&&key(step(p))===key(q));
  ck("sharpness","literal source "+i,core.includes("private def sharp_"+i+" : Word := "+W(p)));
  ck("sharpness","saved V "+i,V(p).toString()===P[i].value);
 }
 ck("sharpness","bad terminal",bad(P[4].word)&&key(P[4].word)===key(D.target));
 for(const subj of I.subjects){
  const s=I.artifacts[subj.kind].text,driver=I.artifacts[subj.kind+"_driver"].text;
  const names=[...s.matchAll(/^#check ([^\n]+)$/gm)].map(x=>x[1]);
  const audits=[...s.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm)].map(x=>x[1]);
  ck("protocol",subj.kind+" check manifest",key(names)===key(subj.progress_checks));
  ck("protocol",subj.kind+" grouped audits",key(audits)===key(subj.literal_audit_directives));
  ck("protocol",subj.kind+" bounded settings",s.includes("set_option maxHeartbeats 8000000")&&s.includes("set_option maxRecDepth 10000"));
  ck("protocol",subj.kind+" no forbidden token",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"")));
  ck("protocol",subj.kind+" fresh source",subj.native_entries===0&&subj.native_object===null);
  for(const p of subj.public_types){
   ck("public_types",p.name+" header",s.includes(p.header+" :=")&&driver.includes(p.header+" :="));
   ck("public_types",p.name+" source use",driver.includes("exact "+subj.module+"."+p.name));
  }
 }
 ck("same_trace_clock","explicit10 threshold",attach.includes("(k : Nat) (hk : 10 ≤ k)"));
 ck("same_trace_clock","accepted5 supplier",attach.includes("original196_source_mod11_after_five")&&attach.includes("have hm : ∀ j, 5 ≤ j → ModElevenReady (w j)"));
 for(let i=1;i<=5;i++)ck("same_trace_clock","actual predecessor "+i,attach.includes("w (k - "+i+")"));
 ck("same_trace_clock","original first-Bad width and columns",attach.includes("¬ (BadWord (iterPairs seed196Columns 3 k).1\n        (iterPairs seed196Columns 3 k).2 ∧"));
 ck("same_trace_clock","all earlier original words",attach.includes("∀ j : Nat, j < k →\n        ¬ BadWord (iterPairs seed196Columns 3 j).1"));
 ck("full_signature","same literal target equality",attach.includes("= fullRawSignature badTarget"));
 ck("full_signature","frozen supplier",I.artifacts.singleton.identity.git_blob==="8cc71805ad7009bd698a8f78d9960bd8eceff325");
 ck("full_signature","actual Ready supplier",attach.includes("ready_foldPrefix (CarryHistory.iterPairs_admissible seed196Columns 3 k hseed)"));
 ck("full_signature","same-word singleton supplier",attach.includes("bad_target_full_fibre_singleton\n    (foldPrefix (iterPairs seed196Columns 3 k).1"));
 for(const o of I.projectOwners.concat(I.stdOwners))ck("whole_owners",o.name||o.path,JSON.stringify(H.ident(o.text))===JSON.stringify(o.identity));
 for(const c of I.projectContracts.concat(I.stdContracts)){
  const o=I.projectOwners.concat(I.stdOwners).find(x=>(x.name||x.path)===c.owner);
  ck("exact_contracts",c.owner+"/"+c.needle,o.text.slice(c.start_character,c.start_character+c.header.length)===c.header&&JSON.stringify(H.ident(c.header))===JSON.stringify(c.header_identity));
 }
 const orig=I.projectOwners.find(x=>x.name==="OriginalArithmetic").text;
 for(const[oldn,newn]of[["full_fold","reconstructed_full"],["width_foldPrefix","reconstructed_width"],["columns_foldPrefix","reconstructed_columns"]]){
  const start=orig.indexOf("private theorem "+oldn),end=orig.indexOf("\n\n",start);
  const block=orig.slice(start,end).replace("private theorem "+oldn,"private theorem "+newn).replaceAll("full_fold ha","reconstructed_full ha");
  ck("private_reconstruction","literal reused "+oldn,attach.includes(block));
 }
 ck("dependencies","core exact15",I.coreProviders.length===15);
 ck("dependencies","unchanged accepted23 union",I.allProviders.length===23);
 ck("dependencies","pending8cc explicit",I.pendingSingleton===true);
 return{schema:"P196_SAFE_HISTORY_STATIC_CHECKS_V1",status:"PASS_STATIC_ONLY",comparisons:checks.length,topics,findings:[],native_entries:0,rawParentEdges:rawTotal,validParentEdges:validTotal,safeParentEdges:safeTotal,maximumSafeDepth:4,clockThreshold:10,checks};
}

