function checkThrough27Repair(I,H,E){
 const checks=[],ck=(name,pass)=>{checks.push({name,pass});if(!pass)throw Error(name);};
 const flat=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const before=[],after=[],pairs=[],sourceIndex=[];
 const allSources=[...I.history,...I.sources,...I.references],map=new Map(allSources.map(r=>[r.pin.git_blob,r]));
 for(const s of allSources)ck("whole.source."+s.pin.git_blob,eq(H.pin(s.text),flat(s.pin)));
 for(let i=0;i<6;i++){
  const old=I.history[i],cur=I.sources[i],ops=I.inverse.files[i].operations,stdout=I.stdout[i],diag=I.original_diagnostic_index.value.failures[i];
  ck("file."+i+".original.pin",eq(flat(old.pin),flat(diag.source)));
  ck("file."+i+".stdout.pin",eq(H.pin(stdout.text),flat(diag.stdout)));
  ck("file."+i+".five.original.errors",(stdout.text.match(/error: failed to synthesize/g)||[]).length===5);
  ck("file."+i+".five.rejected.sorryAx",(stdout.text.match(/sorryAx/g)||[]).length===5);
  ck("file."+i+".empty.stderr",diag.stderr.bytes===0&&diag.stderr.git_blob==="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391");
  ck("file."+i+".original.failed",diag.original_status==="OFFICIAL_COMPILE_FAILED");
  let forward=old.text;for(const op of ops){ck(op.theorem+".unique.original",forward.split(op.original_full).length===2);forward=forward.replace(op.original_full,op.current_full);}
  ck("file."+i+".whole.forward",forward===cur.text);
  let back=cur.text;for(const op of [...ops].reverse()){ck(op.theorem+".unique.current",back.split(op.current_full).length===2);back=back.replace(op.current_full,op.original_full);}
  ck("file."+i+".whole.inverse",back===old.text);
  ck("file."+i+".only.unfold.lines",cur.text.replace(/^  unfold (?:forcedOneStepClaim|forestStepClaim)\n/gm,"")===old.text);
  ck("file."+i+".forced18.share",(cur.text.match(/^  unfold forcedOneStepClaim$/gm)||[]).length===3);
  ck("file."+i+".forest12.share",(cur.text.match(/^  unfold forestStepClaim$/gm)||[]).length===2);
  ck("file."+i+".unchanged.header",cur.text.slice(0,cur.text.indexOf("theorem "))===old.text.slice(0,old.text.indexOf("theorem ")));
  const d0=E(old.text,old.module,old.path,ck),d1=E(cur.text,cur.module,cur.path,ck);
  ck("file."+i+".five.public.declarations",d0.length===5&&d1.length===5);
  for(let j=0;j<5;j++){
   const a=d0[j],b=d1[j],phase=22+j,helper=phase<=24?"forcedOneStepClaim":"forestStepClaim";
   ck(a.name+".same.name",a.name===b.name&&a.name==="step"+phase+"_"+i);
   ck(a.name+".same.entire.type",a.type===b.type);
   ck(a.name+".same.type.pin",eq(a.type_pin,b.type_pin));
   ck(a.name+".only.proof.insertion",b.body===" by\n  unfold "+helper+"\n  decide +kernel\n"&&a.body===" by\n  decide +kernel\n");
   ck(a.name+".retained.outer.Fin8",b.type.includes("∀ code : Fin 8,"));
   ck(a.name+".original.stdout.correspondence",stdout.text.includes(".step"+phase+"_"+i+"' depends on axioms: [propext, sorryAx, Quot.sound]"));
   pairs.push({theorem:a.qualified_name,phase,seed_index:i,helper,before:a,after:b});
  }
  const oldPrint=[...old.text.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),newPrint=[...cur.text.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
  ck("file."+i+".prints.exact",eq(oldPrint,newPrint)&&newPrint.length===5);
  ck("file."+i+".unchanged.numeric.tokens",eq(old.text.match(/\b\d+\b/g),cur.text.match(/\b\d+\b/g)));
  ck("file."+i+".limits.exact",cur.text.includes("set_option maxHeartbeats 16000000\nset_option maxRecDepth 100000"));
  ck("file."+i+".no.escape",!/\bsorry\b|\badmit\b|\bnative_decide\b|^axiom |^unsafe /gm.test(cur.text));
  ck("file."+i+".kernel.method.retained",(cur.text.match(/decide \+kernel/g)||[]).length===5);
  before.push(...d0);after.push(...d1);
  sourceIndex.push({module:cur.module,path:cur.path,original_source:old.pin,current_source:cur.pin,original_status:"OFFICIAL_COMPILE_FAILED",current_status:"PROOF_ONLY_SUCCESSOR_NOT_INVOKED",imports:[...cur.text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),printed_declarations:newPrint.map(n=>"W20ScalarT240.Terminal22Selected16ResidualThrough27."+n),operations:5,changed_public_types:0,changed_literals:0});
 }
 for(const d of [...before,...after,...I.called]){
  const s=map.get(d.source.git_blob),k=d.module+"."+d.name+"."+d.source.git_blob;
  ck(k+".full.source",!!s);ck(k+".exact.boundary",d.type+d.separator+d.body===d.full);
  for(const f of ["full","type","body"])ck(k+"."+f+".pin",eq(H.pin(d[f]),flat(d[f+"_pin"])));
  const a=H.utf8(s.text).slice(d.start_byte,d.end_byte),b=H.utf8(d.full);
  ck(k+".byte.interval",a.length===b.length&&a.every((v,i)=>v===b[i]));
 }
 const forced=I.called.find(d=>d.name==="forcedOneStepClaim"),forest=I.called.find(d=>d.name==="forestStepClaim");
 ck("forced.exposes.Fin2.Boolean.equality",forced.body.includes("∀ eta : Fin 2,")&&forced.body.trim().endsWith("))=true"));
 ck("forest.exposes.Fin2.Boolean.equality",forest.body.includes("∀ c : Fin 2,")&&forest.body.trim().endsWith(")) = true"));
 ck("six.files.exact.scope",I.sources.length===6&&I.history.length===6);
 ck("thirty.proof.edits",pairs.length===30&&I.inverse.counts.proof_bodies===30);
 const statuses=I.original_result.value.subjects;
 ck("original.33.subjects.retained",statuses.length===33);
 ck("original.6.failed",statuses.filter(r=>r.status==="OFFICIAL_COMPILE_FAILED").length===6);
 ck("original.14.pass",statuses.filter(r=>r.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS").length===14);
 ck("original.13.blocked",statuses.filter(r=>r.status==="BLOCKED_BY_FAILED_SUBJECT").length===13);
 return{api:{schema:"p196-through27-six-proof-repair-complete-api-v1",status:"SOURCE_ONLY_SUCCESSOR_NOT_INVOKED",old_own:before,current_own:after,called:I.called,source_map:allSources.map(r=>({module:r.module,path:r.path,pin:r.pin})),counts:{old_own:30,current_own:30,called:I.called.length,full_source_texts:allSources.length,prints:30}},comparison:{schema:"p196-through27-six-proof-repair-author-comparison-v1",status:"ALL_STATIC_CHECKS_PASS",checks,counts:{checks:checks.length,passed:checks.length,files:6,proof_edits:30,old_public_types:30,current_public_types:30,changed_public_types:0,full_source_texts:allSources.length,called:I.called.length,diagnostics:6},complete_pairs:pairs,observed_failure:"Exact original Decidable synthesis errors; corrected source not invoked.",finite_predicate_evaluations:0,compiler_invocations:0},source_index:{schema:"p196-through27-six-proof-repair-source-index-v1",status:"SIX_PROOF_ONLY_SUCCESSORS_NOT_INVOKED",files:sourceIndex,counts:{files:6,prints:30,proof_edits:30},unchanged_supplier_literals:I.references.find(r=>r.module.endsWith("Through27Literals")).pin,native_scope:"Runtime owns any scoped successor; this packet mutates no active cohort."}};
}
