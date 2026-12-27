function checkBlockedThrough36(I,H,E){
 const checks=[],pairs=[],oldOwn=[],currentOwn=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,condition,details=null)=>{checks.push({name,pass:!!condition,...(details===null?{}:{details})});if(!condition)throw Error("Static comparison failed: "+name);};
 const imp=s=>[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
 const prints=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
 const opts=s=>s.split("\n").filter(x=>x.startsWith("set_option "));
 const nums=s=>s.match(/\d+/g)||[];
 const replaceOne=(s,a,b)=>{if(s.split(a).length!==2)throw Error("nonunique inverse region");return s.replace(a,b);};
 check("scope.six",I.sources.length===6&&I.history.length===6);
 check("scope.separate_inferred",I.inverse.status==="BLOCKED_SOURCE_INFERRED_NOT_INVOKED");
 check("scope.observed_packet_retained",I.through27_repair_handoff.pin.git_blob==="8f00beb29543320f655274d3e1b48ab3e0ed75c4");
 const sourceMap={};
 for(const f of [...I.sources,...I.history,...I.references]){
  check("pin."+f.module+"."+f.pin.git_blob,same(H.pin(f.text),f.pin));
  sourceMap[f.pin.git_blob]=f;
 }
 const stateRows=I.original_result.value.subjects;
 check("history.33",stateRows.length===33);
 check("history.14pass",stateRows.filter(x=>x.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS").length===14);
 check("history.6failed",stateRows.filter(x=>x.status==="OFFICIAL_COMPILE_FAILED").length===6);
 check("history.13blocked",stateRows.filter(x=>x.status==="BLOCKED_BY_FAILED_SUBJECT").length===13);
 const originalPassed=stateRows.filter(x=>x.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS");
 for(let i=0;i<6;i++){
  const old=I.history[i],cur=I.sources[i],inv=I.inverse.files[i];
  const os=E(old.text,old.module,old.path,check),cs=E(cur.text,cur.module,cur.path,check);
  oldOwn.push(...os);currentOwn.push(...cs);
  const native=stateRows.find(x=>x.module===old.module);
  check("history.blocked."+i,native?.status==="BLOCKED_BY_FAILED_SUBJECT"&&native.source_git_blob===old.pin.git_blob);
  check("history.uninvoked."+i,native.prior_status==="CURRENT_SOURCE_NOT_INVOKED"&&!native.execution&&!native.axioms&&!native.object);
  check("history.no_pass_changed."+i,!originalPassed.some(x=>x.module===old.module));
  check("module."+i,cur.module===old.module&&inv.module===old.module);
  check("declarations36."+i,os.length===36&&cs.length===36);
  check("definitions9."+i,os.filter(x=>x.kind==="def").length===9);
  check("theorems27."+i,os.filter(x=>x.kind==="theorem").length===27);
  check("leaf_operations9."+i,inv.operations.length===9);
  check("imports."+i,same(imp(old.text),imp(cur.text)));
  check("options."+i,same(opts(old.text),opts(cur.text)));
  check("numbers."+i,same(nums(old.text),nums(cur.text)));
  check("prints."+i,same(prints(old.text),prints(cur.text))&&prints(cur.text).length===18);
  check("sourcepins."+i,same(inv.original_source,old.pin)&&same(inv.current_source,cur.pin));
  let forward=old.text,reverse=cur.text;
  for(const op of inv.operations){
   const a=os.find(x=>x.name===op.name),b=cs.find(x=>x.name===op.name);
   check("op.name."+i+"."+op.name,/^part(27|28|29|30|31|32|33|34|35)_\d+_0_ok$/.test(op.name));
   check("op.full."+i+"."+op.name,a.full===op.old_full&&b.full===op.new_full);
   check("op.type."+i+"."+op.name,a.type===b.type&&a.type===op.old_type&&b.type===op.new_type);
   check("op.oldbody."+i+"."+op.name,a.body===" by\n  decide +kernel\n"&&a.body===op.old_body);
   check("op.newbody."+i+"."+op.name,b.body===" by\n  unfold forestStepClaim\n  decide +kernel\n"&&b.body===op.new_body);
   check("op.samepredicate."+i+"."+op.name,a.type.includes("forestStepClaim"));
   forward=replaceOne(forward,op.old_full,op.new_full);
   reverse=replaceOne(reverse,op.new_full,op.old_full);
  }
  check("whole.forward."+i,forward===cur.text);
  check("whole.reverse."+i,reverse===old.text);
  check("whole.exact_insertion."+i,cur.text.replaceAll("  unfold forestStepClaim\n  decide +kernel\n","  decide +kernel\n")===old.text);
  for(let j=0;j<os.length;j++){
   const a=os[j],b=cs[j],changed=inv.operations.some(x=>x.name===a.name);
   check("decl.name."+i+"."+j,a.qualified_name===b.qualified_name);
   check("decl.type."+i+"."+j,a.type===b.type&&same(a.type_pin,b.type_pin));
   check("decl.prescribed_change."+i+"."+j,changed?b.body===" by\n  unfold forestStepClaim\n  decide +kernel\n":a.full===b.full);
  }
  pairs.push({module:old.module,original_native_row:native,old_full_source:old.text,current_full_source:cur.text,old_source:old.pin,current_source:cur.pin,operations:inv.operations,unchanged_public_types:os.map(x=>({qualified_name:x.qualified_name,type:x.type,pin:x.type_pin})),unchanged_prints:prints(cur.text)});
 }
 const records=[...oldOwn,...currentOwn,...I.called];
 for(const [j,d]of records.entries()){
  const f=sourceMap[d.source.git_blob];
  check("api.source."+j,!!f&&same(d.source,f.pin));
  check("api.reconstruct."+j,d.type+d.separator+d.body===d.full);
  check("api.full_pin."+j,same(H.pin(d.full),d.full_pin));
  check("api.type_pin."+j,same(H.pin(d.type),d.type_pin));
  check("api.body_pin."+j,same(H.pin(d.body),d.body_pin));
  const span=H.utf8(f.text).slice(d.start_byte,d.end_byte),full=H.utf8(d.full);
  check("api.byte_interval."+j,same([...span],[...full]));
 }
 const leaf=I.called.find(x=>x.name==="forestStepClaim");
 check("called.forest_finite_both_bits",leaf.body.includes("∀ c : Fin 2,")&&leaf.body.includes("srcs.all")&&leaf.body.includes("partialEdgeB")&&leaf.body.endsWith(" = true\n"));
 check("called.literals34",I.called.filter(x=>x.module.endsWith("Through36Literals")).length===34);
 check("counts.edits54",I.inverse.files.reduce((n,x)=>n+x.operations.length,0)===54);
 check("counts.types216",oldOwn.length===216&&currentOwn.length===216);
 const source_index={
  schema:"p196-through36-six-blocked-leaf-repair-source-index-v1",status:"BLOCKED_SOURCE_INFERRED_NOT_INVOKED",
  files:I.sources.map((s,i)=>({module:s.module,path:s.path,original_source:I.history[i].pin,current_source:s.pin,
   original_status:"BLOCKED_BY_FAILED_SUBJECT",current_status:s.status,imports:imp(s.text),
   printed_declarations:prints(s.text).map(n=>"W20ScalarT240.Terminal22Selected16ResidualThrough36."+n),
   proof_edits:9,unchanged_public_declarations:36})),
  counts:{files:6,leaf_proof_edits:54,public_declarations:216,unchanged_other_declarations:162,prints:108},
  unchanged_literals:I.references.find(x=>x.module.endsWith("Through36Literals")).pin,
  unchanged_native_pass_guards:I.references.find(x=>x.module.endsWith("Through36Guards")).pin,
  separate_observed_repair:I.through27_repair_handoff.pin,
  qualification:"No original Through36 invocation or compile failure is asserted. The original six files were blocked."
 };
 return {
  api:{schema:"p196-through36-six-blocked-leaf-repair-complete-api-v1",status:"SOURCE_ONLY_NOT_INVOKED",old_own:oldOwn,current_own:currentOwn,called:I.called,source_map:Object.values(sourceMap).map(x=>({module:x.module,path:x.path,pin:x.pin})),counts:{old_own:216,current_own:216,called:I.called.length,full_sources:Object.keys(sourceMap).length}},
  comparison:{schema:"p196-through36-six-blocked-leaf-repair-comparison-v1",status:"ALL_STATIC_CHECKS_PASS",checks,counts:{checks:checks.length,passed:checks.filter(x=>x.pass).length,files:6,leaf_proof_edits:54,unchanged_public_types:216,unchanged_other_full_declarations:162,prints:108,called:I.called.length,full_source_texts:Object.keys(sourceMap).length},complete_pairs:pairs,inferred_only:true,finite_predicate_evaluations:0,compiler_invocations:0},
  source_index
 };
}
