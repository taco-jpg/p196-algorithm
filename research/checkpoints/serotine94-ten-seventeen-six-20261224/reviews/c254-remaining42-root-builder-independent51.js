function review(I,u){
 const checks=[],ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const exact=(raw,p)=>typeof raw==="string"&&u.git(raw)===(p.blob||p.git_blob)&&u.bytes(raw)===p.bytes&&u.sha256(raw)===p.sha256;
 const same=(a,b)=>a.blob===b.blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 for(const[k,a]of Object.entries(I))ck(k+" immutable complete identity",exact(a.raw,a.pin));
 const C=JSON.parse(I.conservation.raw),F=JSON.parse(I.old_final.raw),R=JSON.parse(I.repair.raw),S=I.builder.raw,O=I.old_builder.raw;
 const block=(s,a,b)=>{const x=s.indexOf(a),y=s.indexOf(b,x+a.length);if(x<0||y<0)throw Error("block "+a);return s.slice(x,y);};
 const line=(s,a)=>s.split("\n").find(x=>x.includes(a));
 ck("complete conservation source joins",S===C.complete_new_builder&&O===C.complete_old_builder&&same(I.builder.pin,C.new_builder)&&same(I.old_builder.pin,C.old_builder));
 ck("exact executed old-builder authority",same(F.root_builder,I.old_builder.pin)&&same(I.old_final.pin,C.old_builder_authority)&&F.reviewer==="proof_inventory"&&F.genuine_independent_review===true&&F.check_count===50&&F.all_checks_pass===true&&F.blocking_findings.length===0);
 ck("historical44 scope remains prior authority only",F.scope.native_modules===44&&F.scope.theorem_endpoints===66&&F.scope.explicit_audit_inputs===695&&F.scope.accepted_restore_only===239&&F.scope.registry_pool===331&&!F.native_acceptance_claim);
 let f=O,orig=Array.from({length:O.length},(_,i)=>i),edits=0;const operationResults=[];
 const apply=(new Function(C.complete_transform_helper))();let H={program:O,operations:[]};
 for(const [j,op]of C.complete_operations.entries()){
  const before=f;
  if(u.sha256(before)!==op.before_sha)throw Error("before "+j);
  for(const e of [...op.edits].reverse()){
   if(f.slice(e.before_start,e.before_start+e.from.length)!==e.from)throw Error("forward span "+j);
   f=f.slice(0,e.before_start)+e.to+f.slice(e.before_start+e.from.length);
   orig.splice(e.before_start,e.from.length,...Array(e.to.length).fill(null));
  }
  if(u.sha256(f)!==op.after_sha)throw Error("after "+j);
  let inv=f;
  for(const e of [...op.edits].reverse()){
   if(inv.slice(e.after_start,e.after_start+e.to.length)!==e.to)throw Error("inverse span "+j);
   inv=inv.slice(0,e.after_start)+e.from+inv.slice(e.after_start+e.to.length);
  }
  if(inv!==before)throw Error("operation inverse "+j);
  H=apply(H,op.pattern,op.edits[0].to,op.regex,op.unique,u);
  operationResults.push({operation:j+1,edits:op.edits.length,forward:true,inverse:true});edits+=op.edits.length;
 }
 let inverse=f;
 for(const op of [...C.complete_operations].reverse())for(const e of [...op.edits].reverse())inverse=inverse.slice(0,e.after_start)+e.from+inverse.slice(e.after_start+e.to.length);
 const ids=orig.filter(i=>i!==null),outsideOld=ids.map(i=>O[i]).join(""),outsideNew=orig.map((k,i)=>k===null?"":S[i]).join("");
 ck("20 operations and41 exact spans",C.complete_operations.length===20&&edits===41&&f===S);
 ck("complete serialized old-builder inverse",inverse===O&&C.whole_inverse_exact===true);
 ck("declared transformation helper independently reproduces",H.program===S&&u.eq(H.operations,C.complete_operations));
 ck("all9843 outside bytes remain literal",outsideOld===outsideNew&&u.bytes(outsideOld)===9843&&u.sha256(outsideOld)==="c6767f9d6ff9d02cd16e05cd63c2987210f0cb293278250987792a44b7ea26b7");
 ck("both builder programs parse without execution",typeof(new Function(S))()==="function"&&typeof(new Function(O))()==="function");
 ck("ordinary input identity checks remain literal",block(S," const exact="," ck(\"actual execution parent\"")===block(O," const exact="," ck(\"actual execution parent\""));
 ck("exact future parent and10545 bindings are required",S.includes('E.actual_commit.sha==="04e3ced84b50f5f7dbc8671099292a9923472027"')&&S.includes('E.complete_bindings.length===10545&&E.counts.complete_bindings===10545'));
 ck("checkpoint commit tree and count validation remains literal",line(S,'ck("complete checkpoint map"')===line(O,'ck("complete checkpoint map"'));
 ck("scope42 modules63 endpoints677 inputs241 originals331 pool",S.includes('A.targets.length===42&&A.interfaces.length===63&&A.interfaces.reduce((n,x)=>n+x.explicit_inputs,0)===677&&A.scope.original_modules===241&&A.scope.admitted_module_pool===331'));
 ck("ordered full target equality and target-only restrictions remain",line(S,'ck("ordered target identities"')===line(O,'ck("ordered target identities"'));
 ck("current handoff schema explicitly uses scope",S.includes('eq(A.scope,H.scope)&&eq(A.scope,C.scope)')&&!S.includes("H.selected_scope"));
 ck("whole old pending queue remains literal",line(S,'ck("old pending queue literal"')===line(O,'ck("old pending queue literal"'));
 ck("first two old modules removed with no suffix replacement",S.includes('const oldRemaining=O.targets.slice(2),firstOld=oldRemaining[0],firstNew=A.targets[0],T=I.boxes.partialTwo.value;')&&S.includes('O.targets.length===44&&A.targets.length===42&&eq(A.targets.slice(1),oldRemaining.slice(1))&&eq(firstNew,repairedFirst)'));
 ck("first remaining target changes source field only",S.includes('const repairedFirst={...firstOld,source:A.measured_source_repair.after_source};')&&S.includes('eq(firstOld.source,A.measured_source_repair.before_source)&&eq(firstNew.source,A.measured_source_repair.after_source)&&eq(firstOld.audit,A.measured_source_repair.audit)'));
 ck("all41 other sources and42 audits are explicitly conserved",S.includes('A.measured_source_repair.all_other41_sources_literal===true&&A.measured_source_repair.all42_audits_literal===true'));
 ck("two successes are absent from fresh targets and become originals",S.includes('O.targets.slice(0,2).every(t=>!A.targets.some(x=>x.module===t.module))&&A.scope.original_modules===241&&A.scope.RAW_originals===73'));
 ck("partial-two receipt requires genuine77 exact2-3-18 and no global acceptance",S.includes('T.genuine_independent_review===true&&T.reviewer==="proof_inventory"&&T.check_count===77&&T.all_checks_pass===true&&T.accepted_module_count===2&&T.accepted_endpoint_count===3&&T.accepted_explicit_input_count===18&&T.global_acceptance===null'));
 ck("measured source authority is exact independent45",R.selected_source.blob==="00e59dc85f94be59edef9d0dfe4506baa7548925"&&R.baseline_source.blob==="87d55fc2a35454cbdd9700261cc42e61fe5fec46"&&R.unchanged_audit.blob==="289a6ed8357ac6bbd25b80fe76605e734f82fb02"&&R.execution.independent_checks===45&&R.subject_corrections.length===0);
 ck("policy caps parser and mandatory genuine DATA gate stay literal",block(S,' ck("policy runtime parser literal"'," const gate=")===block(O,' ck("policy runtime parser literal"'," const gate=")&&S.includes('if(typeof I.peer_evaluator!=="string")throw Error("Concrete independent DATA evaluator missing")')&&S.includes('peer.all_checks_pass===true&&peer.checks.length>=4'));
 ck("whole immutable file union and alias validation stay literal",block(S," const gate="," const M=")===block(O," const gate="," const M="));
 ck("exact prior immutable conflicts continue to reject",S.includes('if(old&&!eq(old,p))throw Error("Immutable conflict "+p.path)')&&S.includes('else if(!eq(prior,p))throw Error("Parent conflict "+p.path)'));
 ck("five checkpoint aliases preserve actual execution preimages",S.includes('eq(conflicts.map(x=>x.path).sort(),aliases)')&&S.includes('old&&old.blob===a.from.blob&&old.bytes===a.from.bytes&&old.sha256===a.from.sha256'));
 ck("three live aliases remain exact READY runner and registry",S.includes('live.length===3&&eq(live.map(x=>x.path).sort(),[gate+"dependency-carriers.json",gate+"run_gate.py",gate+"target-registry.json"].sort())'));
 ck("M copies entire old manifest and uses exact proposal targets",S.includes('const M=JSON.parse(JSON.stringify(O));M.schema="P196_R94_CURRENT241_REMAINING42_ACTUAL_MANIFEST_V1";M.targets=A.targets;'));
 ck("only eight execution counters change",line(S,"const changedExecution=")===line(O,"const changedExecution=")&&S.includes('native_targets:42,official_target_replays:42,explicit_imported_type_examples:63,accepted_dependency_modules:241,selected_dependency_modules:241,full_explicit_audit_arguments:677,theorem_endpoints:63,fresh_target_imported_audit_processes:42'));
 ck("whole execution object must match current controller",S.includes('ck("whole current execution contract",eq(M.execution,A.execution)'));
 ck("all fixed resources and restore-only zeros remain literal",block(S,' ck("eight counters only"'," const fresh=")===block(O,' ck("eight counters only"'," const fresh=")&&S.includes('maximum_address_space_bytes===8589934592')&&S.includes('per_stage_wall_seconds===1200')&&S.includes('stack_bytes===67108864')&&S.includes('affinity_cpus===1')&&S.includes('lean_threads===1')&&S.includes('accepted_dependency_source_rebuilds===0')&&S.includes('accepted_dependency_kernel_replays===0'));
 ck("active Lean tree equality check remains mandatory",line(S,'ck("whole active Lean map literal"')===line(O,'ck("whole active Lean map literal"'));
 ck("fresh scope and full argument count join are exact",S.includes('modules:42,endpoints:63,explicit_inputs:677,full_argument_counts:A.targets.map(t=>A.interfaces.filter(p=>p.module===t.module).map(p=>p.explicit_inputs)),imported_audit_processes:42,visibility_only_helpers:0'));
 ck("previous complete provenance and success contexts remain whole",line(S,'ck("whole prior provenance"')===line(O,'ck("whole prior provenance"')&&S.includes('previous_executed_manifest:I.boxes.old.pin,previous_executed_provenance:O.provenance'));
 ck("immutable READY copy and DATA pins remain explicit",block(S,"  current_control_fragments:","  original_scope:")===block(O,"  current_control_fragments:","  original_scope:")&&S.includes("active_READY_immutable_copy:A.READY"));
 ck("current241 restore catalog arithmetic is consistent",S.includes('selected_modules:241,legacy:166,RAW:73,canonical:2,archives:36,raw_intakes:25,full_reports:2,requested_roots:47,current_global_pool:331,registered_rows:108,registered_contexts:42,additional_native_rows:11,additional_external_original_canonical_supplier:1')&&166+73+2===241&&239+2===241&&44-2===42&&66-3===63&&695-18===677);
 ck("closed originals and future root custody remain literal",line(S,'original_log_endpoint:')===line(O,'original_log_endpoint:')&&S.includes('All historical original endpoints CLOSED1.'));
 ck("future candidate FINAL and native result remain null",line(S,'native_result:null,actual_future_candidate:null,actual_FINAL:null')===line(O,'native_result:null,actual_future_candidate:null,actual_FINAL:null')&&line(S,'external_actual_candidate_review:')===line(O,'external_actual_candidate_review:'));
 ck("mandatory current241 validator exact pin joins are required",S.includes('eq(M.provenance.current241_original_restoration.overlay,A.mandatory_current241_overlay)&&eq(A.mandatory_current241_overlay,C.selected.overlay)'));
 ck("whole six-top-level-field inverse logic remains literal",block(S," const changed=["," const workflow=")===block(O," const changed=["," const workflow=")&&S.includes('u.canonical(inverse)===I.boxes.old.raw'));
 ck("sole workflow marker and exact63 terminal check",line(S,'ck("one manifest digest slot"')===line(O,'ck("one manifest digest slot"')&&S.includes('assert acceptance["endpoint_count"]==63 and acceptance["canonical_verifier_invoked"] is False')&&!S.includes('assert acceptance["endpoint_count"]==66 and'));
 ck("rendering and no-self-binding logic remain literal",block(S," const text=",' ck("live selected identities"')===block(O," const text=",' ck("live selected identities"'));
 ck("live READY runner registry still join selected bytes",S.includes('files.get(gate+"dependency-carriers.json").blob===A.READY.blob&&files.get(gate+"run_gate.py").blob===C.selected.runner.blob&&files.get(gate+"target-registry.json").blob===C.selected.registry.blob'));
 ck("proof-source repair is accurately disclosed without active Lean mutation",S.includes('proof_sources_changed:true,target_source_repairs:[A.measured_source_repair],active_lean_tree_changed:false,resource_caps_weakened:false'));
 ck("builder returns all failures for external final gate",S.includes('all_checks_pass:checks.every(c=>c.pass),failures:checks.filter(c=>!c.pass)'));
 ck("constructor has no network compiler original or ref action",S.includes('actions:{native:0,ref:0,original:0}')&&!/\b(?:fetch|require|import|execSync|spawn|process|fs)\s*\(/.test(S));
 ck("construction and candidate status stay explicitly pending",C.genuine_candidate_FINAL==="PENDING_NOT_RUN"&&C.native==="NOT_RUN"&&C.p196==="UNDECIDED");
 return {
  schema:"P196_C254_ROOT_REMAINING42_BUILDER_INDEPENDENT_REVIEW_V1",
  reviewer:"/root/boundary_physical",
  status:checks.every(x=>x.pass)?"GENUINE_CONSTRUCTOR_SOURCE_REVIEW_PASS_ACTUAL_ASSEMBLY_FINAL_PENDING":"FINDINGS",
  subject:I.builder.pin,conservation:I.conservation.pin,checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,
  transformation:{operations:C.complete_operations.length,edits,per_operation:operationResults,whole_forward:f===S,whole_inverse:inverse===O,outside_bytes:u.bytes(outsideOld),outside_sha256:u.sha256(outsideOld)},
  actual_assembly_execution:"NOT_RUN_REAL_CURRENT_DATA_INPUTS_NOT_YET_SUPPLIED",
  future_final_obligations:["Authenticate all actual ordinary input pins and require each parsed box.value to equal JSON.parse(box.raw).","Authenticate the exact peer evaluator bytes and require genuine current PI DATA joins.","Reexecute this constructor on the complete real input recipe and require all_checks_pass with zero failures.","Verify actual immutable candidate commit/tree/sole parent, full bindings, M, rendered workflow, controls, READY, required source repair and originals independently."],
  native:"NOT_RUN",actions:{original_endpoint:false,object_archive:false,native:false,ref:false,control:false}
 };
}
