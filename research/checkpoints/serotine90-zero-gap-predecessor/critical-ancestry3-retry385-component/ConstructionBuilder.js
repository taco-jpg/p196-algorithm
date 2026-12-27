"use strict";
function buildCritical385RetryComponent(I,U){
 const clone=x=>JSON.parse(JSON.stringify(x)),id=r=>r.computed_git_blob||r.git_blob;
 const py=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:id(r)});
 const hash=body=>U.rawIdentity(U.utf8Encode(body,33554432));
 const need=(v,m)=>{if(!v)throw Error(m);};
 const whole=w=>{U.assertIdentity(hash(w.body),w.record,"whole construction input");return w.body;};
 for(const w of Object.values(I.old_runtime))whole(w);
 whole(I.new_source);whole(I.current_authority);whole(I.proof_index);whole(I.proof_review);whole(I.proof_inverse);
 const oldC=I.old_runtime["critical_ancestry3.py"],oldS=I.old_runtime["scope.json"],oldB=I.old_runtime["run-binding.inactive.json"];
 const s0=JSON.parse(oldS.body),a=JSON.parse(I.current_authority.body),s=clone(s0),b=JSON.parse(oldB.body);
 need(a.schema==="p196-critical-ancestry3-recovery385-root-authority-v1"&&a.state==="ROOT_REVIEWED_FAILED_385_CUSTODY_NO_NATIVE_ADMISSION","Final genuine385 Root/peer authority required");
 need(a.independent_failure_review_record&&a.originals.independent_failure_review,"Missing genuine385 peer body");
 need(id(I.new_source.record)==="70753793a21b5387db94a3e9893a549d782b6ec3","Wrong selected scalar proof repair");
 const oldHandoff=I.old_runtime["authority/ancestry3-retry378-handoff.json"],h=JSON.parse(oldHandoff.body),first=h.modules[0],oldFirst=clone(first);
 h.schema="p196-critical-ancestry3-retry385-repaired-source-handoff-v1";
 h.status="SOURCE_ONLY_REPAIRED_RETRY385_CURRENT_EXECUTION_UNBOUND";
 h.previous_handoff_record=py(oldHandoff.record);
 h.prior_failure_authority=py(I.current_authority.record);
 h.previous_failed378_authority=clone(s0.retry_history.authority_record);
 h.scope.current_native_prior_attempts=2;
 h.modules[0].previous_source=clone(first.source);
 h.modules[0].source={...first.source,pin:py(I.new_source.record),raw:I.new_source.body};
 h.modules[0].prior_module_attempts=2;
 h.modules[0].selected_source_native_attempts=0;
 h.modules[0].source_authority={previous_source_authority:oldFirst.source_authority,selected_repair_index:py(I.proof_index.record),selected_repair_review:py(I.proof_review.record),qualification:"Only scalar_g_hs4 proof body gains two finite bit cases; all private premises, public statements, callers and imported audit remain literal. Selected source bytes are unattempted."};
 for(const st of h.stage_plan)if(st.operation==="strict_source_compile_once"){
   const row=h.modules.find(r=>r.module===st.module);need(row,"Missing compile plan module");
   st.input_source=clone(row.source.pin);
 }
 h.repair_qualification="Preserve both earlier scalar-isolation repairs and all six full public interfaces/audits. Only first-source scalar_g_hs4 changes one proof body by explicit s1/s3 bit cases. Two failed logical module attempts are charged conservatively171wall/144CPU; selected current source bytes remain unattempted.";
 const handoffBody=JSON.stringify(h,null,2)+"\n",handoffRec=hash(handoffBody);
 s.status="SOURCE_ONLY_REPAIRED_RETRY385_FULL6_27_CURRENT_EXECUTION_UNBOUND";
 s.prior_native_costs={attempts:2,wall_seconds:171,cpu_seconds:144};
 s.targets[0].source={...s.targets[0].source,...py(I.new_source.record)};
 for(const k of ["bytes","sha256","git_blob"])s.targets[0][k]=py(I.new_source.record)[k];
 s.targets[0].prior_native_attempts=2;
 s.targets[0].source_authority={...s.targets[0].source_authority,previous_repair_authority:clone(s0.targets[0].source_authority),selected_repair_index:py(I.proof_index.record),selected_repair_review:py(I.proof_review.record),qualification:"Selected707537 proof bytes are unattempted; two earlier logical first-module failures are preserved. No native acceptance."};
 s.fixed_input_files=s.fixed_input_files.map(r=>r.path===s.targets[0].source.path?{...r,...py(I.new_source.record)}:r);
 s.source_control.handoff_record=py(handoffRec);
 s.source_control.previous_retry_handoff_record=py(oldHandoff.record);
 s.source_control.previous_component_controller_record=py(oldC.record);
 s.source_control.previous_component_scope_record=py(oldS.record);
 s.source_control.scope_change="SAME_ONE_FOUNDATION_AND_THREE_FRESH_TRIPLES_PRIVATE_BIT_CASE_REPAIR_AND_PRIOR378_PLUS385_DEBIT";
 s.source_control.repaired_source_indices[0]=py(I.proof_index.record);
 s.source_control.last_repair_source_changes=1;
 s.source_control.last_repair_public_statement_changes=0;
 s.source_control.last_repair_audit_changes=0;
 s.source_control.selected_source_native_attempts=[0,0,0];
 const priorScopePath="authority/ancestry3-retry378-scope.original.json",handoffPath="authority/ancestry3-retry385-handoff.json",authorityPath="authority/failed385-retry-authority.original.json";
 s.authority_files.push({path:priorScopePath,record:py(oldS.record)},{path:handoffPath,record:py(handoffRec)},{path:authorityPath,record:py(I.current_authority.record)});
 const root=JSON.parse(a.originals.root_failure_review.body),peer=JSON.parse(a.originals.independent_failure_review.body);
 s.retry_history385={state:"GENUINE_378_AND385_FIRST_MODULE_FAILURES_NO_NATIVE_ACCEPTANCE",authority_file:authorityPath,authority_record:py(I.current_authority.record),root_review_record:py(a.root_failure_review_record),peer_review_record:py(a.independent_failure_review_record),root_review_schema:root.schema,root_review_status:root.status,peer_review_schema:peer.schema,peer_review_status:peer.status,execution:clone(a.execution),failed_source:a.failed_source,failed_stage:a.failed_stage,measured_cost_lexemes:clone(a.measured_cost_lexemes),previous_charged_native_costs:clone(a.previous_charged_native_costs),current_charged_native_costs:clone(a.current_charged_native_costs),charged_prior_native_costs:clone(a.charged_prior_native_costs),charged_cost_derivation:clone(a.charged_cost_derivation),remaining_native_budget:clone(a.remaining_native_budget),previous_scope_file:priorScopePath,previous_scope_record:py(oldS.record),previous_controller_record:py(oldC.record),previous_handoff_file:"authority/ancestry3-retry378-handoff.json",previous_handoff_record:py(oldHandoff.record),previous_history:clone(s0.retry_history),selected_source_native_acceptance:null,old_failed_objects_installed:false};
 s.qualification="Only the exact accepted Foundation source/object enter strict1/2, then the same three selected source/audit pairs make1/8 and eventual4/11. First source707537 changes one private proof body; all public types and audits are literal. Both genuine failed378 and385 attempts are retained, with conservative cumulative2/171/144 under unchanged1200 caps. No old failed object or whole25/31 context is restored. Future current copy, runtime materialization, host, activation and native execution remain unbound.";
 const scopeBody=JSON.stringify(s,null,2)+"\n",scopeRec=hash(scopeBody);
 const pool={},pairs=[],selected=[];
 const keep=w=>{pool[id(w.record)]={record:w.record,body:w.body};return w;};
 const empty=keep({body:"",record:hash("")});
 for(const w of Object.values(I.old_runtime))keep(w);
 keep(I.new_source);keep(I.current_authority);keep({body:handoffBody,record:handoffRec});keep({body:scopeBody,record:scopeRec});
 function change(path,old,edits){
  let body=old.body;const stages=[];
  for(const e of edits){const at=e.offset_utf16===undefined?body.indexOf(e.before):e.offset_utf16;need(at>=0&&body.slice(at,at+e.before.length)===e.before,"Missing positioned old span "+e.label);
   if(e.offset_utf16===undefined)need(body.indexOf(e.before,at+e.before.length)===-1,"Nonunique positioned old span "+e.label);
   const before=keep({body,record:hash(body)}),p={offset_utf16:at,offset_utf8:U.utf8Encode(body.slice(0,at),33554432).length,before:e.before,after:e.after};
   body=body.slice(0,at)+e.after+body.slice(at+e.before.length);const after=keep({body,record:hash(body)});
   stages.push({label:e.label,before_record:before.record,after_record:after.record,positions:[p]});
  }
  const out=keep({body,record:hash(body)});pairs.push({path,kind:edits.length?"POSITIONED_SUCCESSOR":"LITERAL_COPY",before_record:old.record,after_record:out.record,stages});selected.push({path,record:out.record});return out;
 }

 whole(I.new_validation);
 const oldPrepare='        historical_handoff = authorities["authority/ancestry3-handoff.original.json"]\n        handoff = authorities["authority/ancestry3-retry378-handoff.json"]\n        validate_prior378(s, authorities, historical_handoff, handoff)\n';
 const newPrepare='        historical_handoff = authorities["authority/ancestry3-handoff.original.json"]\n        previous_scope = authorities["authority/ancestry3-retry378-scope.original.json"]\n        previous_handoff = authorities["authority/ancestry3-retry378-handoff.json"]\n        handoff = authorities["authority/ancestry3-retry385-handoff.json"]\n        validate_prior378(previous_scope, authorities, historical_handoff, previous_handoff)\n        validate_prior385(s, authorities, previous_scope, previous_handoff, handoff)\n';
 const priorLine='"prior_native_history": self.scope["retry_history"],';
 const controller=change("critical_ancestry3.py",oldC,[
  {label:"Select complete retry385 handoff",before:'"c2795ef9f8371c7f71101b61119832ff0a06740c"',after:JSON.stringify(id(handoffRec))},
  {label:"Charge original378 plus385 logical group costs",before:'spec["prior_native_costs"] == {"attempts": 1, "wall_seconds": 154, "cpu_seconds": 141}',after:'spec["prior_native_costs"] == {"attempts": 2, "wall_seconds": 171, "cpu_seconds": 144}'},
  {label:"Require two genuine prior module attempts in current binding",before:'binding["current_native_prior_attempts"] == 1,',after:'binding["current_native_prior_attempts"] == 2,'},
  {label:"Add separate exact385 validator without editing original378 validator",before:"def check_binding(binding, spec):",after:I.new_validation.body+"def check_binding(binding, spec):"},
  {label:"Validate historical378 under its original scope then current385 additively",before:oldPrepare,after:newPrepare},
  {label:"Keep acceptance old378 history and add distinct current385 history",before:"\n            "+priorLine+"\n",after:"\n            "+priorLine+'\n            "current_retry_native_history": self.scope["retry_history385"],\n'},
  {label:"Keep attempt old378 history and add distinct current385 history",before:"\n                  "+priorLine+"\n",after:"\n                  "+priorLine+'\n                  "current_retry_native_history": self.scope["retry_history385"],\n'},
  {label:"Bind complete selected scope bytes",before:"SPEC = "+JSON.stringify(py(oldS.record)),after:"SPEC = "+JSON.stringify(py(scopeRec))}
 ]);
 const selectedScope=change("scope.json",oldS,[{label:"Bind repaired source and additive385 authority while preserving old378 history",before:oldS.body,after:scopeBody}]);
 b.state="INACTIVE_SOURCE_ONLY_REPAIRED_RETRY385_NO_CURRENT_FOUNDATION_COPY_OR_EXECUTION";
 b.controller_record=py(controller.record);b.scope_record=py(selectedScope.record);b.current_native_prior_attempts=2;
 const selectedBinding=change("run-binding.inactive.json",oldB,[{label:"Propagate literal selected controller/scope and prior2; future execution remains null",before:oldB.body,after:JSON.stringify(b,null,2)+"\n"}]);
 const beforeSource=I.old_runtime[s0.targets[0].source.path],proof=JSON.parse(I.proof_inverse.body);
 const proofPair=proof.pairs[0],proofStages=proofPair.stages;
 need(proof.pairs.length===1&&proofStages.length===1&&proofStages[0].positions.length===1,"Wrong one-position repair inverse");
 const pos=proofStages[0].positions[0];
 const repairedSource=change(s0.targets[0].source.path,beforeSource,[{label:"Exact already sealed private finite-bit proof repair",offset_utf16:pos.offset_utf16,before:pos.before,after:pos.after}]);
 need(id(repairedSource.record)===id(I.new_source.record),"Selected proof source reconstruction mismatch");
 for(const [path,w]of Object.entries(I.old_runtime))if(!["critical_ancestry3.py","scope.json","run-binding.inactive.json",s0.targets[0].source.path].includes(path))change(path,w,[]);
 change(priorScopePath,empty,[{label:"Preserve whole original378 scope as historical validator input",offset_utf16:0,before:"",after:oldS.body}]);
 change(handoffPath,empty,[{label:"Add exact current repaired-source handoff preserving both earlier source histories",offset_utf16:0,before:"",after:handoffBody}]);
 change(authorityPath,empty,[{label:"Retain complete genuine failed385 final Root/peer/raw authority",offset_utf16:0,before:"",after:I.current_authority.body}]);
 need(selected.length===22&&new Set(selected.map(x=>x.path)).size===22,"Runtime22 path closure differs");
 const inverse={schema:"p196-critical-ancestry3-retry385-component-complete-inverse-v1",status:"SOURCE_ONLY_FULL_EDITABLE_BEFORE_AFTER",pool,pairs,pair_count:pairs.length,stage_count:pairs.reduce((n,p)=>n+p.stages.length,0),position_count:pairs.reduce((n,p)=>n+p.stages.reduce((m,t)=>m+t.positions.length,0),0),selected,source_history:{previous_controller:oldC.record,previous_scope:oldS.record,previous_binding:oldB.record,previous_handoff:oldHandoff.record,repaired_source:I.new_source.record,proof_inverse:I.proof_inverse.record,current_failure_authority:I.current_authority.record},qualification:"No old source/proof gates or native operations; retained old378 scope/history and all old bodies remain complete. Current385 cost authority is separate. The handoff compile-plan input pins now agree with its already-selected module sources; this is source metadata alignment, not an extra native stage."};
 return {schema:"p196-critical-ancestry3-retry385-component-construction-v1",status:"SOURCE_ONLY_COMPLETE_UNBOUND_NATIVE_COMPONENT",selected:{controller:controller.record,scope:selectedScope.record,inactive:selectedBinding.record,handoff:handoffRec,source:repairedSource.record,authority:I.current_authority.record},runtime:selected,inverse,prior_native_costs:s.prior_native_costs,history_roles:{retry_history:"LITERAL_HISTORICAL378_1_154_141",retry_history385:"GENUINE_CURRENT385_ADDITIVE_2_171_144",receipt_prior_native_history:"LITERAL_HISTORICAL378",receipt_current_retry_native_history:"GENUINE_CURRENT385"},native_group_caps:s.native_group_caps,counts:s.counts,operations:{source_construction:1,old_source_gate_invocations:0,proof_gate_reexecutions:0,native_runs:0,provider_requests:0,original_acquisitions:0,actual_verifier_invocations:0,synthetic_observed_fixtures:0,ref_changes:0}};
}
