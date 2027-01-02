function checkFrontierBoundNative47(I,H){
const checks=[],findings=[],topics=new Set();
function c(t,n,b){topics.add(t);checks.push({topic:t,name:n,pass:!!b});if(!b)findings.push({topic:t,name:n});}
function e(t,n,a,b){c(t,n,H.equal(a,b));}
const D=I.documents, o=k=>JSON.parse(D[k].raw);
for(const[k,w]of Object.entries(D))e("whole identities","pin "+k,H.textPin(w.raw),w.pin);
const S=D.source.raw,OS=D.prior_source.raw,P=o("plan"),OP=o("prior_plan"),si=o("source_inverse"),pi=o("plan_inverse"),X=o("input"),U=o("unbound_peer"),R=o("handoff");
e("retained gates and inverse","old source peer",U.subject.source,D.prior_source.pin);
e("retained gates and inverse","old plan peer",U.subject.plan,D.prior_plan.pin);
e("retained gates and inverse","old peer status",U.status,"CLOSED_UNBOUND_OBSERVER_PREPARATION_REVIEW");
e("retained gates and inverse","old peer findings",U.findings,[]);
e("retained gates and inverse","source before",si.before,D.prior_source.pin);
e("retained gates and inverse","source after",si.after,D.source.pin);
e("retained gates and inverse","old literal",OS.slice(si.offset_utf16,si.offset_utf16+si.before_text.length),si.before_text);
e("retained gates and inverse","source forward",OS.slice(0,si.offset_utf16)+si.after_text+OS.slice(si.offset_utf16+si.before_text.length),S);
e("retained gates and inverse","source reverse",S.slice(0,si.offset_utf16)+si.before_text+S.slice(si.offset_utf16+si.after_text.length),OS);
e("retained gates and inverse","sole expected pin",si.after_text,"const EXPECTED_PLAN="+JSON.stringify(D.plan.pin)+";");
e("retained gates and inverse","old expected pin",si.before_text,"const EXPECTED_PLAN="+JSON.stringify(D.prior_plan.pin)+";");
e("retained gates and inverse","plan before",pi.before,D.prior_plan.pin);
e("retained gates and inverse","plan after",pi.after,D.plan.pin);
const fields=pi.fields.map(x=>x.key);
e("retained gates and inverse","exact fifteen fields",fields,["status","frozen","original_activation","expected_run","qualification","unbound_fields","root_stage_readback","current_publication_history","syntax_only_preflight","complete_validation_preflight","current_original_evidence","current_origin_binding","activation_consumer_preflight","prepared_control_review","historical_native47_unbound_observer_preparation"]);
const F=JSON.parse(D.prior_plan.raw),B=JSON.parse(D.plan.raw);
for(const r of pi.fields){
e("retained gates and inverse","old presence "+r.key,Object.prototype.hasOwnProperty.call(OP,r.key),r.before_present);
e("retained gates and inverse","new presence "+r.key,Object.prototype.hasOwnProperty.call(P,r.key),r.after_present);
if(r.before_present)e("retained gates and inverse","old whole field "+r.key,OP[r.key],r.before);
if(r.after_present)e("retained gates and inverse","new whole field "+r.key,P[r.key],r.after);
if(r.after_present)F[r.key]=r.after;else delete F[r.key];
if(r.before_present)B[r.key]=r.before;else delete B[r.key];
}
const ordered=(a,ks)=>JSON.stringify(Object.fromEntries(ks.map(k=>[k,a[k]])),null,2)+"\n";
e("retained gates and inverse","whole plan forward",ordered(F,pi.after_key_order),D.plan.raw);
e("retained gates and inverse","whole plan reverse",ordered(B,pi.before_key_order),D.prior_plan.raw);
for(const k of Object.keys(OP))if(!fields.includes(k))e("retained gates and inverse","unchanged whole field "+k,P[k],OP[k]);
e("retained gates and inverse","no unresolved fields",P.unbound_fields,[]);
e("retained gates and inverse","exact pending entry status",P.status,"BOUND_ORIGINAL_CURRENT_EVIDENCE_PENDING_ROOT_OBSERVER_ENTRY");
e("retained gates and inverse","unbound review retained",P.historical_native47_unbound_observer_preparation.distinct_peer,D.unbound_peer.pin);
const E={};e("actual original origin","six names",Object.keys(X.documents),["run","jobs","result","inventory","activation","custody"]);
for(const[k,w]of Object.entries(X.documents)){e("actual original origin","input hash "+k,H.textPin(w.raw),w.pin);e("actual original origin","handoff pin "+k,w.pin,R.documents[k]);e("actual original origin","plan pin "+k,w.pin,P.current_origin_binding.documents[k]);E[k]=JSON.parse(w.raw);}
const run=E.run,jobs=E.jobs,job=jobs.jobs[0],result=E.result,inv=E.inventory,cust=E.custody,act=E.activation;
const origin={run_id:53331806852,job_id:165163851540,head:"4b7c22667c7dcebeae7ba4d5bce5a8f3cb7c9b3f",stage:"4f30af129fac4bcf12a2f780c34703094fab2df1",attempt:1,run_number:1};
for(const[k,v]of Object.entries({id:origin.run_id,head_sha:origin.head,run_attempt:1,run_number:1,status:"completed",conclusion:"failure",event:"push",head_branch:"main",path:P.workflow_path}))e("actual original origin","run "+k,run[k],v);
e("actual original origin","Root handoff",R.origin,origin);e("actual original origin","Root custody",cust.origin,origin);e("actual original origin","current binding",P.current_origin_binding.origin,origin);
e("actual original origin","exact expected run",P.expected_run,{id:origin.run_id,head:origin.head,stage:origin.stage,attempt:1,run_number:1,job_name:"preserve-original-bytes",source_step:"Copy229 exact existing objects and verify frozen fresh Lean sources",job_id:origin.job_id});
e("actual original origin","repository",run.repository.full_name,P.repository);e("actual original origin","sole job count",jobs.total_count,1);e("actual original origin","sole job array",jobs.jobs.length,1);
for(const[k,v]of Object.entries({id:origin.job_id,run_id:origin.run_id,head_sha:origin.head,run_attempt:1,status:"completed",conclusion:"failure",name:P.expected_run.job_name}))e("actual original origin","job "+k,job[k],v);
const steps=job.steps.filter(s=>s.name===P.expected_run.source_step);e("actual original origin","one source step",steps.length,1);e("actual original origin","step failure preserved",steps[0].conclusion,"failure");e("actual original origin","preservation succeeded",job.steps.find(s=>s.name==="Preserve current native evidence and partial outcomes").conclusion,"success");
e("actual original origin","whole custody record",P.current_original_evidence.custody_record,cust);e("actual original origin","whole input pin",P.current_origin_binding.input,D.input.pin);
for(const[k,v]of Object.entries({run_id:origin.run_id,head:origin.head,attempt:1,run_number:1,native_exit_code:1,status:"NATIVE_FAILURE_WITH_PRESERVED_EVIDENCE",git_ref_changes:0,old_original_endpoint_requests:0}))e("actual original origin","result "+k,result[k],v);
e("actual original origin","result inventory",result.inventory,X.documents.inventory.pin);e("actual original origin","result controller",result.controller,P.frozen.controller);e("actual original origin","result manifest",result.manifest,P.frozen.manifest);e("actual original origin","raw tree",result.raw_tree,cust.raw_tree);

const CP=o("control_peer"),REL=o("release"),PE=o("publisher_entry"),PR=o("publisher_result"),PRE=o("prepared_readback"),DR=o("data_receipt");
e("publication and data","peer status",CP.status,"CLOSED_COMPACT_FINITE196_NATIVE47_CONTROL");e("publication and data","peer findings",CP.findings,[]);
e("publication and data","release status",REL.status,"ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH");
for(const k of ["controller","manifest","workflow"])e("publication and data","three exact subjects "+k,[CP.subject[k],REL[k],act[k]],[P.frozen[k],P.frozen[k],P.frozen[k]]);
e("publication and data","actual publication",[PR.parent,PR.commit,PR.activation,PR.ref.success],[origin.stage,origin.head,X.documents.activation.pin,true]);
e("publication and data","prepared checkpoint",[PRE.commit,PE.prepared_stage],["46a4f256eab06e8b1cf156100909916bc19c9a39","46a4f256eab06e8b1cf156100909916bc19c9a39"]);
c("publication and data","actual parent differs",PR.parent!==PRE.commit);e("publication and data","distinction retained",P.current_publication_history.actual_parent_equals_prepared_checkpoint,false);
e("publication and data","saved and published values",o("member_ACTIVATE_json"),act);
e("publication and data","data result",DR.result,P.complete_validation_preflight.result);e("publication and data","data findings",DR.findings,[]);c("publication and data","data origin distinct",DR.origin.run!==origin.run_id);
const MB=o("member_readback"),PB=o("physical_readback"),byPath=new Map(inv.files.map(x=>[x.path,x.pin]));
e("whole custody","current readbacks",[cust.member_readback,cust.physical_readback],[D.member_readback.pin,D.physical_readback.pin]);
e("whole custody","whole dimensions",[inv.files.length,inv.unique_blob_count,inv.total_bytes,MB.binary_members],[82,73,2955409,8]);
e("whole custody","findings",[MB.findings,PB.mismatches],[[],0]);
e("whole custody","Root physical commit",PB.commit,cust.physical_checkpoint.commit);
e("whole custody","original log count and pin",[cust.original_log_requests,cust.original_log],[1,R.original_log]);
for(const row of inv.files){const m=MB.checks.find(x=>x.path===row.path);e("whole custody","member pin "+row.path,m?.pin,row.pin);e("whole custody","whole bytes verified "+row.path,m?.byte_verified,true);}
const Q=o("member_BATCH_RECEIPT_json");
for(const[k,v]of Object.entries({run_id:origin.run_id,head:origin.head,manifest:P.frozen.manifest,source_compiler_invocations:6,imported_type_compiler_invocations:4,prior_provider_compiler_invocations:0,prior_type_reexecutions:0,old_original_endpoint_requests:0,automatic_retry_allowed:false}))e("actual partition","batch "+k,Q[k],v);
e("actual partition","pass indices",Q.results.filter(x=>x.status==="PASS").map(x=>x.index),[0,3,6,8]);e("actual partition","reject indices",Q.results.filter(x=>x.status==="REJECTED").map(x=>x.index),[1,5]);e("actual partition","uninvoked indices",Q.uninvoked.map(x=>x.index),[2,4,7,9]);
e("actual partition","all ten distinct",Q.results.map(x=>x.index).concat(Q.uninvoked.map(x=>x.index)).sort((a,b)=>a-b),P.targets.map(x=>x.index));
e("actual partition","Root same partition",[R.source_and_type_pass_indices,R.rejected_source_indices,R.explicit_uninvoked_indices,R.full_type_audits_passed],[[0,3,6,8],[1,5],[2,4,7,9],13]);
let typeCount=0,objectBytes=0;
for(const row of Q.results){
 const t=P.targets[row.index],pf="source_"+row.index;
 e("actual partition","whole qualified receipt "+row.index,H.textPin(JSON.stringify(row,null,2)+"\n"),byPath.get(pf+"/QUALIFIED_RECEIPT.json"));
 e("actual partition","complete source identity "+row.index,[row.module,row.source,row.original.source],[t.module,t.source,t.source]);
 e("actual partition","source invocation and limits "+row.index,[row.original.original_invocations,row.original.new_guard_source_compiler_invocations,row.original.dependency_cache_compiler_invocations,row.original.limits,row.historical_object_reused],[1,1,0,P.limits,false]);
 if(row.status==="PASS"){
 const a=row.imported_type_audit;typeCount+=a.public_type_count;objectBytes+=row.original.candidate_object.bytes;
 e("types axioms and objects","source acceptance "+row.index,[row.original.status,row.original.exit_code,row.usable_fresh_object,row.original.adoptable_object],["PASS",0,true,true]);
 e("types axioms and objects","object exact "+row.index,row.original.candidate_object,byPath.get(pf+"/"+t.module.split(".").pop()+".olean"));
 e("types axioms and objects","whole type receipt "+row.index,H.textPin(JSON.stringify(a,null,2)+"\n"),byPath.get(pf+"_public_types/RECEIPT.json"));
 e("types axioms and objects","type batch membership "+row.index,Q.type_results.filter(x=>H.equal(x,a)).length,1);
 e("types axioms and objects","complete driver and type acceptance "+row.index,[a.source,a.public_type_count,a.status,a.exit_code,a.structure_field_count],[t.public_type_audit.source,t.public_type_audit.public_type_count,"PASS",0,t.public_type_audit.structure_field_count]);
 e("types axioms and objects","source audit names "+row.index,row.original.printed_axioms.map(x=>x.declaration),t.audits);
 e("types axioms and objects","driver audit names "+row.index,a.printed_axioms.map(x=>x.declaration),t.public_type_audit.audits);
 for(const r of row.original.printed_axioms.concat(a.printed_axioms))c("types axioms and objects","permitted axioms "+row.index+" "+r.declaration,r.axioms.every(x=>P.allowed_axioms.includes(x)));
 e("types axioms and objects","type no replay and exact command "+row.index,[a.original_subject_proof_recompilations,a.accepted_provider_source_invocations,a.command.at(-1)],[0,0,t.public_type_audit.relative_source]);
 }else{e("types axioms and objects","rejected qualification "+row.index,[row.original.exit_code,row.usable_fresh_object,row.original.adoptable_object],[1,false,false]);c("types axioms and objects","rejected no type "+row.index,!byPath.has(pf+"_public_types/RECEIPT.json"));}
}
for(const row of Q.uninvoked){const t=P.targets[row.index],pf="source_"+row.index;e("actual partition","whole uninvoked "+row.index,H.textPin(JSON.stringify(row,null,2)+"\n"),byPath.get(pf+"/UNINVOKED.json"));e("actual partition","uninvoked exact target "+row.index,[row.module,row.source,row.compiler_invocations],[t.module,t.source,0]);c("actual partition","uninvoked no entry "+row.index,!byPath.has(pf+"/SOURCE_CONSUMED.json")&&!byPath.has(pf+"_public_types/AUDIT_ENTRY.json"));c("actual partition","blocked actual imports "+row.index,row.blocked_imports.every(x=>t.imports.includes(x)));}
e("types axioms and objects","type and object totals",[typeCount,objectBytes],[13,1988896]);
e("types axioms and objects","prospective union arithmetic only",P.counts.copied_object_bytes+objectBytes,134077296);

e("retained authority","whole runtime",o("member_RUNTIME_json"),P.expected_runtime);
e("retained authority","whole input verification",o("member_INPUTS_VERIFIED_json"),P.expected_inputs_verified);
e("retained authority","whole provider restore",o("member_RESTORED_QUALIFIED_json"),P.expected_restore);
e("retained authority","retained229 authority",[cust.current_authority.providers,cust.current_authority.current,cust.current_authority.adoption,cust.current_authority.ratification],[P.baseline.actual229,P.baseline.current1183,P.baseline.native46_adoption,P.baseline.native46_ratification]);
e("retained authority","ten targets and24 types",[P.targets.length,P.targets.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),P.targets.reduce((n,t)=>n+t.audits.length,0)],[10,24,24]);
e("retained authority","retained counts",[P.counts.copied_providers,P.counts.copied_object_bytes,P.excluded_source_count],[229,132088400,1183]);
e("retained authority","no admission in original custody",cust.admissions_claimed,0);
for(const[k,v]of Object.entries(P.execution))e("retained authority","preparation zero "+k,v,0);
e("retained authority","Root observer and adopter pending",[R.observer_invocations,R.adopter_invocations],[0,0]);
return{schema:"P196_FRONTIER_NATIVE47_BOUND_OBSERVER_CHECKS_V1",status:findings.length?"FINDINGS":"PASS",comparisons:checks.length,topics:[...topics],findings,checks,subject:{source:D.source.pin,plan:D.plan.pin,input:D.input.pin},execution:{pure_metadata_checks:1,observer_invocations:0,binder_invocations:0,adopter_invocations:0,native_invocations:0,source_compiler_invocations:0,type_compiler_invocations:0,provider_restores:0,original_endpoint_requests:0,ref_mutations:0},qualification:"Static current-evidence and retained-gate review only. No current observer result or admission is asserted."};
}
