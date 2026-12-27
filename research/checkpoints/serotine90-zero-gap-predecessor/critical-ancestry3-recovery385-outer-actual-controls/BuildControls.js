function buildRecovery385ActualControls(input,U){
const need=(v,m)=>{if(!v)throw Error("Recovery385 actual-controls construction: "+m);};
const id=body=>U.rawIdentity(U.utf8Encode(body,33554432));
const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
const check=(row,label)=>{need(row&&typeof row.body==="string",label+" body");U.assertIdentity(id(row.body),norm(row.record),label);return row.body;};
const oldReader=check(input.old_reader,"old reader"),oldTemplate=check(input.old_template,"old template");
need(norm(input.old_reader.record).computed_git_blob==="3187507f0daa94a16346f004d53f301c4b65ce14","exact current donor");
need(norm(input.old_template.record).computed_git_blob==="3ca96385e256da77028b518a10cda12ad8814899","exact current donor template");
const authorityBlock=check(input.current_authority_block,"current385 authority block");
let reader=oldReader;const stages=[];
const edit=(label,before,after,count=1)=>{
 const previous=reader,positions=[];let start=0;
 while(true){const at=reader.indexOf(before,start);if(at<0)break;positions.push({offset_utf16:at,before,after});start=at+before.length;}
 need(positions.length===count,label+" exact span count");
 for(const p of positions.slice().reverse())reader=reader.slice(0,p.offset_utf16)+p.after+reader.slice(p.offset_utf16+before.length);
 stages.push({label,before_record:id(previous),after_record:id(reader),positions});
};
const old=JSON.parse(oldTemplate),fixed={...old.fixed};
for(const [role,row]of Object.entries(input.selected)){check(row,"selected "+role);fixed[role]=row;}
need(fixed.retained382_recovery_authority.body===old.fixed.current_recovery_authority.body,"literal historical382 authority");
const spec=JSON.parse(fixed.host_spec.body),scope=JSON.parse(fixed.component_scope.body),authority=JSON.parse(fixed.current_recovery_authority.body);
need(authority.schema==="p196-critical-ancestry3-recovery385-root-authority-v1"&&authority.state==="ROOT_REVIEWED_FAILED_385_CUSTODY_NO_NATIVE_ADMISSION","final385 authority");
need(norm(fixed.current_recovery_authority.record).computed_git_blob==="2185c8c4624c0083b922b849e1c0d425774fa139","final exact385 authority pin");
need(U.equalLosslessValues(scope.retry_history,JSON.parse(old.fixed.component_scope.body).retry_history),"old378 history unchanged");
need(scope.retry_history385&&U.equalLosslessValues(scope.prior_native_costs,{attempts:2,wall_seconds:171,cpu_seconds:144}),"new cumulative debit");
need(spec.source_preflight_count===spec.source_file_count+3&&spec.source_file_count===spec.source_files.length,"complete reviewed source closure");
need(norm(input.native_reader.record).computed_git_blob&&norm(input.native_template.record).computed_git_blob,"exact matching native controls required");
check(input.native_reader,"new native reader");check(input.native_template,"new native template");
const fixedPins=Object.fromEntries(Object.entries(fixed).map(([k,v])=>[k,norm(v.record)]));
const fixedLine=reader.split("\n").find(x=>x.startsWith("const FIXED="));need(fixedLine,"old fixed line");
edit("all exact selected source roles",fixedLine,"const FIXED="+JSON.stringify(fixedPins)+";");
edit("current entry","function verifyCriticalAncestry3Recovery382ActualHostBoundary(I,U)","function verifyCriticalAncestry3Recovery385ActualHostBoundary(I,U)");
edit("current input schema","p196-critical-ancestry3-recovery382-actual-host-input-v1","p196-critical-ancestry3-recovery385-actual-host-input-v1");
edit("error label","Critical ancestry3 recovery382 host: ","Critical ancestry3 recovery385 host: ");
edit("historical378 debit remains historical","same(failureAuthority.charged_prior_native_costs,scope.prior_native_costs,","same(failureAuthority.charged_prior_native_costs,{attempts:1,wall_seconds:154,cpu_seconds:141},");
edit("historical378 scope history remains historical","same(scope.retry_history.charged_prior_native_costs,scope.prior_native_costs,","same(scope.retry_history.charged_prior_native_costs,{attempts:1,wall_seconds:154,cpu_seconds:141},");
const blockStart=reader.indexOf("/* RECOVERY382_CURRENT_AUTHORITY */"),blockEnd=reader.indexOf("/* END_RECOVERY382_CURRENT_AUTHORITY */");
need(blockStart>=0&&blockEnd>blockStart,"complete old382 block");
const old382=reader.slice(blockStart,blockEnd+"/* END_RECOVERY382_CURRENT_AUTHORITY */".length);
let kept382=old382.replaceAll("I.fixed.current_recovery_authority","I.fixed.retained382_recovery_authority")
 .replaceAll("spec.current_parent_producer","spec.retained382_producer")
 .replaceAll("spec.limits.parent_regular_files","spec.limits.retained382_regular_files")
 .replaceAll("spec.paths.archive===\"original/current382-primary.zip\"","spec.current_parent_producer.whole_retained382_member===\"original/current382-primary.zip\"")
 .replaceAll("spec.paths.current_primary_binding","spec.paths.retained382_primary_binding")
 .replaceAll("scope.prior_native_costs","{attempts:1,wall_seconds:154,cpu_seconds:141}");
edit("preserve whole prior382 authority in distinct lexical role",old382,"{\nconst p=spec.retained382;\n"+kept382+"\n}\n");
edit("old378 producer path is inside retained382","spec.current_parent_producer.whole_retained378_member","spec.retained382_producer.whole_retained378_member");
edit("new host schema","p196-critical-ancestry3-recovery382-host-spec-v1","p196-critical-ancestry3-recovery385-host-spec-v1");
edit("new host active state","ROOT_BOUND_FAILED382_PRIMARY_FOR_ANCESTRY3_RETRY","ROOT_BOUND_FAILED385_PRIMARY_FOR_ANCESTRY3_RETRY",2);
edit("new host activation schema","p196-critical-ancestry3-recovery382-activation-v1","p196-critical-ancestry3-recovery385-activation-v1");
edit("new sole input artifact in inactive binding","inactive.parent_artifact_id===17985147567","inactive.parent_artifact_id===17987990899");
edit("current source closure count","spec.source_files.length===24&&spec.source_preflight_count===27","spec.source_files.length==="+spec.source_file_count+"&&spec.source_preflight_count==="+spec.source_preflight_count);
edit("native cumulative debit","same(scope.prior_native_costs,{attempts:1,wall_seconds:154,cpu_seconds:141},","same(scope.prior_native_costs,{attempts:2,wall_seconds:171,cpu_seconds:144},");
edit("current workflow step source","Verify exact ancestry retry and failed382 authority before any request","Verify exact ancestry retry and failed385 authority before any request");
edit("current workflow step native","Authenticate one failed382 primary and run the exact ancestry retry","Authenticate one failed385 primary and run the exact ancestry retry");
edit("current workflow step collection","Preserve whole current382 and complete or partial retry originals","Preserve whole current385 and complete or partial retry originals");
edit("current workflow step upload","Upload whole current382 primary and ancestry retry evidence","Upload whole current385 primary and ancestry retry evidence");
edit("current source marker",'marker("ANCESTRY3_RECOVERY382_SOURCE")','marker("ANCESTRY3_RECOVERY385_SOURCE")');
edit("current custody marker",'marker("ANCESTRY3_RECOVERY382_CUSTODY")','marker("ANCESTRY3_RECOVERY385_CUSTODY")');
edit("current failure marker",'marker("ANCESTRY3_RECOVERY382_HOST_FAILURE")','marker("ANCESTRY3_RECOVERY385_HOST_FAILURE")');
edit("current source observed count","s.selected_files===27","s.selected_files==="+spec.source_preflight_count);
edit("new output artifact prefix",'"critical-ancestry3-recovery382-"','"critical-ancestry3-recovery385-"');
edit("current output cannot reuse closed382","primary.id!==p.artifact.id&&primary.id!==spec.retained378.artifact.id","primary.id!==p.artifact.id&&primary.id!==spec.retained382.artifact.id&&primary.id!==spec.retained378.artifact.id");
edit("current binding cumulative attempts","current_native_prior_attempts:1","current_native_prior_attempts:2");
edit("current copy cumulative attempts","r.current_native_prior_attempts===1","r.current_native_prior_attempts===2");
edit("copy exact43 fields",'"current_primary_binding_record","retained378_record"','"current_primary_binding_record","retained382_record","retained382_primary_binding_record","retained382_recovery_authority_record","retained382_virtual","retained378_record"');
const copyAnchor=' U.assertIdentity(norm(r.retained378_recovery_authority_record),norm(I.fixed.prior_failure_authority.record),"Copy retains old378 native-cost authority");';
edit("copy retained382 role",copyAnchor,copyAnchor+'\n const retained382Record=norm(r.retained382_record);\n req(retained382Record.bytes===spec.retained382.artifact.bytes&&retained382Record.sha256===spec.retained382.artifact.sha256&&r.retained382_virtual===true,"Copy retains closed whole382 virtually");\n U.assertIdentity(norm(r.retained382_primary_binding_record),norm(spec.retained382.primary_binding_record),"Retained382 whole binding");\n U.assertIdentity(norm(r.retained382_recovery_authority_record),norm(I.fixed.retained382_recovery_authority.record),"Retained382 distinct authority");');
edit("current custody flag","c.whole_current382_verified","c.whole_current385_verified",2);
edit("current custody output label","whole_current382_verified:","whole_current385_verified:");
edit("current physical artifact output label","parent_current382_artifact:p.artifact","parent_current385_artifact:p.artifact,retained382_artifact:spec.retained382.artifact");
edit("retained382 authority output",'recovery_authority_record:norm(I.fixed.current_recovery_authority.record),retained378_recovery_authority_record:','recovery_authority_record:norm(I.fixed.current_recovery_authority.record),retained382_recovery_authority_record:norm(I.fixed.retained382_recovery_authority.record),retained378_recovery_authority_record:');
edit("retained382 virtual output","retained378_virtual:true,retained_companion_virtual:true","retained382_virtual:true,retained378_virtual:true,retained_companion_virtual:true");
edit("current result schema","p196-critical-ancestry3-recovery382-actual-host-boundary-review-v1","p196-critical-ancestry3-recovery385-actual-host-boundary-review-v1");
edit("new native actual reader pin",'"92400fc6039ab48719b88249a80676694a5c2c09"','"'+norm(input.native_reader.record).computed_git_blob+'"');
edit("attempt additive history",'same(attempt.prior_native_history,scope.retry_history,"Native attempt complete genuine prior failure history");','same(attempt.prior_native_history,scope.retry_history,"Native attempt complete genuine prior failure history");\n same(attempt.current_retry_native_history,scope.retry_history385,"Native attempt current385 history");');
edit("acceptance additive history",'same(acceptance.prior_native_history,scope.retry_history,"Acceptance complete genuine prior failure history");','same(acceptance.prior_native_history,scope.retry_history,"Acceptance complete genuine prior failure history");\n same(acceptance.current_retry_native_history,scope.retry_history385,"Acceptance current385 history");');
edit("current output scope qualification"," qualification:\"This reader authenticates genuine current382 recovery provenance and interfaces only. A failed or incomplete batch receives no full admission. The new physical primary retains closed378 and its closed376 companion virtually. Failed382 added no native attempt by source-order deduction, not a measured zero counter. Only one accepted Foundation pair is copied. Prior154/141 are charged positive ceilings, not new measurements. Complete67 native verification and independent admission remain separate. No missing original body is synthesized.\"",' qualification:"This reader authenticates the genuine new385 recovery provenance and current interfaces only. Failed batches receive no admission. Physical385 retains closed382/378/376 virtually; one accepted Foundation pair is copied. Original378 and385 failures remain distinct, with cumulative positive ceilings171/144 and two prior attempts. Full67 native verification and independent actual admission remain separate; no missing body or measured counter is synthesized."');
edit("bind current385 source authority before current run","const e=I.execution;",authorityBlock+"\nconst e=I.execution;");
const template=JSON.parse(oldTemplate);template.fixed=fixed;
for(const role of ["host_source","host_spec","host_workflow","inactive_activation","runtime_companion_authority"])template[role]=fixed[role];
template.schema="p196-critical-ancestry3-recovery385-actual-host-input-v1";
template.status="SOURCE_ONLY_CURRENT385_AUTHORITY_FIXED_CURRENT_EXECUTION_NULL";
template.source_verifier=id(reader);template.source_entry="verifyCriticalAncestry3Recovery385ActualHostBoundary(input,U)";
template.qualification="SOURCE ONLY. Current execution and originals remain NULL. One physical385 carrier retains closed382/378/376 virtually. Genuine cumulative native charge2/171/144; no failed source or current native acceptance.";
need(Object.values(template).filter(v=>v===null).length===15,"all15 current outer slots remainNULL");
Function(reader+";return verifyCriticalAncestry3Recovery385ActualHostBoundary;")();
const templateBody=JSON.stringify(template,null,2)+"\n";
return {schema:"p196-recovery385-actual-controls-construction-v1",status:"SOURCE_CONSTRUCTED_ONLY_ACTUAL_UNINVOKED",reader:{record:id(reader),body:reader},template:{record:id(templateBody),body:templateBody},reader_pair:{before:{record:id(oldReader),body:oldReader},after:{record:id(reader),body:reader},stages},template_pair:{before:{record:id(oldTemplate),body:oldTemplate},after:{record:id(templateBody),body:templateBody}},selected:fixedPins,matching_native_reader:norm(input.native_reader.record),matching_native_template:norm(input.native_template.record),current_execution:null,actual_invocations:0,native_invocations:0,provider_requests:0};
}
