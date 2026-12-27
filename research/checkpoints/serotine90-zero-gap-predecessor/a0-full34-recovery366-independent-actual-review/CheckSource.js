/* Focused source-only successor review. The actual checker and all inherited verifiers remain uninvoked. */
function checkFull34RecoveryIndependentSource(I,U){
 const checks=[];
 const req=(v,m)=>{if(!v)throw Error("Full34 recovery source: "+m);checks.push(m);};
 const eq=(a,b,m)=>req(U.equalLosslessValues(a,b),m);
 const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const body=(w,n)=>{req(w&&typeof w.body==="string",n+" complete body");U.assertIdentity(id(w.body),pin(w.record),n);checks.push(n+" identity");return w.body;};
 req(I.schema==="p196-full34-recovery-independent-source-input-v1","Exact focused source input");
 body(I.utility,"Byte utility");req(pin(I.utility.record).computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","Fixed utility");
 const oldIndex=JSON.parse(body(I.before_index,"Historical complete index"));
 req(pin(I.before_index.record).computed_git_blob==="c286757f1beb3efb3523c9549d809b881f4701a6","Preserved complete c286 history");
 const old={},next={};
 eq(Object.keys(I.before).sort(),["checker","contract","interface","template"].sort(),"Four complete before files");
 eq(Object.keys(I.after).sort(),Object.keys(I.before).sort(),"Four complete after files");
 for(const k of Object.keys(I.before)){old[k]=body(I.before[k],"Before "+k);next[k]=body(I.after[k],"After "+k);}
 const OT=JSON.parse(old.template),NT=JSON.parse(next.template),OI=JSON.parse(old.interface),NI=JSON.parse(next.interface),NC=JSON.parse(next.contract);
 req(OT.schema===NT.schema&&OI.schema===NI.schema,"Existing actual input/interface schemas retained");
 req(NT.status==="SOURCE_ONLY_WAITING_FOR_GENUINE_CURRENT_ORIGINALS"&&NI.status==="SOURCE_ONLY_NO_CURRENT_ORIGINALS_NO_ACTUAL_INVOCATION","Source-only current state");
 eq(NT.originals,{native_input:null,native_result:null,host_input:null,host_result:null},"Four current originals NULL");
 req(NT.expected_execution===null&&NT.expected_original_log===null&&NT.expected_wrapper_records===null,"Three current expected authorities NULL");
 req(Object.keys(NC.current_fields).length===7&&Object.values(NC.current_fields).every(x=>x===null),"Seven contract slots NULL");
 req(Object.values(NT.operations).every(x=>x===0)&&NC.no_current_actual_or_synthetic_invocations===true,"No actual or synthetic invocation");
 req(NT.prepared_interface.body===next.interface,"Whole new prepared interface embedded");
 U.assertIdentity(pin(NT.prepared_interface.record),pin(I.after.interface.record),"Prepared interface identity");
 for(const[k,w]of Object.entries({checker_record:I.after.checker,interface_record:I.after.interface,template_record:I.after.template}))U.assertIdentity(pin(NC[k]),pin(w.record),"New contract "+k);
 const mutable=["host_actual_verifier","host_control_index","host_source","host_spec","host_selector","host_workflow"];
 eq(Object.keys(NT.source_authority).sort(),Object.keys(OT.source_authority).sort(),"Exact nineteen source authority keys");
 req(Object.keys(NT.source_authority).length===19,"Nineteen full selected source bodies");
 for(const[k,w]of Object.entries(NT.source_authority)){
   body(w,"Selected authority "+k);
   if(!mutable.includes(k)){req(w.body===OT.source_authority[k].body,"Literal unchanged authority "+k);U.assertIdentity(pin(w.record),pin(OT.source_authority[k].record),"Literal unchanged record "+k);}
   req(next.checker.includes(k+':"'+pin(w.record).computed_git_blob+'"'),"Actual checker pins "+k);
 }
 req(pin(NT.source_authority.native_actual_verifier.record).computed_git_blob==="1e7866cc90777211e2b192cf1bb18a13e2f89d92","Native actual1e786 literal");
 req(pin(NT.source_authority.native_scope.record).computed_git_blob==="59c84b3332703973dd03c252a837763a04d724b5"&&pin(NT.source_authority.native_controller.record).computed_git_blob==="ca84f90bdde5de381222acac8453315bcfb59194","Native source/scope literal");
 const S=JSON.parse(NT.source_authority.native_scope.body),H=JSON.parse(NT.source_authority.host_spec.body);
 eq(NI.preserved_full_statements,OI.preserved_full_statements,"Both complete full17 callers literal");
 eq(NC.complete_math_interfaces,JSON.parse(old.contract).complete_math_interfaces,"Contract complete full17 interfaces literal");
 eq(NI.scope,OI.scope,"Full2/34/6 and complete context count interface literal");
 eq(NI.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Native1200 group");
 eq(NI.native_prior_debits,OI.native_prior_debits,"Zero native debit remains literal");
 req(NI.native_prior_debits.wall_seconds===0&&NI.native_prior_debits.cpu_seconds===0,"Zero prior after confirmed pre-native366 failure");
 eq(NC.native_budget,JSON.parse(old.contract).native_budget,"All recorded strict native budgets literal");
 eq(NI.native_success_members,OI.native_success_members,"Exact49 native original map literal");
 eq(NI.separate_binding_members,OI.separate_binding_members,"Exact two binding original names literal");
 eq(NI.binding_protocol,OI.binding_protocol,"FULL34_HOST_BINDING schema/IDs literal");
 req(NI.native_success_members.length===49&&NI.separate_binding_members.length===2,"49 native +2 separate");
 const failureSources=I.historical_authority;
 for(const[k,w]of Object.entries(failureSources))body(w,"Historical custody authority "+k);
 req(Object.keys(failureSources).length===3,"Exactly three fixed historical custody authorities");
 const pastRoot=JSON.parse(failureSources.root366.body),pastPeer=JSON.parse(failureSources.peer366.body),pastAudit=JSON.parse(failureSources.retained362.body);
 U.assertIdentity(pin(failureSources.root366.record),pin(H.parent.root_custody_review_record),"Genuine Root366 exact authority");
 U.assertIdentity(pin(failureSources.peer366.record),pin(H.parent.independent_custody_review_record),"Genuine peer366 exact authority");
 U.assertIdentity(pin(failureSources.retained362.record),pin(H.retained_audit.root_custody_review_record),"Genuine retained362 exact authority");
 req(pastRoot.status==="VERIFIED_PRE_NATIVE_PATH_FAILURE_COMPLETE_CUSTODY_ZERO_PROOF_CREDIT"&&pastPeer.status==="PASS_INDEPENDENT_PRE_NATIVE_FAILURE_AND_REPORTED_COMPLETE_CUSTODY_NO_PROOF_CREDIT","Historical366 failure-only status");
 req(pastRoot.native_stages===0&&pastRoot.native_wall_debit===0&&pastRoot.native_cpu_debit===0&&pastPeer.conclusion.current_native_stages===0,"Historical366 contributes zero native debit");
 req(pastAudit.status==="PASS_GENUINE_CURRENT_OLDEST_AUDIT_HOST_OUTPUT_BOUNDARY_NATIVE_ADMISSION_PENDING"&&pastAudit.native_admission===false,"Retained362 custody-only status");
 req(H.parent.terminal_outcome==="FAILURE"&&H.parent.native_wall_debit===0&&H.parent.native_cpu_debit===0&&H.parent.artifact.id===17972463584,"Actual failed366 source-bound input");
 req(NI.historical_failed366.current_success_evidence===false&&NI.historical_failed366.native_stages===0,"Failure never fills current success slots");
 for(const literal of["HI.parent_custody_review","HI.parent_custody_peer","HI.retained_audit_custody_review","HR.original366_native_debit","HR.virtual_retained_audit","HR.authority_source_aliases","e.run_id!==hs.parent.run_id"])
   req(next.checker.includes(literal),"Separate historical/current join "+literal);
 eq(H.output_raw_contract,JSON.parse(OT.source_authority.host_spec.body).output_raw_contract,"Producer native contract literal");
 eq(H.host_binding_export,JSON.parse(OT.source_authority.host_spec.body).host_binding_export,"Producer binding exporter literal");
 const extract=(s,a,b)=>{const p=s.indexOf(a),q=s.indexOf(b,p);req(p>=0&&q>p,"Exact bounded source fragment");return s.slice(p,q);};
 const nativeStart=" const raw={},values={},analyses={},rawRecords={};",nativeEnd=' const jobs=original(HI.terminal_jobs,';
 eq(extract(next.checker,nativeStart,nativeEnd),extract(old.checker,nativeStart,nativeEnd),"Complete24014-byte native joins unchanged");
 eq(extract(next.checker," const scope=JSON.parse(", " keys(I.originals,"),extract(old.checker," const scope=JSON.parse(", " keys(I.originals,"),"Complete2470-byte caller/header/scope checks unchanged");
 const fn=Function(next.checker+";return reviewA0Full34IndependentOriginals;")();
 req(typeof fn==="function"&&fn.length===2,"Prepared actual checker syntax only");
 req(!/\btools\.|\bfetch\s*\(|\bXMLHttpRequest\b|\bWebSocket\b|\bprocess\.|\bchild_process\b/.test(next.checker),"No executable I/O calls in actual checker");
 req(!/\bverifyA0Full34Actual\s*\(|\bverifyFull34\w*ActualHostBoundary\s*\(|\bdecodeFull34\w*BindingOriginals\s*\(/.test(next.checker),"No author verifier or decoder invocation");
 req(next.checker.includes('I.status==="GENUINE_ROOT_SUPPLIED_CURRENT_ORIGINALS"')&&next.checker.includes('I.expected_execution.terminal_outcome==="SUCCESS"')&&next.checker.includes('e.terminal_outcome==="SUCCESS"'),"Future genuine success-only guard retained");
 for(const s of I.recovery_checks.required_checker_literals)req(next.checker.includes(s),"Focused recovery join "+s);
 for(const s of I.recovery_checks.retired_checker_literals)req(!next.checker.includes(s),"Retired current-boundary literal removed "+s);
 const producerIndex=JSON.parse(body(I.producer.index,"Complete recovery producer index")),controlIndex=JSON.parse(body(I.control.index,"Complete recovery control index"));
 for(const[k,w]of Object.entries(I.producer)){body(w,"Recovery producer "+k);}
 for(const[k,w]of Object.entries(I.control)){body(w,"Recovery control "+k);}
 const binds={host_source:I.producer.host,host_spec:I.producer.spec,host_selector:I.producer.selector,host_workflow:I.producer.workflow,host_actual_verifier:I.control.verifier,host_control_index:I.control.index};
 for(const[k,w]of Object.entries(binds)){req(w.body===NT.source_authority[k].body,"New selected body "+k);U.assertIdentity(pin(w.record),pin(NT.source_authority[k].record),"New selected record "+k);}
 req(I.producer.index.body.includes(pin(I.producer.host.record).computed_git_blob)&&I.control.index.body.includes(pin(I.control.verifier.record).computed_git_blob),"Complete final indexes bind the selected source");
 req(pin(I.control.decoder.record).computed_git_blob==="dfa37c1f0c4fc13cac9169367c7139ef6de29259","Existing binding decoder literal");
 const HC=I.control.verifier.body,HCC=JSON.parse(I.control.contract.body);
 const fixedStart=HC.indexOf("const RECOVERY_FIXED=")+"const RECOVERY_FIXED=".length;
 const fixedEnd=HC.indexOf(";\nconst same=",fixedStart);
 req(fixedStart>20&&fixedEnd>fixedStart,"Complete recovery control constants");
 const HF=JSON.parse(HC.slice(fixedStart,fixedEnd));
 for(const k of ["host","spec","workflow","selector","inactive"])U.assertIdentity(pin(HF[k]),pin(I.producer[k].record),"Recovery control exact producer "+k);
 req(HF.source_record_count===28&&HF.spec_schema===H.schema,"Recovery control selected28/schema");
 eq(HF.failed366_artifact,H.parent.artifact,"Recovery control genuine failed366 input");
 U.assertIdentity(pin(HF.failed366_review),pin(failureSources.root366.record),"Recovery control Root366 original");
 U.assertIdentity(pin(HF.failed366_peer),pin(failureSources.peer366.record),"Recovery control peer366 original");
 U.assertIdentity(pin(HF.retained_audit_review),pin(failureSources.retained362.record),"Recovery control retained362 original");
 const membersStart=HC.indexOf("const expectedNativeMembers=")+"const expectedNativeMembers=".length;
 const membersEnd=HC.indexOf(";\nreq(native.status",membersStart);
 req(membersStart>25&&membersEnd>membersStart,"Control complete native member array");
 eq(JSON.parse(HC.slice(membersStart,membersEnd)),NI.native_success_members,"Control exact49 native member map");
 eq(HCC.prospective_native.members,NI.native_success_members,"Control contract exact49 map");
 eq(HCC.separate_binding_export.members,NI.separate_binding_members,"Control contract two separate bindings");
 eq(HCC.separate_binding_export.original_bindings_may_differ_only_in,["input_root","runtime_root","whole_current_carrier_custody"],"Control three materialization substitutions");
 req(HCC.markers.source===HF.markers.source&&HCC.markers.custody===HF.markers.custody&&HCC.markers.compact===HF.markers.compact,"Control recovery markers match frozen constants");
 eq(HCC.prospective_native.group_limits,{wall_seconds:1200,cpu_seconds:1200},"Control native1200 budget");
 req(HCC.prospective_native.prior_debit.wall_seconds===0&&HCC.prospective_native.prior_debit.cpu_seconds===0,"Control native zero prior");
 req(HCC.current_host_input.unknown_fields.length===15&&HCC.current_native_admission===null,"Control fifteen unknown current fields and no admission");
 for(const k of ["observed_execution","original_log","original_native_decoder","original_binding_decoder","current_native_admission","current_artifact","source_review","fresh_clearance"])req(HCC.current_host_input[k]===null,"Control current contract NULL "+k);
 req(HCC.optional_companion.manifest_body_held===false&&HCC.optional_companion.manifest_identity_if_selected===null&&HCC.optional_companion.optional_upload_failure_blocks_native_or_primary_acceptance===false,"Optional companion isolated and current manifest unheld");
 req(HCC.prospective_native.host_control_never_grants_native_admission===true&&HCC.prospective_native.success_requires_all49===true,"Host control is no native admission");
 for(const literal of [
  'U.parseLosslessJSON(p.body).value',
  'U.assertIdentity(id,norm(p.record),label)',
  'U.assertIdentity(norm(rows[0]),norm(spec.accepted_next18[recordKey])',
  'aliasRows.push({field,path,record:norm(rows[0])})',
  'parentCustody.native_stages===0','parentCustody.native_wall_debit===0','parentCustody.native_cpu_debit===0',
  'parentPeer.conclusion.current_native_stages===0','parentPeer.conclusion.native_acceptance===false',
  'auditCustody.native_admission===false',
  'e.terminal_outcome===(job.conclusion==="success"?"SUCCESS":"FAILURE")',
  'job.head_sha===e.source_commit','activation.parent_artifact_id===RECOVERY_FIXED.failed366_artifact.id',
  'native.files.length<=49&&(e.terminal_outcome!=="SUCCESS"||native.files.length===49)',
  'nativeNames.every(n=>expectedNativeMembers.includes(n))',
  'bindings.status==="BOTH_ORIGINAL_BINDINGS_COMPLETE"',
  'report.native_raw_members_added===0','bindings.native31_files_added===0',
  'if(!["input_root","runtime_root","whole_current_carrier_custody"].includes(k))same(bound[k],root[k]',
  'c.whole_current366_verified===true','parent_archive_endpoint_requests:1,parent_storage_transfers:1',
  'o.primary_artifact_id===primary.id','o.complete_artifact_regular_files<=2048',
  'o.complete_uncompressed_bytes<=1610612736',
  'o.status==="OMITTED_NO_PARTIAL_COMPANION_SELECTION"&&o.primary_retained===true&&o.native_acceptance_changed===false',
  'I.current_output_archive_body_requests===0&&I.current_output_archive_bodies_held===false',
  'I.original_log_acquisition_requests===1',
  'native_admission:false,p196:"UNRESOLVED"'
 ])req(HC.includes(literal),"Focused recovery control source join "+literal);
 const controlFn=Function(HC+";return verifyFull34RecoveryActualHostBoundary;")();
 req(typeof controlFn==="function"&&controlFn.length===2,"Recovery host control syntax only");
 req(!/\btools\.|\bfetch\s*\(|\bXMLHttpRequest\b|\bWebSocket\b|\bprocess\.|\bchild_process\b/.test(HC),"Recovery host control no executable I/O");
 const J=JSON.parse(body(I.inverse,"Whole positioned inverse"));
 req(J.pairs.length===4&&J.pair_count===4,"Exactly four successor file pairs");
 let stages=0,positions=0;
 for(const p of J.pairs){
   req(Object.hasOwn(I.before,p.key)&&p.before.body===old[p.key]&&p.after.body===next[p.key],"Exact complete pair "+p.key);
   body(p.before,"Inverse before "+p.key);body(p.after,"Inverse after "+p.key);
   let s=p.before.body;
   for(const step of p.stages){
     stages++;U.assertIdentity(id(s),pin(step.before_record),"Positioned stage input identity");
     for(const q of step.positions){positions++;req(s.slice(q.offset,q.offset+q.remove.length)===q.remove,"Exact forward removed span");s=s.slice(0,q.offset)+q.insert+s.slice(q.offset+q.remove.length);}
     U.assertIdentity(id(s),pin(step.after_record),"Exact forward whole result identity");
   }
   req(s===p.after.body,"Forward selected body");
   for(const step of [...p.stages].reverse())for(const q of [...step.positions].reverse()){req(s.slice(q.offset,q.offset+q.insert.length)===q.insert,"Exact inverse inserted span");s=s.slice(0,q.offset)+q.remove+s.slice(q.offset+q.insert.length);}
   req(s===p.before.body,"Complete inverse restores old file");
 }
 req(stages===J.stage_count&&positions===J.position_count,"All declared stages/positions checked both ways");
 req(NI.authorship_disclosure===NT.reviewer_disclosure&&NC.authorship_disclosure===NT.reviewer_disclosure,"Authorship disclosure consistent");
 req(NI.partial_output_policy===OI.partial_output_policy&&NC.output_authority.root_admission===false&&NC.output_authority.conditional_on_all17_callers===true,"No partial or unconditional proof acceptance");
 req(Object.values(I.operations).every(x=>x===0),"No old suites, actual/synthetic invocation, provider/native/ref work");
 return{schema:"p196-full34-recovery-independent-source-checks-v1",status:"PASS_SOURCE_ONLY_RECOVERY_INDEPENDENT_SUCCESS_INTERFACE",check_count:checks.length,checks,
 selected_records:Object.fromEntries(Object.entries(I.after).map(([k,v])=>[k,pin(v.record)])),inverse_record:pin(I.inverse.record),
 unchanged_native_actual_verifier:"1e7866cc90777211e2b192cf1bb18a13e2f89d92",unchanged_native_block_bytes:24014,unchanged_header_block_bytes:2470,
 full_callers:[17,17],native_originals:49,separate_binding_originals:2,native_stages:6,group_wall_cpu:1200,prior_wall_cpu:0,
 current_slots:7,current_slots_all_null:true,actual_checker_syntax_constructions:1,recovery_host_control_syntax_constructions:1,actual_checker_invocations:0,recovery_host_control_invocations:0,synthetic_fixtures:0,old_suite_replays:0,
 provider_requests:0,archive_requests:0,native_processes:0,ref_changes:0,stages,positions};
}