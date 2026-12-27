"use strict";
function verifyNext18ActualA0Binding(input,U){
 const checks=[],check=(id,ok,detail=null)=>{if(!ok)throw Error("BINDING_CHECK_FAILED:"+id);checks.push({id,pass:true,detail});};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),sorted=a=>[...a].sort();
 const rec=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 const id=raw=>U.rawIdentity(U.utf8Encode(raw,U.LIMITS.logical_record_bytes));
 const bytes=(name,x)=>check("bytes:"+name,same(id(x.raw),rec(x.record)));
 const parse=raw=>JSON.parse(raw);
 check("schema",input.schema==="p196-next18-genuine-A0-host-binding-input-v1");
 bytes("utility",input.utility);
 for(const[k,x]of Object.entries(input.unbound_source))bytes("unbound:"+k,x);
 for(const[k,x]of Object.entries(input.selected))bytes("selected:"+k,x);
 bytes("inverse",input.inverse);
 for(const[k,x]of Object.entries(input.genuine_past_A0))bytes("genuine:"+k,x);
 const u=JSON.parse(input.unbound_source.complete_input.raw),old=Object.fromEntries(u.runtime.map(x=>[x.key,x]));
 const prior=JSON.parse(old.spec.body),s=JSON.parse(input.selected.spec.raw),a=s.accepted_a0,p=s.parent;
 const scope=JSON.parse(old.scope.body),r=scope.accepted_a0_requirement;
 const inv=JSON.parse(input.inverse.raw),act=JSON.parse(input.selected.activation.raw);
 const g=input.genuine_past_A0,root=parse(g.root_admission.raw),peer=parse(g.peer_review.raw),
       rawIndex=parse(g.raw_index.raw),boundary=parse(g.host_boundary.raw),original=U.parseLosslessJSON(g.acceptance.raw).value,
       rootBinding=parse(g.root_binding.raw),effective=parse(g.effective_binding.raw);
 check("prior-author200-not-rerun",JSON.parse(input.unbound_source.checks.raw).checks===200
   &&input.actions.inherited_source_checker_reruns===0);
 check("actual-root-admission-identity",id(g.root_admission.raw).computed_git_blob==="fadc67ff39eb2a3606042ccac0bada16bc758782"
   &&root.status==="ROOT_AND_INDEPENDENT_ADMITTED_A0_CORE14");
 check("actual-independent333-identity",id(g.peer_review.raw).computed_git_blob==="d2092bd6af3abac0dc6fa24d55b34afdcf091454"
   &&peer.status==="PASS_GENUINE_A0_CORE14_NATIVE_AND_HOST_BOUNDARY"&&peer.verdict.checks===333&&peer.verdict.corrections_required===0);
 check("root-peer-literal-reference",same(rec(root.independent.review),g.peer_review.record));
 check("root-original-acceptance-reference",same(rec(root.original_acceptance),g.acceptance.record)
   &&same(rec(root.original31_index),g.raw_index.record));
 check("admitted-parent-only",a.status===root.status&&p.observed_host_status===original.status
   &&original.status==="A0_CORE_ONE_MODULE_TWO_FULL_ENDPOINTS14_ACCEPTED");
 for(const key of ["source_commit","base_commit","run_id","job_id","attempt"]){
   check("past-execution:"+key,p[key]===root.execution[key]&&a.execution[key]===p[key]&&a.carrier[key]===p[key]
     &&original[key]===p[key]&&rootBinding[key]===p[key]&&effective[key]===p[key]);
 }
 check("actual-path-and-workflow-environment",["workflow_name","job_name","runner_temp","os_defpath"].every(k=>a.execution[k]===root.execution[k])
   &&a.execution.workflow_name===s.producer_reference.workflow.name&&a.execution.job_name===s.producer_reference.workflow.job_key
   &&a.execution.runner_temp==="/home/runner/work/_temp"&&a.execution.os_defpath==="/bin:/usr/bin");
 check("producer-component-records",same(rec(a.controller_record),rec(rootBinding.controller_record))
   &&same(rec(a.scope_record),rec(rootBinding.scope_record))
   &&same(rec(a.controller_record),rec(s.producer_reference.component_controller))
   &&same(rec(a.scope_record),rec(s.producer_reference.component_scope)));
 const artifacts=root.artifact_metadata.artifacts;
 for(const key of ["artifact","primary_artifact"]){
   const x=artifacts.find(x=>x.id===p[key].id);
   check("actual-artifact:"+key,!!x&&p[key].bytes===x.size_in_bytes&&"sha256:"+p[key].sha256===x.digest
     &&x.workflow_run.id===p.run_id&&x.workflow_run.head_sha===p.source_commit&&!x.expired);
 }
 check("separate-single-companion",p.artifact.id===17962474776&&p.primary_artifact.id===17962717767
   &&a.carrier.artifact_id===p.artifact.id&&same(a.carrier.archive_record,{bytes:p.artifact.bytes,sha256:p.artifact.sha256})
   &&p.artifact.bytes===749499018&&p.artifact.bytes<=s.limits.parent_max_archive_bytes);
 const cm=root.companion_manifest,custody=boundary.original_markers.custody.value;
 check("actual-companion-manifest",same(p.manifest_record,rec(cm.manifest_record))
   &&p.manifest_member===cm.manifest_member&&p.selected_existing_files===cm.selected_existing_files
   &&p.regular_files===cm.regular_files_including_manifest&&p.total_uncompressed_bytes===cm.total_bytes_including_manifest
   &&p.regular_files===p.selected_existing_files+1&&p.regular_files===465);
 check("actual-primary-binding-and680-table",same(p.primary_binding_record,rec(root.primary_binding_record))
   &&same(p.primary_binding_record,rec(custody.binding_record))
   &&p.primary_payload_files===custody.files&&p.primary_payload_files===680
   &&a.carrier_payload_files===680&&same(a.carrier_binding_record,p.primary_binding_record));
 check("exact-observed-one-intake-no-custody-errors",custody.custody_errors===0&&custody.unverified_files===0
   &&custody.status==="COMPLETE_OUTPUT_INVENTORY"
   &&same(custody.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1}));
 check("frozen-producer-pins",same(p.actual_producer_controller_record,s.producer_reference.host)
   &&same(p.actual_producer_spec_record,s.producer_reference.spec)&&same(p.actual_selector_record,s.producer_reference.selector)
   &&same(p.actual_producer_workflow_record,s.producer_reference.inactive_workflow)
   &&same(p.actual_producer_controller_record,rec(boundary.host_source))
   &&same(p.actual_producer_spec_record,rec(boundary.host_spec)));
 check("Root-custody-and-input-authority",p.root_custody_review===g.root_admission.record.computed_git_blob
   &&a.root_input_review===g.root_admission.record.computed_git_blob
   &&same(a.root_admission_record,g.root_admission.record)&&same(a.independent_review_record,g.peer_review.record));
 check("original-attempt-and-acceptance-records",same(p.observed_native_attempt_record,rec(root.original_attempt))
   &&same(p.observed_acceptance_record,rec(root.original_acceptance)));
 const native=Object.fromEntries(rawIndex.native31.map(x=>[x.member,x.record]));
 check("genuine-native31-map",Object.keys(native).length===31&&rawIndex.missing_native.length===0
   &&rawIndex.incomplete_native.length===0&&rawIndex.originals_synthesized===0);
 for(const name of r.raw_members){const entry=a.evidence_members[r.raw_prefix+"/"+name];
   check("genuine-carried-original:"+name,entry.primary_member==="child/evidence/"+name
     &&same(entry.record,rec(native[name])));
 }
 for(const[key,member]of [[r.root_binding_file,"receipts/current-component-binding.json"],[r.effective_binding_file,"receipts/materialized-component-binding.json"]]){
   const expected=rawIndex.host_bindings.find(x=>x.member===member),entry=a.evidence_members[key];
   check("genuine-original-host-binding:"+key,!!expected&&entry.primary_member===member&&same(entry.record,rec(expected.record)));
 }
 check("genuine-accepted-object",same(a.object_record,rec(root.new_object))
   &&same(a.object_record,rec(original.final_context_records[r.core.context_object]))
   &&a.object_record.computed_git_blob==="c39965095ea8ae2d23a413fa960f2285d74f17a1"
   &&a.object_record.bytes===475112);
 check("object-carried-exactly-once",same(a.evidence_members[r.object_file],{
   primary_member:"child/context/"+r.core.context_object,record:a.object_record})
   &&Object.keys(a.evidence_members).length===34&&new Set(Object.values(a.evidence_members).map(x=>x.primary_member)).size===34);
 check("original-final63-not-new-restoration",original.final_context_objects===26&&original.final_context_files===63
   &&original.retained_parent_objects===25&&original.retained_parent_context_files===60
   &&s.counts.parent_objects===26&&s.counts.parent_context_files===63
   &&s.counts.initial_context_files===65&&s.counts.final_objects===27&&s.counts.final_context_files===66);
 check("accepted-A0-native-scope-no-new-replay",original.fresh_module_count===1&&original.fresh_full_endpoint_count===2
   &&original.fresh_explicit_arguments===14&&a.native_source_compiles===1&&a.native_same_object_replays===1&&a.native_full_audit_files===1
   &&s.counts.accepted_dependency_compiles===0&&s.counts.accepted_dependency_replays===0&&s.counts.accepted_dependency_audits===0);

 const allowed=new Set(["state","parent","accepted_a0","parent_review_files","future"]);
 for(const key of Object.keys(prior))if(!allowed.has(key))check("unchanged-spec-field:"+key,same(prior[key],s[key]));
 check("unchanged-proof-and-native-scope",same(s.component,prior.component)&&same(s.native_limits,prior.native_limits)
   &&same(s.preparation_limits,prior.preparation_limits)&&same(s.strict_input_selection,prior.strict_input_selection)
   &&same(s.output_raw_contract,prior.output_raw_contract));
 check("parent-fixed-schema-and-selection-unchanged",["manifest_member","output_prefix","primary_binding_member","compact_member",
   "expected_manifest_schema","expected_primary_schema","expected_source_schema","expected_result_schema","producer_scope","selection_prefixes",
   "extra_exact_parent_provenance","parent_current_prefixes","role"].every(k=>same(p[k],prior.parent[k])));
 check("fixed-current-host31-and-two-exports",s.output_raw_contract.success_files===31
   &&s.host_binding_export.prefix==="NEXT18_HOST_BINDING"&&s.host_binding_export.first_transfer_id===8300000000
   &&s.host_binding_export.maximum_files===2&&s.host_binding_export.native31_members_added===0);
 const allowedFuturePast=new Set(["parent_source_commit","parent_base_commit","parent_run_id","parent_job_id","parent_artifact",
   "parent_manifest","accepted_A0_object","accepted_A0_native_acceptance","root_admission","independent_review"]);
 check("no-current-authority-created",Object.entries(s.future).every(([k,v])=>allowedFuturePast.has(k)||v===null)
   &&Object.values(input.current_next18).every(v=>v===null));
 check("inactive-current-base-and-clearance",act.state==="INACTIVE_SOURCE_ONLY"
   &&act.base_commit===null&&act.root_host_review===null&&act.fresh_carrier_clearance===null
   &&act.parent_artifact_id===p.artifact.id);
 check("new1200-zero-prior-excludes-parent11-debit",same(s.component.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})
   &&s.component.prior_debits.wall_seconds===0&&s.component.prior_debits.cpu_seconds===0
   &&s.producer_reference.original_component_prior_budget.aggregate_debit.wall_seconds===11
   &&s.producer_reference.original_component_prior_budget.aggregate_debit.cpu_seconds===11);
 check("separate-genuine-Root-peer-files",s.parent_review_files.length===2&&s.parent_review_files.every(x=>
   same(x.record,x.role==="root"?g.root_admission.record:g.peer_review.record)));
 check("only-past-native-admission",root.canonical_replay_key===null&&!root.canonical_ledger_written
   &&a.canonical_replay_key===null&&a.ledger_written===false
   &&s.output_raw_contract.output_verifier===null);
 check("inverse-counts",same(inv.counts,{changed_pairs:5,stages:7,positions:8,literal_admission_copies:2}));
 let stages=0,positions=0;
 for(const pair of inv.pairs){
   check("inverse-before:"+pair.path,same(id(pair.before.body),rec(pair.before.record)));
   check("inverse-after:"+pair.path,same(id(pair.after.body),rec(pair.after.record)));
   let raw=pair.before.body;
   for(const step of pair.stages){
     if(!same(id(raw),step.before))throw Error("inverse before "+step.label);
     const where=[];let pos=0;for(;;){const q=raw.indexOf(step.old,pos);if(q<0)break;where.push(q);pos=q+step.old.length;}
     if(!step.old||!same(where,step.positions))throw Error("inverse position "+step.label);
     raw=raw.split(step.old).join(step.new);
     if(!same(id(raw),step.after))throw Error("inverse after "+step.label);stages++;positions+=where.length;
   }
   check("inverse-forward:"+pair.path,raw===pair.after.body);
   for(let j=pair.stages.length-1;j>=0;j--){
     const step=pair.stages[j],where=step.positions.map((p,k)=>p+k*(step.new.length-step.old.length));
     for(let k=where.length-1;k>=0;k--){const p=where[k];if(raw.slice(p,p+step.new.length)!==step.new)throw Error("inverse reverse span");
       raw=raw.slice(0,p)+step.old+raw.slice(p+step.new.length);}
     if(!same(id(raw),step.before))throw Error("inverse reverse identity");
   }
   check("inverse-backward:"+pair.path,raw===pair.before.body);
 }
 check("complete-seven-stages-eight-positions",stages===7&&positions===8);
 check("host-only-SPEC-pin",input.selected.host.raw===old.host.body.replace(old.spec.record.computed_git_blob,input.selected.spec.record.computed_git_blob));
 check("selector-only-host-record",input.selected.selector.raw===old.selector.body.replace(JSON.stringify(old.host.record),JSON.stringify(input.selected.host.record)));
 let expectedWorkflow=old.workflow.body;for(const k of ["host","spec","selector"])expectedWorkflow=expectedWorkflow.split(old[k].record.computed_git_blob).join(input.selected[k].record.computed_git_blob);
 check("workflow-only-three-dependent-pins",input.selected.workflow.raw===expectedWorkflow);
 const oldAct=JSON.parse(old.activation.body),expectedAct={...oldAct,parent_artifact_id:p.artifact.id,
   controller_git_blob:input.selected.host.record.computed_git_blob,spec_git_blob:input.selected.spec.record.computed_git_blob,
   selector_git_blob:input.selected.selector.record.computed_git_blob,workflow_git_blob:input.selected.workflow.record.computed_git_blob};
 check("activation-only-past-parent-and-pins",same(act,expectedAct));
 for(const copy of inv.authority_copies)check("literal-authority-copy:"+copy.path,same(id(copy.body),copy.record)
   &&same(copy.record,s.parent_review_files.find(x=>x.path===copy.path).record));
 check("no-artifact-body-read-claim",same(input.original_bodies_not_held,[
  "A0_object_c3996509","companion17962474776.zip","primary17962717767.zip","companion_manifest3efb72a1","primary_bindingeb888087"]));
 check("zero-runtime-and-old-suite-actions",Object.values(input.actions).every(v=>v===0));
 return {schema:"p196-next18-genuine-A0-host-binding-checks-v1",status:"PASS_GENUINE_PAST_A0_BINDING_CURRENT_NEXT18_INACTIVE",
  checks:checks.length,results:checks,selected:Object.fromEntries(Object.entries(input.selected).map(([k,x])=>[k,x.record])),
  inherited_source_checks:200,inherited_source_checks_reexecuted:false,
  inverse_counts:inv.counts,actual_A0_parent:{execution:a.execution,artifact:p.artifact,object_record:a.object_record,
    root_admission_record:a.root_admission_record,independent_review_record:a.independent_review_record,original_records:34},
  original_artifact_bodies_unheld:input.original_bodies_not_held,current_execution:input.current_next18,
  actions:input.actions,qualification:"Only the genuine past A0 metadata/admission binding and exact source-pin delta were checked. Root/peer actual-native suites were not reexecuted. Current next18 remains inactive; its future object, result, execution and clearance are NULL. All original physical fingerprints remain in their unchanged raw evidence."};
}
