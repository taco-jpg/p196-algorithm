function validateNativeSix(x,id){
const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ieq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
function ck(label,v){checks.push({label,passed:!!v});if(!v)throw Error(label);}
const {manifest:m,catalog:cat,summary,run,jobs,artifacts:arts,receipts,creations}=x;
ck("original_run",run.status==="completed"&&run.head_sha===x.head&&run.run_attempt===1&&run.id===53192185183);
ck("original_job",jobs.jobs[0].id===164719864448&&jobs.jobs[0].status==="completed"&&jobs.total_count===1);
ck("six_order",eq(summary.targets.map(t=>t.source.git_blob),cat.sources.map(t=>t.source_identity.git_blob)));
const adopted=[];
for(const n of [2,5]){
const r=receipts[n],s=cat.sources[n-1],creation=creations[n],p="target"+n+"_";
ck(p+"full_pass",r.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"&&r.verification_status===r.status);
ck(p+"source",r.exact_source_utf8===s.full_source_utf8&&ieq(id(r.exact_source_utf8),s.source_identity)&&ieq(r.source_after,s.source_identity)&&ieq(r.source,s.source_identity));
ck(p+"manifest",ieq(r.input_manifest,m.identity));
ck(p+"single_original_entry",r.invocations===1&&r.original_entry.source_invocations===0&&r.original_entry.local_status==="EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN");
ck(p+"binding",ieq(r.original_entry.binding_identity,creation.binding_identity)&&r.original_entry.binding.head===x.head&&r.original_entry.binding.run_id==="53192185183"&&r.root_original_binding_validated===true&&r.original_entry.commit===creation.original_response.structuredContent.commit_sha);
ck(p+"runtime",eq(r.runtime_integrity_before,r.runtime_integrity_after)&&r.runtime_integrity_before.status==="EXACT"&&r.runtime_integrity_before.lean_sha256===m.data.runtime.lean_binary_sha256&&r.runtime_integrity_before.standard_object_count===1471);
ck(p+"providers",r.provider_source_objects_unchanged===true&&r.accepted_provider_compiles===0&&r.accepted_provider_replays===0);
for(const [stage,v]of Object.entries(r.stages)){
ck(p+stage+"_success",v.exit_code===0&&v.wall_timeout===false&&v.process_created===true);
ck(p+stage+"_outputs",ieq(id(v.stdout),v.stdout_identity)&&ieq(id(v.stderr),v.stderr_identity));}
for(const [name,a]of [["inline",r.inline_axiom_audit],["imported",r.imported_axiom_audit]]){
ck(p+name+"_reports",a.passed===true&&eq(a.expected,s.exact_ordered_audit_names)&&eq(a.reports.map(t=>t.name),s.exact_ordered_audit_names));
ck(p+name+"_axioms",a.reports.every(t=>t.axioms.every(y=>m.data.allowed_axioms.includes(y))));}
ck(p+"same_object",r.object_versions.length===1&&ieq(r.object_versions[0].identity,r.object)&&r.object.bytes>0);
ck(p+"transport",r.transport_status==="ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED"&&r.compile_preserved_before_checker===true);
for(const [label,c]of [["compile",r.compile_carrier],["result",r.final_carrier]]){
const a=arts.find(t=>t.id===c.artifact_id);
ck(p+label+"_artifact",!!a&&a.expired===false&&a.name===c.artifact_name&&a.size_in_bytes===c.outer_archive.bytes&&a.digest==="sha256:"+c.outer_archive.sha256&&a.workflow_run.id===53192185183&&a.workflow_run.head_sha===x.head);
ck(p+label+"_immutable",c.immutable_overwrite===false&&c.transport.exit_code===0&&!c.transport.wall_timeout);}
adopted.push({target:n,module:s.module,source:s.source_identity,object:r.object,audits:s.exact_ordered_audit_names,compile_carrier:r.compile_carrier,final_carrier:r.final_carrier,status:r.status});}
for(const n of [1,3]){const r=receipts[n];ck("rejected_"+n,r.status==="COMPILE_OR_INLINE_AUDIT_REJECTED"&&r.invocations===1&&!r.object);}
for(const n of [4,6]){const r=summary.targets[n-1];ck("unentered_"+n,r.status==="UNENTERED_BLOCKED"&&r.invocations===0&&r.verification_status===null);}
ck("no_accepted_rebuild",summary.accepted_provider_compiles===0&&summary.accepted_provider_replays===0);
ck("seventeen_providers_five_audits",summary.usable_provider_count===17&&summary.verified_public_theorem_audits===5);
return {checks,check_count:checks.length,adopted};
}