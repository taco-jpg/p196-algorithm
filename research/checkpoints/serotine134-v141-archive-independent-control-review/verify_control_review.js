function review(I,H,regions){
const out=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(id,v)=>out.push({id,pass:!!v}),J=k=>JSON.parse(I[k].content),pin=(r,p)=>{const a=H(r.content);return a.bytes===p.bytes&&a.sha256===p.sha256&&a.git_blob===(p.git_blob||p.git_blob_sha1);};
for(const [k,r]of Object.entries(I))if(r&&r.content)ck("hash."+k,pin(r,r.pin));
const d=J("delta"),bp=J("basePeer"),a=J("acceptance"),b=J("bindings"),q=J("request"),s=J("storage"),c=J("contract");
ck("baseline.PASS",bp.status==="PASS"&&bp.checks_failed===0&&bp.blockers.length===0&&bp.reviewed_commit==="3aa9b98254309c317c9d5cbd49be67c19e9262fc");
for(const t of d.text_deltas){const key={controller:"baseController",hook:"baseHook",workflow:"baseWorkflow"}[t.role];let x=I[key].content;ck("delta.before."+t.role,pin(I[key],t.before));for(const p of t.patches){ck("forward.count."+t.role+"."+p.label,x.split(p.before).length-1===p.occurrences);x=x.split(p.before).join(p.after);}ck("forward."+t.role,x===I[t.role].content);ck("delta.after."+t.role,pin(I[t.role],t.after));for(const p of [...t.patches].reverse()){ck("inverse.count."+t.role+"."+p.label,x.split(p.after).length-1===p.occurrences);x=x.split(p.after).join(p.before);}ck("inverse."+t.role,x===I[key].content);}
const br=regions(I.baseController.content).filter(x=>x.kind==="def"),ar=regions(I.controller.content).filter(x=>x.kind==="def"),changes=[];
ck("32.callables",br.length===32&&same(br.map(x=>x.name),ar.map(x=>x.name)));
for(let k=0;k<br.length;k++){const x=br[k],y=ar[k],z=d.callable_bindings.find(v=>v.name===y.name);if(x.body!==y.body)changes.push(y.name);ck("callable."+y.name,z&&pin({content:x.body},z.before)&&pin({content:y.body},z.after)&&z.byte_identical===(x.body===y.body));}
ck("changed.callables",same(changes,d.changed_callable_names)&&32-changes.length===d.byte_identical_callable_count);
for(const f of d.metadata_frames){ck("frame.old."+f.name,pin({content:f.before_text},bp.input_roles[f.name]));ck("frame.new."+f.name,f.after_text===I[{"REQUEST.json":"request","STORAGE_CONTRACT.json":"storage","ORIGINAL_BINDINGS.json":"bindings"}[f.name]].content);}
const art=a.artifacts.find(x=>x.id===17903061828),o=q.original,r=a.root_original_transcript_review;
ck("original.identity",o.run_id===51924611049&&o.job_id===160539612750&&o.run_attempt===1&&o.head_sha===a.identity.head&&o.run_id===a.identity.run_id&&o.job_id===a.identity.job_id&&o.artifact_id===17903061828&&o.artifact_bytes===8069557);
ck("original.digest",o.artifact_sha256==="952e0308b56ad113c0d033cbb710f63fb114ad3493fbbe5a3309589f346f1003"&&art.digest==="sha256:"+o.artifact_sha256&&art.size_in_bytes===o.artifact_bytes&&art.workflow_run.head_sha===o.head_sha&&art.workflow_run.id===o.run_id);
ck("original.unread",art.acquisition==="UNREAD"&&art.payload_requests===0&&b.actual_artifact_requests===0);
const m=ar.find(x=>x.name==="Export.original_metadata").body,branch=m.match(/run\.get\("head_branch"\)=="([^"]+)"/)?.[1];
ck("original.branch.guard",branch===art.workflow_run.head_branch&&branch===a.frozen_scope.activation_branch);
ck("original.success",o.conclusion==="success"&&a.native_conclusion==="success"&&r.full_cohort_native_acceptance&&r.checks_failed===0&&r.failed_stages.length===0);
ck("original.docs",same(o,b.original)&&same(o,s.original)&&same(o,c.original));
ck("original.3_5_9",r.accepted.length===3&&r.stages.length===9&&r.accepted_module_count===3&&r.accepted_endpoint_count===5&&r.native_stage_count===9);

for(let k=0;k<3;k++){
 const x=b.accepted_modules[k],y=r.accepted[k],t=a.frozen_scope.targets[k],f=a.full_type_inventory.modules[k],p=b.source_pairs[k];
 ck("receipt."+k,same(x.original_accepted_receipt,y));ck("object."+k,same(x.object,y.object)&&x.source.bytes===y.source_bytes&&x.source.sha256===y.source_sha256&&x.module===y.module&&y.module===t.module);
 ck("null_identity."+k,x.object_git_blob===null&&x.trace===null&&x.canonical_replay_key===null&&y.trace===null&&y.canonical_replay_key===null);
 ck("member_paths."+k,x.source_member==="actual-target-files/"+x.module.replaceAll(".","/")+".lean"&&x.object_member==="actual-target-files/"+x.module.replaceAll(".","/")+".olean"&&x.accepted_receipt_member==="accepted-modules/"+x.module+".json");
 ck("full_types."+k,same(x.full_public_types,f.full_public_types)&&same(x.full_expanded_types,f.full_expanded_types)&&same(Object.keys(x.full_public_types),y.endpoints));
 ck("source_origin."+k,p.source_commit===t.source_origin_commit&&p.source_path===t.source_origin_path&&p.source_bytes===t.source_bytes&&p.source_sha256===t.source_sha256&&p.source_git_blob===t.source_git_blob);
 ck("audit_origin."+k,p.audit_commit===t.audit_origin_commit&&p.audit_path===t.audit_origin_path&&p.audit_bytes===t.audit_bytes&&p.audit_sha256===t.audit_sha256&&p.audit_git_blob===t.audit_git_blob&&same(p.genuine_review,t.original_source_review));
 ck("receipt_pins."+k,x.stage_receipt_members.length===3&&x.stage_receipt_members.every((v,i)=>v.member==="stages/"+y.stage_receipts[i].name+".json"&&v.sha256===y.stage_receipts[i].sha256&&v.status==="PASS"));
 ck("standard_axioms."+k,y.explicit_imported_types===y.endpoints.length&&y.endpoints.every(e=>same(y.observed_axioms[e],["Classical.choice","Quot.sound","propext"])));
 ck("no_recredit."+k,y.old_module_builds===0&&y.old_module_replays===0&&y.old_mathematical_credit===0&&y.canonical_verifier_invoked===false&&y.ledger_written===false);
 for(let z=0;z<3;z++){const st=r.stages[k*3+z],kind=["compile","replay","audit"][z];ck("stage."+st.name,st.name===String(k+1).padStart(2,"0")+"-"+kind&&st.kind===kind&&st.module===y.module&&st.status==="PASS"&&st.returncode===0&&!st.timed_out&&!st.interrupted&&st.failure===null&&!st.warning_seen&&same(st.object_hashes_after[y.module],y.object)&&(z===0||same(st.object_hashes_before[y.module],y.object)));ck("stage_sources."+st.name,same(st.source_hashes_before,st.source_hashes_after)&&b.accepted_modules.every(v=>st.source_hashes_before[v.module]===v.source.sha256));}
}
ck("saved_acceptance.pin",pin(I.acceptance,b.acceptance_report));
ck("partition.success",same(s.original_native_partition,b.original_native_partition)&&b.original_native_partition.whole_cohort==="SUCCESS"&&b.original_native_partition.rejected_modules.length===0&&b.original_native_partition.completed_accepted_stages===9&&b.original_native_partition.accepted_endpoints===5);
ck("request.unfrozen",q.status==="UNFROZEN"&&q.root_control_review===null&&q.root_control_review_evidence===null&&q.expected_activation_parent_sha===null);
ck("request.control_pins",q.controller_sha256===I.controller.pin.sha256&&q.hook_sha256===I.hook.pin.sha256&&q.workflow_sha256===I.workflow.pin.sha256);
ck("request.branch",q.branch==="research/serotine95-v141-archive-20261224"&&q.branch!==branch&&I.controller.content.includes('BRANCH = "'+q.branch+'"')&&I.hook.content.includes('REF = "refs/heads/'+q.branch+'"')&&I.workflow.content.includes("      - "+q.branch));
ck("request.once",q.artifact_download_attempts===1&&same(q.original_artifact_acquisitions,{prior:0,current:1,total:1})&&s.actual_original_artifact_requests===0);
ck("zero_commands",q.proof_native_commands===0&&s.proof_native_commands===0&&b.proof_native_commands===0&&c.current_native_proof_commands===0);
ck("custody.pending",s.actual_carrier===null&&s.actual_intake===null&&b.actual_carrier===null&&b.actual_restoration_descriptor===null&&c.actual_carrier===null&&c.current_intake===null);
ck("chunk4.coverage",s.expected_chunks.count===4&&s.expected_chunks.full_chunk_bytes===2097152&&s.expected_chunks.last_chunk_bytes===1778101&&s.expected_chunks.last_offset===6291456&&s.expected_chunks.full_coverage_bytes===o.artifact_bytes&&3*2097152+1778101===o.artifact_bytes);
const e=s.expected_post_preservation_fields;ck("whole_zip.absent",e.original_zip_git_blob===null&&e.original_zip_path===null&&e.original_zip_git_blob_status==="ABSENT"&&e.computed_original_zip_git_blob===null&&e.computed_original_zip_git_blob_status==="COMPUTED_ONLY");
ck("all_caps.unchanged",same(s.caps,bp.storage_limits)&&s.caps.carrier_files===147&&133+4+1+2+4+1+2===147);
ck("inventory.chronology",s.chunk_map.separate_stored_file_identity&&same(s.file_manifest.excludes,["FILE_MANIFEST.json","TRANSPORT_RECEIPT.json"])&&s.receipt.ref_update_status.includes("NOT_ATTEMPTED"));
ck("control_bundle",s.control_provenance.exact_repository_paths.length===4&&s.control_provenance.encoding==="base64"&&s.control_provenance.original_artifact_members_bundled===0);
ck("failure.raw_zip",s.failure_retention.raw_original_zip&&s.failure_retention.receipt_and_partial_blobs&&I.workflow.content.includes("/original.zip"));
const roles={"archive_original.py":"controller","expected_head_hook.py":"hook","research-serotine95-v141-original-archive.yml.txt":"workflow","REQUEST.json":"request","STORAGE_CONTRACT.json":"storage","ORIGINAL_BINDINGS.json":"bindings","CONTROL_DELTA.json":"delta","PREPARATION.json":"preparation"};
ck("contract.8roles",same(Object.keys(roles).sort(),Object.keys(c.input_roles).sort()));
for(const [name,key]of Object.entries(roles))ck("contract.role."+name,pin(I[key],c.input_roles[name]));
ck("contract.schema",c.required_report_schema==="p196-independent-original-archive-control-review-v1"&&c.required_report_status==="PASS");
ck("contract.current_core",c.required_reviewed_commit===I.core&&c.source_snapshot===I.core&&J("preparation").prepared_source_snapshot===I.core);
ck("contract.scope",c.scope.accepted_original_modules===3&&c.scope.accepted_original_endpoints===5&&c.scope.accepted_original_stages===9&&c.scope.archive_chunks===4&&c.scope.original_artifact_download_attempts===1&&c.scope.review_only===true);
return {checks:out,checks_passed:out.filter(v=>v.pass).length,checks_failed:out.filter(v=>!v.pass).length,callables:{total:32,unchanged:32-changes.length,changed:changes},patch_counts:Object.fromEntries(d.text_deltas.map(v=>[v.role,v.patches.length])),original_guard_branch:branch,required_branch:art.workflow_run.head_branch,operations:{original_endpoints:0,payload_reads:0,native:0,python:0,ref_mutations:0}};
}
function extra(I,H,regions){
const C=[],ck=(id,v)=>C.push({id,pass:!!v}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const d=I.correction,p=d.controller_patch;
ck("one_literal_forward",I.old.content.replace(p.before,p.after)===I.current.controller.content);
ck("one_literal_inverse",I.current.controller.content.replace(p.after,p.before)===I.old.content);
const r=regions(I.old.content).filter(x=>x.kind==="def"),s=regions(I.current.controller.content).filter(x=>x.kind==="def");
ck("one_callable_changed",r.length===32&&eq(r.filter((x,k)=>x.body!==s[k].body).map(x=>x.name),["Export.original_metadata"]));
ck("blocked_prior_retained",d.blocked_core==="8649e594cf6a8e010dbce37e7b77c40f91802662"&&d.blocked_final==="c9829f6c849e7781a7d89fe01d1b593a4dd0ee35"&&!d.runtime_guards_weakened&&!d.archive_scope_changed&&!d.proof_scope_changed);
let q=JSON.parse(I.old_request.content);q.controller_sha256=I.current.controller.pin.sha256;ck("request_only_hash",eq(q,JSON.parse(I.current.request.content)));
let z=JSON.parse(I.old_storage.content);z.publication.base=d.blocked_final;ck("storage_only_parent",eq(z,JSON.parse(I.current.storage.content)));
ck("core_parent",eq(I.lineage.parents.map(x=>x.sha),[d.blocked_final]));
for(const f of d.metadata_frames){const v=I.compare.files.find(v=>v.filename===I.prefix+"/"+f.name),h=H(f.after_text);ck("correction_frame."+f.name,h.bytes===f.after_pin.bytes&&h.sha256===f.after_pin.sha256&&h.git_blob===f.after_pin.git_blob_sha1&&v?.sha===h.git_blob);}
ck("correction_scope",I.compare.files.length===13&&I.compare.files.every(x=>x.filename.startsWith(I.prefix+"/"))&&!I.compare.files.some(x=>/expected_head_hook\.py$|\.yml\.txt$/.test(x.filename)));
ck("binding_count",I.binding.frames.length===2&&I.binding.frames.reduce((n,f)=>n+f.changes.length,0)===6);
for(const f of I.binding.frames){
let x=JSON.parse(f.before_text);const set=(p,v)=>{let a=x;for(const k of p.slice(0,-1))a=a[k];a[p.at(-1)]=v;};
for(const c of f.changes){ck("binding_field."+f.name+"."+c.path.join("."),eq(c.path.reduce((a,k)=>a[k],x),c.before));set(c.path,c.after);}
ck("binding_forward."+f.name,JSON.stringify(x,null,2)+"\n"===f.after_text);
for(const c of [...f.changes].reverse())set(c.path,c.before);
ck("binding_inverse."+f.name,JSON.stringify(x,null,2)+"\n"===f.before_text);
ck("binding_actual."+f.name,f.before_text===I.core_documents[f.name].content&&f.after_text===I.current[f.name==="PREPARATION.json"?"preparation":"contract"].content);
}
ck("final_compare",I.final_compare.total_commits===2&&eq(I.final_compare.files.map(x=>x.filename.split("/").at(-1)).sort(),["CONTROL_REVIEW_CONTRACT.json","CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json","PREPARATION.json","PUBLICATION_READBACK.json"].sort()));
return {checks:C,checks_passed:C.filter(x=>x.pass).length,checks_failed:C.filter(x=>!x.pass).length};
}
function runAll(I){const D=Function(I.support.streaming_digests+";return makeStreamingDigests();")();const H=Function("D",I.support.hash_text+";return hashText;")(D);const p=Function(I.support.python_regions+";return pythonRegions;")();return {current:review(I.current,H,p),correction:extra(I.correction,H,p)};}
