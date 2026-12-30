function currentControlReview(d,H,dj){
const c=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),add=(id,pass,detail=null)=>c.push({id,pass:!!pass,detail});
const D=JSON.parse(d.delta.raw),T=JSON.parse(d.template.raw),O=JSON.parse(d.old_template.raw);
for(const k of ["runner","workflow","template","delta","old_runner","old_workflow","old_template","prior_peer","source_peer","source","audit","manifest","identities","failure","receipt"])add("pin_"+k,same(H.fingerprint(d[k].raw),d[k].pin));
for(const k of ["runner","workflow","template"]){add("baseline_"+k,same(D.baseline[k],d["old_"+k].pin));add("candidate_"+k,same(D.candidate[k],d[k].pin));}
add("prior_genuine_control_peer",same(D.baseline.current_control_peer,d.prior_peer.pin));
for(const k of ["runner","workflow"]){
 add("actual_"+k+"_at_executed_head",d["actual_"+k].whole_exact&&same(d["actual_"+k].pin,d["old_"+k].pin)&&d["actual_"+k].commit===D.baseline.head);
 let f=d["old_"+k].raw;for(const [i,e]of D[k].edits.entries()){add(k+"_forward_count_"+i,f.split(e.before).length-1===e.occurrences);f=f.split(e.before).join(e.after);}add(k+"_whole_forward",f===d[k].raw);
 let r=d[k].raw;for(const [i,e]of [...D[k].edits].reverse().entries()){add(k+"_inverse_count_"+i,r.split(e.after).length-1===e.occurrences);r=r.split(e.after).join(e.before);}add(k+"_whole_inverse",r===d["old_"+k].raw);
}
const e=D.runner.edits[0],w=D.workflow.edits[0];
add("one_TARGETS_span",D.runner.edits.length===1&&e.occurrences===1&&e.before.startsWith("TARGETS = ")&&e.after.startsWith("TARGETS = "));
add("two_workflow_runner_hashes",D.workflow.edits.length===1&&w.occurrences===2&&w.before===d.old_runner.pin.sha256&&w.after===d.runner.pin.sha256);
const targets=s=>JSON.parse(s.split("\n").find(l=>l.startsWith("TARGETS = ")).slice(10)),ts=targets(d.runner.raw),os=targets(d.old_runner.raw),t=ts[0],o=os[0];
add("same_sole_module",ts.length===1&&os.length===1&&t.module===o.module);
const allowed=["source_pin","source_git_sha1","source_review_blob","source_review_publication","source_review_path","source_review_origin","source_review_scope","source_origin_publication","source_origin_root","source_status"];
const changes=[...new Set([...Object.keys(o),...Object.keys(t)])].filter(k=>!same(o[k],t[k]));
add("only_ten_current_source_fields",same(changes.slice().sort(),allowed.slice().sort()));
add("all_other_target_fields_unchanged",Object.keys(o).filter(k=>!allowed.includes(k)).every(k=>same(o[k],t[k])));
add("source_pin",same(t.source_pin,[d.source.pin.bytes,d.source.pin.sha256])&&t.source_git_sha1===d.source.pin.git_blob_sha1);
add("audit_pin",same(t.audit_pin,[d.audit.pin.bytes,d.audit.pin.sha256])&&t.audit_git_sha1===d.audit.pin.git_blob_sha1);
add("genuine_source_peer_pin",t.source_review_blob===d.source_peer.pin.git_blob_sha1);
const p=d.source_peer_publication;
add("actual_source_peer_publication",p.whole_read&&p.raw===d.source_peer.raw&&t.source_review_publication===p.origin.commit&&t.source_review_path===p.origin.path);
add("source_review_origin",t.source_review_origin.commit===t.source_review_publication&&t.source_review_origin.path===t.source_review_path&&t.source_review_origin.blob_sha===t.source_review_blob);
add("source_origin_current",t.source_origin_publication===t.source_review_publication&&t.source_review_path===t.source_origin_root+"/CURRENT_SOURCE_REVIEW.json");
add("delta_template_authority",same(D.current_source_authority,T.current_source_authority));
const a=T.current_source_authority;
add("template_source_audit_peer",same(a.source,d.source.pin)&&same(a.audit,d.audit.pin)&&same(a.source_peer,d.source_peer.pin)&&same(T.current_source_peer,d.source_peer.pin));
add("template_current_publication",a.publication===t.source_review_publication&&a.path===t.source_review_path);
add("template_runner_workflow_hashes",T.approved_runner_sha256===d.runner.pin.sha256&&T.approved_workflow_sha256===d.workflow.pin.sha256);

add("disabled_fresh_scope",T.enabled===false&&T.scope_id===d.scope&&T.status==="DISABLED_CURRENT_REPAIR_FRESH_INDEPENDENT_CONTROL_REVIEW_REQUIRED");
add("fresh_authority_null",["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task","required_actual_actor","required_current_control_review","deduplication"].every(k=>T[k]===null));
add("operative_accounting_null",Object.entries(T.prior_accounting).filter(([k])=>k.endsWith("_seconds")).every(([,v])=>v===null));
add("independent_current_reviewer_required",T.expected_current_control_reviewer.includes("independent"));
add("same_peer_alias",T.operative_peer_alias===O.operative_peer_alias&&T.operative_peer_alias.endsWith("/CURRENT_CONTROL_REVIEW.json"));
add("same_branch_target_limit",T.expected_branch==="main"&&same(T.target_order,O.target_order)&&T.maximum_new_targets===1);
add("same_limits_restoration",same(T.limits,O.limits)&&T.runner_budget_seconds===O.runner_budget_seconds&&same(T.provider_restoration,O.provider_restoration));
add("same_manifest_identity_pins",same(T.closed_manifest_pin,[d.manifest.pin.bytes,d.manifest.pin.sha256])&&T.physical_custody_sha256===d.identities.pin.sha256&&same(T.closed_manifest_pin,O.closed_manifest_pin)&&T.physical_custody_sha256===O.physical_custody_sha256);
const counts=["required_selected_providers","available_selected_providers","required_historical_identities","available_historical_identities","final_encoded_parts","final_decoded_bytes","standard_pins_sha256"];
add("same_closure_totals",counts.every(k=>same(T[k],O[k])));
add("same_activation_status_label",T.required_activation_status===O.required_activation_status);
add("all_non_TARGETS_runner_bytes_exact",d.runner.raw.replace(e.after,"")===d.old_runner.raw.replace(e.before,""));
const helper="def emit_public_admitted_evidence(";
add("same_finalized_failure_exporter",d.runner.raw.includes(helper)&&d.runner.raw.slice(d.runner.raw.indexOf(helper))===d.old_runner.raw.slice(d.old_runner.raw.indexOf(helper)));
add("only_owned_ACTIVATION_trigger",d.workflow.raw.includes("paths:\n      - "+T.operative_peer_alias.replace("CURRENT_CONTROL_REVIEW.json","ACTIVATION.json"))&&D.preparation_creates_activation===false);
add("same_source_scope_qualification",same(T.current_scope_qualification,O.current_scope_qualification));
const f=JSON.parse(d.failure.raw),r=JSON.parse(d.receipt.raw);
add("original_failure_record_bound",same(T.current_repair.original_failure_record,d.failure.pin)&&same(D.original_failure.original_failure_record,d.failure.pin));
add("original_whole_cost_bound",T.current_repair.original_whole_runner_seconds===f.whole_runner_charge_seconds&&f.whole_runner_charge_seconds===r.current_runner_charge_seconds);
add("failed_source_not_repeated",T.current_repair.prior_failed_source_repeated===false&&t.source_git_sha1!==f.source.git_blob_sha1);
add("complete_original_receipt",same(f.receipt,d.receipt.pin)&&r.accepted_modules.length===0);
add("latest_observation_not_operative",T.latest_root_accounting_observation.operative_ledger===false&&T.latest_root_accounting_observation.exact_total_seconds===null&&T.latest_root_accounting_observation.old70705_status==="INTERRUPTED_UNKNOWN");
const templateAllowed=["status","scope_id","approved_runner_sha256","approved_workflow_sha256","current_source_authority","current_source_peer","expected_current_control_reviewer","qualification","latest_root_accounting_observation","current_repair",...(["263","267"].includes(d.n)?["required_source_publication_binding"]:[])];
const templateChanges=[...new Set([...Object.keys(O),...Object.keys(T)])].filter(k=>!same(O[k],T[k]));
add("only_named_template_changes",same(templateChanges.slice().sort(),templateAllowed.slice().sort()));
const md=dj(d.old_template.raw,d.template.raw,H);add("template_whole_forward_inverse",md.whole_forward&&md.whole_inverse);
if(d.n==="267"){
 add("required_source_publication_current",same(T.required_source_publication_binding,{commit:t.source_review_publication,path:t.source_review_path,peer_blob:t.source_review_blob}));
 add("complete_original_raw_log",same(H.fingerprint(d.failure_log.raw),d.failure_log.pin)&&same(f.failed_source_log,d.failure_log.pin));
 add("sole_original_error_header",d.failure_log.raw.split("\n").filter(x=>/: error:/.test(x)).length===1&&d.failure_log.raw.includes(".lean:444:10: error: try 'simp' instead of 'simpa'"));
 add("current_source_review65_8",T.current_source_authority.source_review_comparisons===65&&T.current_source_authority.source_review_assessments===8);
}
if(d.n==="263"){
 const P=JSON.parse(d.preimage_template.raw),corr=D.current_metadata_correction;
 add("required_source_publication_current",same(T.required_source_publication_binding,{commit:t.source_review_publication,path:t.source_review_path,peer_blob:t.source_review_blob}));
 add("exact_preserved_template_preimage",same(corr.prior_template,d.preimage_template.pin));
 add("exact_preserved_delta_preimage",same(corr.prior_delta,d.preimage_delta.pin));
 add("only_required_binding_corrected",same(corr.before,P.required_source_publication_binding)&&same(corr.after,T.required_source_publication_binding)&&same(Object.keys(T).filter(k=>!same(T[k],P[k])),["required_source_publication_binding"]));
 add("correction_executable_delta_unchanged",same(JSON.parse(d.preimage_delta.raw).runner,D.runner)&&same(JSON.parse(d.preimage_delta.raw).workflow,D.workflow));
}
return{schema:"p196-focused-current-repair-control-comparisons-v1",scope:d.scope,count:c.length,failed:c.filter(x=>!x.pass),checks:c,target_changed_fields:changes,template_changed_fields:templateChanges,template_exact_delta:md,source_review_rerun:0,native:0,provider:0,helper:0,old_suite:0,ref_write:0};
}
