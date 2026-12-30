function check280Repair01(C,B,P,H,pyToJson,applyMetadata){
 const rows=[],c=(id,ok)=>rows.push({id,pass:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const n of ["runner","workflow","template","installation"])c("current_identity."+n,eq(H.fingerprint(C[n].raw),C[n].pin));
 function inverseCheck(name,old,current,group){
  let f=old;for(const e of group){c(name+".forward_unique."+e.label,f.split(e.before).length-1===e.occurrences);f=f.split(e.before).join(e.after);}
  c(name+".whole_forward",f===current);
  let b=current;for(const e of [...group].reverse()){c(name+".inverse_unique."+e.label,b.split(e.after).length-1===e.occurrences);b=b.split(e.after).join(e.before);}
  c(name+".whole_inverse",b===old);
 }
 inverseCheck("runner",B.runner.raw,C.runner.raw,C.delta.doc.runner.edits);
 inverseCheck("workflow",B.workflow.raw,C.workflow.raw,C.delta.doc.workflow.edits);
 c("only1plus2",C.delta.doc.runner.edits.length===1&&C.delta.doc.workflow.edits.length===2);
 c("runner_remainder_byte_exact",B.runner.raw.replace(/^TARGETS = .+$/m,"TARGETS = <BOUND>")===C.runner.raw.replace(/^TARGETS = .+$/m,"TARGETS = <BOUND>"));
 const target=pyToJson(C.runner.raw.split("\n").find(l=>l.startsWith("TARGETS = ")).slice(10))[0];
 c("target_single",pyToJson(C.runner.raw.split("\n").find(l=>l.startsWith("TARGETS = ")).slice(10)).length===1);
 for(const k of ["module","source_imports","source_commands","source_queries","audit_pin","audit_git_sha1","audit_imports","audit_commands","audit_queries","literal_declarations"])c("unchanged_target."+k,eq(target[k],B.target[k]));
 c("target_source_pin",eq(target.source_pin,[B.source.pin.bytes,B.source.pin.sha256])&&target.source_git_sha1===B.source.pin.git_blob_sha1);
 c("target_current_peer",target.source_review_blob===B.peer.pin.git_blob_sha1&&target.source_review_publication===P.peer_commit&&target.source_review_path===P.peer_path);
 c("target_source_origin",target.source_origin_publication===P.source_commit&&target.source_origin_root===P.source_root);
 c("target_peer_origin",target.source_review_origin.commit===P.peer_commit&&target.source_review_origin.path===P.peer_path&&target.source_review_origin.blob_sha===B.peer.pin.git_blob_sha1);
 c("workflow_two_new_runner_hashes",C.workflow.raw.split(C.runner.pin.sha256).length-1===2&&!C.workflow.raw.includes(B.runner.pin.sha256));
 const T=C.template.doc,old=B.template.doc;
 c("template_disabled",T.enabled===false&&T.status==="DISABLED_CURRENT_ROOT_REPAIR_CONTROL_REVIEW_REQUIRED");
 for(const k of ["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task","deduplication","required_actual_actor","required_current_control_review"])c("fresh_null."+k,T[k]===null);
 for(const k of ["scope_id","target_order","maximum_new_targets","limits","runner_budget_seconds","provider_restoration","physical_custody_sha256","standard_pins_sha256","closed_manifest_pin","required_selected_providers","available_selected_providers","required_historical_identities","available_historical_identities","final_encoded_parts","final_decoded_bytes","required_activation_status","operative_peer_alias","expected_current_control_reviewer","zero_admission_export_provenance"])c("unchanged_template."+k,eq(T[k],old[k]));
 c("template_current_revision",T.current_revision==="280repair01"&&T.current_scope_qualification.current_revision==="280repair01");
 c("template_runner_workflow_binding",T.approved_runner_sha256===C.runner.pin.sha256&&T.approved_workflow_sha256===C.workflow.pin.sha256);
 c("template_source_peer_binding",eq(T.current_source_authority.source,B.source.pin)&&eq(T.current_source_authority.audit,B.audit.pin)&&eq(T.current_source_peer,B.peer.pin));
 c("template_required_publication",T.required_source_publication_binding.commit===P.source_commit&&T.required_source_publication_binding.genuine_peer_origin.commit===P.peer_commit&&T.required_source_publication_binding.genuine_peer_origin.path===P.peer_path);
 c("actual_failed_baseline",T.current_executed_baseline.head==="99f517ce2777b31e3c717879770dacbc1e0a7c8f"&&eq(T.current_executed_baseline.runner,B.runner.pin)&&eq(T.current_executed_baseline.workflow,B.workflow.pin)&&eq(T.current_executed_baseline.genuine_control_review,B.original_peer.pin));
 c("retained_original61_12",B.original_peer.doc.comparison_count===61&&B.original_peer.doc.assessment_count===12);
 c("baseline_peer_exact_runner",eq(B.original_peer.doc.inputs.runner,B.runner.pin)&&eq(B.original_peer.doc.inputs.workflow,B.workflow.pin));
 c("manifest_whole_unchanged",eq(C.delta.doc.manifest_unchanged,B.manifest.pin));
 c("identities_whole_unchanged",eq(C.delta.doc.identities_unchanged,B.identities.pin));
 c("unchanged56_60_222_122555208",T.available_selected_providers===56&&T.available_historical_identities===60&&T.final_encoded_parts===222&&T.final_decoded_bytes===122555208);
 const F=C.installation.doc.files;
 c("installation_same9_paths",F.length===9&&eq(F.map(f=>f.path),B.installation.doc.files.map(f=>f.path)));
 const byRole=role=>F.find(f=>f.role===role);
 c("install_runner_workflow",eq(byRole("runner").pin,C.runner.pin)&&eq(byRole("workflow").pin,C.workflow.pin));
 c("install_template",eq(byRole("disabled_template_not_operative_activation").pin,C.template.pin));
 c("install_source",eq(byRole("exact_new_target_source_required_alias").pin,B.source.pin)&&byRole("exact_new_target_source_required_alias").origin.commit===P.source_commit);
 c("install_native_audit_alias",byRole("exact_full_literal_audit_required_native_alias").path.endsWith("/"+B.paths.module+"Audit.lean.txt")&&byRole("exact_full_literal_audit_required_native_alias").origin.path.endsWith("/"+B.paths.module+"LiteralAudit.lean.txt")&&eq(byRole("exact_full_literal_audit_required_native_alias").pin,B.audit.pin));
 c("install_current_source_peer",eq(byRole("exact_genuine_source_peer_required_alias").pin,B.peer.pin)&&byRole("exact_genuine_source_peer_required_alias").origin.path===P.peer_path);
 c("install_manifest_alias",eq(byRole("exact_current_provider_manifest_required_alias").pin,B.manifest.pin));
 c("preserve_ACT",!F.some(f=>f.path.endsWith("/ACTIVATION.json"))&&C.installation.doc.original_consumed_activation.preserved_at_head==="99f517ce2777b31e3c717879770dacbc1e0a7c8f"&&C.installation.doc.original_consumed_activation.preparation_must_not_modify===true);
 for(const n of ["template","installation"]){const d=C.metadata_delta.doc.documents.find(x=>x.name===n);c("metadata_forward."+n,JSON.stringify(applyMetadata(B[n].doc,d,false),null,2)+"\n"===C[n].raw);c("metadata_inverse."+n,JSON.stringify(applyMetadata(C[n].doc,d,true),null,2)+"\n"===B[n].raw);}
 return {schema:"p196-native280repair01-focused-author-comparisons-v1",counts:{comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length},records:rows,executions:{current_focused:1,old_control_suite:0,source_suite:0,provider:0,native:0,ref:0}};
}