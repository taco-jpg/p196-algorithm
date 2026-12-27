function reviewThreeFinal(i,U,G){
 const f=JSON.parse(i.finalReceipt),ct=JSON.parse(i.bindingFiles["CONTROL_REVIEW_CONTRACT.json"].content),checks=[],c=(name,ok)=>checks.push({name,pass:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=s=>{const x=U.utf8encode(s);return {bytes:x.length,sha256:U.sha256(x),git_blob:G(x,U)};};
 c("actual immutable final",i.final.sha==="3287f0c8def008fcfbe5dcfc1a6cf0ec1afd65e0"&&i.final.tree.sha==="a1871fad219fb6262b55173ec04f98364c7c8e94");
 c("final actual sole binding parent",eq(i.final.parents.map(x=>x.sha),[i.binding.sha])&&i.binding.sha==="c54e76e896df6a9d0546f4f6271bfa95579844bf");
 c("whole current final receipt pin",eq(pin(i.finalReceipt),{bytes:136598,sha256:"69f10488141203ee7dbb444cbf829735fd1e294e2675fad8d72e475c257fbd75",git_blob:"9ff9733f55afd3ae774b3c78f2e6f380004ea0e4"}));
 c("exact one final receipt replacement",i.finalDelta.changes.length===1&&i.finalDelta.changes[0].path===i.prefix+"/PUBLICATION_READBACK.json"&&i.finalDelta.changes[0].old.sha==="b5ee81fe3a2c84d17494ad654dd66b4465103654"&&i.finalDelta.changes[0].current.sha===pin(i.finalReceipt).git_blob);
 c("final receipt source snapshots",f.required_reviewed_commit===i.core.sha&&f.required_source_snapshot===i.core.sha&&f.core.commit===i.core.sha&&f.core.tree===i.core.tree.sha&&f.core.gate_tree===i.gateTree.sha);
 c("final receipt binding actual metadata",f.binding.commit===i.binding.sha&&f.binding.tree===i.binding.tree.sha&&eq(f.binding.actual_ordered_parents,[i.core.sha]));
 c("final request sole binding parent fulfilled",f.final_publication_plan.parent===i.binding.sha&&f.final_publication_plan.additional_parents.length===0&&f.final_publication_plan.only_changed_path==="PUBLICATION_READBACK.json"&&f.final_publication_plan.self_readback_is_not_preclaimed===true);
 c("core87 binding7 whole versions distinguished",f.core_file_read_count===87&&f.documentary_file_read_count===7&&f.total_pre_receipt_current_file_version_reads===94&&Object.keys(i.files).length===87&&Object.keys(i.bindingFiles).length===7);
 c("current runtime contract exact",ct.reviewed_commit===i.core.sha&&ct.source_snapshot===i.core.sha&&ct.target_descriptor_sha256==="3018a7665142fa2deecd4aef8586a964dde7523b87231138f6367ccd62c6256f");
 c("fixed3 full4 nine stages6 old111 grafts",f.counts.new_modules===3&&f.counts.full_public_endpoints===4&&f.counts.new_native_stages===9&&f.counts.old_imports===6&&f.counts.original_grafts===111&&f.accepted_modules_excluded===52);
 c("preparer whole static reproduction exact",eq(f.whole_static_reproduction,i.authorReproduction)&&f.whole_static_reproduction.actual_static_checks_passed===239&&f.whole_static_reproduction.actual_static_checks_failed===0);
 c("binding producer55 independent returned reproduction",i.bindingReproduction.exact===true&&i.bindingReproduction.checks===55&&i.bindingReproduction.failed===0&&f.binding_static_results.checks_passed===55&&f.binding_static_results.checks_failed===0);
 c("old direct core plan still unfulfilled",f.core_publication_qualification.original_requested_parent_plan_fulfilled===false&&f.core_publication_qualification.actual_joint_publication_commit===i.core.sha&&eq(f.core_publication_qualification.actual_ordered_parents,i.core.parents.map(x=>x.sha)));
 c("binding actual sole plan fulfilled",f.binding_publication_qualification.actual_sole_core_parent_fulfilled===true);
 c("same-batch main full-audit dependency guard retained",f.same_batch_main_dependency_guard_unchanged===true&&f.selected_main_must_pass_own_full_audit_before_closure_import===true);
 c("all genuine source ancestry verified",f.all_three_source_author_report_and_final_ancestry_verified===true);
 c("source audit peer controller workflow unchanged",f.source_audit_peer_controller_workflow_unchanged_after_core===true);
 c("no old result parser rerun",f.original_result_parser_reexecuted===false);
 c("zero original payload reads",f.original_graft_payloads_read===0);
 c("no activation or approvals preclaimed",f.activation_allowed===false&&f.activation_base===null&&f.current_root_control_review===null&&f.current_independent_control_review===null);
 c("zero preparer execution operations",Object.values(f.operations).every(x=>x===0));
 c("P196 undecided",f.original196_status==="UNDECIDED");
 return{checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,blockers:checks.filter(x=>!x.pass).map(x=>x.name)};
}
