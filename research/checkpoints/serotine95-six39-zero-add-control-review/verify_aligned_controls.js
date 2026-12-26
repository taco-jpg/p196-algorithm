function verifyAlignedControls(i,U,G) {
 const checks=[];const check=(name,pass)=>checks.push({name,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=text=>{const b=U.utf8encode(text);const h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const stable=x=>Array.isArray(x)?x.map(stable):(x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x);
 const canonical=x=>JSON.stringify(stable(x)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const changes=(a,b,p="")=>{if(eq(a,b))return[];if(a&&b&&typeof a==="object"&&typeof b==="object")return[...new Set([...Object.keys(a),...Object.keys(b)])].flatMap(k=>changes(a[k],b[k],p?p+"."+k:k));return[p];};
 const cp=pin(i.controller),sp=pin(i.source),ap=pin(i.audit),pp=pin(i.peerText);
 const descriptor=U.sha256(U.utf8encode(canonical(i.scope.targets)));
 const beforeLiteral='TARGET_DESCRIPTOR_SHA="'+i.beforeDescriptor+'"',afterLiteral='TARGET_DESCRIPTOR_SHA="'+descriptor+'"';
 check("exactly_one_controller_literal",i.beforeController.split(beforeLiteral).length===2&&i.controller.split(afterLiteral).length===2);
 check("whole_controller_forward_inverse",i.beforeController.replace(beforeLiteral,afterLiteral)===i.controller&&i.controller.replace(afterLiteral,beforeLiteral)===i.beforeController);
 check("all_executable_regions_and_methods_unchanged",i.beforeController.slice(i.beforeController.indexOf("\ndef "))===i.controller.slice(i.controller.indexOf("\ndef ")));
 check("computed_descriptor",descriptor===i.descriptor&&descriptor===i.contract.target_descriptor_sha256);
 check("six39_fixed_counts",i.scope.new_module_count===6&&i.scope.new_endpoint_count===39&&i.scope.new_native_stages===18&&i.scope.old_module_count===15);
 check("same_module_and_endpoint_selection",eq(i.scope.targets.map(t=>[t.module,t.endpoints]),i.beforeScope.targets.map(t=>[t.module,t.endpoints])));
 check("same_phase_schedule",eq(i.scope.phase_schedule,i.beforeScope.phase_schedule));
 check("all_five_fields_unfrozen",i.scope.status==="UNFROZEN"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>i.scope[k]===null));
 const t=i.scope.targets[0],p=i.peer;
 check("genuine_source_peer_status",p.status==="SOURCE_API_PASS_NATIVE_PENDING"&&p.reviewed_commit===i.sourcePair&&p.blockers.length===0&&p.native_acceptance===false);
 check("peer_bytes_and_pins",pp.bytes===t.original_source_review.bytes&&pp.sha256===t.original_source_review.sha256&&pp.git_blob===t.original_source_review.git_blob);
 for(const role of ["source","audit"]) {
   const q=p[role],current=role==="source"?sp:ap;
   check(role+"_origin_commit_matches_peer",t[role+"_origin_commit"]===q.commit&&q.commit===i.sourcePair);
   check(role+"_origin_path_matches_peer",t[role+"_origin_path"]===q.path);
   check(role+"_bytes_sha_git_match",current.bytes===q.bytes&&current.sha256===q.sha256&&current.git_blob===q.git_blob&&current.bytes===t[role+"_bytes"]&&current.sha256===t[role+"_sha256"]&&current.git_blob===t[role+"_git_blob"]);
 }
 check("twenty_full_public_and_expanded_type_maps",eq(Object.keys(p.full_public_types),t.endpoints)&&eq(Object.keys(p.full_expanded_types),t.endpoints));
 check("full_type_comparisons_preserved",p.full_type_checks.length===20&&p.full_type_checks.every(q=>q.whole_public_body_equal&&q.baseline_raw_equal&&q.source_audit_trim_equal));
 check("full_twenty_axiom_commands",eq(t.source_axiom_commands,t.endpoints)&&eq(t.audit_axiom_commands,t.endpoints));
 const patch=i.patch,original=i.source.replace(patch.after,patch.before),op=pin(original);
 check("one_private_patch_occurrence",i.source.split(patch.after).length===2&&original.replace(patch.before,patch.after)===i.source);
 check("inverse_source_matches_original_bytes",op.bytes===i.beforeScope.targets[0].source_bytes&&op.sha256===i.beforeScope.targets[0].source_sha256&&op.git_blob===i.beforeScope.targets[0].source_git_blob);
 check("audit_bytes_unchanged",ap.bytes===i.beforeScope.targets[0].audit_bytes&&ap.sha256===i.beforeScope.targets[0].audit_sha256&&ap.git_blob===i.beforeScope.targets[0].audit_git_blob);
 for(let j=1;j<6;j++)check("unchanged_target_"+j,eq(i.scope.targets[j],i.beforeScope.targets[j]));
 for(const [role,v] of Object.entries(i.contract.roles))check("control_role_"+role,role==="controller"?["bytes","sha256","git_blob"].every(k=>v[k]===cp[k]):eq(v,i.beforeContract.roles[role]));
 const scopeChanges=changes(i.beforeScope,i.scope);
 check("exact_seventeen_scope_changes",scopeChanges.length===17);
 check("contract_binds_exact_current_core",i.contract.reviewed_commit===i.core&&i.contract.source_snapshot===i.core&&i.contract.required_reviewed_commit===i.core);
 check("fixed_strict_controls",i.scope.old_builds===0&&i.scope.old_replays===0&&i.scope.accepted_dependency_native_calls===0&&i.scope.new_tool_builds===0&&i.scope.canonical_verifier_invoked===false);
 check("eight_complete_readbacks",i.readbacks.length===8&&i.readbacks.every(r=>r.status==="fulfilled"&&r.value.exact===true));
 return{checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,scope_changed_paths:scopeChanges,pins:{controller:cp,source:sp,audit:ap,peer:pp},descriptor};
}
