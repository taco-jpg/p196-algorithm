(function verifyHeadsCollectorRecovery(T,H,G){
 const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),J=r=>JSON.parse(T[r]),pin=s=>G.textPin(s),same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const old=J("historical_packet"),now=J("packet02"),before=J("historical_tree_plan"),after=J("tree_plan02"),rec=J("reset_recovery"),inv=J("packet02_inverse"),C=J("config");
 for(const [r,p]of Object.entries(J("recovery_inputs").roles)){const actual=pin(T[r]);ck("full_body_git:"+r,actual.git_blob===p.git_blob);ck("full_body_sha256:"+r,actual.sha256===p.sha256);ck("full_body_bytes:"+r,actual.bytes===p.bytes);}
 ck("old_packet_full_inverse",inv.before===T.historical_packet&&same(inv.baseline,pin(T.historical_packet)));ck("new_packet_full_inverse",inv.after===T.packet02&&same(inv.current,pin(T.packet02)));ck("inverse_changes_no_executable_bytes",inv.executable_bytes_changed===0);
 ck("same_parent",same(before.fixed_parent,after.fixed_parent)&&same(C.fixed_parent,now.fixed_parent));
 ck("same_frozen_controls",same(now.controls,old.controls)&&same(now.controls.publisher,pin(T.publisher))&&same(now.controls.workflow,pin(T.workflow)));
 for(const key of ["configuration","API","inverse","configuration_inverse","complete_API_inverse","consumption_contract","runtime","producer","terminal","executed_baseline","selected_archives","excluded_archives","original_acquisition_order","original_custody","source_and_input","limits","derivation","static","canonical_planner","whole_verifier","first_ref","actual_successor626","actual_required103"])ck("unchanged_packet_field:"+key,same(now[key],old[key]));
 for(const row of old.candidate_files_excluding_packet){const match=after.files.find(x=>x.path===row.path);ck("preserve_core_leaf:"+row.role,match&&same(row.pin,match.pin)&&match.mode===row.mode);}
 ck("old_packet_preserved_as_history",after.files.some(x=>x.role==="historical_packet"&&same(x.pin,pin(T.historical_packet))));
 ck("old_plan_preserved_as_history",after.files.some(x=>x.role==="historical_tree_plan"&&same(x.pin,pin(T.historical_tree_plan))));
 ck("old_inputs_preserved_as_history",after.files.some(x=>x.role==="historical_tree_inputs"&&same(x.pin,pin(T.historical_tree_inputs))));
 const aliases=after.files.filter(x=>x.role==="reset_recovery");ck("exact_three_nonexecuted_recovery_aliases",aliases.length===3&&aliases.every(x=>same(x.pin,pin(T.reset_recovery)))&&same(aliases.map(x=>x.path),rec.recovery_selection.distinct_plain_JSON_receipt_paths));
 ck("extra_workflow_directory_leaf_is_JSON_only",aliases.some(x=>x.path===".github/workflows/heads_seam625_intake01_diagnostic_collector01_recovery.json")&&after.files.filter(x=>x.path.startsWith(".github/workflows/")&&x.path.endsWith(".yml")).length===1);
 ck("publisher_only_sparse_checkout",T.workflow.includes("/"+C.control_directory+"/publish_original_artifacts.py")&&!T.workflow.includes("IMMUTABLE_RECOVERY.json"));
 ck("unknown_historical_outcomes_preserved",rec.status==="HISTORICAL_TREE_AND_COMMIT_OUTCOMES_UNKNOWN_UNSELECTED_NO_RECREATION"&&rec.interrupted_sequence.actual_dispatched_prefix==="UNKNOWN"&&rec.interrupted_sequence.candidate_commit==="UNKNOWN");
 ck("empty_search_is_not_noncreation_proof",rec.post_reset_commit_search.qualification.includes("not proof"));
 const unknown=new Set(before.nodes.map(x=>x.sha));ck("no_unknown_historical_tree_recreated",after.nodes.every(x=>!unknown.has(x.sha)));
 for(let i=0;i<8;i++){const op=J("recovery_node_"+i),node=after.nodes[i],created=H.unwrap(op.create_response);ck("selected_exact_tree_create:"+i,op.expected===node.sha&&created.sha===node.sha&&op.precheck.missing===true&&op.precheck.exists===false&&op.no_recreation===true);ck("selected_create_distinct_from_unknown:"+i,!unknown.has(op.expected));}
 ck("current_eight_node_complete_canonical",after.nodes.length===8&&after.files.length===48&&J("whole_checks02").failed===0&&J("whole_checks02").passed===1864);
 ck("current_eight_node_complete_alias_recovery",J("representation_checks02").failed===0&&J("representation_checks02").passed===2500&&Object.keys(J("representation_checks02").observed).length===8);
 const commit=J("commit_record02").commit;ck("actual_selected_commit_parent",commit.sha==="d08679865d11f3ddcb63537afa7c779bc65c2022"&&commit.tree.sha===after.tree&&commit.parents.length===1&&commit.parents[0].sha===C.fixed_parent.commit);
 ck("actual_two_execution_leaves",J("physical_report02").complete_paths.length===2&&J("physical_report02").opaque_paths===0);
 ck("reports_and_root_guards_unchanged",after.files.every(x=>!x.path.startsWith("reports/"))&&after.nodes.every(x=>!x.path.startsWith("reports/"))&&C.actions.original_requests===0&&C.actions.ownlog_requests===0&&C.actions.ref_mutations===0&&C.actions.runtime_actions===0);
 const passes=checks.filter(x=>x.pass).length,failures=checks.length-passes;return{schema:"p196.heads-diagnostic-collector01-recovery-binding-checks.v1",status:failures?"FAIL":"PASS",passes,failures,checks};
})