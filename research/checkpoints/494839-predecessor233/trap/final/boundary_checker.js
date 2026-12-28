function verifyTrap4Boundary(x,H,T,B){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),c=(name,pass)=>checks.push({name,pass:!!pass});
 for(const [label,p]of [["stage",x.stage_plan],["candidate",x.candidate_plan],["ready",x.ready_plan]]){
  c(label+" unique complete owned leaves",new Set(p.owned_files.map(z=>z.path)).size===p.owned_leaf_count&&p.owned_files.length===p.owned_leaf_count);
  c(label+" whole owned tree serialization",B(p.owned_files,H,T).sha===p.owned_tree);
  for(const tr of p.owned_tree_records)c(label+" actual owned tree hash "+tr.path,T(tr.tree,H).sha===tr.sha);
  for(const br of p.ancestor_boundaries){c(label+" ancestor before "+br.path,T(br.before.tree,H).sha===br.before.sha);c(label+" ancestor after "+br.path,T(br.after.tree,H).sha===br.after.sha);}
  c(label+" final ancestor root",p.ancestor_boundaries.find(z=>z.path==="").after.sha===p.expected_root);
  c(label+" immutable scope",p.scope.subjects===4&&p.scope.original_dependencies===1&&p.scope.total_modules===5&&p.scope.new_source_axiom_commands===9&&p.required_synthetic_cases===35);
 }
 c("actual stage commit and sole parent",x.stage_commit.sha===x.candidate_plan.base_commit&&x.stage_commit.tree.sha===x.stage_plan.expected_root&&x.stage_commit.parents.length===1&&x.stage_commit.parents[0].sha===x.stage_plan.base_commit);
 c("actual candidate commit and sole stage parent",x.candidate_commit.sha===x.ready_plan.base_commit&&x.candidate_commit.tree.sha===x.candidate_plan.expected_root&&x.candidate_commit.parents.length===1&&x.candidate_commit.parents[0].sha===x.stage_commit.sha);
 c("actual stage root serialization",T(x.stage_root.tree,H).sha===x.stage_plan.expected_root);
 c("actual candidate root serialization",T(x.candidate_root.tree,H).sha===x.candidate_plan.expected_root);
 c("stage actual58 added and no modifications",x.stage_compare.files.length===58&&x.stage_compare.files.every(z=>z.status==="added"));
 c("stage full actual path and SHA delta",x.stage_plan.tree_elements.every(z=>x.stage_compare.files.some(a=>a.filename===z.path&&a.sha===z.sha)));
 c("candidate actual6 additions and2 modifications",x.candidate_compare.files.length===8&&x.candidate_compare.files.filter(z=>z.status==="added").length===6&&x.candidate_compare.files.filter(z=>z.status==="modified").length===2);
 c("candidate full actual path and SHA delta",x.candidate_plan.tree_elements.every(z=>x.candidate_compare.files.some(a=>a.filename===z.path&&a.sha===z.sha)));
 const cm=new Map(x.candidate_plan.owned_files.map(z=>[z.path,z])),rm=new Map(x.ready_plan.owned_files.map(z=>[z.path,z]));
 for(const f of x.stage_plan.owned_files)if(f.path!=="gate/INPUTS.json")c("stage leaf byte identity preserved "+f.path,eq(f,cm.get(f.path)));
 for(const f of x.candidate_plan.owned_files)if(f.path!=="gate/INPUTS.json")c("candidate leaf byte identity preserved in ready "+f.path,eq(f,rm.get(f.path)));
 c("ready exactly two paths",x.ready_plan.tree_elements.length===2&&x.ready_plan.tree_elements[0].path===x.ready_plan.owned_prefix+"/gate/INPUTS.json"&&x.ready_plan.tree_elements[1].path===x.ready_plan.actual_workflow.path);
 c("only one ready literal changes",x.ready_inputs.raw.replace('"ready": true','"ready": false')===x.final_inputs.raw&&(x.final_inputs.raw.match(/"ready": false/g)||[]).length===1);
 c("only one workflow digest changes",x.ready_workflow.raw.replace(x.ready_inputs.pin.sha256,x.final_inputs.pin.sha256)===x.final_workflow.raw&&x.final_workflow.raw.split(x.final_inputs.pin.sha256).length===2);
 c("final candidate INPUTS source-stage identity",x.final_inputs.value.source_stage_commit===x.stage_commit.sha&&x.final_inputs.value.source_stage_tree===x.stage_commit.tree.sha&&x.final_inputs.value.ready===false);
 c("ready retains complete frozen INPUTS except ready",x.ready_inputs.value.ready===true&&eq({...x.ready_inputs.value,ready:false},x.final_inputs.value));
 c("final fixed35 and all root peer bindings",x.final_inputs.value.required_synthetic_tests===35&&x.final_inputs.value.template_review.git_blob===x.root_peer.git_blob&&x.final_inputs.value.controller_review.git_blob===x.core_peer.git_blob&&x.final_inputs.value.fixture_review.git_blob===x.core_peer.git_blob&&x.final_inputs.value.restoration_review.git_blob===x.core_peer.git_blob);
 for(const [field,pin]of [["controller",x.controller],["tests",x.fixture],["restoration",x.restoration]])c("unchanged operative "+field,eq(x.final_inputs.value[field],pin)&&eq(x.ready_inputs.value[field],pin));
 c("whole11-field final INPUTS inverse record",x.inputs_inverse.operations.length===11&&x.inputs_inverse.forward_exact&&x.inputs_inverse.inverse_exact);
 c("whole digest-only final workflow inverse",x.workflow_inverse.occurrences===1&&x.workflow_inverse.whole_inverse_exact===true);
 c("ten complete operative paths",x.operative.paths.length===10&&new Set(x.operative.paths.map(z=>z.path)).size===10);
 for(const row of x.operative.paths){const expected=row.path===x.candidate_plan.actual_workflow.path?x.candidate_plan.actual_workflow.pin:cm.get(row.path.slice(x.candidate_plan.owned_prefix.length+1));c("operative actual path bound "+row.path,expected?.git_blob===row.pin.git_blob&&expected?.sha256===row.pin.sha256&&expected?.bytes===row.pin.bytes);}
 c("18 complete stage/candidate committed reads",x.stage_readbacks.length===10&&x.candidate_readbacks.length===8&&[...x.stage_readbacks,...x.candidate_readbacks].every(z=>z.full_readback===true));
 for(const row of [...x.stage_readbacks,...x.candidate_readbacks])c("committed read "+row.ref.slice(0,8)+" "+row.path,/^[0-9a-f]{40}$/.test(row.pin.git_blob)&&row.pin.bytes>=0&&/^[0-9a-f]{64}$/.test(row.pin.sha256));
 c("reserved branch absent and no prior push run",x.guard.matching_refs.length===0&&x.guard.prior_push_runs===0);
 c("all4 first-invocation subjects unchanged",x.manifest.subjects.length===4&&x.manifest.subjects.every(z=>z.status==="NOT_INVOKED"&&z.prior_status==="NOT_INVOKED"));
 c("sole Spec original and exact dependency graph",x.manifest.foundation_bundle.selected.length===1&&x.manifest.foundation_bundle.selected[0].module==="P196.W20ScalarT240.Spec"&&x.manifest.original_objects.length===0&&Object.keys(x.manifest.imports).length===5);
 c("ready remains unmaterialized",x.ready_plan.status==="PROJECTION_ONLY_NOT_MATERIALIZED_NOT_ACTIVATED");
 const failures=checks.filter(z=>!z.pass);return{schema:"p196-incoming-trap-four-exact-final-boundary-comparison-v1",status:failures.length?"REVIEW_REQUIRED":"EXACT_INERT_CANDIDATE_READY_PROJECTION_AUTHOR_PASS",checks_total:checks.length,checks_passed:checks.length-failures.length,failures,checks,root_control_source_peers_reused:true,native_or_fixture_invocations:0,ref_mutations:0};
}
