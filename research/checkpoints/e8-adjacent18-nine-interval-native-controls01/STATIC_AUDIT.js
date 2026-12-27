function auditNativeControls(d,H,G){
 const checks=[...d.initial];const eq=(x,y)=>JSON.stringify(H.canon(x))===JSON.stringify(H.canon(y));
 const ck=(id,pass,detail)=>{checks.push({id,pass:!!pass,detail});if(!pass)throw Error(id);};
 const p=d.plan.value,b=d.baselinePlan.value,f=d.frozenPlan.value,c=d.config,fr=d.freeze.value;
 ck("baseline.executed_commit",d.baselineCommit.sha===d.baseline.head&&d.baselineCommit.tree.sha===d.baseline.tree,d.baseline);
 ck("parent.fixed",d.parentCommit.sha===c.candidate_parent&&d.parentCommit.tree.sha===c.candidate_parent_tree,{commit:c.candidate_parent,tree:c.candidate_parent_tree});
 ck("source.root",d.root.value.source_commit===fr.source_commit&&d.root.value.source_tree===fr.source_tree,d.root.pin);
 ck("source.root_scope",d.root.value.selected_scope.proof_modules===3&&d.root.value.selected_scope.printed_endpoints===9&&d.root.value.selected_scope.accepted_dependency_count===100,d.root.value.target_counts);
 ck("maintenance.zero_proof",d.maintenance.value.selected_proof_modules===0&&d.maintenance.value.printed_endpoints===0&&d.maintenance.value.builds===0&&d.maintenance.value.replays===0,d.maintenance.value.status);
 for(const k of ["accepted_input","intake_transport","limits","runtime_artifact","schema","binding_status","repository","pending_bindings"])ck("unchanged.plan."+k,eq(p[k],b[k]),G.textPin(JSON.stringify(p[k])));
 ck("input.exact622",eq(p.accepted_input,f.native_input)&&p.proof.accepted_input_pairs===622,p.accepted_input);
 ck("input.required100",p.scope.accepted_dependency_count===100&&Object.keys(d.dependencies.value.records).length===100,d.dependencies.pin);
 ck("scope.no_profile4",p.scope.profile4_included===false&&!p.proof.target_order.some(x=>/Nine.*Profile|Profile4/.test(x)),p.proof.target_order);
 ck("scope.no_native_claim",p.scope.new_mathematical_acceptance===false&&p.scope.new_targets_verified===false&&p.scope.new_gate_invoked===false&&p.scope.source_theorems_uncompiled===true,false);
 for(const k of ["provider_objects","actual_native_result","actual_native_context","actual_native_run","actual_native_job","future_accepted_context"])ck("future.null."+k,p.scope[k]===null,null);
 ck("cohort.valid",/^[a-z][a-z0-9_]{0,31}$/.test(p.cohort_id)&&p.cohort_id===c.cohort_id,p.cohort_id);
 ck("cohort.native_prefix",d.api.value.native_prefix==="e8-native-scalar-moving622-"+p.cohort_id,d.api.value.native_prefix);
 ck("cohort.target_order",eq(p.proof.target_order,f.target_order)&&eq(d.api.value.target_order,f.target_order),f.target_order);
 ck("cohort.counts",eq(p.proof.endpoint_counts,[4,2,3])&&p.proof.endpoint_count===9&&p.proof.target_count===3,[4,2,3]);
 for(const [k,v]of Object.entries({source_commit:fr.source_commit,source_tree:fr.source_tree,plan_path:fr.source_plan.path,plan_sha256:fr.source_plan.sha256,plan_bytes:fr.source_plan.bytes}))ck("source."+k,p.proof[k]===v,v);
 ck("source.bundle",eq(p.proof.source_bundle,{path:d.actualFiles.bundle.path,sha256:fr.bundle.sha256,bytes:fr.bundle.bytes}),p.proof.source_bundle);
 ck("source.bundle_base",p.proof.base_commit===fr.bundle_base,fr.bundle_base);
 for(const [k,field,planField]of [["gate","controller_sha256","runner_sha256"],["utility","utility_sha256","utility_sha256"],["fixed_input_validator","intake_sha256","intake_sha256"]])ck("engine."+k,p.proof[field]===d.engines[k].pin.sha256&&f[planField]===p.proof[field],d.engines[k].pin);
 ck("engine.result_intake",f.required_result_intake.sha256===d.engines.future_result_intake.pin.sha256,d.engines.future_result_intake.pin);
 ck("limits.frozen",eq(p.limits.original_proof_stage_limits,f.limits),f.limits);
 const opts=["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"];
 for(const [m,v]of Object.entries(f.modules)){ck("target.pending_credit."+m,v.classification==="NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE"&&v.definition_only===false&&v.new_mathematical_credit===true,{classification:v.classification,credit:"PROSPECTIVE_ONLY"});ck("target.source_options."+m,eq(v.options,opts),v.options);}
 for(const [review,source]of [["peer_adjacent","source_adjacent"],["peer_balance","source_balance"],["peer_interval_extraction","source_interval"]]){const r=d.sources[review];ck("peer."+review,eq(r.value.source,d.sources[source].pin)&&r.value.source_changes_requested.length===0,{pin:r.pin,schema:r.value.schema,status:r.value.status});}
 ck("peer.interval_route",d.sources.peer_interval_extraction.value.subject.original_source02.git_blob===d.sources.peer_interval_math.value.source.git_blob,{extraction:d.sources.peer_interval_extraction.pin,mathematics:d.sources.peer_interval_math.pin});
 for(const e of d.api.value.exact_utility_supplier_excerpts)ck("utility.span."+e.name,d.engines.utility.text.slice(e.offset_utf16,e.offset_utf16+e.text.length)===e.text,{offset:e.offset_utf16,text:e.text});
 for(const [i,x]of d.inverse.value.wrapper_plan.changes.entries()){const get=(o,q)=>q.reduce((y,k)=>y[k],o);ck("inverse.JSON."+i,eq(get(b,x.path),x.old_value)&&eq(get(p,x.path),x.new_value),{path:x.path,reason:x.reason});}
 let wf=d.baselineWorkflow.text;for(const [i,x]of d.inverse.value.workflow.groups.entries()){ck("inverse.WF."+i,wf.split(x.old_text).length-1===x.count,{count:x.count,old:x.old_text,new:x.new_text});wf=wf.split(x.old_text).join(x.new_text);}
 ck("inverse.WF.forward",wf===d.workflow.text,d.workflow.pin);for(const x of [...d.inverse.value.workflow.groups].reverse())wf=wf.split(x.new_text).join(x.old_text);ck("inverse.WF.reverse",wf===d.baselineWorkflow.text,d.baselineWorkflow.pin);
 const rev=JSON.parse(d.plan.text);for(const x of [...d.inverse.value.wrapper_plan.changes].reverse()){let o=rev;for(const k of x.path.slice(0,-1))o=o[k];o[x.path.at(-1)]=x.old_value;}ck("inverse.JSON.reverse",JSON.stringify(rev,null,2)+"\n"===d.baselinePlan.text,d.baselinePlan.pin);
 const times=[...d.workflow.text.matchAll(/^        timeout-minutes: ([0-9]+)$/gm)].map(x=>Number(x[1]));ck("workflow.step_budget",times.reduce((x,y)=>x+y,0)===359,{timeouts:times,sum:359});ck("workflow.job_budget",d.workflow.text.includes("    timeout-minutes: 360\n"),360);
 ck("sparse.count",d.sparse.value.paths.length===78&&new Set(d.sparse.value.paths.map(x=>x.path)).size===78,d.sparse.value.counts);
 for(const x of d.sparse.value.paths){const v=x.role==="FRESH_CONTROL"?d.deployed.find(a=>a.path===x.path):d.parentLeaves[x.path]??d.baselineLeaves[x.path];ck("sparse.leaf."+x.path,!!v&&(v.git_blob??v.sha)===x.git_blob&&(v.bytes??v.size)===x.bytes&&v.mode===x.mode&&v.type===x.type,{git_blob:x.git_blob,bytes:x.bytes,role:x.role});}
 for(const [sha,r]of Object.entries(d.trees))ck("tree.canonical."+sha,G.treeHash(r.value.tree)===sha&&!r.value.truncated,{entries:r.value.tree.length});
 for(const x of d.materializations)ck("original.alias."+x.path,!d.parentLeaves[x.path]&&d.baselineLeaves[x.path]?.sha===x.git_blob&&x.path===x.full_path,{git_blob:x.git_blob,bytes:x.bytes});
 return {schema:"e8-frozen9-native-author-static-checks-v1",status:"PASS_STATIC_SOURCE_CONTROL_AND_DEPENDENCY_CHECKS_ONLY",checks,check_count:checks.length,failed:checks.filter(x=>!x.pass).length,compiler_invocations:0,checker_invocations:0,original_reads:0,opaque_body_reads:0,runtime_invocations:0,ref_writes:0};
}
