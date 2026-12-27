const checks=[];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pinEq=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
const ck=(name,condition,kind="binding")=>checks.push({name,kind,pass:condition===true});
for(const [key,pin] of Object.entries(spec.records)){ck("record:"+key,pinEq(hashes(records[key].body),pin)&&pinEq(records[key].pin,pin));}
const V=k=>records[k].value;
const p=V("packet"),s=V("source"),b=V("bundle"),old=V("prior_bundle"),idx=V("index"),d=V("delta"),m=V("manifest"),pred=V("predicate"),hist=V("history"),contract=V("contract"),parent=V("parent"),srcPeer=V("prior_source_peer"),rtPeer=V("prior_runtime_peer"),out=V("prior_outcome");
ck("case",p.case_id===spec.case_id&&s.case_id===spec.case_id&&idx.case_id===spec.case_id&&pred.case_id===spec.case_id&&m.case_id===spec.case_id);
ck("parent",p.sole_parent===spec.parent&&s.sole_parent===spec.parent&&idx.sole_parent===spec.parent&&parent.sha===spec.parent&&parent.tree.sha===spec.parent_tree);
ck("parent_tree",s.parent_tree===spec.parent_tree&&idx.parent_tree===spec.parent_tree&&m.proposed_parent_tree===spec.parent_tree);
ck("branch",p.branch===spec.branch&&s.branch===spec.branch&&m.proposed_branch===spec.branch);
ck("prior_source_reused",srcPeer.checks_passed===281&&srcPeer.checks_failed===0&&srcPeer.source_review_passed===true);
ck("prior_runtime_reused",rtPeer.effective_passes===259&&rtPeer.failed===0&&rtPeer.completed_comparison_replays===0);
ck("prior_actual_reused",out.actual_checks===113&&out.candidate===spec.parent&&out.tree===spec.parent_tree&&out.original_fetches===1&&out.query_replays===0);
ck("latest_outcome_binding",pinEq(p.latest_completed_query.outcome,records.prior_outcome.pin)&&pinEq(p.latest_completed_query.retention,records.prior_retention.pin));
ck("owner_file_count",Object.keys(b.files).length===16&&idx.entries.length===16);
ck("index_paths_unique",new Set(idx.entries.map(x=>x.path)).size===16);
for(const [path,f] of Object.entries(b.files)){
 ck("file:"+path,pinEq(hashes(f.body),f.pin));
 const e=idx.entries.find(x=>x.path===path);
 ck("index:"+path,!!e&&e.mode===f.mode&&e.type==="blob"&&e.sha===f.pin.git_blob&&pinEq(e.pin,f.pin));
 ck("safe_path:"+path,!path.startsWith("/")&&!path.split("/").includes("..")&&f.mode==="100644");
}
for(const [path,f] of Object.entries(b.unchanged_parent_files)){
 const prior=old.unchanged_parent_files[path];
 ck("original:"+path,pinEq(hashes(f.body),f.pin)&&!!prior&&f.body===prior.body&&pinEq(f.pin,prior.pin),"source");
}
ck("original_count",Object.keys(b.unchanged_parent_files).length===3,"source");
for(const [name,f] of Object.entries(s.source_files)){
 const current=b.files[spec.base+"/"+name];
 ck("source_packet:"+name,!!current&&current.body===f.body&&pinEq(current.pin,f.pin),"source");
}
for(const [name,x] of Object.entries(d.programs)){
 const currentPath=name==="workflow.yml"?spec.workflow:spec.base+"/"+name;
 const oldPath=name==="workflow.yml"?spec.old_workflow:spec.old_base+"/"+name;
 const now=b.files[currentPath],previous=old.files[oldPath];
 ck("program_pin:"+name,pinEq(now.pin,x.current)&&pinEq(previous.pin,x.prior),"source");
 let forward=previous.body;
 for(let n=0;n<x.inverse_groups.length;n++){
  const g=x.inverse_groups[n];ck("delta_count:"+name+":"+n,forward.split(g.from).length-1===g.count,"source");forward=forward.split(g.from).join(g.to);
 }
 ck("whole_forward:"+name,forward===now.body,"source");
 let inverse=now.body;
 for(const g of [...x.inverse_groups].reverse())inverse=inverse.split(g.to).join(g.from);
 ck("whole_inverse:"+name,inverse===previous.body,"source");
 ck("delta_groups:"+name,x.inverse_groups.length===spec.group_counts[name],"source");
}
ck("declared_groups",eq(d.whole_inverse_group_counts,spec.group_counts)&&eq(p.whole_forward_inverse_group_counts,spec.group_counts),"source");
for(const x of m.files){
 const f=b.files[x.path]||b.unchanged_parent_files[x.path];
 ck("manifest:"+x.path,!!f&&pinEq(f.pin,x.pin),"runtime");
}
ck("manifest_exact_paths",m.files.length===18&&new Set(m.files.map(x=>x.path)).size===18,"runtime");
const base=pred.base_predicate;
ck("base_predicate",base.width===19&&base.depth===228&&base.t0===0&&base.closure===true&&base.rows===229&&base.distinct_independent_rows===228&&eq(base.coefficients,[0,18]),"source");
ck("exact_prefix",eq(pred.selected_prefix,{row:193,positions:[0,1,2],values:[14,11,11],additional_unit_clauses:3}),"source");
ck("independent_laps",eq(base.additional_lap_equalities,[])&&eq(base.additional_lap_inequalities,[])&&eq(base.mass_class_restrictions,[]),"source");
ck("no_auxiliary",pred.additional_auxiliary_variables===0&&pred.additional_selector_variables===0&&["additional_carry_constraints","additional_tail_constraints","additional_mass_constraints","additional_lap_constraints"].every(k=>eq(pred[k],[])),"source");
const builder=b.files[spec.base+"/build_predicate.py"].body;
ck("single_original_build",builder.split("encoder.build(WIDTH, DEPTH, closure=True, t0=0)").length===2,"source");
ck("only_selected_units",builder.includes("for position, value in enumerate((14, 11, 11)):\n        clauses.append([words[193][position][value]])")&&builder.split("clauses.append(").length===2,"source");
const checker=b.files[spec.base+"/check_candidate.py"].body;
ck("all_original_edges",checker.includes("for phase in range(DEPTH):")&&checker.includes("reference.mwedgeOK_direct(")&&checker.includes("reference.nextSeam(phase, source) == target")&&checker.includes("rows[-1] != rows[0]"),"source");
ck("exact_checker_prefix",checker.includes('require(rows[193][:3] == [14, 11, 11], "Q193 prefix [14,11,11]")'),"source");
const goal=b.files[spec.base+"/SearchGoal.lean.txt"].body;
ck("original_goal",goal.includes("N228Construction.First228 Q")&&goal.includes("(∃ T : List Nat, Q 193 = 14 :: 11 :: 11 :: T)"),"source");
const emit=b.files[spec.base+"/emit_certificate.py"].body;
ck("certificate_original228",emit.includes("range(19)")&&emit.includes("12*group, 12*(group+1)")&&emit.includes("MovingWall.mwedgeOK 10 (N228Construction.edge228 Q ")&&emit.includes('"  decide"')&&emit.includes('"new_modules": 21, "original_edge_obligations": 228'),"source");
ck("certificate_axiom_audits",emit.includes("#print axioms first228")&&emit.includes("#print axioms ordinary_positive_lychrel")&&emit.includes("#print axioms decimal_positive_lychrel"),"source");
ck("retained_novelty",hist.status==="NO_IDENTICAL_ISSUED_RELAXED141111_FOUND_IN_RETAINED_TEAM_HISTORY"&&hist.team_retained_replies.length===2&&eq(hist.requested_predicate.Q193_prefix,[14,11,11])&&hist.query_executions===0,"source");
ck("historical_relation_qualification",pred.prior_consumed_queries_qualification.includes("relative to their old1066 issuance"),"source");
ck("caps",pinCaps(pred.resource_caps)&&pinCaps(m.resource_caps)&&pinCaps(contract.resource_caps),"runtime");
function pinCaps(c){return eq(c,{address_space_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,threads:1});}
ck("query_maxima",eq(pred.maxima,{worker_calls:1,cnf_builds:1,solver_instances:1,solve_calls:1,candidate_checks:1,certificate_emissions:1,compiler_calls:0}),"runtime");
ck("no_automatic_retry",pred.automatic_retry===false&&pred.automatic_width_sweep===false&&contract.automatic_retry===false&&contract.automatic_fallback===false,"runtime");
const launch=b.files[spec.base+"/run_once.py"].body,worker=b.files[spec.base+"/worker.py"].body,wf=b.files[spec.workflow].body;
ck("release_required",launch.includes('release.get("execution_authorized") is not True')&&launch.includes('release.get("maximum_solver_calls") != 1')&&launch.includes('release.get("source_manifest") != pin(manifest_bytes)'),"runtime");
ck("resource_enforcement",launch.includes("CAP_BYTES = 8*1024*1024*1024")&&launch.includes("CPU_SECONDS = 1200")&&launch.includes("WALL_SECONDS = 1200")&&launch.includes("resource.RLIMIT_AS")&&launch.includes("resource.RLIMIT_CPU")&&launch.includes("process.wait(timeout=WALL_SECONDS)"),"runtime");
ck("single_worker",launch.split("subprocess.Popen(").length===2,"runtime");
ck("single_solve",worker.split("solver.solve()").length===2&&worker.split("encoder.Cadical153(").length===2&&worker.split("= build_problem(repo)").length===2,"runtime");
ck("zero_compiler",worker.includes('"lean_invocations": 0')&&launch.includes('"compiler_calls": 0'),"runtime");
ck("workflow_literal",wf.includes("branches:\n      - "+spec.branch)&&wf.includes("cancel-in-progress: false")&&!wf.includes("workflow_dispatch")&&!wf.includes("pull_request"),"runtime");
ck("workflow_limits",wf.includes("timeout-minutes: 35")&&wf.includes("timeout-minutes: 23")&&wf.includes("timeout-minutes: 5"),"runtime");
ck("workflow_retention",wf.includes("if: always()")&&wf.includes("retention-days: 90")&&wf.includes("compression-level: 0"),"runtime");
ck("provider_unchanged",b.files[spec.base+"/requirements.txt"].body===old.files[spec.old_base+"/requirements.txt"].body&&pred.solver.implementation==="python-sat Cadical153"&&pred.solver.python_sat_version==="1.9.dev27","runtime");
ck("negative_scope",pred.negative_result.includes("no Lean exclusion")&&pred.positive_result.includes("kernel checking is mandatory"),"source");
const failed=checks.filter(x=>!x.pass);
return {schema:"d64b-relaxed141111-independent-root-source-runtime-comparison-v1",case_id:spec.case_id,checks,checks_passed:checks.length-failed.length,checks_failed:failed.length,failed,partitions:Object.fromEntries(["binding","source","runtime"].map(k=>[k,{passed:checks.filter(x=>x.kind===k&&x.pass).length,failed:checks.filter(x=>x.kind===k&&!x.pass).length}])),source_changes:0,query_calls:0,compiler_calls:0,original_requests:0,host_calls:0,ref_actions:0};