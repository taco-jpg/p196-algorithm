function validateDepthCompilePreparation(files, sha256, utf8bytes) {
  const checks=[]; function ok(name,condition){checks.push({name,pass:condition===true});if(!condition)throw Error(name);}
  const read=p=>JSON.parse(files[p]); const plan=read("first_compile_plan.json"), ep=read("harness/endpoint_plan.json");
  const inv=read("harness/import_inventory.json"), inputs=read("harness/execution_inputs.json"), review=read("independent_source_review.json");
  const oldInv=read("history/route_first_compile_parent/harness/import_inventory.json");
  const oldInputs=read("history/route_first_compile_parent/harness/execution_inputs.json");
  const route=read("accepted_dependency_evidence/route_original_compile_receipt.json");
  const rc=read("accepted_dependency_evidence/rc_compile_receipt.json");
  const official=read("accepted_dependency_evidence/rc_official_receipt.json");
  const invocation=read("accepted_dependency_evidence/rc_invocation.json");
  const derivation=read("derivation.json");
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  ok("final_source_sha",sha256(files["ProfileReachDepth.lean.txt"])==="0ac8ac64bffb532834d3ddc44917fe1663a50f77cd691d977283655f6ebc5bbb");
  ok("final_source_bytes",utf8bytes(files["ProfileReachDepth.lean.txt"]).length===16330);
  ok("source_review_exact",sha256(files["independent_source_review.json"])==="c242a3e0e179169c9b9ee7662d49f4797d00648f2b6f7bd138e46bd1f1732c5c");
  ok("review_current_source",review.source_sha256===plan.source_sha256&&review.reviewed_commit===plan.source_packet_commit);
  ok("review_pass",review.status==="PASS_PROFILE_REACH_DEPTH_RECURSOR_REPAIR_SOURCE"&&review.dependency_repair_status==="PASS_PROFILE_REACH_DEPTH_DEPENDENCY_REPAIR_SOURCE");
  for(const [key,path] of Object.entries({harness_sha256:"harness/compile_new_module.py",execution_inputs_sha256:"harness/execution_inputs.json",inventory_sha256:"harness/import_inventory.json",endpoint_plan_sha256:"harness/endpoint_plan.json",source_review_sha256:"independent_source_review.json"}))ok("plan_pin:"+key,plan[key]===sha256(files[path]));
  ok("all_79_pairs_unchanged",inv.modules.length===79&&same(inv.modules,oldInv.modules));
  ok("all_819_inputs_unchanged",inputs.protected_files.length===819&&same(inputs.protected_files,oldInputs.protected_files));
  ok("source_added_only_prospectively",plan.target_source_installed===false&&plan.target_object_must_be_absent===true);
  ok("endpoint_scope",ep.endpoint_count===8&&ep.endpoints.length===8&&new Set(ep.endpoints).size===8&&ep.module===plan.module);
  ok("no_pending_P196_imports",same(ep.pending_or_unaccepted_P196_dependencies,[]));
  const byModule=Object.fromEntries(inv.modules.map(r=>[r.module,r])),seen=new Set();
  function visit(m){ok("known_import:"+m,!!byModule[m]);if(seen.has(m))return;seen.add(m);for(const d of byModule[m].direct_p196_imports)visit(d);}
  for(const m of inv.direct_imports)visit(m);
  ok("transitive_closure_79",seen.size===79&&inv.accepted_dependency_modules===79&&inv.prospective_total_module_closure===80);
  const root="/workspace/scratch/41adaf5a294f/";
  const map=Object.fromEntries(inputs.protected_files.map(r=>[r.path,r.sha256]));
  ok("unique_819_paths",Object.keys(map).length===819);
  for(const r of inv.modules){ok("source_protection:"+r.module,map[root+r.source]===r.source_sha256);ok("object_protection:"+r.module,map[root+r.object]===r.object_sha256);}
  ok("actual_route_compile_pass",route.status==="COMPILER_SUCCESS"&&route.returncode===0&&route.object_bytes>64&&same(route.protected_inputs_before,route.protected_inputs_after));
  const routeOld={...route.protected_inputs_before},oldTarget=root+"anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileRcRouteProjection.lean";
  ok("actual_route_820",Object.keys(routeOld).length===820&&routeOld[oldTarget]===route.source_sha256);delete routeOld[oldTarget];
  ok("actual_route_minus_one_exact",Object.keys(routeOld).length===819&&Object.entries(map).every(([p,h])=>routeOld[p]===h));
  ok("actual_rc_compile_237",rc.status==="COMPILER_SUCCESS"&&Object.keys(rc.protected_inputs_before).length===237&&same(rc.protected_inputs_before,rc.protected_inputs_after));
  ok("actual_rc_official_pass",official.status==="PASS"&&invocation.status==="PASS"&&Object.keys(invocation.protected_before).length===968&&same(invocation.protected_before,invocation.protected_after));
  let current=files["harness/compile_new_module.py"];
  for(const e of [...derivation.edits].reverse()){
    ok("inverse_current:"+e.after_sha256,sha256(current)===e.after_sha256);
    for(const at of [...e.result_positions].reverse()){ok("inverse_span:"+at,current.slice(at,at+e.new.length)===e.new);current=current.slice(0,at)+e.old+current.slice(at+e.new.length);}
    ok("inverse_previous:"+e.before_sha256,sha256(current)===e.before_sha256);
  }
  ok("exact_harness_inverse",current===files["history/route_first_compile_parent/harness/compile_new_module.py"]);
  ok("only_four_harness_edits",derivation.edits.length===4);
  for(const k of ["operations_review_sha256","first_compile_run_id","first_compile_job_id","first_compile_source_commit","first_compile_artifact_id","actual_compile_receipt","actual_object"])ok("typed_null:"+k,plan[k]===null);
  ok("resources",plan.first_timeout_seconds===60&&plan.max_seconds===1200&&plan.address_space_limit_bytes===8589934592&&plan.stack_kib===262144&&plan.lean_threads===1);
  for(const k of ["compiler_calls","checker_calls","old_import_compiles","old_import_replays"])ok("zero:"+k,plan[k]===0);
  for(const [p,raw] of Object.entries(files)){ok("safe_relative_path:"+p,p&&!p.startsWith("/")&&!p.split("/").some(x=>x==="."||x==="..")&&typeof raw==="string");}
  return {schema:"p196-depth-first-compile-metadata-validation-v1",status:"PASS_SOURCE_METADATA_ONLY",checks:checks.length,failures:[],source_sha256:plan.source_sha256,harness_sha256:plan.harness_sha256,accepted_dependency_modules:79,prospective_closure:80,existing_protected_paths:819,prospective_compile_protections:820,operations_review_bound:false,actual_compile:null,restoration_calls:0,compiler_calls:0,checker_calls:0,AST_calls:0,native_queries:0,checks_performed:checks};
}
