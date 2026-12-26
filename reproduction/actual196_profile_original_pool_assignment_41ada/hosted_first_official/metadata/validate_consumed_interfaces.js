function validateOriginalPoolConsumedInterfaces(F,A,H) {
 const J=p=>JSON.parse(F[p]),plan=J("plan.json"),strict=J("expected/plan.json"),row=strict.modules[0],receipt=J("original_compile_evidence/compiler_stage_receipt.json"),requirements=J("requirements.json");
 const checks=[],check=(id,ok)=>{checks.push({id,pass:!!ok});if(!ok)throw Error(id);};
 for(const key of ["source","object","compile_receipt","compile_log","source_snapshot"])check("wrapper-protected-extra-already-in-map-"+key,Object.hasOwn(strict.files,row[key]));
 for(const path of ["anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean","anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker"])check("wrapper-runtime-already-in-map-"+path,Object.hasOwn(strict.files,path));
 check("original-compiler-log-pin",receipt.compiler_log_sha256===H(F["original_compile_evidence/compiler_stage_log.log"]).sha256);
 check("original-source-snapshot-pin",receipt.source_sha256===H(F["original_compile_evidence/compiler_stage_source_snapshot.lean"]).sha256);
 const expectedGuard={status:"PASS_ACTUAL_EXISTING_POOL_AND_NATIVE_CNF_BINDING",accepted_dependency_modules:89,complete_target_closure:90,protected_paths:2853,accepted_module_pins:strict.accepted_module_pins,compiler_calls:0,checker_calls:0,old_proof_replays:0,existing_pool_source_recompiles:0,existing_pool_official_replays:0,native_cnf_proof_replays:0,original_intake_calls:0};
 const roots={plan:strict,row,cr:receipt,accepted:expectedGuard},accesses=[],source=F["run_first_replay.py.template"];
 for(const m of source.matchAll(/\b(plan|row|cr|accepted)((?:\['[A-Za-z_]\w*'\])+(?:\[\d+\])?)/g)){
  const ks=[...m[2].matchAll(/\['([^']+)'\]|\[(\d+)\]/g)].map(v=>v[1]??Number(v[2]));let value=roots[m[1]];
  for(const k of ks){check("wrapper-metadata-selector-"+m[1]+m[2],value!==null&&typeof value==="object"&&Object.hasOwn(value,k));value=value[k];}
  accesses.push({variable:m[1],path:ks});
 }
 const known=new Set(Object.values(A).map(x=>x.sha256));for(const sha of Object.keys(requirements.contents))known.add(sha);known.add(H(F["plan.json"]).sha256);
 const hashChecks=[];
 for(const p of ["source_scope.py.inc","run_first_replay.py.template","freeze_actual_plan.py","restore_inputs.py","run_first_official.py"])for(const m of F[p].matchAll(/['"]([0-9a-f]{64})['"]/g))hashChecks.push({path:p,line:F[p].slice(0,m.index).split("\n").length,sha256:m[1],known:known.has(m[1])});
 for(const v of hashChecks)check("literal-hash-has-actual-source-"+v.path+":"+v.line,v.known);
 const exactNames=J("metadata/exact_helper_endpoint_binding.json");check("exact-two-helper-qualified-names",exactNames.module_matches&&exactNames.all_endpoints_exact);
 return {schema:"p196-original-pool-additional-consumed-interface-source-audit-v1",status:"PASS",check_count:checks.length,checks,wrapper_actual_selectors:accesses,hash_literals:hashChecks,guard_result_model:"Static fields from the unchanged accepted original dependency guard, not a guard invocation.",subject_calls:0,source_evaluations:0,fixture_calls:0,freezer_calls:0,proof_calls:0,original_calls:0};
}
