function verifyU26OneForward27(files,H) {
  const rows=[]; const check=(name,pass,detail)=>rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const j=p=>JSON.parse(files[p]); const eq=(a,b)=>H.canon(a)===H.canon(b);
  const module="SeventeenOneU26OneForward27", source=files[module+".lean"], audit=files[module+"Audit.lean"];
  const report=j("LEAN_VERIFICATION.json"), failed=j("failed_attempt1/LEAN_VERIFICATION.json");
  const scope=j("SOURCE_SCOPE.json"), accounting=j("ATTEMPT_ACCOUNTING.json"), delta=j("REPAIR_DELTA.json"), types=j("PUBLIC_TYPES.json");
  check("current_source_identity",eq(H.fingerprint(source),report.source)&&eq(report.source,scope.source));
  check("current_audit_identity",eq(H.fingerprint(audit),report.audit)&&eq(report.audit,scope.audit));
  check("three_actual_successful_stages",report.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT"&&eq(report.stages.map(x=>x.stage),["compile","official_replay","imported_audit"]));
  check("exact_runtime_limits",eq(report.limits,{memory_bytes:8589934592,cpu_seconds:60,wall_seconds:60,cpus:1,stack_bytes:67108864}));
  check("pinned_foundation",report.foundation.sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4");
  check("pinned_compiler",report.runtime.compiler.sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
  check("pinned_official_checker",report.runtime.checker.sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
  for(const r of report.stages){
    check(r.stage+"_return_and_time",r.returncode===0&&r.timed_out===false&&r.seconds<60);
    check(r.stage+"_whole_log",H.fingerprint(files[r.log]).sha256===r.log_sha256);
    check(r.stage+"_same_object",eq(r.object,report.object));
    check(r.stage+"_foundation_preserved",r.foundation_sha256_after===report.foundation.sha256&&r.dependency_objects_unchanged===true);
    const measured=j(r.stage+".resource.json");
    check(r.stage+"_measured_resources",eq(measured.memory,[8589934592,8589934592])&&eq(measured.cpu,[60,60])&&eq(measured.stack,[67108864,67108864])&&measured.affinity.length===1&&eq(measured,r.resource_evidence));
    check(r.stage+"_resource_receipt_hash",eq(H.fingerprint(files[r.stage+".resource.json"]),r.resource_evidence_binding));
  }
  check("replay_log_empty",files["official_replay.log"]==="");
  const axioms=[...files["compile.log"].matchAll(/depends on axioms: \[([^\]]*)\]/g)].map(x=>x[1].split(",").map(y=>y.trim()).filter(Boolean));
  check("all_four_axiom_reports",axioms.length===4&&axioms.every(x=>x.every(y=>["propext","Quot.sound","Classical.choice"].includes(y))));
  check("compile_and_literal_reports_equal",files["compile.log"]===files["imported_audit.log"]);
  check("no_current_holes_or_unsafe",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(source+"\n"+audit));
  check("strict_options",["set_option autoImplicit false","set_option Elab.async false"].every(x=>source.includes(x)));
  check("four_public_names",eq([...source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),types.public_declarations.map(x=>x.name))&&types.public_declarations.length===4);
  for(const t of types.public_declarations){
    const start=source.indexOf("theorem "+t.name)+("theorem "+t.name).length;
    check("literal_type_"+t.name,source.slice(start,source.indexOf(" := by",start))===t.complete_literal_type&&audit.includes("example"+t.complete_literal_type+" :=")&&H.fingerprint(t.complete_literal_type).sha256===t.type_sha256);
  }
  let forward=files["failed_attempt1/"+module+".lean"];
  check("exact_five_repairs",delta.operations.length===5);
  for(let i=0;i<delta.operations.length;i++){const o=delta.operations[i];check("forward_unique_"+i,forward.split(o.before).length===2);forward=forward.replace(o.before,o.after);}
  check("whole_forward_exact",forward===source);
  let backward=source;for(const o of [...delta.operations].reverse())backward=backward.replace(o.after,o.before);
  check("whole_inverse_exact",backward===files["failed_attempt1/"+module+".lean"]);
  check("literal_audit_never_changed",audit===files["failed_attempt1/"+module+"Audit.lean"]);
  check("all_public_types_never_changed",types.public_declarations.every(t=>{const s=backward.indexOf("theorem "+t.name)+("theorem "+t.name).length;return backward.slice(s,backward.indexOf(" := by",s))===t.complete_literal_type;}));
  check("failed_compile_retained",failed.status==="FAILED"&&failed.stages.length===1&&failed.stages[0].stage==="compile"&&failed.stages[0].returncode===1&&failed.stages[0].timed_out===false&&H.fingerprint(files["failed_attempt1/compile.log"]).sha256===failed.stages[0].log_sha256);
  check("four_actual_processes_only",accounting.actual_process_count===4&&accounting.actual_compile_count===2&&accounting.actual_official_replay_count===1&&accounting.actual_imported_audit_count===1&&accounting.passed_stage_reruns===0);
  check("total_cost_retained",accounting.total_process_seconds===failed.stages[0].seconds+report.stages.reduce((n,x)=>n+x.seconds,0));
  check("no_original_or_controller_action",accounting.original_provider_requests===0&&accounting.compact_decoder_invocations===0&&accounting.native_controller_invocations===0);
  check("same_ten_imported_objects",Object.keys(j("DEPENDENCY_BINDINGS.json")).length===10&&report.stages.every(x=>x.dependency_objects_unchanged));
  const encoding=j("OBJECT_ENCODING.json");
  check("gzip_raw_object_binding",eq(encoding.raw,report.object)&&eq(encoding.raw,scope.object)&&encoding.round_trip_byte_exact===true&&encoding.gzip_mtime===0&&encoding.raw_binary_not_duplicated_in_Git_packet===true);
  check("conditional_scope",scope.conditional_only===true&&scope.no_branch_exclusion===true&&scope.no_realizability_claim===true&&scope.accepted_global_pool_change===0&&scope.P196==="UNDECIDED");
  check("frozen_full_consumer_unchanged",scope.full_original196_consumer_unchanged==="7c1a23a693efdad11ccfd6cdf89511c6a726f5b9"&&report.full_project_endpoint_compiled===false);
  check("exact_width_strengthening",eq(scope.widths,{V_min:29,L_min:31}));
  check("six_correlated_rows",eq(scope.correlated_rows,[[9,9,9,9,18,16,1,0,0],[12,2,12,4,9,9,0,1,1],[13,3,13,7,14,9,1,0,1],[14,4,14,8,17,14,0,1,0],[14,4,14,8,17,15,0,1,1],[14,4,14,9,18,16,1,0,0]]));
  const providers=j("PROVIDER_BINDINGS.json");
  for(const p of providers.providers){
    for(const [name,pin] of Object.entries(p.local_copies))check("provider_"+p.tag+"_"+name,eq(H.fingerprint(files["reference/"+p.tag+"/"+name]),pin));
    if(p.authenticated_whole_readback){
      const text=files["reference/"+p.tag+"/PUBLICATION_READBACK.json"], rb=JSON.parse(text);
      check("provider_"+p.tag+"_whole_readback",eq(H.fingerprint(text),p.authenticated_whole_readback)&&rb.status==="PASS_ROOT_WHOLE_PUBLICATION_READBACK");
      for(const [name,pin] of Object.entries(p.local_copies)){const row=rb.readbacks.find(x=>x.path===name);check("provider_"+p.tag+"_published_"+name,!!row&&row.whole_exact===true&&["bytes","sha256","git_blob_sha1"].every(k=>row[k]===pin[k]));}
    }
  }
  return {schema:1,status:rows.every(x=>x.pass)?"PASS_CURRENT_COMPONENT_DATA":"FAIL_CURRENT_COMPONENT_DATA",checks:rows.length,failures:rows.filter(x=>!x.pass).length,rows,qualification:"DATA checks authenticate the preserved new component stages; they do not rerun Lean, old proofs, original acquisition, or any project/native controller."};
}
