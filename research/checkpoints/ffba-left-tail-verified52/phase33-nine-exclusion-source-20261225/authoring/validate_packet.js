function validatePacket(files,input,H) {
  const checks=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const ok=(id,value)=>{checks.push({id,pass:!!value});if(!value)throw Error(id);};
  const pin=(path,text)=>({path,sha256:H.sha256(text),git_blob:H.gitBlobOfText(text,H.utf8),utf8_bytes:H.utf8(text).length});
  ok("input_schema",input.schema==="p196-phase33-nine-exclusion-validation-input/v1");
  for(const r of input.members) {
    ok("file_exists:"+r.path,typeof files[r.path]==="string");
    const a=pin(r.path,files[r.path]);
    ok("sha256:"+r.path,a.sha256===r.sha256);
    ok("git_blob:"+r.path,a.git_blob===r.git_blob);
    ok("utf8_bytes:"+r.path,a.utf8_bytes===r.utf8_bytes);
  }
  const reg=JSON.parse(files["registry.json"]);
  const dep=JSON.parse(files["dependency_bindings.json"]);
  const headers=JSON.parse(files["complete_headers.json"]);
  const source=files[reg.source],parsed=H.inspectLeanSource(source);
  const core=JSON.parse(files[dep.accepted_context.core_path]);
  const report=JSON.parse(files["author_source_report.json"]);
  ok("source_full_sha",H.sha256(source)===reg.sha256);
  ok("source_full_blob",H.gitBlobOfText(source,H.utf8)===reg.git_blob);
  ok("source_full_size",H.utf8(source).length===reg.utf8_bytes);
  ok("source_three_audits",parsed.audits.length===3);
  ok("source_four_headers",Object.keys(parsed.declarations).length===4);
  ok("registry_audits_exact",eq(parsed.audits,reg.endpoints));
  ok("registry_imports_exact",eq(parsed.imports,reg.imports));
  ok("complete_source_headers_exact",eq(parsed.declarations,headers.declarations));
  ok("complete_audit_headers_exact",eq(parsed.audits,headers.audit_endpoints));
  ok("accepted_core_full_sha",H.sha256(files[dep.accepted_context.core_path])===dep.accepted_context.core_sha256);
  ok("accepted_core_count",core.accepted_count===537&&core.pairs.length===537);
  ok("accepted_core_unique",new Set(core.pairs.map(x=>x.module)).size===537);
  const byModule=new Map(core.pairs.map(r=>[r.module,r]));
  ok("two_direct_imports",dep.direct_imports.length===2&&eq(dep.direct_imports,parsed.imports));
  ok("no_unaccepted_imports",dep.unaccepted_imports.length===0);
  for(const r of dep.direct_tuples)ok("direct_accepted_tuple:"+r.module,eq(r,byModule.get(r.module)));
  ok("direct_tuple_modules_exact",eq(dep.direct_tuples.map(x=>x.module),dep.direct_imports));
  ok("thirteen_support_sources",dep.support_sources.length===13);
  for(const r of dep.support_sources) {
    const s=files[r.path],p=H.inspectLeanSource(s);
    ok("support_sha:"+r.module,H.sha256(s)===r.source_sha256);
    ok("support_blob:"+r.module,H.gitBlobOfText(s,H.utf8)===r.git_blob);
    ok("support_size:"+r.module,H.utf8(s).length===r.utf8_bytes);
    ok("support_imports:"+r.module,eq(p.imports,r.imports));
    ok("support_tuple:"+r.module,eq(r.tuple,byModule.get(r.module)));
    ok("support_source_tuple:"+r.module,r.source_sha256===r.tuple.source_sha256&&eq(r.imports,r.tuple.imports));
  }
  ok("eight_complete_api_headers",headers.adopted_api_headers.length===8);
  for(const r of headers.adopted_api_headers) {
    const p=H.inspectLeanSource(files[r.path]);
    ok("api_header:"+r.name,p.declarations[r.name]?.header===r.header);
    ok("api_source_sha:"+r.name,H.sha256(files[r.path])===r.source_sha256);
  }
  const priv=dep.private_api;
  ok("private_target_header",H.inspectLeanSource(files[priv.target_source]).declarations[priv.target_name]?.header===priv.complete_header);
  ok("imported_private_macro",files[priv.macro_source].includes(priv.macro)&&source.includes(priv.macro));
  for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 10000","maxHeartbeats 4000000"])
    ok("source_option:"+opt,source.includes("set_option "+opt));
  ok("no_placeholder_proof",!/\b(?:sorry|admit|axiom)\b/.test(source));
  ok("no_by_contra",!/\bby_contra\b/.test(source));
  ok("no_reduce_procedure_rewrite",!/\b(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce(?:Mod|Div|Add)/s.test(source));
  ok("full_terminal10_equation",source.includes("(hmap : phase34Prefix D=E++[10])"));
  ok("actual_input_reverse1",source.includes("(hTr : exitCarry T.reverse 1=1)"));
  ok("actual_aligned_reverse1",source.includes("(hDr : exitCarry D.tail.reverse 1=1)"));
  ok("actual_output_reverse1",source.includes("(hEr : exitCarry E.tail.reverse 1=1)"));
  ok("true_symbolic_low_inlet",source.includes("aligned S (b/10) 1"));
  ok("full_residual_terminal",source.includes("R=W++[10]"));
  ok("full_length_short_word_guard",source.includes("R.length=L.length+1"));
  ok("state_rewrite_before_unfold",source.includes("rw [h9] at hs\n    simpa [PhaseThirtyThreeHeadState] using hs"));
  ok("same_trace_reuse",source.includes("returning_phase31_thirty_eight_trace Q h"));
  ok("same_trace_head2_append",source.includes("(Q 33).headD 0≠9 ∧ (Q 31).headD 0≠2"));
  ok("native_not_claimed",report.execution.native_acceptance===false);
  ok("independent_peer_pending",report.execution.independent_source_review==="PENDING");
  for(const k of ["lean_compiler_calls","kernel_checker_calls","import_audit_execution_calls","accepted_proof_replays","object_reads","intake_calls","archive_reads"])
    ok("execution_zero:"+k,report.execution[k]===0);
  return {
    schema:"p196-phase33-nine-exclusion-author-validation/v1",
    status:"PASS_TEXT_HASH_HEADER_IMPORT_AND_BINDING_CHECKS",
    execution_context:"CLOUD_V8_TEXT_AND_HASH_ONLY",
    source_sha256:reg.sha256,
    checks_passed:checks.length,checks,
    native_execution:false,mathematical_or_kernel_acceptance_claim:false
  };
}
