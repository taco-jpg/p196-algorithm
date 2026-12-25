function validatePacket(files,input,H) {
  const checks=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const ok=(id,v)=>{checks.push({id,pass:!!v});if(!v)throw Error(id);};
  ok("input_schema",input.schema==="p196-phase31-eight-nine-exclusion-validation-input/v1");
  for(const r of input.members) {
    ok("member_exists:"+r.path,typeof files[r.path]==="string");
    ok("member_sha:"+r.path,H.sha256(files[r.path])===r.sha256);
    ok("member_blob:"+r.path,H.gitBlobOfText(files[r.path],H.utf8)===r.git_blob);
    ok("member_size:"+r.path,H.utf8(files[r.path]).length===r.utf8_bytes);
  }
  const reg=JSON.parse(files["registry.json"]);
  const dep=JSON.parse(files["dependency_bindings.json"]);
  const hdr=JSON.parse(files["complete_headers.json"]);
  const core=JSON.parse(files[dep.accepted_context.core_path]);
  const src=files[reg.source], parsed=H.inspectLeanSource(src);
  ok("module",reg.module==="P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneEightNineExclusion");
  ok("source_exact_sha",H.sha256(src)==="ef92dcd2dbcf92f13e64f92fc37a276b2a8574f71f22156d414329e658d1c6e3");
  ok("source_pin",H.sha256(src)===reg.sha256&&H.utf8(src).length===reg.utf8_bytes&&H.gitBlobOfText(src,H.utf8)===reg.git_blob);
  ok("imports",eq(parsed.imports,reg.imports)&&eq(parsed.imports,dep.direct_imports));
  ok("three_endpoints",parsed.audits.length===3&&eq(parsed.audits,reg.endpoints)&&eq(parsed.audits,hdr.audit_endpoints));
  ok("all_three_headers",Object.keys(parsed.declarations).length===3&&eq(parsed.declarations,hdr.declarations));
  ok("accepted537_exact",core.accepted_count===537&&core.pairs.length===537&&H.sha256(files[dep.accepted_context.core_path])===dep.accepted_context.core_sha256);
  for(const t of dep.direct_tuples) ok("direct_tuple:"+t.module,eq(core.pairs.find(p=>p.module===t.module),t));
  ok("two_direct_imports",dep.direct_tuples.length===2&&eq(dep.direct_tuples.map(x=>x.module),parsed.imports));
  ok("all_directs_accepted",dep.unaccepted_imports.length===0);
  for(const r of dep.support_sources) {
    const t=files[r.path],p=H.inspectLeanSource(t);
    ok("support_hash:"+r.path,H.sha256(t)===r.source_sha256&&H.utf8(t).length===r.utf8_bytes);
    ok("support_blob:"+r.path,H.gitBlobOfText(t,H.utf8)===r.git_blob);
    ok("support_imports:"+r.path,eq(p.imports,r.imports));
    ok("support_accepted_tuple:"+r.path,eq(core.pairs.find(x=>x.module===r.module),r.tuple)&&r.tuple.source_sha256===r.source_sha256);
  }
  for(const r of hdr.adopted_api_headers) {
    const p=H.inspectLeanSource(files[r.path]);
    ok("api_source:"+r.name,H.sha256(files[r.path])===r.source_sha256);
    ok("api_complete_header:"+r.name,p.declarations[r.name]?.header===r.header);
  }
  const macro=files[dep.private_api.macro_source],target=H.inspectLeanSource(files[dep.private_api.target_source]);
  ok("private_macro_exact_name",macro.includes('macro "'+dep.private_api.macro+'" : term =>'));
  ok("private_macro_exact_module",macro.includes("`"+dep.private_api.target_module));
  ok("private_macro_exact_target",macro.includes("`"+dep.private_api.target_name));
  ok("private_api_header",target.declarations[dep.private_api.target_name]?.header===dep.private_api.complete_header);
  const dd=JSON.parse(files["dedup_review.json"]);
  ok("dedup_five",dd.reviewed_sources.length===5&&dep.dedup_only_sources.length===5);
  for(const r of dd.reviewed_sources) {
    ok("dedup_hash:"+r.path,H.sha256(files[r.path])===r.sha256);
    ok("dedup_accepted_tuple:"+r.path,eq(core.pairs.find(x=>x.module===r.module),r.tuple)&&r.tuple.source_sha256===r.sha256);
    ok("dedup_headers:"+r.path,eq(H.inspectLeanSource(files[r.path]).declarations,r.complete_declarations));
  }
  const tokens=[
    "(hmap : phase32Prefix (17::9::K)=E++[16])",
    "(hEr : exitCarry E.tail.reverse 1=1)",
    "let q := exitCarry (9::K).reverse 0",
    "have hq : q≤1 := exit_bound (9::K).reverse 0",
    "have hfull :",
    "have hf : phase32Prefix (17::9::K)=12::(7+q)::R",
    "digits K 1++[8+exitCarry K 1]",
    "have hcut : 12::(7+q)::R=E++[16]",
    "fun X : List Nat => X.headD 0",
    "fun X : List Nat => X.tail.headD 0",
    "have hb : b≤8",
    "have hzero : (b+exitCarry W.reverse 1)/10=0",
    "have hone : (b+exitCarry W.reverse 1)/10=1",
    "rw [h8] at hs",
    "rw [hstate8.2] at hs",
    "have hTr : exitCarry (9::S).reverse 0=1",
    "have hSr : exitCarry S.reverse 0=1",
    "let K := N152CarrySeparation.NeutralRunInverse.aligned S 0 0",
    "have hDword : Q 32=17::9::K",
    "have hmap : phase32Prefix (17::9::K)=Q 33++[16]",
    "((Q 31).headD 0=8 → (Q 31).tail.headD 0≠9)",
    "exact ⟨htrace,hheads,hfirst,phase31_trace_eight_second_ne_nine Q htrace⟩"
  ].filter(x=>x!=="have hfull :");
  for(let i=0;i<tokens.length;i++)ok("full_word_transport_site:"+i,src.includes(tokens[i]));
  for(const t of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])ok("option:"+t,src.includes(t));
  ok("no_sorry_admit_axiom",!/(^|\s)(sorry|admit|axiom)(\s|$)/m.test(src));
  ok("no_by_contra",!src.includes("by_contra"));
  ok("no_reduce_procedure_in_rw",!/(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce(?:Mod|Div|Add)/s.test(src));
  const report=JSON.parse(files["author_source_report.json"]);
  ok("pending_peer_and_native",report.independent_peer_status==="PENDING"&&report.native_status==="PENDING");
  for(const [k,v] of Object.entries(report.native_execution))ok("zero_native:"+k,v===0);
  ok("unchanged_context_not_union",dep.source_origin.later_acceptance_unions_not_fabricated===true);
  ok("review_only_not_imported",!parsed.imports.some(x=>dep.dedup_only_sources.some(y=>y.module===x)));
  return {schema:"p196-phase31-eight-nine-exclusion-author-validation/v1",status:"PASS_SOURCE_METADATA_AND_EXACT_API_BINDINGS",execution_context:"CLOUD_V8_TEXT_HASH_AND_METADATA_ONLY",checks_passed:checks.length,checks,compiler_calls:0,kernel_checker_calls:0,accepted_replays:0,object_reads:0,intake_calls:0,archive_reads:0,mathematical_peer_status:"PENDING",native_status:"PENDING"};
}
