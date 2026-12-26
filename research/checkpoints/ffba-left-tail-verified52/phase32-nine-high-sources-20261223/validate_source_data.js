function validate(docs,H){
  const checks=[]; const ck=(name,ok)=>checks.push({name,pass:!!ok});
  const parse=p=>JSON.parse(docs[p]);
  const source=docs["RootEightPhaseThirtyTwoNineHighSources.lean"];
  const ins=H.inspectLeanSource(source),reg=parse("registry.json");
  ck("exact_source_sha",H.sha256(source)==="866f92947d5fd953185763340c20aed3e7e0804eb2176e9bc633de994ffcc67a");
  ck("exact_source_git_blob",H.gitBlobOfText(source,H.utf8)==="4d4af845dc998fe0e36baedd74d7b71e5de381f1");
  ck("exact_source_bytes",H.utf8(source).length===7952);
  ck("sole_pending_direct_import",JSON.stringify(ins.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoNineSources"]));
  ck("three_audit_names",ins.audits.length===3&&JSON.stringify(ins.audits)===JSON.stringify(reg.endpoints));
  ck("source_only_registry",reg.status==="SOURCE_ONLY_NATIVE_PENDING");
  ck("four_declarations",Object.keys(ins.declarations).length===4);
  const heads=parse("complete_headers.json");
  for(const [name,row] of Object.entries(heads)){
    ck(name+":complete_header",ins.declarations[name]?.header===row.header);
    ck(name+":header_sha",H.sha256(row.header)===row.sha256);
  }
  ck("no_placeholder_proof",!/(?:^|\n)\s*(?:sorry|admit|axiom)\b/.test(source));
  ck("no_external_execution_tactic",!/(native_decide|run_tac|unsafe|extern|IO\.)/.test(source));
  for(const line of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])ck(line,source.includes(line));
  const required=[
    "hmap : phase30AfterSecond L u=15::S",
    "change (10:Nat)=15 at hh",
    "(f+u/10)%10+(u+q)%10=15",
    "ffba_head8_phase30_digit_preimage f r 7",
    "have hpre : f=7 ∨ f=16",
    "have hhigh : 6≤(f+r)%10",
    "digits M ((f+u/10)/10)++[2+exitCarry M ((f+u/10)/10)]",
    "ffba_twelve_nine_nine_reverse_digits_cons f M 0",
    "phase32_nine_actual_source 1 S M A",
    "NineEarlierSources 1 S M A ∧",
    "hSf : exitCarry S 1=0",
    "hSr : exitCarry S.reverse 0=0",
    "hmap32 : phase32AfterSecond M 10 1=(9::A)++[16]",
    "phase32AfterSecond R 17 1=A++[16]",
    "R.length=A.length",
    "exitCarry T.reverse 0=0",
    "exitCarry T 0=0",
    "R=N152CarrySeparation.NeutralRunInverse.aligned T 0 0",
    "SecondNineCompleteTrace Q ∧",
    "have hkeep := hwhole",
    "hrow12 : Q 12=P++[2]",
    "h8 : (Q 31).headD 0=8",
    "h9 : (Q 33).tail.headD 0=9",
    "hthird9 : (Q 33).tail.tail.headD 0=9",
    "Q 31=8::15::8::T",
    "Q 32=17::10::17::R",
    "Q 33=12::9::9::A",
    "phase32_ten_complete_charge M (9::A) hM hmap32"
  ];
  for(const text of required)ck("retained_contract:"+text,source.includes(text));
  ck("no_extra_suffix_nonempty",!/(?:hTne|hRne|hAne|T≠\[\]|R≠\[\]|A≠\[\])/.test(source));
  ck("no_known_rw_simp_procedure_pattern",!/\b(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce(?:Mod|Div|Add)/.test(source));
  ck("no_by_contra_environment_dependency",!/\bby_contra\b/.test(source));
  const core=parse("authority/core580.json"),dep=parse("accepted_dependency_bindings.json");
  const orig=parse("authority/accepted581_new_original_pass.json"),ar=parse("authority/accepted581_review.json");
  ck("core580_exact",H.sha256(docs["authority/core580.json"])==="dce19637a90aaf8c549e5485f772c1541a8ce3b091b9250849ce5f646e8ce8e0"&&core.accepted_count===580&&core.pairs.length===580);
  ck("accepted581_original_sha",H.sha256(docs["authority/accepted581_new_original_pass.json"])==="c1e67bed48cdd35cf1d47221a4034ebf2a8d66e8ae277d7ae9c5b46b3966bc1a");
  ck("accepted581_original_annex_link",H.sha256(docs["authority/accepted581_new_original_pass.json"])===ar.outputs["new_original_pass.json"].sha256);
  ck("accepted581_metadata_only_annex",ar.accepted_count===581&&ar.proof_calls===0&&ar.archive_calls===0);
  ck("accepted581_original_context",orig.accepted_context.count===580&&orig.accepted_context.accepted_core_sha256===H.sha256(docs["authority/core580.json"]));
  ck("accepted581_original_receipt",orig.receipt_sha256==="772a4968781b66e307b571f895aa0345aea6b86ef0809e74f6d477af5fd5240c");
  ck("accepted581_original_object",orig.object_sha256==="dbf288fea3f5ec89ff197a367516c420206f642f444f432200d0e44caa2d7eb5");
  ck("seventeen_full_accepted_snapshots",dep.tuples.length===17);
  ck("no_catalog_reconstruction",dep.current_catalog_not_reconstructed===true&&dep.accepted_proof_replays===0);
  for(const t of dep.tuples){
    const s=docs[t.source_path],i=H.inspectLeanSource(s);
    ck(t.module+":source_sha",H.sha256(s)===t.source_sha256);
    ck(t.module+":source_size",H.utf8(s).length===t.source_bytes);
    ck(t.module+":git_blob",H.gitBlobOfText(s,H.utf8)===t.git_blob);
    ck(t.module+":imports",JSON.stringify(i.imports)===JSON.stringify(t.imports));
    const r=core.pairs.find(x=>x.module===t.module);
    ck(t.module+":accepted_authority",r?r.source_sha256===t.source_sha256&&r.object_sha256===t.object_sha256&&JSON.stringify(r.imports)===JSON.stringify(t.imports):orig.module===t.module&&orig.source_sha256===t.source_sha256&&orig.object_sha256===t.object_sha256);
  }
  const apis=parse("api_contracts.json");ck("ten_complete_supplier_headers",apis.length===10);
  for(const a of apis){
    ck(a.name+":exact_header",H.inspectLeanSource(docs[a.path]).declarations[a.name]?.header===a.header);
    ck(a.name+":header_sha",H.sha256(a.header)===a.header_sha256);
    ck(a.name+":supplier_source_sha",H.sha256(docs[a.path])===a.source_sha256);
  }
  const defs=parse("complete_definitions.json");ck("fourteen_full_definition_bodies",defs.length===14);
  for(const d of defs){
    ck(d.name+":complete_body_present",docs[d.path].includes(d.full_text)&&d.full_text.includes("\n"));
    ck(d.name+":definition_sha",H.sha256(d.full_text)===d.sha256);
  }
  const macros=parse("api_macro_contracts.json");ck("three_full_macro_bindings",macros.length===3);
  for(const m of macros){
    ck(m.name+":defining_full_source",m.full_defining_source_in_packet&&docs[m.path].includes(m.complete_macro)&&H.sha256(docs[m.path])===m.source_sha256);
    ck(m.name+":full_target_body",m.full_target_body_in_packet&&!!H.inspectLeanSource(docs[m.target_path]).declarations[m.target_name]);
    ck(m.name+":private_target_name",m.complete_macro.includes(m.target_name));
  }
  const p=parse("prerequisite_binding.json"),ps=docs["prerequisite/RootEightPhaseThirtyTwoNineSources.lean"];
  ck("fixed080_complete_source",H.sha256(ps)==="080716d1e588ad46b552a4ae652f5c1652c681c135e9fd543c383ef2443716e2"&&H.utf8(ps).length===9783);
  ck("fixed080_manifest",H.sha256(docs["prerequisite/manifest.json"])==="f2954332676ddaa2e78f0852a8a0070ea3979e3d57137b198ac24adb950be78e");
  ck("fixed080_binding",H.sha256(docs["prerequisite/publication_binding.json"])==="378063dfb35574bda998ef468b80d5ec3e54c3bd6d1ce7ee712c9ccb786ef434");
  ck("fixed080_actual_commit",p.commit==="d8113fa1eed9e7b050a882727532bcfed54432c8"&&p.tree==="9919d02af784404b49c6bc930da49de88c1a49ef");
  ck("prerequisite_pending_honestly",p.status==="STATIC_PEER_PASS_NATIVE_PENDING"&&p.accepted_object_sha256===null&&p.original_success_receipt===null);
  ck("old_macro_disclosure_preserved",parse("prerequisite/api_macro_contracts.json").digit_preimage_macro.full_defining_source_serialized===false);
  const annex=parse("provenance/phase28_full_source_annex.json");
  ck("full7c409_supplement",H.sha256(docs[annex.source_path])===annex.source_sha256&&H.gitBlobOfText(docs[annex.source_path],H.utf8)===annex.git_blob&&H.utf8(docs[annex.source_path]).length===7256);
  const recovery=parse("provenance/earlier_sources_recovery_handoff.json");
  ck("full87fb_recovery_text",recovery.source.text===docs["support/RootEightPhaseThirtyThreeTwelveEarlierSources.lean"]);
  ck("full87fb_exact_sha",H.sha256(recovery.source.text)==="87fb6fbf64895c81d4e588f7d51693f80c42039388696fb81041d14334569578");
  const peer=parse("adopted_reviews/phase32_nine_environment_review.json");
  ck("full_prerequisite_peer_exact",H.sha256(docs["adopted_reviews/phase32_nine_environment_review.json"])==="a4e31d19962b3ad6268eef52b142a95712ecbbe23f4c1f57623ff646bdeb5145");
  ck("peer_pass_current080",peer.status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API"&&peer.subject.sha256===p.source.sha256&&peer.source_status==="SOURCE_ONLY_NATIVE_PENDING"&&peer.submitted_source_changed===false);
  ck("peer_binding_exact",H.sha256(docs["adopted_reviews/phase32_nine_environment_publication_binding.json"])==="5aadfbc233909ea3a35b6b61c2092d5ce3fd55f608860b73b8498ee3bb2cd56b");
  const scope=parse("scope_and_claims.json");
  ck("author_cloud_text_only",scope.metadata_execution_context==="CLOUD_V8_TEXT_DATA_ONLY"&&scope.proof_compiler_checker_calls===0&&scope.object_reads===0&&scope.archive_reads===0);
  ck("no_whole_branch_claim",scope.scope_boundaries.whole_head8_exclusion===false&&scope.scope_boundaries.whole_J0_exclusion===false&&scope.scope_boundaries.cycle_realization===false);
  ck("removed_actual_row",JSON.stringify(scope.removed_row)===JSON.stringify({s:1,source_head:3,source_reverse_tail_outlet:1,aligned_head:8}));
  ck("retained_actual_row",JSON.stringify(scope.retained_high_row)===JSON.stringify({s:1,source_head:8,source_reverse_tail_outlet:0,aligned_head:17}));
  return {schema:"p196-phase32-nine-high-author-validation/v1",execution_context:"CLOUD_V8_TEXT_DATA_ONLY",status:checks.every(x=>x.pass)?"PASS_SOURCE_TEXT_HASH_AND_API":"FAIL_METADATA",checks,checks_total:checks.length,checks_passed:checks.filter(x=>x.pass).length,native_execution:false,proof_calls:0,numerical_census_calls:0};
}
