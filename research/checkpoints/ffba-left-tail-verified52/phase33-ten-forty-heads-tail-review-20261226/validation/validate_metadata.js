function validateMetadata(H, docs, input) {
  const checks = [];
  function check(name, ok, evidence = null) {
    const row = {name, passed: !!ok};
    if (evidence !== null) row.evidence = evidence;
    checks.push(row);
    if (!ok) throw Object.assign(new Error(name), {checks});
  }
  const equal = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const read = path => {
    check("file_present:"+path, typeof docs[path] === "string");
    return docs[path];
  };
  for (const pin of input.input_files) {
    const text = read(pin.path);
    check("sha256:"+pin.path, H.sha256(text) === pin.sha256);
    check("git_blob:"+pin.path, H.gitBlobOfText(text,H.utf8) === pin.git_blob);
    check("utf8_bytes:"+pin.path, H.utf8(text).length === pin.utf8_bytes);
  }
  const source = docs[input.source_path];
  check("subject_fixed_sha256", H.sha256(source) === input.source_sha256);
  check("subject_fixed_git_blob", H.gitBlobOfText(source,H.utf8) === input.source_git_blob);
  check("subject_fixed_size", H.utf8(source).length === input.source_utf8_bytes);
  check("subject_full_git_readback_recorded", input.source_git_readback_exact === true);
  const parsed = H.inspectLeanSource(source);
  const frozenHeaders = JSON.parse(docs["subject_headers.json"]);
  check("subject_full_headers_and_audits_bound", equal(parsed,frozenHeaders));
  check("subject_three_public_audits", parsed.audits.length === 3);
  check("subject_four_declarations", Object.keys(parsed.declarations).length === 4);
  check("subject_no_axiom_or_admit_source", !/^\s*(axiom|sorry|admit)\b/m.test(source) && !/\b(sorry|admit)\b/.test(source));
  check("autoImplicit_false", source.includes("set_option autoImplicit false"));
  check("async_false", source.includes("set_option Elab.async false"));
  check("recursion_limit_unchanged_author_value", source.includes("set_option maxRecDepth 10000"));
  check("heartbeat_limit_unchanged_author_value", source.includes("set_option maxHeartbeats 4000000"));
  check("no_known_rw_simp_procedure_pattern", !/\b(?:rw|rewrite)\s*\[[^\]]*\bNat\.reduce(?:Mod|Div|Add)\b/s.test(source));
  check("no_by_contra_tactic", !/\bby_contra\b/.test(source));
  const coreText=docs["context/accepted553_core.json"], core=JSON.parse(coreText);
  check("exact_adopted_core_sha",H.sha256(coreText)===input.accepted_core_sha256);
  check("exact_553_count",core.accepted_count===553 && core.pairs.length===553);
  const map=new Map(core.pairs.map(r=>[r.module,r]));
  check("unique_accepted_module_names",map.size===553);
  check("subject_not_preaccepted",!map.has(input.module));
  const assessed=JSON.parse(docs["context/accepted553_original_evidence_review.json"]);
  check("core_assessor_original_evidence_only",assessed.status==="PASS_ORIGINAL_EVIDENCE_ONLY");
  check("core_assessor_exact_output",assessed.outputs["core553.json"].sha256===input.accepted_core_sha256);
  check("core_assessor_preserves_incomplete544",assessed.original544_whole_gate_passed===false);
  check("core_assessor_no_new_proof_calls",assessed.proof_calls===0 && assessed.archive_calls===0);
  const deps=JSON.parse(docs["dependency_bindings.json"]);
  check("direct_import_order_exact",equal(parsed.imports,deps.imports));
  check("exact_two_direct_imports",deps.imports.length===2);
  check("fourteen_reviewed_api_snapshots",deps.reviewed_api_snapshots.length===14);
  for(const row of deps.reviewed_api_snapshots) {
    const t=docs[row.path], p=H.inspectLeanSource(t), accepted=map.get(row.module);
    check("support_source_hash:"+row.module,H.sha256(t)===row.source_sha256);
    check("support_git_blob:"+row.module,H.gitBlobOfText(t,H.utf8)===row.git_blob);
    check("support_size:"+row.module,H.utf8(t).length===row.utf8_bytes);
    check("support_accepted_tuple:"+row.module,equal(accepted,row.tuple));
    check("support_exact_import_order:"+row.module,equal(p.imports,accepted.imports));
    check("support_core_source_sha:"+row.module,accepted.source_sha256===row.source_sha256);
  }
  for(const row of deps.direct_accepted_tuples)
    check("direct_full_tuple:"+row.module,equal(map.get(row.module),row));
  const visited=new Set(), external=new Set();
  function visit(n) {
    if(visited.has(n)||external.has(n))return;
    const r=map.get(n);
    if(!r) {check("external_not_missing_project:"+n,!n.startsWith("P196."));external.add(n);return;}
    visited.add(n);r.imports.forEach(visit);
  }
  parsed.imports.forEach(visit);
  check("transitive_accepted_closure_exact",equal([...visited].sort(),deps.accepted_transitive_modules));
  check("external_standard_imports_exact",equal([...external].sort(),deps.external_standard_imports));
  const api=JSON.parse(docs["api_contracts.json"]);
  check("seven_complete_supplier_headers",api.theorem_headers.length===7);
  check("eight_complete_supplier_definitions",api.definitions.length===8);
  for(const row of api.theorem_headers) {
    const t=docs[row.path], p=H.inspectLeanSource(t);
    check("supplier_header:"+row.name,p.declarations[row.name]?.header===row.header);
    check("supplier_header_sha:"+row.name,H.sha256(row.header)===row.header_sha256);
    check("supplier_header_source:"+row.name,H.sha256(t)===row.source_sha256);
  }
  for(const row of api.definitions) {
    check("supplier_definition:"+row.name,docs[row.path].includes(row.text));
    check("supplier_definition_sha:"+row.name,H.sha256(row.text)===row.sha256);
    check("supplier_definition_source:"+row.name,H.sha256(docs[row.path])===row.source_sha256);
  }
  const priv=api.private_api;
  check("private_macro_named_in_supplier",docs[priv.macro_source].includes(priv.macro));
  check("private_target_complete_header",H.inspectLeanSource(docs[priv.target_source]).declarations[priv.target_name]?.header===priv.complete_header);
  check("private_macro_used_only_existing_name",source.includes(priv.macro+" 5") && source.includes(priv.macro+" g"));
  const alias=JSON.parse(docs["support/lean419_length_eq_zero_alias.json"]);
  check("lean419_length_alias_present",alias.text.includes("abbrev length_eq_zero := @length_eq_zero_iff"));
  check("lean419_alias_exact_source_hash",alias.full_source_sha256==="2c527a7b8bae9c624deda318fa2074f7713cf634fbc5dcb1f43e66a4958ed7fc");
  const allowed=new Set(["propext","Classical.choice","Quot.sound"]);
  for(const original of input.originals) {
    const base="originals/"+original.group+"/";
    const result=JSON.parse(docs[base+"original_result.json"]);
    const receipt=JSON.parse(docs[base+"receipt.json"]);
    const snap=docs[base+"source.lean"], p=H.inspectLeanSource(snap);
    const tuple=map.get(result.module);
    check("original_source_sha:"+original.group,H.sha256(snap)===original.source_sha256 && result.source_sha256===original.source_sha256);
    check("original_receipt_sha:"+original.group,H.sha256(docs[base+"receipt.json"])===original.receipt_sha256 && result.receipt_sha256===original.receipt_sha256);
    check("original_object_pin:"+original.group,result.object_sha256===original.object_sha256 && receipt.olean_sha256===original.object_sha256);
    check("original_core_tuple:"+original.group,tuple.source_sha256===original.source_sha256 && tuple.object_sha256===original.object_sha256 && equal(tuple.imports,p.imports));
    check("original_receipt_source_and_module:"+original.group,receipt.module===result.module && receipt.source_sha256===original.source_sha256);
    check("original_pass_unchanged:"+original.group,receipt.passed===true && receipt.source_unchanged===true && receipt.axiom_audit_passed===true);
    check("original_actual_context:"+original.group,result.accepted_context.count===original.count);
    check("original_no_imported_audit_claim:"+original.group,result.separate_imported_audit_claimed===false);
    check("original_no_accepted_replay:"+original.group,result.accepted_context.accepted_compilations===0 && result.accepted_context.accepted_replays===0);
    check("original_two_steps:"+original.group,receipt.steps.length===2);
    for(const step of receipt.steps) {
      check("original_step_exit:"+original.group+":"+step.name,step.exit_code===0);
      check("original_step_log:"+original.group+":"+step.name,H.sha256(docs[base+(step.name==="compile"?"compile.log":"official_kernel_replay.log")])===step.log_sha256);
    }
    check("original_step_names:"+original.group,equal(receipt.steps.map(s=>s.name),["compile","official_kernel_replay"]));
    check("original_audit_names:"+original.group,equal(Object.keys(receipt.axioms).sort(),p.audits.slice().sort()) && p.audits.length===original.expected_audits);
    check("original_result_audits:"+original.group,equal(receipt.axioms,result.axioms));
    for(const [n,ax] of Object.entries(receipt.axioms))
      check("original_allowed_axioms:"+n,ax.length>0 && new Set(ax).size===ax.length && ax.every(x=>allowed.has(x)));
    check("original_not_p196_decision:"+original.group,result.p196_decided===false);
  }
  check("following_peer_exact_sha",H.sha256(docs["adopted_reviews/following_environment_review.json"])==="718c8ab0271e970926d074960e0914fc3733d846d63b457fdb112a3e5f9d6540");
  check("forty_peer_exact_sha",H.sha256(docs["adopted_reviews/forty_cap_review.json"])==="10d8c51ac3ec4bd5dce0699c2cd943f8eada55951a3a02cdeb58a50103c8e48f");
  const sourceAnchors={
    coefficient_two:"(digits A 0++[2+exitCarry A 0])",
    full_terminal_input:"(hmap : phase18Prefix (5::g::A)=V++[4])",
    full_terminal_output:"phase36AfterSecond A g=S++[4]",
    exact_suffix_length:"S.length=A.length",
    nil_and_singleton_guards:"cases V with\n  | nil =>",
    second_short_word_guard:"cases V1 with\n    | nil =>",
    actual_reverse_bit:"let q := exitCarry A.reverse 0",
    true_quotient:"have hgq : (g+q)/10=0",
    same_suffix_head_map:"L.headD 0=9+2*g+exitCarry S.reverse 0",
    bounded_actual_aligned_word:"(hR : bounded R)",
    actual_reverse_of_R:"have hRr : exitCarry R.reverse 0=1",
    original_trace_saved:"have hkeep := hprior",
    original_following_saved:"have hfollowKeep := hfollow",
    same_W_aligned:"let A := N152CarrySeparation.NeutralRunInverse.aligned W 1 1",
    bounded_Q36_and_full_map:"hQ36,hm36,hQ37",
    same_T_identification:"have hTword : T=(5+g)::S",
    exact_physical_carry:"(exitCarry (Q 39).tail.reverse 1)",
    nil_L_actual_port_closes:"| nil => simp [exitCarry] at hLf",
    exact_prior_exclusions:"obtain ⟨_,_,_,_,_,_,_,hne,hforce⟩ := hprior.2.2",
    full_prior_output:"exact ⟨hkeep.1,hkeep.2.1,hkeep.2.2,hfollowKeep,W,A,S",
    row0:"(g=0 ∧ c=1 ∧ k=1 ∧ a=10 ∧ x=1)",
    row1:"(g=1 ∧ c=0 ∧ k=0 ∧ a=11 ∧ x=2)",
    row2:"(g=1 ∧ c=0 ∧ k=1 ∧ a=11 ∧ x=3)",
    row3:"(g=1 ∧ c=1 ∧ k=0 ∧ a=12 ∧ x=4)",
    row4:"(g=1 ∧ c=1 ∧ k=1 ∧ a=12 ∧ x=5)"
  };
  for(const [name,text] of Object.entries(sourceAnchors))
    check("reviewed_full_source_anchor:"+name,source.includes(text));
  const location=JSON.parse(docs["author_metadata/source_locator_status.json"]);
  check("author_commit_not_invented",location.status==="SOURCE_GIT_BLOB_EXACT_AUTHOR_TREE_LOCATOR_PENDING");
  const manifest=JSON.parse(docs["author_metadata/publication_manifest.json"]);
  const authorRow=manifest.files.find(r=>r.git_blob===input.source_git_blob);
  check("author_local_manifest_exact_source",authorRow?.sha256===input.source_sha256 && authorRow.bytes===input.source_utf8_bytes);
  check("review_execution_is_text_only",input.execution_context==="CLOUD_V8_TEXT_HASH_METADATA_ONLY" && input.runtime_calls===0 && input.source_changes===0);
  return {schema:"p196-ten-forty-heads-independent-data-validation/v1",status:"PASS",execution_context:input.execution_context,checks_passed:checks.length,checks_failed:0,checks,proof_calls:0,compiler_calls:0,checker_calls:0,object_reads:0,source_changes:0};
}
