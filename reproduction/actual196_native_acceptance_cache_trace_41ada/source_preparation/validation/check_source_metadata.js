return function validate(input, H) {
  const checks = [];
  const eq = (a,b) => H.json(a) === H.json(b);
  const add = (name, pass, detail) => checks.push({name, pass:!!pass, ...(detail === undefined ? {} : {detail})});
  const files=input.files, source=files[input.lean_path].raw;
  const parse=path=>JSON.parse(files[path].raw);
  for (const [path,file] of Object.entries(files)) {
    add("raw_identity:"+path,eq(H.identity(file.raw),file.id));
    add("safe_path:"+path,!path.startsWith("/")&&!path.split("/").includes("..")&&!path.includes("\\"));
  }
  add("exact_source_identity",eq(H.identity(source),input.source));
  add("exact_parent_import",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[input.parent_module]));
  add("exact_namespace",source.includes("namespace "+input.namespace+"\n")&&source.trimEnd().endsWith("end "+input.namespace));
  add("no_unproved_declarations",!/^axiom\b|^constant\b|^opaque\b|\bsorry\b|\badmit\b/m.test(source));
  add("no_execution_or_unsafe_shortcut",!/^#eval|^#reduce|^unsafe\b|\bnative_decide\b/m.test(source));
  add("no_new_choice_or_allocation",!/\bClassical\.choose\b|\bchoose\b|\bnoncomputable\b|\bnewId\b/.test(source));
  const declarations=[...source.matchAll(/^theorem ([a-z_]+)([\s\S]*?) :=(?: by)?/gm)].map(m=>({name:m[1],qualified_name:input.namespace+"."+m[1],full_type:m[0].replace(/ :=(?: by)?$/,""),status:"UNCOMPILED"}));
  const statements=parse("endpoint_statements.json");
  add("exact_four_public_statements",eq(declarations,statements.endpoints)&&declarations.length===4);
  const endpointPlan=parse("endpoint_plan.json");
  add("endpoint_order",eq(endpointPlan.endpoints,declarations.map(x=>x.name)));
  add("print_order",eq([...source.matchAll(/^#print axioms ([a-z_]+)$/gm)].map(m=>m[1]),endpointPlan.endpoints));
  add("qualified_endpoint_order",eq(endpointPlan.qualified_endpoints,declarations.map(x=>x.qualified_name)));
  add("no_fake_actual_audits",endpointPlan.actual_audit_results===null&&endpointPlan.target_compiled===false);
  const inv=parse("import_inventory.json"), oldInv=parse("reference/bridge_import_inventory.json");
  add("all_30_original_pairs_unchanged",eq(inv.modules,oldInv.modules)&&inv.modules.length===30);
  for(const row of inv.modules) {
    add("accepted_source_pin:"+row.module,/^[a-f0-9]{64}$/.test(row.source_sha256)&&Number.isInteger(row.source_bytes)&&row.source_bytes>0);
    add("accepted_object_pin:"+row.module,/^[a-f0-9]{64}$/.test(row.object_sha256)&&Number.isInteger(row.object_bytes)&&row.object_bytes>0);
  }
  add("counts",inv.accepted_import_module_count===30&&inv.pending_import_module_count===4&&inv.all_import_module_count===34&&inv.target_closure_module_count===35);
  add("inventory_source_pin",eq(inv.source,input.source));
  add("target_actuals_null",inv.actual_object===null&&inv.actual_compile_receipt===null&&inv.actual_official_receipt===null&&inv.target_compiled===false);
  const graph=new Map([...inv.modules,...inv.pending_modules].map(x=>[x.module,x.direct_p196_imports]));
  graph.set(input.module,inv.direct_p196_imports);
  const seen=new Set(), visiting=new Set();
  function visit(name) {
    if(visiting.has(name))throw Error("cyclic import graph");
    if(seen.has(name))return;
    if(!graph.has(name))throw Error("missing graph module "+name);
    visiting.add(name);
    for(const child of graph.get(name))visit(child);
    visiting.delete(name);seen.add(name);
  }
  visit(input.module);
  add("exact_35_graph_closure",seen.size===35&&graph.size===35);
  add("exact_parent_only_direct_import",eq(inv.direct_p196_imports,[input.parent_module]));
  for(const row of inv.pending_modules) {
    add("pending_source_pin:"+row.module,/^[a-f0-9]{64}$/.test(row.source.sha256)&&row.source.bytes>0);
    add("pending_FULL:"+row.module,row.actual_full_acceptance===null&&row.actual_official_receipt===null);
  }
  const bridge=inv.pending_modules.find(x=>x.module===input.parent_module);
  const parentReview=parse("reference/bridge_source_api_review.json");
  add("parent_source_exact",eq(bridge.source,files["reference/NativeEdgeAdmissionBridge.lean.txt"].id));
  add("parent_review_source_exact",parentReview.source_sha256===bridge.source.sha256&&parentReview.source_bytes===bridge.source.bytes);
  add("parent_review_status",parentReview.status==="PASS_NATIVE_EDGE_ADMISSION_BRIDGE_SOURCE_API"&&parentReview.target_compiled===false);
  add("parent_review_identity",eq(bridge.source_api_review,files["reference/bridge_source_api_review.json"].id));
  const contract=parse("semantic_contract.json"), record=parse("source_record.json");
  add("source_only_contract",contract.status==="UNCOMPILED_SOURCE_ONLY"&&contract.source_only&&contract.execution_authorized===false);
  add("source_only_record",record.status==="UNCOMPILED_SOURCE_ONLY"&&record.target_compiled===false&&record.execution_authorized===false);
  add("same_objects",Object.values(contract.same_objects).every(v=>v===true)&&Object.keys(contract.same_objects).length===7);
  add("no_whole_formula_claim",contract.whole_native_CNF_equivalence===false&&contract.actual_pool_snapshot_verified===false&&contract.python_interpreter_verified===false&&contract.P196==="UNRESOLVED");
  for(const key of ["subject_calls","proof_calls","compiler_calls","original_intake_calls"])add("zero_calls:"+key,contract[key]===0&&record[key]===0);
  add("all_four_actual_boundaries_explicit",contract.remaining_obligations.length>=7&&contract.actual_trace_checked===false&&contract.new_ID_allocation===false&&contract.new_witness===false&&contract.new_assignment===false);
  const mapping=parse("python_source_mapping.json"), python=files["reference/ice_sat.py.txt"].raw;
  add("exact_python_pin",eq(mapping.python_source,files["reference/ice_sat.py.txt"].id)&&files["reference/ice_sat.py.txt"].id.sha256===input.python_sha256);
  for(const row of mapping.rows) {
    const excerpt=files[row.reference_path].raw;
    add("python_exact_span:"+row.python,python.slice(row.start_offset,row.end_offset)===excerpt);
    add("python_span_pin:"+row.python,eq(H.identity(excerpt),{git_blob:row.git_blob,sha256:row.sha256,bytes:row.bytes}));
    add("python_start_line:"+row.python,python.slice(0,row.start_offset).split("\n").length===row.line_start);
  }
  add("actual_dictionary_return",files["reference/python/acceptance.py.txt"].raw.includes("if w in self.words:return self.words[w]"));
  add("actual_miss_lookup_then_store",files["reference/python/acceptance.py.txt"].raw.includes("a=self.v('accept',w); self.words[w]=a"));
  add("actual_source_then_target",files["reference/python/add_edge.py.txt"].raw.includes("self.clause([-self.acceptance(u),self.acceptance(v)])"));
  const literals=[
    ["numeric_value_rows","words : List (WordKey × Nat)"],
    ["literal_accept_key","row.2 = pool (.accept row.1.1 row.1.2)"],
    ["initial_positive_ids","decide (0 < row.2 ∧"],
    ["hit_absent_receipt","then decide (receipt = none)"],
    ["miss_positive_exact","decide (0 < value ∧ value = acceptanceId pool w)"],
    ["cached_return","then lookupWordId cache.words w.key"],
    ["miss_uses_receipt","else receiptId receipt"],
    ["no_receipt_zero_sentinel","| none => 0"],
    ["insertion_same_return","words := (w.key, returnedId cache w receipt) :: cache.words"],
    ["independent_rows_use_return","rowsWithId N pool w (returnedId cache w receipt)"],
    ["source_before_target_state","callCacheAfter (markedCache cache event.edge)\n    event.edge.source event.sourceLookup"],
    ["duplicate_no_reads","then decide (event.sourceLookup = none ∧ event.targetLookup = none)"],
    ["same_native_check","checkNativeEdge (forgetValues cache) event.edge &&"],
    ["current_state_recurse","checkReceiptedTrace pool (numericEdgeCacheAfter cache event) rest"],
    ["actual_coherence_initial_hyp","(hcache : cacheCheck pool cache = true)"],
    ["receipts_checker_hyp","(hcheck : checkReceiptedTrace pool cache events = true)"],
    ["same_M_rc_x_pool_label","checked_native_trace_preserves_same_assignment M hc rc x pool label"],
    ["same_old_assignment","(hold : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label) old)"],
    ["old_clauses_retained","(old ++ numericTraceDelta N pool cache events)"],
    ["trace_native_conclusion","checkNativeTrace (forgetValues cache) (events.map Event.edge) = true"],
    ["dependent_induction_reverted","revert hcheck hmember"],
    ["verified_decide_intro","apply decide_eq_true"]
  ];
  for(const[name,lit]of literals)add("literal:"+name,source.includes(lit));
  const body=(s,start,end)=>s.slice(s.indexOf(start),s.indexOf(end,s.indexOf(start))).split(":=").slice(1).join(":=").trim();
  const oldRows=body(files["reference/PrefixAcceptanceContinuation.lean.txt"].raw,"private def acceptanceRows","private def acceptanceRowRules");
  let newRows=body(source,"def rowsWithId","def numericCallDelta");
  newRows=newRows.replaceAll("w.reversedLetters","rev").replaceAll("w.slot","slot").replaceAll("(value,","(pool (.accept (letters rev) (nativeCenter slot)),");
  const strip=s=>s.replace(/\s+/g,"");
  add("independent_rows_become_exact_parent_only_after_ID_substitution",strip(oldRows)===strip(newRows));
  const edgeBlock=source.slice(source.indexOf("def numericEdgeDelta"),source.indexOf("private theorem target_cache_projection"));
  add("numeric_source_before_target",edgeBlock.indexOf("event.edge.source event.sourceLookup")<edgeBlock.indexOf("event.edge.target event.targetLookup"));
  add("implication_uses_numeric_returns",edgeBlock.includes("(returnedId (markedCache cache event.edge)")&&edgeBlock.includes("(returnedId (targetNumericCache cache event)"));
  const api=parse("proof_api_reference.json");
  add("Lean_version",api.lean_version==="4.19.0");
  add("six_verified_API_signatures",api.stdlib_signatures.length===6&&api.stdlib_signatures.every(x=>x.source_url.includes("/v4.19.0/")&&x.signature_line.includes(x.name.split(".").at(-1))));
  const dedup=parse("bounded_dedup.json");
  add("bounded_search_not_exhaustive",dedup.no_exhaustive_novelty_claim===true&&dedup.searches.length===4&&dedup.searches.every(x=>x.status==="fulfilled"&&x.results.length===0));
  add("no_duplicate_owner_reported",dedup.no_live_duplicate_known===true&&dedup.ownership.frontier_audit.includes("Only author"));
  const refinement=parse("history/source_refinement.json");
  const draftPaths=["history/draft0_uncompiled.lean.txt","history/draft1_uncompiled.lean.txt",input.lean_path];
  for(let i=1;i<refinement.drafts.length;i++) {
    let current=files[draftPaths[i-1]].raw;
    const edits=refinement.drafts[i].edits;
    for(let j=0;j<edits.length;j++) {
      const [before,after]=edits[j];
      add("author_refinement_unique:"+i+":"+j,current.split(before).length===2);
      current=current.replace(before,after);
    }
    add("author_refinement_forward:"+i,current===files[draftPaths[i]].raw);
    for(const[before,after]of [...edits].reverse())current=current.replace(after,before);
    add("author_refinement_inverse:"+i,current===files[draftPaths[i-1]].raw);
    const types=[...files[draftPaths[i-1]].raw.matchAll(/^theorem ([a-z_]+)([\s\S]*?) :=(?: by)?/gm)].map(m=>m[0].replace(/ :=(?: by)?$/,""));
    add("author_refinement_statements_unchanged:"+i,eq(types,declarations.map(x=>x.full_type)));
  }
  const failures=checks.filter(x=>!x.pass);
  return {schema:"p196-native-acceptance-cache-trace-author-source-metadata-checks-v1",status:failures.length?"FAIL":"PASS_SOURCE_METADATA_ONLY",source:input.source,checks,check_count:checks.length,failures:failures.length,all_checks_pass:failures.length===0,compiler_calls:0,proof_calls:0,subject_calls:0,original_intake_calls:0,Lean_elaborated:false};
};