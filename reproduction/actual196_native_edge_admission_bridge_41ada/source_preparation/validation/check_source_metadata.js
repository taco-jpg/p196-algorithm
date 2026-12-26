return function checkBridgeSourceMetadata(input, H) {
  const checks=[];
  const check=(name,pass)=>checks.push({name,pass:pass===true});
  const eq=(a,b)=>JSON.stringify(H.canonical(a))===JSON.stringify(H.canonical(b));
  const f=input.files,cfg=input.config,src=f[cfg.path].raw;
  for(const [path,row] of Object.entries(f)){
    const id=H.identity(row.raw);
    for(const key of ["git_blob","sha256","bytes"])check("identity."+path+"."+key,id[key]===row.id[key]);
  }
  const j=path=>JSON.parse(f[path].raw);
  const inv=j("import_inventory.json"),ep=j("endpoint_plan.json"),st=j("endpoint_statements.json"),sem=j("semantic_contract.json"),record=j("source_record.json"),api=j("proof_api_reference.json");
  check("source.identity",eq(H.identity(src),cfg.source));
  check("source.single_namespace",src.includes("namespace "+cfg.namespace+"\n")&&src.trimEnd().endsWith("end "+cfg.namespace));
  check("source.public_count",(src.match(/^theorem /gm)||[]).length===3);
  check("source.print_order",eq((src.match(/^#print axioms \S+/gm)||[]).map(x=>cfg.namespace+"."+x.slice(14)),ep.ordered_endpoints));
  check("source.imports",eq((src.match(/^import \S+/gm)||[]).map(x=>x.slice(7)),inv.direct_p196_imports));
  check("source.no_axiom",!/^\s*axiom\s/m.test(src));
  check("source.no_sorry",!/\b(sorry|admit)\b/.test(src));
  check("source.no_unqualified_Word_binder",!/:\s*Word\b/.test(src));
  for(const [name,s] of Object.entries(st.statements)){
    check("statement.present."+name,src.includes(s.text.trimEnd()+" := by"));
    for(const key of ["bytes","sha256","git_blob"])check("statement.identity."+name+"."+key,H.identity(s.text)[key]===s[key]);
  }
  check("counts.accepted",inv.modules.length===30&&inv.accepted_import_module_count===30);
  check("counts.pending",inv.pending_modules.length===3&&inv.pending_import_module_count===3);
  check("counts.union",inv.all_import_module_count===33&&inv.target_closure_module_count===34);
  const edgeInv=j("reference/edge_import_inventory.json"),nativeInv=j("reference/normalization_import_inventory.json");
  check("accepted.exact_edge_rows",eq(inv.modules,edgeInv.modules));
  const byName=new Map(inv.modules.map(r=>[r.module,r]));
  check("accepted.unique",byName.size===30);
  for(const row of nativeInv.modules){
    const old=byName.get(row.module);
    check("native_overlap.present."+row.module,!!old);
    for(const k of ["source_sha256","source_bytes","object_sha256","object_bytes","direct_p196_imports"])
      check("native_overlap."+k+"."+row.module,eq(old?.[k],row[k]));
  }
  check("native_overlap.count",nativeInv.modules.length===13);
  const graph=new Map(inv.modules.map(r=>[r.module,r.direct_p196_imports]));
  for(const row of inv.pending_modules)graph.set(row.module,row.direct_p196_imports);
  const visited=new Set(),active=new Set();let closed=true,acyclic=true;
  function visit(m){if(active.has(m)){acyclic=false;return;}if(visited.has(m))return;if(!graph.has(m)){closed=false;return;}active.add(m);for(const d of graph.get(m))visit(d);active.delete(m);visited.add(m);}
  for(const d of inv.direct_p196_imports)visit(d);
  check("graph.closed",closed);
  check("graph.acyclic",acyclic);
  check("graph.exact_union",visited.size===33&&[...graph.keys()].every(x=>visited.has(x)));
  check("graph.target_absent",!graph.has(cfg.module));
  const bindings=[
    ["PrefixAcceptanceContinuation","reference/PrefixAcceptanceContinuation.lean.txt","reference/prefix_source_api_review.json"],
    ["NativeSuccessorNormalization","reference/NativeSuccessorNormalization.lean.txt","reference/normalization_source_api_review.json"],
    ["EdgeAcceptanceContinuation","reference/EdgeAcceptanceContinuation.lean.txt","reference/edge_source_api_review.json"]
  ];
  for(const [name,path,peerPath] of bindings){
    const row=inv.pending_modules.find(r=>r.module.endsWith("."+name)),peer=j(peerPath);
    check("pending.pin."+name,eq(row.source,f[path].id));
    check("pending.peer_pin."+name,eq(row.source_api_review,f[peerPath].id));
    check("pending.peer_source."+name,peer.source_sha256===row.source.sha256&&peer.source_bytes===row.source.bytes&&peer.source_git_blob===row.source.git_blob);
    check("pending.full_null."+name,row.actual_full_acceptance===null&&row.actual_official_receipt===null);
  }
  const pendingPrefix=inv.pending_modules.find(r=>r.module.endsWith(".PrefixAcceptanceContinuation"));
  const prefixRoot=j("reference/prefix_strict_root_adoption.json");
  check("prefix.strict_only",pendingPrefix.target_compiled===true&&pendingPrefix.full_acceptance_pending===true&&prefixRoot.full_kernel_acceptance===false);
  check("prefix.actual_source",prefixRoot.source_sha256===pendingPrefix.source.sha256&&prefixRoot.source_bytes===17533);
  check("prefix.actual_object",prefixRoot.object_sha256===pendingPrefix.actual_object.sha256&&prefixRoot.object_bytes===920064);
  check("prefix.root_pin",eq({...pendingPrefix.actual_strict_acceptance,commit:undefined},{...f["reference/prefix_strict_root_adoption.json"].id,commit:undefined}));
  for(const row of inv.pending_modules.filter(r=>!r.module.endsWith(".PrefixAcceptanceContinuation"))){
    check("pending.uncompiled."+row.module,row.target_compiled===false&&row.actual_compile_receipt===null&&row.actual_object===null);
  }
  for(const r of api.references)check("api.pin."+r.file,eq(r.pin,f[r.file].id));
  const edge=f["reference/EdgeAcceptanceContinuation.lean.txt"].raw,native=f["reference/NativeSuccessorNormalization.lean.txt"].raw,prefix=f["reference/PrefixAcceptanceContinuation.lean.txt"].raw,rows=f["reference/NativeVendorRows.lean.txt"].raw,clauses=f["reference/ClauseSemantics.lean.txt"].raw;
  check("conversion.request_definition",src.includes("⟨letters w.reversedLetters, nativeCenter w.slot⟩"));
  check("conversion.native_view",native.includes("⟨f.pairs, f.center.map (fun c => 2 * c)⟩"));
  check("conversion.source_center",prefix.includes("if slot.val = 0 then none else some (slot.val - 1)"));
  check("conversion.target_center",rows.includes("if z = 0 then none else some (2 * (z - 1))"));
  check("conversion.sample_word",clauses.includes("⟨w.letters, slotCenter w.slot.val⟩"));
  check("conversion.two_literal_cases",src.includes("by_cases hz : w.slot.val = 0")&&src.includes("if_pos hz, Option.map")&&src.includes("if_neg hz, Option.map"));
  check("conversion.no_equality_hypothesis",st.statements.request_native_word.text==="theorem request_native_word (w : Request) :\n    (requestNative w).word = w.sample.word\n");
  check("admission.validity_api",native.includes("theorem valid_fold_ready")&&src.includes("valid_fold_ready (requestNative e.source) hvalid"));
  check("admission.successor_api",native.includes("theorem successor_fold_eq_stepWord")&&src.includes("rw [← successor_fold_eq_stepWord (requestNative e.source)]"));
  check("admission.output_word_by_congruence",src.includes("congrArg NativeFold.word hsuccessor"));
  check("admission.representation_rewrites",src.split("simpa only [request_native_word]").length-1===2);
  const statement=st.statements.native_edge_admission.text;
  check("admission.only_native_premises",statement.includes("(hvalid : validFold (requestNative e.source) = true)")&&statement.includes("(hsuccessor : successorFold (requestNative e.source) = requestNative e.target)"));
  check("admission.Core_facts_are_conclusions",statement.includes(") :\n    Ready e.source.sample.word ∧\n      stepWord e.source.sample.word = e.target.sample.word"));
  check("checker.duplicate_policy",src.includes("if e.key ∈ cache.implications then true"));
  check("checker.native_fresh_test",src.includes("else validFold (requestNative e.source) &&\n    decide (successorFold (requestNative e.source) = requestNative e.target)"));
  check("checker.same_cache_recursion",src.includes("checkNativeTrace (edgeCacheAfter cache e) es"));
  check("checker.existing_edge_recursion",edge.includes("checkTrace (edgeCacheAfter cache e) es"));
  check("checker.per_edge_soundness",src.includes("have hadmission := native_edge_admission e hparts.1 (of_decide_eq_true hparts.2)"));
  check("checker.trace_soundness_used",src.includes("cache events (check_native_trace_sound cache events hcheck) hkeys old hold"));
  check("trace.existing_endpoint_reused",edge.includes("theorem checked_edge_trace_preserves_same_assignment")&&src.includes("exact checked_edge_trace_preserves_same_assignment M hc rc x pool label"));
  check("trace.same_assignment",st.statements.checked_native_trace_preserves_same_assignment.text.includes("truthAssignment (Meaning M rc x) ∘ label"));
  check("trace.finite_key_premises",st.statements.checked_native_trace_preserves_same_assignment.text.includes("RequestAgreement pool label e.source ∧ RequestAgreement pool label e.target"));
  check("trace.no_extra_CutSupport",!src.includes("CutSupport"));
  check("trace.no_new_assignment_definition",!/^.*def .*assignment.*:=/m.test(src));
  check("status.endpoint_uncompiled",ep.status==="UNCOMPILED_SOURCE_ONLY"&&ep.actual_compile_receipt===null&&ep.actual_axiom_audits===null);
  check("status.record_uncompiled",record.status==="UNCOMPILED_SOURCE_ONLY"&&record.actual_compile_receipt===null&&record.actual_object===null&&record.actual_official_receipt===null);
  check("status.no_execution",record.execution_authorized===false&&record.compiler_calls===0&&record.proof_calls===0&&record.original_intake_calls===0);
  check("scope.actual_trace_explicit",sem.actual_trace_correspondence_required.length===5&&sem.not_claimed.includes("Whole current native CNF coverage"));
  check("scope.no_core_axiom",sem.fresh_native_check.core_ready_assumed===false&&sem.fresh_native_check.core_stepWord_equality_assumed===false&&sem.exact_representation.supplied_word_equality_premise===false);
  return {schema:"p196-native-edge-admission-bridge-author-source-metadata-validation-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_METADATA_ONLY":"SOURCE_METADATA_FAILURE",check_count:checks.length,all_checks_pass:checks.every(x=>x.pass),checks,failures:checks.filter(x=>!x.pass),subject_calls:0,compiler_calls:0,proof_calls:0,original_intake_calls:0};
};