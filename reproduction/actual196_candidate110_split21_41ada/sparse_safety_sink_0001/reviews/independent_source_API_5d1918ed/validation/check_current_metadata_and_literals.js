function checkSparseSafetySinkSourceMetadata(input, describe) {
  const rows=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(name,actual,expected,evidence)=>rows.push({name,pass:same(actual,expected),actual,expected,evidence});
  const {source,API,imports,request,Root,primary,commit,changed_paths,source_pin,API_pin}=input;
  check("source_whole_pin",describe(source),source_pin,"whole saved source bytes");
  check("API_source_pin",API.source,source_pin,"source_API.json");
  check("request_API_pin",request.source_API,API_pin,"review_request.json");
  check("source_direct_imports",source.split("\n").filter(l=>l.startsWith("import ")),["import P196.FoldedDFAMonitor.SparseCertificate0001"],"literal source line");
  check("Root_FULL_schema",Root.schema,"p196.root.sparse_certificate0001.FULL_adoption.v1","accepted authority, old proofs not replayed");
  check("Root_FULL_status",Root.status,"FULL_SPARSE_CERTIFICATE0001_COMPILE_SAME_OBJECT_KERNEL_AND_FIVE_AXIOMS_ACCEPTED","accepted authority");
  check("Root_FULL",Root.FULL_accepted,true,"accepted authority");
  check("dependency_list_exact",imports.modules,Root.complete_closure,"current dependency alias equals accepted complete closure");
  check("dependency_count",imports.modules.length,23,"current imports");
  check("dependency_names_unique",new Set(imports.modules.map(m=>m.module)).size,23,"current imports");
  const seen=new Set();
  for(const m of imports.modules){
    check("topological_"+m.module,m.imports.filter(n=>n.startsWith("P196.")).every(n=>seen.has(n)),true,"accepted import order consumed unchanged");
    check("source_object_available_"+m.module,Number.isInteger(m.source.bytes)&&m.source.bytes>0&&Number.isInteger(m.object.bytes)&&m.object.bytes>0,true,"serialized input metadata only");
    check("pair_hashes_"+m.module,/^[0-9a-f]{64}$/.test(m.source.sha256)&&/^[0-9a-f]{64}$/.test(m.object.sha256),true,"exact pair metadata only");
    seen.add(m.module);
  }
  check("new_target_not_imported",seen.has(API.module),false,"acyclic target extension");
  check("single_direct_supplier_present",seen.has(API.direct_imports[0]),true,"accepted supplier");
  check("closure_size",API.total_project_closure,imports.modules.length+1,"target plus exact imports");
  check("accepted_old_source_compiles",imports.accepted_source_compilations_requested,0,"reuse scope");
  check("accepted_old_kernel_replays",imports.accepted_kernel_replays_requested,0,"reuse scope");
  check("new_compile_authorized",imports.compilation_of_new_source_authorized,false,"source-only scope");
  const literals=[
    ["complete_rows_definition","rows ++ (List.finRange N).map (fun a => (a, MonitorState.m3))"],
    ["membership_exact_disjunction","(a, m) ∈ completeRows rows ↔ m = .m3 ∨ (a, m) ∈ rows"],
    ["membership_forward_projection","exact Or.inl (congrArg Prod.snd heq).symm"],
    ["membership_every_finite_state","⟨a, List.mem_ofFn.mpr ⟨a, rfl⟩, rfl⟩"],
    ["sink_first_membership","decide (m = .m3 ∨ (a, m) ∈ rows)"],
    ["same_start","decide ((M.start, MonitorState.m0) ∈ rows)"],
    ["all_pair_symbols","rows.all (fun row => pairSymbols.all (fun q =>"],
    ["same_allowed_boundary","if pairAllowed (row.2 == .m0) q.val then"],
    ["exact_step","containsWithSink rows (M.step row.1 q.val)\n          (monitorStep row.2 q.val)"],
    ["same_terminal_domain","rows.all (fun row => centerSymbols.all (fun c =>"],
    ["same_bad_terminal_implication","boolImplies (badTerminal row.2 c) (!(M.final row.1 c))"],
    ["exact_existing_safety_target","checkSparseSafety M (completeRows rows) = true"],
    ["sink_transition_rfl","· subst m\n        exact Or.inl rfl"],
    ["stored_transition_hypothesis","(List.all_eq_true.mp htransitions (a, m) hmem) q hq"],
    ["stored_transition_guard","simpa only [hallowed, if_true] using hlocal"],
    ["disallowed_transition_branch","    · rfl\n  · apply List.all_eq_true.mpr"],
    ["sink_terminal_branch","· subst m\n      simp [badTerminal, boolImplies]"],
    ["stored_terminal_hypothesis","(List.all_eq_true.mp hterminals (a, m) hmem) c hc"],
    ["unchanged_horn","checkSparseHorn (alphabetDFA M) productRows"],
    ["actual_seed_exact","(alphabetDFA M).final ((alphabetDFA M).step (alphabetDFA M).start 7) (some 18)"],
    ["existing_global_consumer","apply sparse_certificate196_sound M productRows (completeRows safetyRows)"],
    ["completed_safety_only","checkSparseSafetyWithSink_sound (alphabetDFA M) safetyRows hsafety"]
  ];
  for(const [n,v]of literals)check("literal_"+n,source.includes(v),true,"static exact-source interface observation; not Lean parsing/evaluation");
  check("source_no_placeholder_axiom",/\bsorry\b|\badmit\b|^\s*axiom\s|\bnative_decide\b|\bunsafe\b/m.test(source),false,"literal text screen, manual source review also performed");
  check("audit_lines",source.split("\n").filter(l=>l.startsWith("#print axioms ")),["#print axioms checkSparseSafetyWithSink_sound","#print axioms certificate196WithSink_sound"],"exact new endpoint order");
  check("explicit_limits",["set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(l=>source.includes(l)),true,"source options");
  check("finRange_primary_definition",primary.finRange.includes("def finRange (n : Nat) : List (Fin n) := ofFn fun i => i"),true,"Lean4.19 tagged primary source");
  check("mem_ofFn_primary_signature",primary.ofFn.includes("theorem mem_ofFn {n} {f : Fin n → α} {a : α} : a ∈ ofFn f ↔ ∃ i, f i = a"),true,"Lean4.19 tagged primary source");
  check("absorbing_monitor_primary",primary.monitor.includes("| .m3, _ => .m3"),true,"accepted exact monitor definition");
  check("old_Horn_call",primary.sparse.includes("checkSparseHorn (alphabetDFA M) productRows &&"),true,"accepted existing certificate interface");
  check("old_seed_call",primary.sparse.includes("(alphabetDFA M).final ((alphabetDFA M).step (alphabetDFA M).start 7) (some 18)"),true,"accepted existing actual196 seed interface");
  check("source_commit",commit.sha,"5d1918edc99af894a7aece50bdd93c75d180d243","immutable metadata");
  check("source_tree",commit.tree.sha,"627a508e05b8f94b2ca7d4ee6b7a607da9ba61fe","immutable metadata");
  check("source_sole_parent",commit.parents.map(p=>p.sha),["f1a9a548cb3319e5c6a071ca57fd774472dbd3d4"],"immutable metadata");
  check("source_paths",changed_paths.files.length,4,"immutable current source publication");
  const expected={module:"P196.FoldedDFAMonitor.SparseSafetySink0001",source:source_pin,direct_imports:["P196.FoldedDFAMonitor.SparseCertificate0001"],accepted_dependency_count:23,total_project_closure:24,ordered_endpoints:["Agent104.DFASafety.SparseSafetySink0001.checkSparseSafetyWithSink_sound","Agent104.DFASafety.SparseSafetySink0001.certificate196WithSink_sound"],source_only:true,compiled:false,FULL_accepted:false,object:null,actual_calls:0,P196:"UNRESOLVED"};
  check("request_field_set",Object.keys(request.required_fields).sort(),Object.keys(expected).sort(),"typed requested scope");
  for(const [n,v]of Object.entries(expected)){
    check("request_field_"+n,request.required_fields[n],v,"typed request");
    check("API_field_"+n,API[n],v,"current API");
  }
  return {schema:"p196.independent.sparse_safety_sink0001.static_comparisons.v1",rows,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass),source_parser_calls:0,finite_evaluation_calls:0,proof_execution_calls:0,old_proof_replay:0};
}
