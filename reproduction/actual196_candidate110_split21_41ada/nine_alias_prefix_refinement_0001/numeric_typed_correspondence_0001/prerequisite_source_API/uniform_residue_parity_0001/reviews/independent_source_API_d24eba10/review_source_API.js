
return function inspectExistingSource(inputs) {
  const {source, root, commit, directory, literalChecks, priorArt} = inputs;
  const rows=[];
  const check=(id,actual,expected)=>{
    const pass=JSON.stringify(actual)===JSON.stringify(expected);
    rows.push({id,pass,actual,expected});
  };
  const raw=source.raw;
  const r=root.data;
  const ns="Agent104.DFASafety.NativeRefinements.UniformResidueParityData0001";
  const module="P196.FoldedDFAMonitor.NativeRefinements.UniformResidueParityData0001";
  const theorem="saved_alias_pair_counts_differ";
  const statement="([13, 7] : List Nat).length % 2 ≠ ([1, 12, 7] : List Nat).length % 2 ∧\n    ([3, 4, 15] : List Nat).length % 2 ≠ ([3, 10] : List Nat).length % 2";
  const tail="theorem "+theorem+" :\n    "+statement+" := by\n  decide +kernel\n\n#print axioms "+theorem+"\nend "+ns+"\n";
  check("current_root_commit",commit.sha,"d24eba10897d44d8f821d9bde8e3f21f23e1c7a8");
  check("current_root_tree",commit.tree.sha,"72c1f70a667d49bb3b71dd89aa107ed39ac03c70");
  check("current_root_sole_parent",commit.parents.map(x=>x.sha),["fd223a0d2cba955c91c8b13df151572b287501c1"]);
  check("source_intake_exact_pin",source.pin,{bytes:105357,sha256:"b410757db1e88c68f0db1e4086a426d58d8114d29bd8db105fbf9b54a05b3123",git_blob:"61f39b1d7e14415122b81bfd995ac82fa215fefe"});
  check("root_review_intake_exact_pin",root.pin,{bytes:3397,sha256:"0264dfa459b6f27716847507f0ffd1f1246a9570ec6a07d93b201a2208edf96d",git_blob:"e8510582930ffc837c6e287adf957bf5b9b0a6db"});
  const expectedNames=["Root_source_review.json","UniformResidueParityData0001.lean","bounded_prior_art_response.json","source_literal_checks.json"];
  check("source_parent_four_paths",directory.map(x=>x.name).sort(),expectedNames.sort());
  const wanted={"Root_source_review.json":root.pin,"UniformResidueParityData0001.lean":source.pin,"bounded_prior_art_response.json":priorArt.pin,"source_literal_checks.json":literalChecks.pin};
  for(const row of directory){
    check("parent_path_identity:"+row.name,{type:row.type,sha:row.sha,size:row.size},{type:"file",sha:wanted[row.name].git_blob,size:wanted[row.name].bytes});
  }
  check("root_schema",r.schema,"p196.root.existing_numeric_prerequisite_source_review.v1");
  check("root_status",r.status,"SOURCE_AND_NUMERIC_LITERAL_COMPATIBILITY_REVIEWED_TARGET_UNCOMPILED");
  check("root_source_pin_matches_actual_saved_body",r.source,source.pin);
  check("root_module",r.module,module);
  check("root_namespace",r.namespace,ns);
  check("namespace_declaration",raw.includes("namespace "+ns+"\n"),true);
  check("source_header_scope",raw.includes("/- Exact new residue/parity transition skeleton. Finals are unspecified. -/"),true);
  const headers=[...raw.matchAll(/^def ([A-Za-z0-9_]+) : ([^\n]+?) :=/gm)].map(m=>({name:m[1],type:m[2]}));
  check("exact_public_definition_types",headers,[{name:"states",type:"Nat"},{name:"stateCoordinates",type:"Array (Nat × Nat × Nat)"},{name:"unitTerminalMasks",type:"Array Nat"},{name:"transitions",type:"Array (Array Nat)"}]);
  check("root_public_declaration_types_match_source_headers",r.public_declarations.slice(0,4),headers);
  check("current_theorem_tail_verbatim",raw.endsWith(tail),true);
  check("root_theorem_statement_exact",r.public_declarations[4],{name:theorem,type:statement.replace(/\n    /g," "),source_proof:"decide +kernel"});
  check("closed_theorem_no_parameters",raw.includes("theorem "+theorem+" :\n"),true);
  check("theorem_has_no_literal_array_references",/\b(states|stateCoordinates|unitTerminalMasks|transitions)\b/.test(tail),false);
  check("single_local_proof_body",raw.slice(raw.indexOf("theorem "+theorem)).match(/:= by\n([^\n]+)\n/)[1],"  decide +kernel");
  check("no_implicit_table_correctness_assertion",/theorem (?:transition|safe|closed|accept|seed|reach)/i.test(raw),false);
  check("no_DFA_or_final_labels_definition",headers.some(x=>/final|accept|automaton|dfa/i.test(x.name)),false);
  check("no_hidden_proof_or_evaluation_commands",/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|run_tac|run_elab|initialize)\b|#(?:eval|reduce)\b/.test(raw),false);
  check("ordered_endpoint_bound",r.ordered_audit_endpoints,[ns+"."+theorem]);
  check("dependency_boundary_is_Core_only",r.source_imports,["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]);
  check("source_direct_import_current",raw.split("\n").filter(x=>x.startsWith("import ")),["import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]);
  check("accepted_closure_adopted",r.accepted_import_closure,{P196_imports:13,total_including_target:14,canonical_current_source:"Core8142",reuse_from:"f79b601a44a8ab49cd62e718425bae948dbcad0f",same_Core_and_12_transitive_source_object_pairs:true,imports_recompiled:0});
  check("root_literal_check_record_has_ten_completed_passes",{count:literalChecks.data.length,all_pass:literalChecks.data.every(x=>x.pass===true)},{count:10,all_pass:true});
  check("root_literal_checks_adopted_not_reexecuted",[r.checks,r.failures],[10,0]);
  check("source_status_remains_uncompiled",[r.source_review_only,r.source_code_changed,r.target_compiler_calls,r.compiler_or_kernel_acceptance],[true,false,0,false]);
  check("prior_numeric_input_pin_preserved",r.numeric_source,{file:"inputs/uniform_residue_parity_refinement.json",key:"rootUniformResidueParity105357NumericInput",blob:"6c87192c68499b670a1d14a774a2c991442682fc",sha:"5e161e6af9ed6fed216b67f5c5df68a620a7bb814c0faac88eef36913d76d4e4",bytes:84810});
  check("prior_global_absence_not_claimed",r.prior_art_scope.global_absence_claim,false);
  check("bounded_search_record_preserved",priorArt.data,{total_count:0,incomplete_results:false,items:[]});
  check("P196_not_resolved",r.P196,"UNRESOLVED");
  return {schema:"p196.independent.uniform_residue_parity.source_API_static_checks.v1",scope:"Saved-source text and current metadata only; no literal table recomputation or finite decide evaluation.",checks:rows,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,adopted_prior_literal_checks:10,prior_literal_checks_replayed:0,subject_evaluations:0};
};