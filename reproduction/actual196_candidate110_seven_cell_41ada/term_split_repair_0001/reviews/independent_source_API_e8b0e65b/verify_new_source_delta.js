function verifySevenCellTermSplitRepair(input,pinText){
 const checks=[];
 const eq=(name,actual,expected)=>{checks.push({name,passed:JSON.stringify(actual)===JSON.stringify(expected),actual,expected});};
 const yes=(name,value)=>eq(name,!!value,true);
 const old=input.old_source,current=input.current_source,request=JSON.parse(input.request),derivation=JSON.parse(input.derivation),failure=JSON.parse(input.failure),prior=JSON.parse(input.prior_root_API),inventory=JSON.parse(input.accepted_inventory);
 const oldBody="  classical\n  by_contra h\n  apply no_invariant_preserving_seven_cells M hc hs hseed\n  simpa only [not_or, not_not, SevenCells] using h\n";
 const conditions=[
 ["h010","M.step M.start 10 = 6"],
 ["h63","M.step 6 3 = M.start"],
 ["h01","M.step M.start 1 = 15"],
 ["h154","M.step 15 4 = 9"],
 ["h910","M.step 9 10 = 1"],
 ["h116","M.step 1 16 = 4"],
 ["h151","M.step 15 1 = 4"]
 ];
 const branches=[
 "Or.inl h010",
 "Or.inr (Or.inl h63)",
 "Or.inr (Or.inr (Or.inl h01))",
 "Or.inr (Or.inr (Or.inr (Or.inl h154)))",
 "Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h910))))",
 "Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h116)))))",
 "Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h151))))))"
 ];
 const bodyStart=" := by\n";
 const theoremStart=current.indexOf("theorem seven_cell_repair_clause ");
 const oldStart=old.indexOf("theorem seven_cell_repair_clause ");
 const bodyIndex=current.indexOf(bodyStart,theoremStart)+bodyStart.length;
 const oldIndex=old.indexOf(bodyStart,oldStart)+bodyStart.length;
 const footer="\n#print axioms word_checks\n";
 const body=current.slice(bodyIndex,current.indexOf(footer,bodyIndex));
 eq("new_exact_pin",pinText(current),request.source);
 eq("old_exact_pin",pinText(old),request.prior_failed_source);
 eq("source_commit",input.source_commit,"e8b0e65b0292e515361f5d29696d0a021d741f85");
 eq("source_tree",input.source_tree,"a2d7c702f1db2e2d7b4b993b44708a15a5d632ce");
 eq("sole_parent",input.parents,["c3f57bf41233406fdcd767313bab3407b0a17095"]);
 eq("derivation_parent",derivation.parent_source,request.prior_failed_source);
 eq("derivation_new",derivation.new_source,request.source);
 eq("old_body_unique",old.split(oldBody).length-1,1);
 eq("derivation_old_literal",derivation.operation.old,oldBody);
 eq("derivation_new_literal",derivation.operation.new,body);
 eq("derivation_occurrences",derivation.operation.occurrences,1);
 eq("exact_forward_replace",old.replace(oldBody,body),current);
 eq("exact_inverse_replace",current.replace(body,oldBody),old);
 eq("new_body_unique",current.split(body).length-1,1);
 eq("all_prefix_bytes_unchanged",current.slice(0,bodyIndex),old.slice(0,oldIndex));
 eq("all_suffix_bytes_unchanged",current.slice(current.indexOf(footer,bodyIndex)),old.slice(old.indexOf(footer,oldIndex)));
 eq("final_public_statement_unchanged",current.slice(theoremStart,bodyIndex),old.slice(oldStart,oldIndex));
 eq("imports",current.split("\n").filter(x=>x.startsWith("import ")),["import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]);
 eq("unchanged_imports",current.split("\n").filter(x=>x.startsWith("import ")),old.split("\n").filter(x=>x.startsWith("import ")));
 eq("resource_options",current.split("\n").filter(x=>x.startsWith("set_option ")),old.split("\n").filter(x=>x.startsWith("set_option ")));
 eq("three_axiom_prints",current.split("\n").filter(x=>x.startsWith("#print axioms ")),["#print axioms word_checks","#print axioms no_invariant_preserving_seven_cells","#print axioms seven_cell_repair_clause"]);
 eq("namespace",current.split("\n").find(x=>x.startsWith("namespace ")),"namespace "+request.namespace);
 eq("module",request.module,"P196.FoldedDFAMonitor.NativeRefinements.Candidate110SevenCellObstruction");
 eq("seven_condition_lines",body.split("\n").filter(x=>/^\s*if /.test(x)).map(x=>x.trim()),conditions.map(([n,c])=>"if "+n+" : "+c+" then"));
 eq("seven_else_lines",body.split("\n").filter(x=>x.trim()==="else").length,7);
 eq("seven_branch_lines",body.split("\n").filter(x=>/^\s*Or\./.test(x)).map(x=>x.trim()),branches.slice().reverse());
 for(let i=0;i<7;i++){
  const [n,c]=conditions[i];
  eq("condition_"+n,derivation.proof_structure.equality_cases[i].condition,c);
  eq("branch_"+n,derivation.proof_structure.equality_cases[i].false_branch,branches[i]);
  yes("branch_occurs_once_"+n,body.split(branches[i]+"\n").length-1===1);
 }
 yes("same_M_contradiction",body.includes("False.elim (no_invariant_preserving_seven_cells M hc hs hseed\n                    ⟨h010, h63, h01, h154, h910, h116, h151⟩)"));
 eq("false_elim_once",body.split("False.elim").length-1,1);
 eq("no_classical_command",body.includes("classical"),false);
 eq("no_unavailable_tactic",current.includes("by_contra"),false);
 for(const token of ["sorry","admit","axiom ","native_decide","unsafe ","run_tac"]){eq("absent_proof_shortcut_"+token,current.includes(token),false);}
 eq("prior_Root_status",prior.status,"ACCEPTED_SOURCE_API_UNCOMPILED");
 eq("prior_source_link",prior.source.sha256,request.prior_failed_source.sha256);
 eq("prior_endpoint_order",prior.endpoints,request.endpoints);
 eq("adopted_import_count",inventory.accepted_import_module_count,13);
 eq("adopted_target_closure",inventory.target_closure_module_count,14);
 eq("adopted_no_pending",inventory.pending_import_module_count,0);
 eq("failure_status",failure.status,"VERIFIED_COMPILER_ERROR_UNAVAILABLE_BY_CONTRA_TACTIC");
 eq("failure_source",failure.source,request.prior_failed_source);
 eq("failure_endpoint",failure.failure.failed_endpoint,request.endpoints[2]);
 eq("failure_line",failure.failure.line,82);
 eq("failure_literal",failure.failure.literal,"by_contra h");
 eq("failure_compiler_return",failure.returncode,1);
 eq("failure_no_object",failure.object,null);
 eq("failure_no_accepted_endpoint",failure.accepted_mathematical_endpoints,0);
 eq("failure_intake_closed",failure.original_and_decoder_scopes_permanently_closed,true);
 eq("failure_intake", [failure.original_requests,failure.decoder_invocations,failure.archive_requests],[1,1,0]);
 eq("failure_no_FULL",failure.full_kernel_acceptance,false);
 eq("source_compiler_calls",request.source_compiler_calls,0);
 eq("no_original_reopen",request.original_or_decoder_reopens,0);
 eq("new_source_object",derivation.object,null);
 eq("new_source_not_FULL",derivation.full_kernel_acceptance,false);
 eq("P196_unresolved",derivation.P196,"UNRESOLVED");
 eq("required_field_count",Object.keys(request.required_fields).length,12);
 for(const [key,value] of Object.entries(request.required_fields)){eq("required_"+key,value,true);}
 const failed=checks.filter(x=>!x.passed);
 return {schema:"p196.seven_cell.term_split_repair.independent_new_comparisons.v1",status:failed.length?"FAILED":"PASS",total:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,execution_scope:"New source literal, data and exact-identity comparisons only. No Lean or physical computation, old validator, original, decoder, runtime, fixture or subject invocation."};
}
return verifySevenCellTermSplitRepair;