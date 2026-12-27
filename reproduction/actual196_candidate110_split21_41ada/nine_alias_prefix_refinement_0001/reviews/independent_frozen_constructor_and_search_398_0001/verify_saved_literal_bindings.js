function bind398SavedLiteralInputs(files, emit) {
  const rows=[],eq=(id,observed,expected)=>{const r={id,status:JSON.stringify(observed)===JSON.stringify(expected)?"PASS":"FAIL",observed,expected};rows.push(r);if(emit)emit(r);};
  const diag=JSON.parse(files.diagnosis.raw),sc=JSON.parse(files.search_continuation.raw),cc=JSON.parse(files.constructor_continuation.raw);
  const block=files.register_Lean.raw.split("def savedAliases : List (List Nat × List Nat) :=")[1].split("theorem saved_aliases_separated")[0];
  const pairs=[...block.matchAll(/\((\[[0-9,]+\]),\s*(\[[0-9,]+\])\)/g)].map(x=>[JSON.parse(x[1]),JSON.parse(x[2])]);
  eq("new_binding/nine_literal_pair_count",pairs.length,9);
  const colors=[[385,383],[386,381],[388,387],[389,390],[387,388],[393,392],[389,390],[394,395],[396,397]];
  for(let j=0;j<9;j++){
    eq("new_binding/saved_Lean_pair_"+j,[diag.aliases[j].acceptedWord.pairs,diag.aliases[j].physicalInput.pairs],pairs[j]);
    eq("new_binding/declared_prefix_colors_"+j,diag.aliases[j].proposedColors,colors[j]);
  }
  eq("new_binding/retired_diagnosis_commit",diag.rejectedCommit,sc.retired_scope.commit);
  eq("new_binding/constructor_retired_commit",cc.retired_candidate,sc.retired_scope.commit);
  eq("new_binding/retired_batch",sc.retired_scope.last_batch,17);
  eq("new_binding/retired_next_uninvoked",sc.retired_scope.batch18_uninvoked,true);
  eq("new_binding/current_constructor_pending",sc.actual_constructor_output,null);
  eq("new_binding/current_frontier_pending",sc.actual_frontier,null);
  const failed=rows.filter(x=>x.status==="FAIL").length;
  return {schema:"p196.independent.nine_alias398.saved_literal_binding.v1",status:failed?"FAILED_LITERAL_BINDING":"PASS_SAVED_LITERAL_BINDINGS",passed:rows.length-failed,failed,checks:rows,previous_current_checks_adopted:513,previous_checks_replayed:0,constructor_calls:0,search_calls:0,transition_functions_evaluated:0,physical_evaluations:0};
}