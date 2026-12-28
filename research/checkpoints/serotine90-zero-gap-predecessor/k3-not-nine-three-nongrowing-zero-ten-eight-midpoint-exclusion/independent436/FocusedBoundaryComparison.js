function reviewEightMidpointProofBoundary436(input,U) {
  const A=JSON.parse(input.author_input.body);
  const source=A.pool[A.roles.source].body;
  const C=JSON.parse(A.pool[A.roles.construction].body);
  const name="global_not_nine_three_nongrowing_zero_ten_eight_midpoint_exclusion";
  const mark="theorem "+name+"\n",at=source.indexOf(mark);
  const hs=at+mark.length,he=source.indexOf(" :\n",hs),ps=source.indexOf(" := by",he);
  const namespaceEnd=source.indexOf("\nend ",ps),axiomAt=source.indexOf("\n#print axioms ",ps);
  const end=axiomAt>=0&&axiomAt<namespaceEnd?axiomAt:namespaceEnd;
  const valid=at>=0&&he>at&&ps>he&&end>ps;
  const observed=valid?source.slice(ps+6,end).trim():null;
  const passed=valid&&observed===C.public_proof.trim();
  return {
    schema:"p196-436-eight-midpoint-focused-proof-boundary-result-v1",
    status:passed?"PASS_FOCUSED_REVIEWER_CORRECTION":"FAIL_FOCUSED_REVIEWER_CORRECTION",
    check_count:1,passed:passed?1:0,failed:passed?0:1,
    checks:[{name:"Complete public proof is preserved in construction",status:passed?"PASS":"FAIL",observed_characters:observed===null?null:observed.length,expected_characters:C.public_proof.trim().length}],
    first_result_preserved:"c7e718fb6fc016fe681c120e9eca1c89d8f1957d",
    original_input:"d5f8fb85a8844786e3d8c61e9e9180be5f64a852",
    previous_passed_observations_replayed:0,corrected_whole_invocations:0,
    selected_source_changes:0,native_calls:0,ancestor_replays:0,lean_calls:0
  };
}
