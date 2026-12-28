function checkQ14SixThreeManualNotes433(I,U){
  const expected=["q14_six_u_inlet","q14_six_small_low","q14_six_u_upper"];
  const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
  for(const w of [I.source,I.original_checks,I.original_checker,I.corrected_main,I.utility]){
    const r=id(w.body);if(r.bytes!==w.record.bytes||r.sha256!==w.record.sha256||r.computed_git_blob!==w.record.computed_git_blob)throw Error("Whole focused input identity mismatch");
  }
  const first=JSON.parse(I.original_checks.body);
  if(first.count!==410||first.passed!==407||first.failed!==3)throw Error("Unexpected original result");
  if(JSON.stringify(first.failures.map(x=>x.name).sort())!==JSON.stringify(expected.map(x=>"manual-helper-review:"+x).sort()))throw Error("Unexpected correction scope");
  if(JSON.stringify(I.targets)!==JSON.stringify(expected)||I.assessments.length!==3)throw Error("Unexpected target list");
  const observations=I.assessments.map(h=>({name:"manual-helper-review:"+h.name,pass:h.status==="MANUAL_LINEAR_IMPLICATION_REVIEW_SOURCE_ONLY"&&h.assessment.trim().length>0,retained_assessment:h.assessment,original_length:h.assessment.length}));
  const failed=observations.filter(x=>!x.pass);
  return {schema:"p196-root179-q14-six-following-three-note-predicate-result-v1",status:failed.length?"FAIL":"PASS",count:3,passed:3-failed.length,failed:failed.length,observations,original_result:I.original_checks.record,original_input:I.original_input,selected:I.selected,qualification:"Exactly the three failed note-presence observations. Whole original410 is not replayed; the arbitrary length threshold is removed without changing any manual assessment, Lean source or audit.",source_edits:0,audit_edits:0,corrected_main_invocations:0,ancestor_gate_replays:0,native_invocations:0};
}