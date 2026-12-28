function focusEarlierFourIdentity(I,U,first){
  if(first.total!==40||first.passed!==39||first.failed!==1||first.failed_observations[0].name!=="complete37-body custody")throw Error("Unexpected first outcome");
  const targets=first.failed_observations[0].detail.filter(x=>!x.pass);
  if(targets.length!==9)throw Error("Unexpected focused target count");
  const observations=targets.map(t=>{
    const row=I.pool[t.sha],actual=U.rawIdentity(U.utf8Encode(row.body));
    const pass=actual.bytes===row.record.bytes&&actual.computed_git_blob===row.record.computed_git_blob&&actual.sha256===row.record.sha256&&actual.computed_git_blob===t.sha&&(row.record.git_blob===undefined||row.record.git_blob===t.sha);
    return {name:"affected identity "+t.sha,pass,actual,expected:row.record};
  });
  const failed=observations.filter(x=>!x.pass);
  return {schema:"p196.actual-earlier-fringe.independent433.focused-identity-result.v1",status:failed.length?"FOCUSED_FAILURE":"PASS_FOCUSED_IDENTITY_ONLY",total:9,passed:9-failed.length,failed:failed.length,observations,failed_observations:failed,replayed_passing_subrecords:0,replayed_source_observations:0,whole_checker_invoked:false,native:0,ancestor_replay:0};
}
