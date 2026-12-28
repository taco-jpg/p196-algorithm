function assembleEvenExitPredecessorReview(primary, target, history) {
  const group="scope",label="no guard or stronger-room caller added";
  if(primary.status!=="FAIL_SOURCE_REVIEW"||primary.failures.length!==1||
      primary.failures[0].group!==group||primary.failures[0].label!==label)
    throw Error("Unexpected primary failure set");
  if(target.status!=="PASS_TARGETED_READER_RESOLUTION"||target.checks!==1||
      target.rows.length!==1||!target.rows[0].pass||
      target.rows[0].group!==group||target.rows[0].label!==label)
    throw Error("Targeted premise-location correction is not closed");
  const out=JSON.parse(JSON.stringify(primary));
  const indices=out.rows.map((r,i)=>r.group===group&&r.label===label?i:-1).filter(i=>i>=0);
  if(indices.length!==1||out.rows.some((r,i)=>i!==indices[0]&&!r.pass))
    throw Error("A different unresolved check remains");
  out.rows[indices[0]]={...target.rows[0],resolution:"One targeted reader correction; all152 other primary checks retained without re-execution."};
  out.status="PASS_SOURCE_REVIEW";
  out.failedChecks=0;
  out.historicalReaderFailures=primary.failures;
  out.failures=[];
  out.endpoints=out.endpoints.map(e=>({...e,status:"PASS_SOURCE_REVIEW"}));
  out.executionScope={substantiveComparisons:1,targetedReaderChecks:1,readerFailureInvocations:1,newSourceDefects:0,newMathematicalReplays:0,nativeInvocations:0};
  out.history=history;
  return out;
}
