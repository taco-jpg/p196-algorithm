function resolvePredecessorPremiseLocation(I){
  const {H,U}=new Function(I.hashAndParser+";return{H,U};")();
  for(const[k,a]of [["source",I.source],["physical",I.physical]]){
    const p=H.textPin(a.raw);for(const z of ["bytes","sha256","git_blob"])if(p[z]!==a.pin[z])throw Error("Target identity mismatch "+k+" "+z);
  }
  const actualName="global_not_nine_fifteen_nine_even_exit_incoming_small_return";
  const q=U.signature(I.source.raw,actualName),p=U.signature(I.physical.raw,"even_exit_incoming_small_return");
  const pass=JSON.stringify(q.names)===JSON.stringify(I.expectedOriginalNames)&&
    !p.names.some(n=>/Guard|Beta|Phase|AfterFinal/.test(n))&&
    !q.names.some(n=>/Strict|Room|Guard|Beta|Phase|AfterFinal/.test(n))&&
    I.source.raw.slice(q.end+2).includes("have hStrict : j + 2 < N := by");
  return{schema:"p196-even-exit-predecessor-targeted-reader-report-v1",status:pass?"PASS_TARGETED_READER_RESOLUTION":"FAIL_TARGETED_READER_RESOLUTION",checks:1,rows:[{...I.target,pass,actualPublicNames:q.names,physicalPublicNames:p.names,correction:I.correction}],priorReport:I.priorReport,sourceEdits:0,newMathematicalComparisons:0,ancestorReplays:0,nativeInvocations:0};
}
