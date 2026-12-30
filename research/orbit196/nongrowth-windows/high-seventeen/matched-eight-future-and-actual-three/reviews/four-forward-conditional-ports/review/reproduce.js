function reproduceSevenFourForwardContinuation(checkerRaw,inputRaw){
  const {U,reviewSevenFourForwardContinuation}=new Function(checkerRaw+"\nreturn {U,reviewSevenFourForwardContinuation};")();
  const expectedChecker={"bytes":55063,"sha256":"cff8cf70abeece740c2f6cd3e382f35344d235509d164872b7a13b99ea5b6cfc","git_blob":"c2e40bbcbda2cc9bff8d845023d089eba66cb0e8"},expectedInput={"bytes":428402,"sha256":"47b684e145acaf8e0959f4be544ed4a14f8465f2f0b828dbdc3e432886a373e8","git_blob":"10da7ca4c034de14bc75d1b387c4b91ae276c2e0"};
  const pin=(raw,expected)=>{const got=U.pin(raw);for(const key of ["bytes","sha256","git_blob"])if(got[key]!==expected[key])throw Error("Exact input identity mismatch: "+key);};
  pin(checkerRaw,expectedChecker);pin(inputRaw,expectedInput);
  const report=JSON.stringify(reviewSevenFourForwardContinuation(JSON.parse(inputRaw)),null,2)+"\n";
  pin(report,{"bytes":1732772,"sha256":"4f484242118d7da451366993627075174dc3965cee97ae874f5a0a7bdb445184","git_blob":"2e529519948138b5c44d6c551221bc0747fcf100"});return report;
}
