// Cloud V8 reproduction; provide exact Git blob text through readBlob(sha).
async function reproduce(readBlob) {
  const program=await readBlob("49c2dd707683c964a03576acff7444f15e9461eb");
  const input=JSON.parse(await readBlob("10f9973d9efe8b6ddf49aa6bb2e2397bef9e3cfc"));
  const expected=await readBlob("7452d66fc380603aabfc655acf7f3337e829c2ed");
  const a=JSON.stringify(new Function("input",program)(input),null,2)+"\n";
  const b=JSON.stringify(new Function("input",program)(input),null,2)+"\n";
  if(a!==expected||b!==expected)throw Error("whole-report mismatch");
  return {status:"PASS_SOURCE_ONLY_UNCOMPILED",runs:2,whole_reports_equal:true};
}
