// Standalone source-review reproducer; fetchBlob returns the whole immutable UTF-8 blob.
// No Lean/compiler/host/runtime or author/helper suite is invoked.
async function reproduce(fetchBlob) {
  const code = await fetchBlob("a019be8209a31625ec5684b99ca15f4ae67187c1");
  const U = new Function(code + "\nreturn U;")();
  const expectCode = {"bytes":56564,"sha256":"5d99765ffee8e70c66395192dc94b1b46de4924788b71b5eec8c32234875c2c5","git_blob":"a019be8209a31625ec5684b99ca15f4ae67187c1"};
  const check = (raw, p) => { const q=U.pin(raw); for(const k of ["bytes","sha256","git_blob"]) if(q[k]!==p[k]) throw Error("Identity mismatch "+p.git_blob+" "+k); };
  check(code, expectCode);
  const manifestRaw = await fetchBlob("d369016b34669f4fc16bd1e90e833d91105c4614");
  check(manifestRaw, {"bytes":5677,"sha256":"78d34ca7fb7839bb92985f0678f40cb5143770f94aa989c0f7c967f1110d583f","git_blob":"d369016b34669f4fc16bd1e90e833d91105c4614"});
  const manifest=JSON.parse(manifestRaw), bodies=[];
  for(const part of manifest.parts){const raw=await fetchBlob(part.git_blob);check(raw,part);bodies.push(raw);}
  const inputRaw=bodies.join("");check(inputRaw,manifest.whole);
  const review=new Function(code+"\nreturn reviewActualReturnPair;")();
  const report=review(JSON.parse(inputRaw));
  const reportRaw=JSON.stringify(report,null,2)+"\n";
  check(reportRaw,{"bytes":497134,"sha256":"bf20a7e497503d619c82b559001e278200b7fec3b2f0a0ea0598e6b5504ea746","git_blob":"a215cf3c62f6814f2c7eaafbffcd30f5be7a7255"});
  return {report,reportRaw,pin:U.pin(reportRaw)};
}
