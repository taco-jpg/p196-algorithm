function reproduceRepair(readText,H) {
  const manifest=JSON.parse(readText("INPUTS_MANIFEST.json"));
  const bodies=manifest.parts.map((p,i)=>{
    if(p.index!==i)throw Error("Input part order differs");
    const body=readText(p.path),pin=H(body);
    if(pin.bytes!==p.bytes||pin.sha256!==p.sha256||pin.git_blob!==p.git_blob)throw Error("Input part differs: "+p.path);
    return body;
  });
  const whole=bodies.join(""),pin=H(whole);
  if(pin.bytes!==manifest.whole.bytes||pin.sha256!==manifest.whole.sha256||pin.git_blob!==manifest.whole.git_blob)throw Error("Whole serialized input differs");
  const {I,C}=JSON.parse(whole);
  for(const row of manifest.current_source_inputs){
    const p=H(C[row.path]);
    if(p.bytes!==row.bytes||p.sha256!==row.sha256||p.git_blob!==row.git_blob)throw Error("Current complete input differs: "+row.path);
  }
  const actual=Function("I","C","H",readText("check_repair.js")+";return checkRepair(I,C,H);")(I,C,H);
  const expected=JSON.parse(readText("AUTHOR_CHECKS.json"));
  if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error("Published author result differs");
  return actual;
}
