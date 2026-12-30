function reproduceIndependentActualQs13(inputManifestRaw, inputParts, checkerRaw) {
  const manifest = JSON.parse(inputManifestRaw);
  if (inputParts.length !== manifest.parts.length) throw Error("complete input part count");
  const inputRaw = inputParts.join("");
  const input = JSON.parse(inputRaw);
  const {H,U} = new Function(input.records.utilities.raw + "return {H,U};")();
  for (let i=0;i<inputParts.length;i++) {
    const p=H.textPin(inputParts[i]), e=manifest.parts[i].pin;
    if(p.git_blob!==e.git_blob || p.sha256!==e.sha256 || p.bytes!==e.bytes) throw Error("input part "+i);
  }
  const whole=H.textPin(inputRaw);
  for(const k of ["git_blob","sha256","bytes"]) if(whole[k]!==manifest.whole[k]) throw Error("complete input "+k);
  if(H.textPin(checkerRaw).git_blob!=="f83400cd8360b058a7779a3698b7446ff49317df") throw Error("selected checker");
  const report=new Function("input",checkerRaw)(input);
  const raw=U.json(report);
  if(H.textPin(raw).git_blob!=="75193420f61f457340ebc3730d8b1a4a1879df9e") throw Error("entire report mismatch");
  return raw;
}
