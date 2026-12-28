// Pure JavaScript source-review reproduction; no Lean/native execution.
function reproduceActualResidual(files) {
  const {H,U}=new Function(files["review/UTILITY.js"]+";return {H,U};")();
  const manifest=JSON.parse(files["review/INPUT_PARTS.json"]);
  const raw=manifest.parts.map(p=>{
    const s=files[p.path];
    if(typeof s!=="string"||H.textPin(s).git_blob!==p.git_blob)throw Error("Input part mismatch: "+p.path);
    return s;
  }).join("");
  if(H.textPin(raw).git_blob!==manifest.whole.git_blob)throw Error("Whole input mismatch");
  return U.json(new Function("input",files["review/CHECKER.js"])(JSON.parse(raw)));
}
