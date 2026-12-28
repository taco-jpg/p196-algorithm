// Pure JavaScript source-review reproduction; no Lean/native/provider execution.
function reproduceCropTerminal(files) {
  const manifest=JSON.parse(files["review/INPUT_PARTS.json"]);
  const utility=new Function(files["review/UTILITY.js"]+"; return {H,U};")();
  const input=manifest.parts.map(p=>{
    const raw=files[p.path];
    if(!raw||utility.H.textPin(raw).git_blob!==p.git_blob)throw Error("Input part mismatch: "+p.path);
    return raw;
  }).join("");
  if(utility.H.textPin(input).git_blob!==manifest.whole.git_blob)throw Error("Whole input mismatch");
  const code=files["review/CHECKER.js"];
  const result=new Function("input",code)(JSON.parse(input));
  return utility.U.json(result);
}
