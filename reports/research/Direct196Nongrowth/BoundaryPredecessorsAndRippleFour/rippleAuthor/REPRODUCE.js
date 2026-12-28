function reproduceActualRippleFour(files) {
  const buildInput=JSON.parse(files["build/INPUT.json"]);
  const {H}=new Function(buildInput.hashAndParser+";return{H};")();
  const buildCode=files["build/BUILD.js"];
  if(H.textPin(buildCode).git_blob!=="bb7e3dba08b35b8c0f4f6334228df7568c8df8c1")throw Error("builder identity");
  const build=new Function(buildCode+";return buildActualRippleFour;")();
  const built=build(buildInput);
  const paths={core:"sources/P196/Direct196Nongrowth/NongrowingFourRippleIsolation.lean",coreAudit:"audits/NongrowingFourRippleIsolation.lean",consumer:"sources/P196/Direct196Nongrowth/EvenResidualGrowthRippleFour.lean",consumerAudit:"audits/EvenResidualGrowthRippleFour.lean"};
  for(const[k,path]of Object.entries(paths))if(built.artifacts[k]!==files[path])throw Error("whole source/audit mismatch "+k);
  const input=JSON.parse(files["author/INPUT.json"]);
  const code=files["author/CHECKER.js"];
  if(H.textPin(code).git_blob!=="b98dc7a630c9333a90ac58119d8cf5d13f05656d")throw Error("checker identity");
  const compare=new Function(code+";return compareActualRippleFour;")();
  const report=compare(input),raw=JSON.stringify(report,null,2)+"\n";
  if(raw!==files["author/REPORT.json"])throw Error("whole report mismatch");
  return {status:report.status,checks:report.checks,findings:report.findings.length,selected:built.pins,report:H.textPin(raw),native:0};
}
