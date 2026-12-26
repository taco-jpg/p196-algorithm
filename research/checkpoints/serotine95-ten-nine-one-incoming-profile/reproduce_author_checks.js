// Saved-text author checks only; no Lean, proof replay, census, network or intake.
const fs=require("fs"),path=require("path"),read=n=>fs.readFileSync(path.join(__dirname,n),"utf8");
const get=(n,s)=>new Function(read(n)+"\nreturn "+s+";")();
const result=get("verify_source.js","verifyTenNineOneSource")(JSON.parse(read("AUTHOR_INPUTS.json")),get("evidence_utilities.js","makeEvidenceUtilities")(),get("streaming_digests.js","makeStreamingDigests")(),get("lean_declarations.js","declarations"),get("lean_declarations.js","binderNames"));
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(read("AUTHOR_CHECKS.json"))))throw Error("Author result differs");
if(result.checks_failed)throw Error("Author checks blocked");
console.log(JSON.stringify({checks_passed:result.checks_passed,checks_failed:result.checks_failed,native_executions:0,census_executions:0}));
