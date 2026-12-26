// Reproduce only saved-text static/API review; no Lean, native, census or original acquisition.
const fs=require("fs"),path=require("path"),read=n=>fs.readFileSync(path.join(__dirname,n),"utf8");
const get=(n,s)=>new Function(read(n)+"\nreturn "+s+";")();
const U=get("evidence_utilities.js","makeEvidenceUtilities")(),G=get("streaming_digests.js","makeStreamingDigests")();
const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return {bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
const manifest=JSON.parse(read("INPUT_MANIFEST.json"));let raw="";
for(const part of manifest.parts){const text=read(part.path),p=pin(text);for(const k of ["bytes","sha256","git_blob"])if(p[k]!==part[k])throw Error("Part mismatch "+part.path);raw+=text;}
if(JSON.stringify(pin(raw))!==JSON.stringify(manifest.whole))throw Error("Whole input mismatch");
const I=JSON.parse(raw),result=get("verify_source.js","verifySixThreeFourteenSource")(I,U,G,get("lean_declarations.js","declarations"),get("lean_declarations.js","binderNames"));
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(read("STATIC_CHECKS.json"))))throw Error("Static review differs");
const contract=get("verify_report_contract.js","verifySixThreeFourteenReport")(JSON.parse(read("COMBINED_REVIEW.json")),I,result);
if(JSON.stringify(contract)!==JSON.stringify(JSON.parse(read("REPORT_CONTRACT_CHECKS.json"))))throw Error("Report contract differs");
if(result.checks_failed||contract.checks_failed)throw Error("Review blocked");
console.log(JSON.stringify({static:result.checks_passed,contract:contract.checks_passed,native_executions:0,census_executions:0}));
