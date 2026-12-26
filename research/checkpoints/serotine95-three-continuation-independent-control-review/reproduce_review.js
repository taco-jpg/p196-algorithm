// Offline static review reproduction. No production controller or original byte intake is invoked.
const fs = require("fs"), path = require("path");
const read = name => fs.readFileSync(path.join(__dirname,name),"utf8");
const evaluate = (name,symbol) => new Function(read(name)+"\nreturn "+symbol+";")();
const U=evaluate("evidence_utilities.js","makeEvidenceUtilities")();
const G=evaluate("streaming_digests.js","makeStreamingDigests")();
const M=JSON.parse(read("INPUT_MANIFEST.json"));
const pin=text=>{const bytes=U.utf8encode(text),h=G.gitCreate(bytes.length);G.update(h,bytes);return {bytes:bytes.length,sha256:U.sha256(bytes),git_blob:G.finish(h)};};
let raw="";
for(const part of M.parts){const text=read(part.path),p=pin(text);for(const k of ["bytes","sha256","git_blob"])if(p[k]!==part[k])throw Error("Input part mismatch: "+part.path+"/"+k);raw+=text;}
if(JSON.stringify(pin(raw))!==JSON.stringify(M.whole))throw Error("Whole input mismatch");
const I=JSON.parse(raw);
const result=evaluate("verify_controls.js","verifyThreeContinuationControls")(I,U,G,evaluate("python_regions.js","pythonRegions"),evaluate("lean_declarations.js","declarations"),evaluate("lean_declarations.js","binderNames"));
const saved=JSON.parse(read("STATIC_CHECKS.json"));
if(JSON.stringify(result)!==JSON.stringify(saved))throw Error("Static result differs");
const contract=evaluate("verify_report_contract.js","verifyThreeContinuationReport")(JSON.parse(read("COMBINED_REVIEW.json")),JSON.parse(I.files.final_contract.content),result);
if(JSON.stringify(contract)!==JSON.stringify(JSON.parse(read("REPORT_CONTRACT_CHECKS.json"))))throw Error("Report contract differs");
if(result.checks_failed||contract.checks_failed)throw Error("Review blocked");
console.log(JSON.stringify({static_pass:result.checks_passed,contract_pass:contract.checks_passed,production_invocations:0,native_invocations:0}));
