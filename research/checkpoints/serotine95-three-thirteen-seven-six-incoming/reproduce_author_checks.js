// Pure saved-text checks. No Lean, original endpoint, byte intake or production validator.
const fs=require("fs"),path=require("path");
const read=n=>fs.readFileSync(path.join(__dirname,n),"utf8");
const evaluate=(file,symbol)=>new Function(read(file)+"\nreturn "+symbol+";")();
const I=JSON.parse(read("AUTHOR_INPUTS.json"));
const result=evaluate("verify_source.js","verifySevenSixElevenSource")(I,evaluate("evidence_utilities.js","makeEvidenceUtilities")(),evaluate("streaming_digests.js","makeStreamingDigests")(),evaluate("lean_declarations.js","declarations"),evaluate("lean_declarations.js","binderNames"));
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(read("AUTHOR_CHECKS.json"))))throw Error("Author text-check result differs");
if(result.checks_failed)throw Error("Author text checks failed");
console.log(JSON.stringify({checks_passed:result.checks_passed,checks_failed:result.checks_failed,native_invocations:0,old_scalar_invocations:0}));
