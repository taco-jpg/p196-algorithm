import fs from "node:fs";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8");
const H=new Function(read("hash_factory.js")+";return makeHash;")()(read("streaming_digests.js"),read("hash_text.js"));
const L=new Function(read("declarations.js")+";return {declarations,auditExamples,explicitArguments};")();
const R=new Function(read("verify_extension.js")+";return verifySevenSourceExtension;")()(JSON.parse(read("INPUTS.json")),H,L);
const E=JSON.parse(read("SEVEN_SOURCE_EXTENSION.json"));
if(JSON.stringify(R.checks)!==JSON.stringify(E.checks)||R.checks_failed)throw Error("Dependency reproduction mismatch");
console.log(JSON.stringify({status:R.status,checks_passed:R.checks_passed,checks_failed:R.checks_failed,native_calls:0}));
