import fs from "node:fs";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8");
const U=new Function(read("evidence_utilities.js")+";return makeEvidenceUtilities();")();
const verify=new Function(read("verify_native_transcript.js")+";return verifyNativeTranscript;")();
const input=JSON.parse(read("PARSER_INPUTS.json"));input.log=read("ORIGINAL_JOB.log");
const result=verify(input,U),expected=JSON.parse(read("TRANSCRIPT_RESULT.json"));
if(JSON.stringify(result)!==JSON.stringify(expected))throw Error("Saved original reproduction differs");
console.log(JSON.stringify({status:result.status,checks_passed:result.checks_passed,checks_failed:result.checks_failed,accepted_module_count:result.accepted_module_count,accepted_endpoint_count:result.accepted_endpoint_count,native_calls:0,original_requests:0}));
