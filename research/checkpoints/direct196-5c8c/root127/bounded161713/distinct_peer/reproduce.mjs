import fs from "node:fs";
const read=n=>fs.readFileSync(new URL(n,import.meta.url),"utf8");
const H=new Function(read("integrity.js"))();
const review=new Function(read("peer_check.js"))();
const actual=review(JSON.parse(read("complete_inputs.json")),H);
const saved=JSON.parse(read("peer_result.json"));
if(JSON.stringify(actual)!==JSON.stringify(saved))throw new Error("Peer result differs from the saved executed record");
console.log(JSON.stringify({status:actual.status,passed:actual.passed,failures:actual.failures.length,assessments:actual.assessments.length,native_actions:0}));
if(actual.failures.length)process.exitCode=1;
