import {readFileSync} from "node:fs";
const read=n=>readFileSync(new URL(n,import.meta.url),"utf8");
const H=new Function(read("../hash_factory.js")+";return makeHash;")()(read("../streaming_digests.js"),read("../hash_text.js"));
const L=new Function(read("../declarations.js")+";return {declarations,auditExamples,explicitArguments};")();
const V=new Function(read("verify_repair.js")+";return verifyRepair;")();
const r=V(JSON.parse(read("INPUT.json")),H,L);
if(JSON.stringify(r)!==JSON.stringify(JSON.parse(read("AUTHOR_CHECKS.json"))))throw Error("Returned reproduction mismatch");
process.stdout.write(JSON.stringify({status:r.status,checks:r.checks_passed,failed:r.checks_failed,native_acceptance:false})+"\n");
