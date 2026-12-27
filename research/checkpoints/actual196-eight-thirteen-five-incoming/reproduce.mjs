import {readFileSync} from "node:fs";
const read=n=>readFileSync(new URL(n,import.meta.url),"utf8");
const H=new Function(read("hash_factory.js")+";return makeHash;")()(read("streaming_digests.js"),read("hash_text.js"));
const L=new Function(read("declarations.js")+";return {declarations,auditExamples,explicitArguments};")();
const verify=new Function(read("author_check.js")+";return verify8135;")();
const r=verify(JSON.parse(read("AUTHOR_INPUT.json")),H,L);
if(JSON.stringify(r)!==JSON.stringify(JSON.parse(read("AUTHOR_CHECK_RESULT.json"))))throw Error("Returned reproduction mismatch");
process.stdout.write(JSON.stringify({checks:r.checks_passed,failed:r.checks_failed,status:r.status,native_acceptance:false})+"\n");
