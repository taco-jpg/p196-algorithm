import {readFileSync} from "node:fs";
const read=name=>readFileSync(new URL(name,import.meta.url),"utf8");
const H=new Function(read("hash_factory.js")+";return makeHash;")()(read("streaming_digests.js"),read("hash_text.js"));
const L=new Function(read("declarations.js")+";return {declarations,auditExamples,explicitArguments};")();
const verify=new Function(read("author_check.js")+";return verifySevenSixNine;")();
const result=verify(JSON.parse(read("AUTHOR_INPUT.json")),H,L);
const expected=JSON.parse(read("AUTHOR_CHECK_RESULT.json"));
if(JSON.stringify(result)!==JSON.stringify(expected)) throw Error("Returned reproduction mismatch");
process.stdout.write(JSON.stringify({status:result.status,checks_passed:result.checks_passed,checks_failed:result.checks_failed,native_acceptance:false})+"\n");
