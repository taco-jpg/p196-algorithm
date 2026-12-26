import {readFileSync} from "node:fs";
const read=n=>readFileSync(new URL(n,import.meta.url),"utf8");
const D=Function(read("DIGESTS.js")+";return makeStreamingDigests();")();
const H=Function("D",read("HASH_TEXT.js")+";return hashText;")(D);
const P=Function(read("LEAN_TEXT.js")+";return {declarations,explicitArguments,auditExamples};")();
const I=JSON.parse(read("AUTHOR_INPUTS.json"));
const R=Function(read("verify_source_packet.js")+";return checkOneFiveSix;")()(I,H,P);
if(R.checks_failed||JSON.stringify(R)!==JSON.stringify(JSON.parse(read("AUTHOR_CHECKS.json"))))throw new Error("Author source-check reproduction mismatch");
for(const f of JSON.parse(read("INPUT_MANIFEST.json")).files){const p=H(read(f.path));if(p.bytes!==f.bytes||p.sha256!==f.sha256||p.git_blob!==f.git_blob)throw new Error("File identity mismatch: "+f.path);}
console.log(JSON.stringify({checks_passed:R.checks_passed,checks_failed:R.checks_failed,exact_reproduction:true,new_scalar_diagnostic_rerun:false,native_acceptance:false}));
