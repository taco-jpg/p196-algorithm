import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url));
const read=n=>fs.readFileSync(path.join(here,n),"utf8");
const makeHash=new Function(read("hash_factory.js")+";return makeHash;")();
const H=makeHash(read("streaming_digests.js"),read("hash_text.js"));
const manifest=JSON.parse(read("INPUT_MANIFEST.json"));
let text="";
for(const p of manifest.parts){const s=read(p.path);if(JSON.stringify(H(s))!==JSON.stringify({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}))throw Error("Part pin: "+p.path);text+=s;}
if(JSON.stringify(H(text))!==JSON.stringify(manifest.complete))throw Error("Complete input pin");
const source=new Function(read("check_eight.js")+";return reviewEight;")()(JSON.parse(text),H);
const binding=new Function(read("check_binding.js")+";return reviewBinding;")()(JSON.parse(read("BINDING_INPUT.json")));
if(JSON.stringify(source)!==JSON.stringify(JSON.parse(read("SOURCE_REVIEW_RESULT.json"))))throw Error("Source result mismatch");
if(JSON.stringify(binding)!==JSON.stringify(JSON.parse(read("BINDING_REVIEW_RESULT.json"))))throw Error("Binding result mismatch");
console.log(JSON.stringify({source_checks:source.checks_passed,binding_checks:binding.checks_passed,failed:source.checks_failed+binding.checks_failed,native_executions:0},null,2));
if(source.checks_failed+binding.checks_failed)process.exitCode=1;

