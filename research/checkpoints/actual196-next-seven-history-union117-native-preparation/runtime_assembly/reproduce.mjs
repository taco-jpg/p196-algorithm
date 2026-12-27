import {readFileSync} from "node:fs";
const here=n=>readFileSync(new URL(n,import.meta.url),"utf8");
const root=new URL("../../../../",import.meta.url);
const D=Function(here("../restoration_assembly/streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",here("../restoration_assembly/hash_text.js")+"\nreturn hashText;")(D);
const M=JSON.parse(here("INPUT_REFERENCES.json")),F={};
for(const r of M.files){const text=readFileSync(new URL(r.path,root),"utf8");if(JSON.stringify(H(text))!==JSON.stringify({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}))throw Error("Input pin "+r.path);F[r.role]=text;}
const I=Function(here("assemble_input.js")+"\nreturn assembleInput;")()(F,M);
const result=Function(here("check_runtime.js")+"\nreturn checkRuntime;")()(I,H);
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(here("../AUTHOR_CHECKS.json"))))throw Error("Saved checks differ");
console.log(JSON.stringify(result));
