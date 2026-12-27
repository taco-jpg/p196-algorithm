import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const root=path.dirname(path.dirname(fileURLToPath(import.meta.url)));
const read=n=>fs.readFileSync(path.join(root,n),"utf8");
const D=Function(read("preparation/streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",read("preparation/hash_text.js")+"\nreturn hashText;")(D);
const R=Function(read("preparation/review_helpers.js")+"\nreturn reviewHelpers;")()(H);
const input=JSON.parse(read("preparation/BINDING_INPUTS.json"));
if(!R.same(H(read("CURRENT_FILE_PINS.json")),input.current_core_manifest))throw Error("Core manifest");
if(!R.same(H(read("CORE_READBACK_RECEIPT.json")),input.core_readback_pin))throw Error("Core receipt");
const build=Function(read("preparation/bind_core.js")+"\nreturn bindFiveCore;")();
const g=build(input,H,R);for(const [n,t]of Object.entries(g.files))if(read(n)!==t)throw Error("Binding output "+n);
const map=new Map(),manifest=JSON.parse(read("CURRENT_FILE_PINS.json"));
for(const p of manifest.text_files){let text=read(p.path);if(p.path==="CONTROL_REVIEW_CONTRACT.json")text=input.old_contract;if(p.path==="READINESS.json")text=input.old_readiness;
 if(!R.same(H(text),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}))throw Error("Reconstructed core "+p.path);map.set(path.join(root,p.path),text);}
map.set(path.join(root,"CURRENT_FILE_PINS.json"),read("CURRENT_FILE_PINS.json"));
const corefs={readFileSync:(p,e)=>{if(e!=="utf8"||!map.has(p))throw Error("Core virtual read "+p);return map.get(p);}};
let stdout="";const code=read("preparation/reproduce_runtime.mjs").replace(/^import .*;\n/gm,"").replace(/import\.meta\.url/g,JSON.stringify(path.join(root,"preparation/reproduce_runtime.mjs")));
Function("fs","path","fileURLToPath","process",code)(corefs,path,x=>x,{stdout:{write:s=>stdout+=s}});
const prior=JSON.parse(stdout);
process.stdout.write(JSON.stringify({status:"PASS_COMPLETE_BOUND_CURRENT_REPRODUCTION",binding_checks:g.report.checks_passed,checks_failed:0,core:input.core_metadata.sha,
 current_core_text_versions:map.size,core_reproduction:prior,original_log_or_object_reads:0,python_or_lean_executions:0,ref_mutations:0})+"\n");
