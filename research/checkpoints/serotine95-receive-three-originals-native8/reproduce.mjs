import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url));
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const D=Function(read("authoring/streaming_digests.js")+";return makeStreamingDigests;")()();
const H=Function("D",read("authoring/hash_text.js")+";return hashText;")(D);
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const checkPin=(body,pin,label)=>{const p=H(body);if(p.bytes!==pin.bytes||p.sha256!==pin.sha256||p.git_blob!==pin.git_blob)throw Error("Complete pin mismatch "+label);};
const pinIndex=JSON.parse(read("REPRODUCTION_FILE_PINS.json"));
for(const row of pinIndex.files)checkPin(read(row.path),row,row.path);
const M=JSON.parse(read("AUTHOR_INPUTS_MANIFEST.json"));
const joined=M.parts.map(p=>{const b=read(p.path);checkPin(b,p,p.path);return b;}).join("");
checkPin(joined,M.joined,"joined author input");
const I=JSON.parse(joined);
const build=Function(read("authoring/build_receiver.js")+";return buildNative8ThreeReceiver;")();
const check=Function(read("authoring/check_receiver.js")+";return checkNative8ThreeReceiver;")();
const boundary=Function(read("authoring/check_boundary_models.js")+";return boundaryModelsNative8Three;")();
const B=build(I,H);
for(const[p,b]of Object.entries(B.files))if(read(p)!==b)throw Error("Regenerated file mismatch "+p);
const result=check(I,B,H),models=boundary(B);
if(result.checks_failed||!equal(result,JSON.parse(read("AUTHOR_CHECKS.json"))))throw Error("Author static result mismatch");
if(models.checks_failed||!equal(models,JSON.parse(read("BOUNDARY_CASES.json"))))throw Error("Boundary model result mismatch");
process.stdout.write(JSON.stringify({
 source_checks:result.checks_passed,boundary_models:models.checks_passed,failures:0,
 regenerated_outputs:Object.keys(B.files).length,frames:B.frames.length,
 changed_callables:B.bindings.filter(r=>r.status==="CHANGED").length,
 literal_callables:B.bindings.filter(r=>r.status==="UNCHANGED").length,
 fixed:{groups:1,modules:3,full_endpoints:4,selected_members:24,context_providers:114},
 python_processes:0,native_processes:0,original_requests:0,ref_mutations:0
},null,2)+"\n");
