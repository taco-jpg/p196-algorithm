import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url));
const root=path.dirname(here);
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const D=Function(read("author/streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",read("author/hash_text.js")+"\nreturn hashText;")(D);
const R=Function(read("author/review_helpers.js")+"\nreturn reviewHelpers;")()(H);
const manifest=JSON.parse(read("author/INPUT_MANIFEST.json")),inputs={};
for(const row of manifest.files){const body=read(row.read_path);if(R.stable(H(body))!==R.stable(row.pin))throw Error("Input identity: "+row.path);inputs[row.path]=body;}
const current={...inputs};
for(const p of ["REVIEW_CONTRACT.json","READINESS.json","author/CORE_READBACK_RECEIPT.json","author/INPUT_MANIFEST.json","author/BINDING_DELTA.json","author/RECEIVER_DELTA.json","author/WORKFLOW_DELTA.json","author/core/REVIEW_CONTRACT.json","author/core/READINESS.json"])current[p]=read(p);
const author=Function(read("author/check_receiver.js")+"\nreturn checkReceiver;")()(inputs,H,R);
const models=Function(read("author/check_models.js")+"\nreturn checkModels;")()(inputs);
const binding=Function(read("author/check_binding.js")+"\nreturn checkBinding;")()(current,inputs,H,R);
for(const [name,result]of [["AUTHOR_CHECKS",author],["MODEL_CHECKS",models],["BINDING_CHECKS",binding]]){if(result.checks_failed)throw Error(name+" failed: "+JSON.stringify(result.checks.filter(x=>!x.pass)));if(R.stable(result)!==R.stable(JSON.parse(read("author/"+name+".json"))))throw Error(name+" differs from saved result");}
process.stdout.write(JSON.stringify({schema:"p196-seven-receiver-complete-js-reproduction-v1",status:"PASS",input_count:manifest.input_count,author,models,binding,python_executions:0,original_requests:0,native_processes:0,ref_changes:0},null,2)+"\n");
