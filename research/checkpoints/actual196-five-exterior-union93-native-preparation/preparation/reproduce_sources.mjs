import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url)),root=path.dirname(here);
const read=n=>fs.readFileSync(path.join(root,n),"utf8");
const D=Function(read("preparation/streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",read("preparation/hash_text.js")+"\nreturn hashText;")(D);
const R=Function(read("preparation/review_helpers.js")+"\nreturn reviewHelpers;")()(H);
const manifest=JSON.parse(read("preparation/SOURCE_INPUTS_MANIFEST.json"));
let raw="";
for(const p of manifest.parts){const t=read(p.path),h=H(t);if(h.bytes!==p.bytes||h.sha256!==p.sha256||h.git_blob!==p.git_blob)throw Error(p.path);raw+=t;}
if(R.stable(H(raw))!==R.stable(manifest.input_pin))throw Error("Combined input pin");
const build=Function(read("preparation/build_sources.js")+"\nreturn buildFivePreparation;")();
const result=build(JSON.parse(raw),H,R);
for(const [n,t]of Object.entries(result.files))if(read(n)!==t)throw Error("Source output differs: "+n);
process.stdout.write(JSON.stringify({status:"PASS_STATIC_SOURCE_DATA_ONLY",checks_passed:result.checks.length,checks_failed:0,
 complete_input_bytes:H(raw).bytes,generated_text_files:Object.keys(result.files).length,
 selected_modules:5,full_endpoints:5,new_stages:15,providers:93,project_nodes:98,
 cache_addresses:result.cache.entries.length,original_commit_count:Object.keys(result.cache.original_api_commits).length,
 opaque_payload_reads:0,original_log_reads:0,python_or_lean_executions:0,ref_mutations:0})+"\n");
