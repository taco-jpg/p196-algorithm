import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url));
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const D=Function(read("authoring/streaming_digests.js")+";return makeStreamingDigests;")()();
const H=Function("D",read("authoring/hash_text.js")+";return hashText;")(D);
const M=JSON.parse(read("binding/CURRENT_BOUND_FILE_MANIFEST.json")),F={};
for(const row of M.files){const b=read(row.path),p=H(b);if(p.bytes!==row.bytes||p.sha256!==row.sha256||p.git_blob!==row.git_blob)throw Error("Current whole file mismatch "+row.path);F[row.path]=b;}
const I=JSON.parse(F["binding/BINDING_INPUTS.json"]);
const check=Function(F["binding/check_binding.js"]+";return checkNative8ThreeBinding;")();
const result=check(F,I,H);
if(result.checks_failed||JSON.stringify(result)!==JSON.stringify(JSON.parse(F["binding/BINDING_CHECKS.json"])))throw Error("Documentary binding mismatch");
const reconstructed={...F};
for(const d of JSON.parse(F["binding/BINDING_DELTA.json"]).modifications){if(reconstructed[d.path]!==d.after)throw Error("Current inverse frame differs");reconstructed[d.path]=d.before;}
const run=Function(F["run_returned.js"]+";return runReturnedReceiver;")()(reconstructed);
if(JSON.stringify(run.result)!==JSON.stringify(I.current_result))throw Error("Whole original author runner mismatch");
process.stdout.write(JSON.stringify({source_checks:run.result.source_checks,boundary_models:run.result.boundary_models,binding_checks:result.checks_passed,failures:0,source_commit:I.core_commit.sha,frames:run.result.frames,regenerated_outputs:run.result.regenerated_outputs,current_read_files:M.files.length,python_processes:0,original_requests:0,native_processes:0,ref_mutations:0},null,2)+"\n");
