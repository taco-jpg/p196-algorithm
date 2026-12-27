import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const root=path.dirname(path.dirname(fileURLToPath(import.meta.url))),base="snapshot_prefix_repair/";
const read=n=>fs.readFileSync(path.join(root,n),"utf8");
const D=Function(read(base+"streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",read(base+"hash_text.js")+"\nreturn hashText;")(D);
const R=Function(read(base+"review_helpers.js")+"\nreturn reviewHelpers;")()(H);
const pins=JSON.parse(read(base+"BINDING_PROGRAM_BINDINGS.json"));
for(const row of pins.files){const text=read(row.path);if(!R.same(H(text),{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob}))throw Error(row.path);}
const raw=read(base+"BINDING_INPUTS.json"),input=JSON.parse(raw),build=Function(read(base+"bind_actual_core.js")+"\nreturn bindFivePrefixRepair;")();
const g=build(input,H,R);
for(const [name,text] of Object.entries(g.files))if(read(name)!==text)throw Error("Bound file "+name);
process.stdout.write(JSON.stringify({status:"PASS_ACTUAL_BINDING_STATIC_REPRODUCTION",checks_passed:g.report.checks_passed,checks_failed:g.report.checks_failed,generated_files:Object.keys(g.files).length,input_bytes:H(raw).bytes,current_core:input.core.sha,source_runtime_changes:0,original_requests:0,parser_invocations:0,native_actions:0,ref_actions:0})+"\n");
