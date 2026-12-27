import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const root=path.dirname(path.dirname(fileURLToPath(import.meta.url)));
const read=n=>fs.readFileSync(path.join(root,n),"utf8");
const base="snapshot_prefix_repair/";
const D=Function(read(base+"streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",read(base+"hash_text.js")+"\nreturn hashText;")(D);
const R=Function(read(base+"review_helpers.js")+"\nreturn reviewHelpers;")()(H);
const m=JSON.parse(read(base+"INPUTS_MANIFEST.json"));let raw="";
for(const p of m.parts){const text=read(p.path);if(!R.same(H(text),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}))throw Error("Input part "+p.path);raw+=text;}
if(!R.same(H(raw),m.input_pin))throw Error("Complete input pin");
const build=Function(read(base+"check_repair.js")+"\nreturn buildFivePrefixRepair;")();
const out=build(JSON.parse(raw),H,R),snapshots=new Set(["CONTROL_REVIEW_CONTRACT.json","READINESS.json","CURRENT_REVISION.json"]);
for(const [name,text] of Object.entries(out.files)){const actual=read(snapshots.has(name)?base+"core_snapshot/"+name:name);if(actual!==text)throw Error("Generated file "+name);}
process.stdout.write(JSON.stringify({status:"PASS_STATIC_PREFIX_REPAIR_NOT_NATIVE_EXECUTION",checks_passed:out.report.checks_passed,checks_failed:out.report.checks_failed,generated_files:Object.keys(out.files).length,input_bytes:H(raw).bytes,boundary_cases:out.report.boundary_cases,reader:H(out.files["git_origin_cache.py"]),controller:H(out.files["prepare_five_union93_gate.py"]),original_terminal_requests:0,original_log_reads:0,original_parser_invocations:0,python_or_lean_executions:0,native_dispatches:0,ref_mutations:0})+"\n");
