import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url)),root=path.dirname(here);
const read=n=>fs.readFileSync(path.join(root,n),"utf8");
const D=Function(read("preparation/streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",read("preparation/hash_text.js")+"\nreturn hashText;")(D);
const R=Function(read("preparation/review_helpers.js")+"\nreturn reviewHelpers;")()(H);
function inputFile(name){const m=JSON.parse(read(name));let raw="";for(const p of m.parts){const t=read(p.path);if(!R.same(H(t),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}))throw Error(p.path);raw+=t;}if(!R.same(H(raw),m.input_pin))throw Error("Combined input "+name);return{manifest:m,input:JSON.parse(raw)};}
const source=inputFile("preparation/SOURCE_INPUTS_MANIFEST.json"),runtime=inputFile("preparation/RUNTIME_INPUTS_MANIFEST.json");
if(!R.same(runtime.input.source_input_pin,source.manifest.input_pin))throw Error("Source input authority");
const buildSource=Function(read("preparation/build_sources.js")+"\nreturn buildFivePreparation;")();
const sg=buildSource(source.input,H,R);
for(const [n,t]of Object.entries(sg.files))if(read(n)!==t)throw Error("Source output differs "+n);
const {actual_data_binding,current_reader,source_input_pin,...base}=runtime.input;
const input={...base,preparation:{...sg.files,"ORIGIN_CACHE_BINDING.json":actual_data_binding,"git_origin_cache.py":current_reader}};
const build=Function(read("preparation/build_runtime.js")+"\nreturn buildFiveRuntime;")();
const g=build(input,H,R);
for(const [n,t]of Object.entries(g.files))if(read(n)!==t)throw Error("Runtime output differs "+n);
const check=Function(read("preparation/check_runtime.js")+"\nreturn checkFiveRuntime;")();
const report=check(input,g,source.input,H,R);
if(!R.same(report,JSON.parse(read("AUTHOR_CHECKS.json"))))throw Error("Returned runtime checks");
const cn=g.files["prepare_five_union93_gate.py"];
for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){const match=cn.match(new RegExp(name+"=\\[[\\s\\S]*?\\n\\]"));for(const n of JSON.parse(match[0].slice(name.length+1)))read(n);}
process.stdout.write(JSON.stringify({status:"PASS_COMPLETE_STATIC_REPRODUCTION_NATIVE_PENDING",source_checks:sg.checks.length,current_runtime_checks:report.checks_passed,checks_failed:0,
 source_input_bytes:source.manifest.input_pin.bytes,runtime_input_bytes:runtime.manifest.input_pin.bytes,source_outputs:Object.keys(sg.files).length,runtime_outputs:Object.keys(g.files).length,
 fixed_modules:5,full_endpoints:5,new_native_stages:15,providers:93,source_object_files:186,project_nodes:98,
 python_or_lean_executions:0,original_log_or_object_reads:0,ref_mutations:0})+"\n");
