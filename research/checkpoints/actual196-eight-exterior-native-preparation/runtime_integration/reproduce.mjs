import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url));
const root=path.dirname(here);
const read=name=>fs.readFileSync(path.join(here,name),"utf8");
const D=Function(read("streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",read("hash_text.js")+"\nreturn hashText;")(D);
const R=Function(read("review_helpers.js")+"\nreturn reviewHelpers;")()(H);
const manifest=JSON.parse(read("INPUT_MANIFEST.json"));
let raw="";
for(const part of manifest.parts){
 const text=read(part.path);
 if(JSON.stringify(H(text))!==JSON.stringify(part.pin))throw Error("Input part mismatch "+part.path);
 raw+=text;
}
if(JSON.stringify(H(raw))!==JSON.stringify(manifest.whole))throw Error("Complete input mismatch");
const input=JSON.parse(raw);
const build=Function(read("build_runtime.js")+"\nreturn buildEightRuntime;")();
const check=Function(read("check_runtime.js")+"\nreturn checkEightRuntime;")();
const finish=Function(read("finish_runtime.js")+"\nreturn finishEightRuntime;")();
const built=build(input,H,R);
const checks=check(input,built,H,R);
if(checks.checks_failed)throw Error(JSON.stringify(checks.checks.filter(x=>!x.pass)));
const files=finish(input,built,checks,H);
for(const [name,text] of Object.entries(files)){
 if(fs.readFileSync(path.join(root,name),"utf8")!==text)throw Error("Generated file differs "+name);
}
process.stdout.write(JSON.stringify({status:"PASS",checks_passed:checks.checks_passed,checks_failed:0,
 boundary_models:checks.boundary_models.length,generated_files:Object.keys(files).length,
 python_executions:0,lean_executions:0,original_endpoint_requests:0,opaque_payload_reads:0,ref_mutations:0})+"\n");
