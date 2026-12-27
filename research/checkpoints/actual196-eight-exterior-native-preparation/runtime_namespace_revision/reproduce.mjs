import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url)),root=path.dirname(here);
const read=n=>fs.readFileSync(path.join(here,n),"utf8");
const common=n=>fs.readFileSync(path.join(root,"runtime_integration",n),"utf8");
const D=Function(common("streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",common("hash_text.js")+"\nreturn hashText;")(D);
const R=Function(common("review_helpers.js")+"\nreturn reviewHelpers;")()(H);
const manifest=JSON.parse(read("INPUT_MANIFEST.json"));
let raw="";
for(const part of manifest.parts){const t=read(part.path);if(JSON.stringify(H(t))!==JSON.stringify(part.pin))throw Error("Namespace input part "+part.path);raw+=t;}
if(JSON.stringify(H(raw))!==JSON.stringify(manifest.whole))throw Error("Namespace whole input");
const input=JSON.parse(raw),build=Function(read("build_revision.js")+"\nreturn buildNamespaceRevision;")();
const files=build(input,H,R);
for(const[n,t]of Object.entries(files))if(fs.readFileSync(path.join(root,n),"utf8")!==t)throw Error("Namespace revision differs "+n);
const bindingInput=JSON.parse(common("BINDING_INPUTS.json"));
const virtual={};
for(const r of bindingInput.core_file_records)virtual[path.join(root,r.name)]=fs.readFileSync(path.join(root,r.name),"utf8");
for(const n of ["runtime_integration/BINDING_INPUTS.json","runtime_integration/bind_core.js","runtime_integration/reproduce_binding.mjs","runtime_integration/CORE_READBACK_RECEIPT.json","runtime_integration/RUNTIME_CORE_BINDING.json","runtime_integration/BINDING_DELTA.json","runtime_integration/BINDING_CHECKS.json"])
 virtual[path.join(root,n)]=fs.readFileSync(path.join(root,n),"utf8");
for(const[n,t]of Object.entries(input.before_files))virtual[path.join(root,n)]=t;
const oldFs={readFileSync:(p,e)=>{if(e!=="utf8"||typeof virtual[p]!=="string")throw Error("Missing historical source file "+p);return virtual[p];}};
const oldUrl="file:///"+path.join(root,"runtime_integration/reproduce_binding.mjs").replace(/^\/+/,"");
const runner=common("reproduce_binding.mjs").replace(/^import .*;\n/gm,"").replace(/import\.meta\.url/g,JSON.stringify(oldUrl));
let previous="";
Function("fs","path","fileURLToPath","process",runner)(oldFs,path,fileURLToPath,{stdout:{write:s=>{previous+=s;}}});
const old=JSON.parse(previous),report=JSON.parse(files["AUTHOR_CHECKS.json"]);
if(old.binding_checks!==38||old.core.checks_passed!==624||old.failed!==0)throw Error("Historical reconstruction differs");
process.stdout.write(JSON.stringify({status:"PASS",current_checks:report.checks_passed,current_failed:report.checks_failed,
 namespace_models:report.boundary_models.length,historical_reconstructed_binding:old.binding_checks,
 historical_reconstructed_runtime:old.core.checks_passed,source_audit_changes:0,python_executions:0,lean_executions:0,ref_mutations:0})+"\n");
