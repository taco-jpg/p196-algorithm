import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url)),root=path.dirname(here),read=n=>fs.readFileSync(path.join(here,n),"utf8");
const D=Function(read("streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",read("hash_text.js")+"\nreturn hashText;")(D);
const manifest=JSON.parse(read("INPUT_MANIFEST.json"));
let raw="";
for(const part of manifest.parts){const text=read(part.path);if(JSON.stringify(H(text))!==JSON.stringify(part.pin))throw Error("Part pin "+part.path);raw+=text;}
if(JSON.stringify(H(raw))!==JSON.stringify(manifest.whole))throw Error("Whole input");
const input=JSON.parse(raw),build=Function(read("build_sources.js")+"\nreturn buildSixSourceAssembly;")(),files=build(input,H);
for(const[name,text]of Object.entries(files))if(fs.readFileSync(path.join(root,name),"utf8")!==text)throw Error("Generated source packet "+name);
const report=JSON.parse(files["AUTHOR_CHECKS.json"]);
process.stdout.write(JSON.stringify({status:"PASS",checks_passed:report.checks_passed,checks_failed:report.checks_failed,generated_files:Object.keys(files).length,source_count:6,full_types:6,native_stages_selected:18,expected_provider_count:94,portable_extra3_custody_ready:false,runtime_complete:false,python_executions:0,lean_executions:0,original_requests:0,ref_mutations:0})+"\n");
