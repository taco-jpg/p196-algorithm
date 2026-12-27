import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url)),root=path.dirname(here);
const read=n=>fs.readFileSync(path.join(here,n),"utf8");
const D=Function(read("streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",read("hash_text.js")+"\nreturn hashText;")(D);
const input=JSON.parse(read("BINDING_INPUTS.json"));
const build=Function(read("bind_core.js")+"\nreturn bindEightRuntime;")();
const output=build(input,H);
for(const[n,t]of Object.entries(output))if(fs.readFileSync(path.join(root,n),"utf8")!==t)throw Error("Bound output differs "+n);
const delta=JSON.parse(output["runtime_integration/BINDING_DELTA.json"]);
const virtual={};
for(const record of input.core_file_records)virtual[path.join(root,record.name)]=fs.readFileSync(path.join(root,record.name),"utf8");
for(const frame of delta.modifications){
 const p=path.join(root,frame.path);
 if(virtual[p]!==frame.after)throw Error("Bound frame differs "+frame.path);
 virtual[p]=frame.before;
}
for(const record of input.core_file_records){
 const pin=H(virtual[path.join(root,record.name)]);
 if(pin.bytes!==record.bytes||pin.sha256!==record.sha256||pin.git_blob!==record.git_blob)throw Error("Core reconstruction mismatch "+record.name);
}
let coreOutput="";
const coreFs={readFileSync:(p,encoding)=>{if(encoding!=="utf8"||typeof virtual[p]!=="string")throw Error("Missing reconstructed core file "+p);return virtual[p];}};
const runner=virtual[path.join(here,"reproduce.mjs")].replace(/^import .*;\n/gm,"").replace(/import\.meta\.url/g,JSON.stringify(import.meta.url));
Function("fs","path","fileURLToPath","process",runner)(coreFs,path,fileURLToPath,{stdout:{write:s=>{coreOutput+=s;}}});
const result=JSON.parse(coreOutput),binding=JSON.parse(output["runtime_integration/BINDING_CHECKS.json"]);
if(result.checks_passed!==624||result.checks_failed!==0)throw Error("Current core reproduction differs");
process.stdout.write(JSON.stringify({status:"PASS",binding_checks:binding.checks_passed,failed:binding.checks_failed,
 core:result,reconstructed_core_files:input.core_file_records.length,python_executions:0,lean_executions:0,ref_mutations:0})+"\n");
