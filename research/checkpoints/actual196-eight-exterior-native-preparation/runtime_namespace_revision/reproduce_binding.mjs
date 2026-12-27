import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url)),root=path.dirname(here);
const read=n=>fs.readFileSync(path.join(here,n),"utf8");
const current=n=>fs.readFileSync(path.join(root,n),"utf8");
const D=Function(current("runtime_integration/streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",current("runtime_integration/hash_text.js")+"\nreturn hashText;")(D);
const input=JSON.parse(read("BINDING_INPUTS.json"));
const bind=Function(read("bind_core.js")+"\nreturn bindCurrentEight;")();
const output=bind(input,H);
for(const [name,text]of Object.entries(output))if(current(name)!==text)throw Error("Binding output differs "+name);
const virtual={};
for(const r of input.core_readbacks) {
 const name=r.path.slice(input.prefix.length+1);
 const text=name==="CONTROL_REVIEW_CONTRACT.json"?input.core_contract:name==="READINESS.json"?input.core_readiness:current(name);
 const p=H(text);
 if(p.bytes!==r.bytes||p.sha256!==r.sha256||p.git_blob!==r.git_blob)throw Error("Current core text differs "+name);
 virtual[path.join(root,name)]=text;
}
const coreFs={readFileSync:(p,e)=>{if(e!=="utf8"||typeof virtual[p]!=="string")throw Error("Missing exact core file "+p);return virtual[p];}};
const sourceUrl="file:///"+path.join(root,"runtime_namespace_revision/reproduce.mjs").replace(/^\/+/,"");
const sourceRunner=read("reproduce.mjs").replace(/^import .*;\n/gm,"").replace(/import\.meta\.url/g,JSON.stringify(sourceUrl));
let previous="";
Function("fs","path","fileURLToPath","process",sourceRunner)(coreFs,path,fileURLToPath,{stdout:{write:s=>{previous+=s;}}});
const source=JSON.parse(previous),report=JSON.parse(output["runtime_namespace_revision/BINDING_CHECKS.json"]);
if(source.status!=="PASS"||source.current_checks!==103||source.current_failed!==0)throw Error("Current source reconstruction failed");
process.stdout.write(JSON.stringify({status:"PASS",binding_checks:report.checks_passed,binding_failed:0,current_core:input.actual_core.sha,current_source:source,source_audit_changes:0,runtime_changes_at_binding:0,python_executions:0,lean_executions:0,ref_mutations:0})+"\n");
