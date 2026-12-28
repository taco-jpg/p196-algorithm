import { readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
const here = dirname(fileURLToPath(import.meta.url));
const read = name => readFileSync(join(here,name),"utf8");
const cjs = text => { const module={exports:{}}; new Function("module","exports",text)(module,module.exports); return module.exports; };
const H = cjs(read("hash_runtime.cjs")).H;
const manifest = JSON.parse(read("INPUTS.json"));
const bindings=[];
const equal=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
for(const [name,pin] of Object.entries(manifest.programs)){
 const actual=H(read(name));bindings.push({name:"program "+name,passed:equal(actual,pin)});
}
const texts={};
for(const part of manifest.parts){
 const raw=read(part.file);bindings.push({name:"part "+part.file,passed:equal(H(raw),part.pin)});
 const data=JSON.parse(raw);
 for(const [key,text] of Object.entries(data)){if(Object.hasOwn(texts,key))throw Error("Duplicate input "+key);texts[key]=text;}
}
for(const ref of manifest.references){bindings.push({name:"reference "+ref.key,passed:equal(H(texts[ref.key]),{bytes:ref.bytes,sha256:ref.sha256,git_blob:ref.git_blob})});}
if(Object.keys(texts).length!==manifest.references.length)throw Error("Whole input set mismatch");
if(bindings.some(row=>!row.passed))throw Error("Input/program binding failure");
const U=cjs(read("metadata_runtime.cjs"))();
const result=cjs(read("check_source.cjs"))({texts,constants:manifest.constants},H,U);
const output={...result,input_binding_checks:bindings.length,input_binding_failures:0,whole_reference_count:manifest.references.length,whole_reference_bytes:manifest.reference_bytes,returned_total_checks:result.checks_passed+bindings.length};
console.log(JSON.stringify(output,null,2));
if(result.checks_failed)throw Error("Current author check failed");
