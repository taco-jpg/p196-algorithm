import fs from "node:fs/promises";
import path from "node:path";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {reviewStructuralData}=require("./check_structural_data.js");
const {H}=require("./hash_runtime.js");
export async function reproduce(evidenceDirectory){
 const manifest=JSON.parse(await fs.readFile(new URL("./INPUT_REFERENCES.json",import.meta.url),"utf8"));
 const inputs={prefix:manifest.runtime_prefix,files:{},descriptors:{}};
 for(const e of manifest.entries){
  const content=await fs.readFile(path.join(evidenceDirectory,e.local_file),"utf8"),hash=H(content);
  if(!["bytes","sha256","git_blob"].every(k=>hash[k]===e[k]))throw Error("Input pin mismatch: "+e.key);
  const f={ref:e.commit,path:e.path,hash,content,complete:true};
  if(e.role==="files"||e.role==="descriptors")inputs[e.role][e.key]=f;else inputs[e.role]=f;
 }
 return reviewStructuralData(inputs,H);
}
if(process.argv[1]&&path.resolve(process.argv[1])===path.resolve(new URL(import.meta.url).pathname)){
 if(!process.argv[2])throw Error("Supply a directory containing the already saved ordinary UTF-8 references. This runner performs no network or original/payload acquisition.");
 const result=await reproduce(process.argv[2]);
 process.stdout.write(JSON.stringify(result,null,2)+"\n");
 if(result.failed)process.exitCode=1;
}
