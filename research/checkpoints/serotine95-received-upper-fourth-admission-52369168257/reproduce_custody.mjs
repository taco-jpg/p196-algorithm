import fs from "node:fs";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url),{H}=require("./hash_runtime.cjs"),{checkAdmission}=require("./check_custody.cjs");
const read=n=>JSON.parse(fs.readFileSync(new URL(n,import.meta.url),"utf8")),refs=read("ADMISSION_INPUT_REFERENCES.json"),X=read("ADMISSION_BASE_INPUTS.json"),texts={},cache={};
for(const r of refs){
 let t=cache[r.git_blob];
 if(t===undefined){const h={Accept:"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28"};if(process.env.GITHUB_TOKEN)h.Authorization="Bearer "+process.env.GITHUB_TOKEN;
 const response=await fetch("https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/"+r.git_blob,{headers:h});if(!response.ok)throw Error("Immutable ordinary input "+r.id+" "+response.status);
 const b=await response.json();if(b.encoding!=="base64")throw Error("Input encoding");t=Buffer.from(b.content,"base64").toString("utf8");cache[r.git_blob]=t;}
 const p=H(t);if(p.bytes!==r.bytes||p.sha256!==r.sha256||p.git_blob!==r.git_blob)throw Error("Whole input pin "+r.id);texts[r.id]=t;
}
const roles={descriptor:"descriptor",batch:"batch",original_metadata:"ORIGINAL_METADATA.json",zip_inventory:"ZIP_INVENTORY.json",tar_inventory:"TAR_INVENTORY.json",validation:"VALIDATION.json",saved_case:"CASE.json",custody:"CUSTODY_AT_VERIFICATION.json",artifact_bindings:"artifact_bindings",dependency_context:"dependency_context",run_identity:"run_identity",current_case:"current_case",native_result:"native_result",provider_union:"provider_union"};
for(const[k,id]of Object.entries(roles))X[k]=JSON.parse(texts[id]);
X.references=refs.filter(r=>!["current_case","native_result","provider_union"].includes(r.id));X.texts=Object.fromEntries(X.references.map(r=>[r.id,texts[r.id]]));
const checks=checkAdmission(X,H),failed=checks.filter(x=>!x.pass);console.log(JSON.stringify({checks:checks.length,failed,original_requests:0,archive_requests:0,native_processes:0,opaque_body_reads:0},null,2));if(failed.length)process.exitCode=1;
