import fs from "node:fs";
import path from "node:path";
import cp from "node:child_process";
import {fileURLToPath} from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url));
const repo=path.resolve(process.argv[2]||process.cwd());
const read=n=>fs.readFileSync(path.join(here,n),"utf8");
const U=new Function(read("evidence_utilities.js")+"\nreturn makeEvidenceUtilities;")()();
const G=new Function(read("evidence_utilities.js")+"\nreturn defsGitBlob;")();
const P=new Function(read("python_regions.js")+"\nreturn pythonRegions;")();
const refs=JSON.parse(read("INPUT_REFERENCES.json"));
const input=JSON.parse(read("ROOT_REVIEW_METADATA.json"));
for(const group of ["files","baseline","final_files"]){input[group]={};for(const p of refs[group]){
 const content=cp.execFileSync("git",["-C",repo,"show",p.commit+":"+p.path],{encoding:"utf8",maxBuffer:16*1024*1024});
 const b=U.utf8encode(content);
 if(b.length!==p.bytes||U.sha256(b)!==p.sha256||G(b,U)!==p.git_blob)throw new Error("Input identity mismatch: "+p.path);
 input[group][p.key]={content,sha:p.git_blob};
}}
input.original_result=JSON.parse(input.files[input.original_result_from_core_file].content);
const review=new Function(read("review_controls.js")+"\n"+read("review_final_binding.js")+"\nreturn reviewThreeFinal;")();
const result=review(input,U,G,P);
const expected=JSON.parse(read("COMBINED_REVIEW.json"));
if(JSON.stringify(result)!==JSON.stringify(expected))throw new Error("Review result differs from sealed report");
process.stdout.write(JSON.stringify({status:result.status,checks_passed:result.checks_passed,checks_failed:result.checks_failed})+"\n");
