import fs from "node:fs";
import {execFileSync} from "node:child_process";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8");
const H=new Function(read("hash_factory.js")+";return makeHash;")()(read("streaming_digests.js"),read("hash_text.js"));
const same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
const manifest=JSON.parse(read("INPUTS_MANIFEST.json"));
const input=manifest.parts.map(p=>{const s=read(p.path);if(!same(H(s),p))throw Error("Part pin "+p.path);return s;}).join("");
if(!same(H(input),manifest.whole))throw Error("Whole input pin");
const I=JSON.parse(input),files={};
for(const[p,r]of Object.entries(I.files_by_actual_git_reference)){
 if(!/^[0-9a-f]{40}$/.test(r.commit)||r.path.startsWith("/")||r.path.split("/").includes(".."))throw Error("Invalid Git reference");
 const s=execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:32*1024*1024});
 if(!same(H(s),r))throw Error("Exact referenced text mismatch "+p);
 files[p]=s;
}
delete I.files_by_actual_git_reference;delete I.input_materialization;I.files=files;
const L=new Function(read("declarations.js")+";return {declarations,auditExamples,explicitArguments};")();
const PY=new Function(read("python_regions.js")+";return pythonRegions;")();
const R=new Function(read("root_control_review.js")+";return rootThirteenControlReview;")()(I,H,L,PY);
const expected=JSON.parse(read("CONTROL_REVIEW.json"));
if(JSON.stringify(R.checks)!==JSON.stringify(expected.checks)||R.checks_passed!==expected.checks_passed||R.checks_failed!==expected.checks_failed)throw Error("Review reproduction mismatch");
if(R.checks_failed)throw Error("Control blocked");
console.log(JSON.stringify({status:R.status,checks_passed:R.checks_passed,checks_failed:R.checks_failed,exact_git_inputs:Object.keys(files).length,native_calls:0}));
