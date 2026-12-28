import fs from "node:fs";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url),{H}=require("./hash_runtime.cjs"),{checkData}=require("./check_data.cjs");
const read=n=>JSON.parse(fs.readFileSync(new URL(n,import.meta.url),"utf8"));
const E=read("INPUT_REFERENCES.json"),V=read("EVIDENCE.json"),T={};
for(const r of E){
 const headers={Accept:"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28"};
 if(process.env.GITHUB_TOKEN)headers.Authorization="Bearer "+process.env.GITHUB_TOKEN;
 const res=await fetch("https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/"+r.git_blob,{headers});
 if(!res.ok)throw Error("Input "+r.id+" "+res.status);
 const b=await res.json();if(b.encoding!=="base64")throw Error("Encoding");
 const t=Buffer.from(b.content,"base64").toString("utf8"),h=H(t);
 if(h.bytes!==r.bytes||h.sha256!==r.sha256||h.git_blob!==r.git_blob)throw Error("Whole ordinary input "+r.id);T[r.id]=t;
}
const R=checkData(T,E,V,H);if(JSON.stringify(R)!==JSON.stringify(read("DATA_CHECKS.json")))throw Error("Complete result mismatch");
const failed=R.checks.filter(x=>!x.pass);console.log(JSON.stringify({checks:R.checks.length,failed,data_only:true,control_approval:false,native_acceptance:false},null,2));if(failed.length)process.exitCode=1;
