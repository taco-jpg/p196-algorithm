import fs from "node:fs";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url),{H}=require("./hash_runtime.cjs"),{check}=require("./check_source.cjs");
const read=n=>JSON.parse(fs.readFileSync(new URL(n,import.meta.url),"utf8"));
const refs=read("INPUT_REFERENCES.json"),V=read("AUTHOR_EVIDENCE.json"),expected=read("AUTHOR_CHECKS.json"),T={};
for(const r of refs){
 const headers={Accept:"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28"};
 if(process.env.GITHUB_TOKEN)headers.Authorization="Bearer "+process.env.GITHUB_TOKEN;
 const response=await fetch("https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/"+r.git_blob,{headers});
 if(!response.ok)throw Error("Immutable ordinary input "+r.id+" "+response.status);
 const b=await response.json();if(b.encoding!=="base64")throw Error("Input encoding");
 const t=Buffer.from(b.content,"base64").toString("utf8"),h=H(t);
 if(h.bytes!==r.bytes||h.sha256!==r.sha256||h.git_blob!==r.git_blob)throw Error("Whole input pin "+r.id);T[r.id]=t;
}
const actual=check(T,refs,V,H),failed=actual.checks.filter(x=>!x.pass);
if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error("Author result differs from the saved complete result");
console.log(JSON.stringify({checks:actual.checks.length,failed,diagnostics:actual.diagnostics,lean_processes:0,native_acceptance:false},null,2));
if(failed.length)process.exitCode=1;
