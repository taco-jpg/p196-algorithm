import fs from "node:fs";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {H}=require("./hash_runtime.cjs");
const {check}=require("./check_source.cjs");
const {checkReport}=require("./check_report.cjs");
const read=name=>JSON.parse(fs.readFileSync(new URL(name,import.meta.url),"utf8"));
const refs=read("INPUT_REFERENCES.json"),V=read("EVIDENCE.json"),report=read("CONTROL_REVIEW.json"),T={};
for(const ref of refs){
 const headers={Accept:"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28"};
 if(process.env.GITHUB_TOKEN)headers.Authorization="Bearer "+process.env.GITHUB_TOKEN;
 const response=await fetch("https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/"+ref.git_blob,{headers});
 if(!response.ok)throw Error("Immutable input read failed: "+ref.id+" "+response.status);
 const body=await response.json();
 if(body.encoding!=="base64")throw Error("Unsupported immutable input encoding: "+ref.id);
 const text=Buffer.from(body.content,"base64").toString("utf8"),pin=H(text);
 if(body.sha!==ref.git_blob||pin.git_blob!==ref.git_blob||pin.sha256!==ref.sha256||pin.bytes!==ref.bytes)throw Error("Whole immutable input mismatch: "+ref.id);
 T[ref.id]=text;
}
const source=check(T,refs,V,H),contract=checkReport(report,JSON.parse(T.contract),source,T,H);
const result={source_checks:source.length,report_checks:contract.length,failed:[...source,...contract].filter(x=>!x.pass),native_processes:0,original_requests:0,parser_invocations:0,archive_requests:0,opaque_body_reads:0};
console.log(JSON.stringify(result,null,2));
if(result.failed.length)process.exitCode=1;
