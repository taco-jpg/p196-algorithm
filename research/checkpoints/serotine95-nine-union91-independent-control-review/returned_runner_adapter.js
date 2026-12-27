function runReviewModule(files,references,bodies){
const program=files["reproduce.mjs"],allowed=['import fs from "node:fs";','import path from "node:path";','import {fileURLToPath} from "node:url";','import {execFileSync} from "node:child_process";'];
for(const x of program.split("\n").filter(x=>x.startsWith("import ")))if(!allowed.includes(x))throw Error("Unexpected review runner import");
const body=program.split("\n").filter(x=>!allowed.includes(x)).join("\n").replaceAll("import.meta.url","moduleURL"),output=[];
const norm=p=>{const out=[];for(const x of p.split("/")){if(!x||x===".")continue;if(x==="..")out.pop();else out.push(x);}return "/"+out.join("/");};
const path={join:(...a)=>norm(a.join("/")),dirname:p=>norm(p).slice(0,norm(p).lastIndexOf("/"))||"/"};
const fs={readFileSync:(p,encoding)=>{const n=norm(p);if(encoding!=="utf8"||!n.startsWith("/review/")||!Object.hasOwn(files,n.slice(8)))throw Error("Unexpected review file read");return files[n.slice(8)];}};
const bySpec=new Map(references.files.map(r=>[r.commit+":"+r.path,r]));
const execFileSync=(command,args,options)=>{
 if(command!=="git"||args[0]!=="--no-lazy-fetch"||args[1]!=="-C"||args[2]!=="/repository"||options.encoding!=="utf8"||options.env.GIT_NO_LAZY_FETCH!=="1")throw Error("Unexpected child command");
 const r=bySpec.get(args[4]);if(!r)throw Error("Unknown immutable input");
 if(args[3]==="rev-parse")return r.git_blob+"\n";
 if(args[3]==="show")return bodies[r.id];
 throw Error("Unexpected Git operation");
};
const process={argv:["node","reproduce.mjs","/repository"],env:{},stdout:{write:x=>output.push(x)}};
Function("fs","path","fileURLToPath","execFileSync","process","moduleURL",body)(fs,path,u=>{if(u!=="file:///review/reproduce.mjs")throw Error("Unexpected module URL");return "/review/reproduce.mjs";},execFileSync,process,"file:///review/reproduce.mjs");
return output.join("");
}