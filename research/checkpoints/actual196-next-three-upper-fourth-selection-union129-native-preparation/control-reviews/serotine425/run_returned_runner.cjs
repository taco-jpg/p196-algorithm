"use strict";
const fs=require("node:fs/promises"),path=require("node:path"),{pathToFileURL}=require("node:url");
(async()=>{
 const root=__dirname;
 const {reproduce}=await import(pathToFileURL(path.join(root,"reproduce.mjs")).href);
 const readLocal=name=>fs.readFile(path.join(root,name),"utf8");
 const readReference=async r=>{
   if(!/^[a-f0-9]{40}$/.test(r.ref)||r.path.startsWith("/")||r.path.split("/").includes("..")||/\.(olean|tar|gz|zip|log)$/.test(r.path))throw Error("Nonordinary reference");
   if(process.env.P196_REVIEW_INPUT_ROOT)return fs.readFile(path.join(process.env.P196_REVIEW_INPUT_ROOT,r.ref,r.path),"utf8");
   const url="https://api.github.com/repos/taco-jpg/p196-algorithm/contents/"+r.path.split("/").map(encodeURIComponent).join("/")+"?ref="+r.ref;
   const headers={Accept:"application/vnd.github.raw+json","User-Agent":"p196-read-only-current-control-reproduction"};
   if(process.env.GITHUB_TOKEN)headers.Authorization="Bearer "+process.env.GITHUB_TOKEN;
   const response=await fetch(url,{headers});
   if(!response.ok)throw Error("Ordinary reference HTTP "+response.status+" "+r.key);
   return response.text();
 };
 process.stdout.write(JSON.stringify(await reproduce(readLocal,readReference),null,2)+"\n");
})().catch(e=>{process.stderr.write(String(e)+"\n");process.exitCode=1;});
