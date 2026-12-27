function runPublishedAuthor(files){
const program=files["author/reproduce.mjs"];
const imports=['import fs from "node:fs";','import path from "node:path";','import {fileURLToPath} from "node:url";'];
for(const line of program.split("\n").filter(x=>x.startsWith("import ")))if(!imports.includes(line))throw Error("Unexpected author import");
const body=program.split("\n").filter(x=>!imports.includes(x)).join("\n").replaceAll("import.meta.url","moduleURL");
const output=[];
const norm=p=>{const a=[];for(const x of p.split("/")){if(!x||x===".")continue;if(x==="..")a.pop();else a.push(x);}return "/"+a.join("/");};
const path={join:(...a)=>norm(a.join("/")),dirname:p=>norm(p).slice(0,norm(p).lastIndexOf("/"))||"/"};
const fs={readFileSync:(p,enc)=>{if(enc!=="utf8")throw Error("Only UTF8");const n=norm(p);if(!n.startsWith("/packet/"))throw Error("Outside packet");const key=n.slice(8);if(!Object.hasOwn(files,key))throw Error("Missing "+key);return files[key];}};
Function("fs","path","fileURLToPath","process","moduleURL",body)(fs,path,u=>{if(u!=="file:///packet/author/reproduce.mjs")throw Error("Unexpected URL");return "/packet/author/reproduce.mjs";},{stdout:{write:s=>output.push(s)}},"file:///packet/author/reproduce.mjs");
return JSON.parse(output.join(""));
}