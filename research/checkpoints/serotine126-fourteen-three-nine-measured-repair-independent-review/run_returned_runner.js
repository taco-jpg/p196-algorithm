function runVirtualMjs(files,name) {
 const source=files[name],imports=['import fs from "node:fs";\n','import path from "node:path";\n','import {fileURLToPath} from "node:url";\n'];let body=source;
 for(const line of imports){if(!body.startsWith(line))throw Error("Unexpected runner import frame");body=body.slice(line.length);}
 const hits=(body.match(/import\.meta\.url/g)||[]).length;if(hits!==1)throw Error("Expected one module URL");body=body.replace("import.meta.url","moduleURL");
 const reads=[],norm=p=>{if(typeof p!=="string"||!p.startsWith("/"))throw Error("Expected fixed absolute path");const s=[];for(const x of p.split("/")){if(x===""||x===".")continue;if(x===".."){if(!s.length)throw Error("Path escape");s.pop();}else s.push(x);}return "/"+s.join("/");};
 const fs={readFileSync(p,enc){if(enc!=="utf8")throw Error("Only UTF8 fixture reads");const absolute=norm(p);if(!absolute.startsWith("/review/"))throw Error("Fixture escape");const key=absolute.slice(8);if(!Object.hasOwn(files,key))throw Error("Missing fixture "+key);reads.push(key);return files[key];}};
 const path={dirname:p=>p.slice(0,p.lastIndexOf("/"))||"/",join:(...x)=>norm(x.join("/"))},fileURLToPath=u=>{if(typeof u!=="string"||!u.startsWith("file:///"))throw Error("Unexpected URL");return u.slice(7);};let output="";
 Function("fs","path","fileURLToPath","process","moduleURL",body)(fs,path,fileURLToPath,{stdout:{write:s=>output+=s}},"file:///review/"+name);
 return {result:JSON.parse(output),reads,execution:"Complete returned runner body with three documented Node-import adapters; in-memory UTF8 reads only."};
}