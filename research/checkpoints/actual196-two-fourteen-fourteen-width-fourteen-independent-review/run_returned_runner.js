function runReturnedRunner(files){
 const imports=['import fs from "node:fs";','import path from "node:path";','import { fileURLToPath } from "node:url";'];
 let script=files["reproduce.mjs"];
 for(const line of imports){if(script.split(line).length!==2)throw Error("unexpected import");script=script.replace(line,"");}
 if(script.split("import.meta.url").length!==2)throw Error("unexpected module URL");
 script=script.replace("import.meta.url",JSON.stringify("/REVIEW/reproduce.mjs"));
 const reads=[],out=[];
 const fs={readFileSync(p,encoding){if(encoding!=="utf8"||!p.startsWith("/REVIEW/"))throw Error("read boundary");const name=p.slice(8);if(!Object.prototype.hasOwnProperty.call(files,name))throw Error("missing returned file "+name);reads.push(name);return files[name];}};
 const path={dirname:p=>p.slice(0,p.lastIndexOf("/")),join:(...xs)=>xs.join("/")};
 new Function("fs","path","fileURLToPath","process",script)(fs,path,x=>x,{stdout:{write:s=>out.push(s)}});
 const output=out.join("");return {reads,output,result:JSON.parse(output),adaptation:"Only three read-only Node import bindings and import.meta.url; all remaining returned runner bytes execute unchanged.",native_processes:0};
}
