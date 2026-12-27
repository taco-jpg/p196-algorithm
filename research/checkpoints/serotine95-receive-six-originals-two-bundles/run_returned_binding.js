function runReturnedBindingRunner(files) {
 let body=files["reproduce_binding.mjs"];
 const imports=['import fs from "node:fs";','import path from "node:path";','import {fileURLToPath} from "node:url";'];
 for(const x of imports){if(body.split(x).length!==2)throw Error("Review import mismatch");body=body.replace(x,"");}
 if(body.split("import.meta.url").length!==2)throw Error("Review module URL mismatch");
 body=body.replace("import.meta.url","moduleURL");
 const reads=[],out=[];
 const fs={readFileSync:(p,enc)=>{if(enc!=="utf8"||!p.startsWith("/review/"))throw Error("Review file boundary");const k=p.slice(8);if(!Object.hasOwn(files,k))throw Error("Unbound review file "+k);reads.push(k);return files[k];}};
 const path={dirname:p=>p.slice(0,p.lastIndexOf("/")),join:(a,b)=>a+"/"+b};
 const fileURLToPath=x=>{if(x!=="file:///review/reproduce_binding.mjs")throw Error("Review URL boundary");return "/review/reproduce_binding.mjs";};
 const process={stdout:{write:x=>out.push(x)}};
 Function("fs","path","fileURLToPath","process","moduleURL",body)(fs,path,fileURLToPath,process,"file:///review/reproduce_binding.mjs");
 return {result:JSON.parse(out.join("")),reads,mode:"COMPLETE_RETURNED_MJS_READ_ONLY_IMPORT_ADAPTER",external_processes:0};
}
