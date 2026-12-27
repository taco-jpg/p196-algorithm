function runReturnedReceiverAuthor(files){
 const name="author/reproduce.mjs",imports=['import fs from "node:fs";\n','import path from "node:path";\n','import { fileURLToPath } from "node:url";\n'];let body=files[name];
 for(const line of imports){if(!body.startsWith(line))throw Error("Unexpected import frame");body=body.slice(line.length);}
 if(body.split("import.meta.url").length!==2)throw Error("Unexpected URL use");body=body.replace("import.meta.url","moduleURL");
 const reads=[],out=[];const fs={readFileSync(p,e){if(e!=="utf8"||!p.startsWith("/packet/"))throw Error("Unexpected virtual read");const k=p.slice(8);if(!Object.hasOwn(files,k))throw Error("Missing returned file "+k);reads.push(k);return files[k];}};
 const path={dirname(p){if(p==="/packet/author/reproduce.mjs")return "/packet/author";if(p==="/packet/author")return "/packet";throw Error("Unexpected dirname "+p);},join(a,b){if(a!=="/packet"||b.startsWith("/")||b.split("/").some(s=>!s||s==="."||s===".."))throw Error("Unexpected join");return a+"/"+b;}};
 const fileURLToPath=u=>{if(u!=="file:///packet/"+name)throw Error("Unexpected URL");return "/packet/"+name;};
 Function("fs","path","fileURLToPath","moduleURL","process",body)(fs,path,fileURLToPath,"file:///packet/"+name,{stdout:{write(s){out.push(s);}}});
 return {schema:"p196-r126-returned-author-runner-v1",adapter:"Three fixed Node import bindings and one import.meta.url replacement; all reads served from exact returned UTF8 strings.",local_node_invocation:false,python_executions:0,original_requests:0,native_processes:0,reads,stdout:out.join(""),result:JSON.parse(out.join(""))};
}
