function runReturnedMjs(files,name){
 const imports=['import fs from "node:fs";\n','import path from "node:path";\n','import {fileURLToPath} from "node:url";\n'];let body=files[name];
 for(const s of imports){if(!body.startsWith(s))throw Error("Unexpected import frame");body=body.slice(s.length);}
 if(body.split("import.meta.url").length!==2)throw Error("Unexpected module URL count");body=body.replace("import.meta.url","moduleURL");
 const read=[],output=[];const fs={readFileSync(p,e){if(e!=="utf8"||!p.startsWith("/packet/"))throw Error("Unexpected virtual read");const k=p.slice(8);if(!Object.hasOwn(files,k))throw Error("Missing returned file "+k);read.push(k);return files[k];}};
 const path={dirname(p){if(p!=="/packet/"+name)throw Error("Unexpected module path");return "/packet";},join(a,b){if(a!=="/packet"||b.startsWith("/")||b.includes(".."))throw Error("Unexpected relative path");return a+"/"+b;}};
 const fileURLToPath=u=>{if(u!=="file:///packet/"+name)throw Error("Unexpected URL");return "/packet/"+name;};
 Function("fs","path","fileURLToPath","moduleURL","process",body)(fs,path,fileURLToPath,"file:///packet/"+name,{stdout:{write(s){output.push(s);}}});
 return {stdout:output.join(""),reads:read,result:JSON.parse(output.join("")),adapter:"Three fixed Node imports and one module URL; read-only in-memory UTF8 files",local_node_invocation:false};
}

