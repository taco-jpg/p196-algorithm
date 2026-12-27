function runReturnedReview(files,authorFiles,name){
 const imports=['import fs from "node:fs";\n','import path from "node:path";\n','import {fileURLToPath} from "node:url";\n'];let body=files[name];
 for(const s of imports){if(!body.startsWith(s))throw Error("Unexpected import frame");body=body.slice(s.length);}
 if(body.split("import.meta.url").length!==2)throw Error("Unexpected module URL count");body=body.replace("import.meta.url","moduleURL");
 const read=[],out=[],prefix=JSON.parse(files["INPUT_LOCATIONS.json"]).author_prefix+"/";
 const fs={readFileSync(p,e){if(e!=="utf8")throw Error("Unexpected encoding");let value;
  if(p.startsWith("/packet/"))value=files[p.slice(8)];
  else if(p.startsWith("/repo/"+prefix))value=authorFiles[p.slice(6+prefix.length)];
  else throw Error("Unexpected virtual path");
  if(typeof value!=="string")throw Error("Missing complete UTF8 file "+p);read.push(p);return value;
 }};
 const path={dirname(p){if(p!=="/packet/"+name)throw Error("Unexpected module path");return "/packet";},
 join(a,b){if(a!=="/packet"||b.startsWith("/")||b.includes(".."))throw Error("Unexpected relative path");return a+"/"+b;},
 resolve(a,b,c){if(a!=="/packet"||b!=="../../.."||!c.startsWith(prefix)||c.includes(".."))throw Error("Unexpected repository path");return "/repo/"+c;}};
 const fileURLToPath=u=>{if(u!=="file:///packet/"+name)throw Error("Unexpected module URL");return "/packet/"+name;};
 Function("fs","path","fileURLToPath","moduleURL","process",body)(fs,path,fileURLToPath,"file:///packet/"+name,{stdout:{write(s){out.push(s);}}});
 return {stdout:out.join(""),reads:read,result:JSON.parse(out.join("")),adapter:"Three exact Node imports and one module URL; read-only pinned UTF8 paths",local_node_invocation:false};
}
