function runReturnedCurrentReceiver(F){
 const script=F["reproduce_current.mjs"],header='import fs from "node:fs";\nimport path from "node:path";\nimport {fileURLToPath} from "node:url";\n';
 if(!script.startsWith(header)||script.split("import.meta.url").length!==2)throw Error("Unexpected exact runner imports");
 const body=script.slice(header.length).replace("import.meta.url",JSON.stringify("file:///review/reproduce.mjs"));let output="";
 const fs={readFileSync(p,enc){if(enc!=="utf8"||!p.startsWith("/review/"))throw Error("Read-only boundary");const key=p.slice(8);if(!Object.prototype.hasOwnProperty.call(F,key))throw Error("Missing "+key);return F[key];}};
 const path={dirname(p){if(p!=="/review/reproduce.mjs")throw Error("Root boundary");return "/review";},join(a,b){if(a!=="/review"||b.startsWith("/")||b.split("/").includes(".."))throw Error("Path boundary");return a+"/"+b;}};
 const fileURLToPath=u=>{if(u!=="file:///review/reproduce.mjs")throw Error("URL boundary");return "/review/reproduce.mjs";};
 const process={stdout:{write(s){output+=String(s);}}};
 Function("fs","path","fileURLToPath","process",body)(fs,path,fileURLToPath,process);
 return{mode:"READ_ONLY_IN_MEMORY_NODE_IMPORT_ADAPTER",output,result:JSON.parse(output),node_processes:0,lean_processes:0,original_requests:0};
}
