function reproduceIncomingReview(F,ROOT){
 const header='import fs from "node:fs";\nimport path from "node:path";\nimport {fileURLToPath} from "node:url";\n';
 if(!F["reproduce.mjs"].startsWith(header))throw Error("Unexpected module imports");
 const body=F["reproduce.mjs"].slice(header.length).replace("import.meta.url",'"file:///review/incoming/reproduce.mjs"');
 const fs={readFileSync(p,e){if(e!=="utf8")throw Error("UTF8 only");if(p.startsWith("/review/incoming/")){const key=p.slice(17);if(!Object.hasOwn(F,key))throw Error("Missing current "+key);return F[key];}if(p.startsWith("/review/root/")){const key=p.slice(13);if(!Object.hasOwn(ROOT,key))throw Error("Missing root "+key);return ROOT[key];}throw Error("Read boundary");}};
 const path={dirname(p){if(p!=="/review/incoming/reproduce.mjs")throw Error("Script path");return"/review/incoming";},resolve(a,b){if(a!=="/review/incoming"||b!=="../root")throw Error("Reference root");return"/review/root";},join(a,b){if(!["/review/incoming","/review/root"].includes(a)||b.startsWith("/")||b.split("/").includes(".."))throw Error("Path boundary");return a+"/"+b;}};
 const fileURLToPath=u=>{if(u!=="file:///review/incoming/reproduce.mjs")throw Error("Module URL");return"/review/incoming/reproduce.mjs";};let output="";const process={stdout:{write(s){output+=String(s);}}};
 Function("fs","path","fileURLToPath","process",body)(fs,path,fileURLToPath,process);return{mode:"READ_ONLY_IN_MEMORY_EXACT_MODULE_BODY",output,result:JSON.parse(output),python_processes:0,original_requests:0,native_processes:0};
}