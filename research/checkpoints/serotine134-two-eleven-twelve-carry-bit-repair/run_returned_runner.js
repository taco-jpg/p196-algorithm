function runReturnedCarryRepair(F){
 const pre='import {readFileSync} from "node:fs";\n',s=F["reproduce.mjs"];
 if(!s.startsWith(pre))throw Error("Exact read-only import");
 class LocalURL{constructor(p,b){if(b!=="review://carry/reproduce.mjs"||typeof p!=="string"||p.includes("..")||p.startsWith("/")||p.includes(":")||!Object.hasOwn(F,p))throw Error("Mapped author file only");this.path=p;}}
 let output="",reads=0;const read=(u,e)=>{if(!(u instanceof LocalURL)||e!=="utf8"||typeof F[u.path]!=="string")throw Error("Read boundary");reads++;return F[u.path];};
 Function("readFileSync","URL","console",s.slice(pre.length).replaceAll("import.meta.url",JSON.stringify("review://carry/reproduce.mjs")))(read,LocalURL,{log(x){output+=String(x);}});
 return{mode:"READ_ONLY_IN_MEMORY_NODE_IMPORT_ADAPTER",report:JSON.parse(output),complete_file_reads:reads,node_processes:0,lean_processes:0,native_processes:0,original_requests:0,ref_mutations:0};
}
