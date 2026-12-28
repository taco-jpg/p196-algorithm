function runReturnedWidthElevenReceiverReview(F,T){
 const imports='import {readFileSync} from "node:fs";\nimport {execFileSync} from "node:child_process";\n',script=F["reproduce.mjs"];
 if(!script.startsWith(imports))throw Error("Exact runner imports");
 class LocalURL{constructor(path,base){if(base!=="review://local/reproduce.mjs"||typeof path!=="string"||path.includes("..")||path.startsWith("/")||path.includes(":")||path.includes("\0"))throw Error("Read-only file boundary");this.path=path;}}
 const fs=(u,encoding)=>{if(!(u instanceof LocalURL)||encoding!=="utf8"||typeof F[u.path]!=="string")throw Error("Unmapped reviewer file");return F[u.path];};
 let reads=0,output="";
 const exec=(command,args,options)=>{if(command!=="git"||args.length!==2||args[0]!=="show"||options.encoding!=="utf8"||typeof T[args[1]]!=="string")throw Error("Exact ordinary Git-reference boundary");reads++;return T[args[1]];};
 Function("readFileSync","execFileSync","URL","console",script.slice(imports.length).replaceAll("import.meta.url",JSON.stringify("review://local/reproduce.mjs")))(fs,exec,LocalURL,{log(x){output+=String(x);}});
 return {mode:"READ_ONLY_IN_MEMORY_NODE_IMPORT_ADAPTER",result:JSON.parse(output),ordinary_reference_reads:reads,node_processes:0,python_processes:0,native_processes:0,original_requests:0,opaque_body_reads:0};
}
