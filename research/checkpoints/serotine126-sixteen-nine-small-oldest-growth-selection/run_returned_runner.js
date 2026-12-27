async function runReturnedRunner(files) {
 const body=files["reproduce.mjs"],line='import fs from "node:fs/promises";\n';
 if(!body.startsWith(line))throw Error("Unexpected runner import");
 const transformed=body.slice(line.length).replaceAll("import.meta.url","ENTRY_URL");
 class PacketURL{constructor(path,base){this.path=path==="."?"":((base&&typeof base==="object"?base.path:"")+path);}}
 const reads=[],stdout=[],fs={readFile:async(url,encoding)=>{if(encoding!=="utf8"||!(url.path in files))throw Error("Unexpected read "+url.path);reads.push(url.path);return files[url.path];}};
 const AsyncFunction=Object.getPrototypeOf(async function(){}).constructor;
 await new AsyncFunction("fs","URL","ENTRY_URL","console",transformed)(fs,PacketURL,"file:///packet/reproduce.mjs",{log:x=>stdout.push(String(x))});
 return{mode:"WHOLE_RETURNED_MJS_BODY_WITH_READ_ONLY_NODE_IMPORT_ADAPTER",reads,stdout,local_node_invocation:false,filesystem_access:false,network_access:false};
}

