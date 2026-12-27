function runReturnedRestoration(files){
 const runner=files["restoration_assembly/reproduce.mjs"],header='import {readFileSync} from "node:fs";\n';
 if(!runner.startsWith(header)||runner.split("new URL(p,import.meta.url)").length!==2)throw Error("Exact readonly adapter frames");
 let body=runner.slice(header.length).replace("new URL(p,import.meta.url)","p"),output=[];
 const readFileSync=(p,encoding)=>{
  if(encoding!=="utf8"||typeof p!=="string")throw Error("UTF8 only");
  const path=p.startsWith("../")?p.slice(3):"restoration_assembly/"+p;
  if(!(path in files))throw Error("Missing returned file "+path);return files[path];
 };
 Function("readFileSync","console",body)(readFileSync,{log:x=>output.push(x)});
 if(output.length!==1)throw Error("One runner result");
 return JSON.parse(output[0]);
}
