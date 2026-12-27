function runReturnedRunner(files){
 let source=files["reproduce.mjs"];
 for(const statement of [
  'import { readFileSync } from "node:fs";',
  'import { fileURLToPath } from "node:url";',
  'import { dirname, join } from "node:path";'
 ]){
  if(!source.includes(statement))throw Error("Unexpected import frame");
  source=source.replace(statement,"");
 }
 if(source.split("import.meta.url").length!==2)throw Error("Unexpected module URL frame");
 source=source.replace("import.meta.url",'"file:///virtual/reproduce.mjs"');
 const outputs=[],process={exitCode:0};
 const readFileSync=(p,encoding)=>{
  if(encoding!=="utf8"||!p.startsWith("/virtual/"))throw Error("Unexpected read");
  const k=p.slice("/virtual/".length);
  if(!(k in files))throw Error("Missing exact file "+k);
  return files[k];
 };
 Function("readFileSync","fileURLToPath","dirname","join","console","process",source)(
  readFileSync,()=>"/virtual/reproduce.mjs",()=>"/virtual",(...p)=>p.join("/"),
  {log:x=>outputs.push(x)},process);
 if(outputs.length!==1||process.exitCode!==0)throw Error("Returned runner failed");
 return JSON.parse(outputs[0]);
}