function runReturnedRunner(files) {
 const prefix='import { readFileSync } from "node:fs";\n';
 const code=files["reproduce.mjs"];
 if(!code.startsWith(prefix))throw new Error("Unexpected import");
 const reads=[],stdout=[],process={exitCode:0};
 const readFileSync=(path,encoding)=>{
   if(encoding!=="utf8"||typeof files[path]!=="string")throw new Error("Missing complete text "+path);
   reads.push(path);return files[path];
 };
 new Function("readFileSync","console","process",code.slice(prefix.length))(readFileSync,{log:x=>stdout.push(String(x))},process);
 if(stdout.length!==1)throw new Error("Unexpected output count");
 return {exit_code:process.exitCode,read_paths:reads,report:JSON.parse(stdout[0]),node_processes:0,lean_processes:0};
}
