function runReturnedTask16Mjs(bundle){
 const reads=[],first='import { readFileSync } from "node:fs";\n';
 if(!bundle.scripts["reproduce.mjs"].startsWith(first))throw Error("Unexpected returned MJS import");
 const available={"author_checks/INPUTS.json":bundle.manifestText};
 for(const[k,s]of Object.entries(bundle.scripts))available["author_checks/"+k]=s;
 for(const[k,s]of Object.entries(bundle.files))available["author_checks/inputs/"+k]=s;
 function readFileSync(name,encoding){if(encoding!=="utf8"||typeof name!=="string"||typeof available[name]!=="string")throw Error("Unavailable returned full file "+name);reads.push(name);return available[name];}
 let output="";const process={exitCode:0,stdout:{write:s=>{output+=s;}}};
 Function("readFileSync","process",bundle.scripts["reproduce.mjs"].slice(first.length))(readFileSync,process);
 return {exit_code:process.exitCode,read_paths:reads,report:JSON.parse(output)};
}
if(typeof module!=="undefined")module.exports={runReturnedTask16Mjs};
