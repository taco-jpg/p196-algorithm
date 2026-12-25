import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
function projectAcceptedTerminalCases(source) {
 const match=source.match(/def terminalCases : List \(List Word × List Nat\) := (\[[^\n]+\])/);
 if(!match)throw Error("literal table missing");
 const rows=JSON.parse(match[1].replaceAll("(","[").replaceAll(")","]"));
 if(rows.length!==57)throw Error("table length");
 const target=[1,7,15,10,9,8];
 const selected=rows.map((row,index)=>({index,history:row[0],allowed:row[1]})).filter(row=>JSON.stringify(row.history.at(-1))===JSON.stringify(target)&&row.allowed.includes(3));
 if(selected.length!==8||selected.some(row=>row.history.length!==9))throw Error("projection shape");
 return{indices_zero_based:selected.map(row=>row.index),selected_histories:selected.map(row=>row.history),selected_allowed:selected.map(row=>row.allowed)};
}
const source=readFileSync(process.argv[2],"utf8");
const sha=createHash("sha256").update(source).digest("hex");
if(sha!=="734ef662d063f019ac604b7e6638ba675200fc2b0a1ce51079b8b5bebe6a8a92")throw Error("accepted source pin mismatch");
process.stdout.write(JSON.stringify({source_sha256:sha,...projectAcceptedTerminalCases(source)},null,2)+"\n");
