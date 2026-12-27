import fs from "node:fs";
import path from "node:path";
const root=path.resolve(process.argv[2]||".");
const read=n=>fs.readFileSync(path.join(root,n),"utf8");
const INPUT=JSON.parse(read("INPUTS.json"));
const HASH=new Function(read("BYTE_HASH.js")+";return{utf8,sha256,gitBlob}")();
for(const [name,body] of [
 ["ActualElevenFirstOlderSixthColumn.lean.txt",INPUT.current.source],
 ["ImportedAudit.lean.txt",INPUT.current.audit],
 ["ENDPOINTS.json",JSON.stringify(INPUT.current.metadata,null,2)+"\n"],
 ["ARGUMENT.md",INPUT.current.note],
 ["REPAIR.json",JSON.stringify(INPUT.repair,null,2)+"\n"]
])if(read(name)!==body)throw Error("artifact/input mismatch: "+name);
const result=new Function("INPUT","HASH",read("AUTHOR_DATA.js"))(INPUT,HASH);
const text=JSON.stringify(result,null,2)+"\n";
if(text!==read("AUTHOR_DATA_REPORT.json"))throw Error("report replay mismatch");
process.stdout.write(text);
