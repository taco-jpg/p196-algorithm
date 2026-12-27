import fs from "node:fs";
import path from "node:path";
const root=path.resolve(process.argv[2]||".");
const read=n=>fs.readFileSync(path.join(root,n),"utf8");
const INPUT=JSON.parse(read("INPUTS.json"));
for(const [file,body] of [
 ["ActualElevenFirstOlderSixthColumn.lean.txt",INPUT.source],
 ["ImportedAudit.lean.txt",INPUT.audit],
 ["ENDPOINTS.json",JSON.stringify(INPUT.metadata,null,2)+"\n"],
 ["ARGUMENT.md",INPUT.note]
])if(read(file)!==body)throw Error("file/input mismatch: "+file);
const HASH=new Function(read("BYTE_HASH.js")+";return{utf8,sha256,gitBlob}")();
const result=new Function("INPUT","HASH",read("AUTHOR_DATA.js"))(INPUT,HASH);
const actual=JSON.stringify(result,null,2)+"\n";
if(actual!==read("AUTHOR_DATA_REPORT.json"))throw Error("report replay mismatch");
process.stdout.write(actual);
