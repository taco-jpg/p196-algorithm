import fs from "node:fs";
import path from "node:path";
const root=path.resolve(process.argv[2]||".");
const read=n=>fs.readFileSync(path.join(root,n),"utf8");
const INPUT=JSON.parse(read("INPUTS.json"));
const HASH=new Function(read("BYTE_HASH.js")+";return{utf8,sha256,gitBlob}")();
for(const [name,body] of [
 ["generic/FirstOlderNongrowingPredecessor.lean.txt",INPUT.generic.source],
 ["generic/ImportedAudit.lean.txt",INPUT.generic.audit],
 ["generic/ENDPOINTS.json",JSON.stringify(INPUT.generic_metadata,null,2)+"\n"],
 ["actual/ActualElevenFirstOlderPredecessor.lean.txt",INPUT.actual.source],
 ["actual/ImportedAudit.lean.txt",INPUT.actual.audit],
 ["actual/ENDPOINTS.json",JSON.stringify(INPUT.actual_metadata,null,2)+"\n"]
])if(read(name)!==body)throw Error("artifact/input mismatch: "+name);
const report=new Function("INPUT","HASH",read("AUTHOR_DATA.js"))(INPUT,HASH);
const text=JSON.stringify(report,null,2)+"\n";
if(text!==read("AUTHOR_DATA_REPORT.json"))throw Error("whole report replay mismatch");
process.stdout.write(text);
