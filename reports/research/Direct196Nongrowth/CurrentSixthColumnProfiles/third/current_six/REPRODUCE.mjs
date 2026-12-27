import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const root=process.argv[2]||".";
const read=name=>fs.readFileSync(path.join(root,name),"utf8");
const recipe=JSON.parse(read("REPRODUCTION.json"));
function pin(text){const b=Buffer.from(text,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};}
for(const [key,name]of [["input","BUILD_INPUTS.json"],["builder","build_source.js"],["checker","check_source.js"],["source","ActualElevenOlderThirdSixthFourteen.lean.txt"],["audit","ImportedAudit.lean.txt"],["metadata","ENDPOINTS.json"],["report","AUTHOR_CHECKS.json"]])if(JSON.stringify(pin(read(name)))!==JSON.stringify(recipe[key]))throw Error("Pin mismatch: "+name);
const input=JSON.parse(read("BUILD_INPUTS.json"));
const built=new Function(read("build_source.js"))()(input);
for(const [key,name]of [["source","ActualElevenOlderThirdSixthFourteen.lean.txt"],["audit","ImportedAudit.lean.txt"],["metadata_raw","ENDPOINTS.json"]])if(built[key]!==read(name))throw Error("Whole construction mismatch: "+name);
const result=new Function(read("check_source.js"))()(input,built);
const report=JSON.stringify(result,null,2)+"\n";
if(report!==read("AUTHOR_CHECKS.json"))throw Error("Whole author report mismatch");
console.log(JSON.stringify({passed:result.passed,findings:result.findings_count,source:pin(built.source),audit:pin(built.audit),whole_report_exact:true}));
