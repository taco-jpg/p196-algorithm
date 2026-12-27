import {readFileSync} from "node:fs";
import {resolve} from "node:path";
import {createHash} from "node:crypto";
const base=resolve(process.argv[2]??".");
const read=p=>readFileSync(resolve(base,p),"utf8");
const pin=s=>{const b=Buffer.from(s,"utf8");return{bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),git_blob:createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};};
const recipe=JSON.parse(read("REPRODUCTION.json"));
for(const [path,p]of [["BUILD_INPUTS.json",recipe.input],["build_source.js",recipe.builder],["check_source.js",recipe.checker],["AUTHOR_CHECKS.json",recipe.report]]){
 if(JSON.stringify(pin(read(path)))!==JSON.stringify(p))throw Error("Pinned input mismatch: "+path);
}
const input=JSON.parse(read("BUILD_INPUTS.json"));
const built=new Function(read("build_source.js"))()(input);
const report=new Function(read("check_source.js"))()(input,built);
const outputs={
 genericSource:"generic/OlderThirdSixPrefixHistoryCuts.lean.txt",
 genericAudit:"generic/ImportedAudit.lean.txt",
 actualSource:"actual/ActualElevenOlderThirdSixPrefixHistory.lean.txt",
 actualAudit:"actual/ImportedAudit.lean.txt",
 genericMetadataRaw:"generic/ENDPOINTS.json",
 actualMetadataRaw:"actual/ENDPOINTS.json"
};
for(const[k,path]of Object.entries(outputs)){
 if(built[k]!==read(path)||JSON.stringify(pin(built[k]))!==JSON.stringify(recipe.outputs[k]))throw Error("Whole output mismatch: "+path);
}
const raw=JSON.stringify(report,null,2)+"\n";
if(raw!==read("AUTHOR_CHECKS.json"))throw Error("Whole author report mismatch");
console.log(JSON.stringify({status:"PASS_WHOLE_BYTE_EXACT",checks:report.checks_passed,findings:report.findings_count,report:pin(raw),native:0},null,2));
