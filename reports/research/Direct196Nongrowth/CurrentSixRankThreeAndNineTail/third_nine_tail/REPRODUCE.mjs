import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { createHash } from "node:crypto";
const root=resolve(process.argv[2]||".");
const raw=p=>readFileSync(resolve(root,p),"utf8");
const pin=s=>{const b=Buffer.from(s,"utf8");return{bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),git_blob:createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const equal=(a,b,label)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw new Error("Mismatch: "+label);};
const manifest=JSON.parse(raw("REPRODUCTION.json"));
for(const x of [manifest.input,manifest.builder,manifest.checker,manifest.parent_review]){
 const {path,...expected}=x;equal(pin(raw(path)),expected,path);
}
const input=JSON.parse(raw("BUILD_INPUTS.json"));
const built=new Function(raw("build_source.js"))()(input);
const report=new Function(raw("check_source.js"))()(input,built,raw(manifest.parent_review.path));
const outputs={
 "generic/OlderThirdEarlierPredecessorCuts.lean.txt":built.genericSource,
 "generic/ImportedAudit.lean.txt":built.genericAudit,
 "generic/ENDPOINTS.json":built.genericMetadataRaw,
 "actual/ActualElevenOlderThirdNineTail.lean.txt":built.actualSource,
 "actual/ImportedAudit.lean.txt":built.actualAudit,
 "actual/ENDPOINTS.json":built.actualMetadataRaw,
 "AUTHOR_CHECKS.json":JSON.stringify(report,null,2)+"\n"
};
for(const [p,s]of Object.entries(outputs)){
 if(s!==raw(p))throw new Error("Whole text mismatch: "+p);
 equal(pin(s),manifest.expected_outputs[p],p);
}
console.log(JSON.stringify({status:"PASS_DATA_ONLY",checks:report.checks_passed,findings:report.findings_count,whole_outputs:Object.keys(outputs).length,native:0}));
