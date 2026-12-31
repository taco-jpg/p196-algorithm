import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const root=path.resolve(process.argv[2]??".");
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const pin=s=>{const b=Buffer.from(s,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const need=(ok,m)=>{if(!ok)throw new Error(m);};
const inventory=JSON.parse(read("review_input_manifest.json"));
for(const row of inventory.files){
 need(!path.isAbsolute(row.path)&&!row.path.split("/").includes(".."),"unsafe input path");
 const got=pin(read(row.path));need(got.bytes===row.bytes&&got.sha256===row.sha256&&got.git_blob===row.git_blob,"input identity "+row.path);
}
const B=JSON.parse(read("complete_review_inputs.json"));
for(const r of Object.values(B.official)){const got=pin(r.content);need(got.git_blob===r.sha&&got.sha256===r.sha256&&got.bytes===r.bytes,"official primary source "+r.path);}
const scalar=new Function(read("local_arithmetic.js")+";return enumerateWidthTen;")();
const calculated=scalar();need(same(calculated,JSON.parse(read("local_arithmetic.json"))),"arithmetic output");need(same(calculated,B.arithmetic),"arithmetic input binding");
const whole=new Function(read("review_checker.js")+";return reviewHighWidthTen;")()(B,pin);
need(same(whole,JSON.parse(read("original_whole_review.json"))),"whole review output");
need(whole.passed===956&&whole.failed===1&&whole.findings[0].id==="TACTIC-1","original finding boundary");
const D={
 original:B.I.source,selected:read("inputs/repair/source.lean.txt"),
 original_audit:B.I.audit,selected_audit:read("inputs/repair/full3-audit.lean.txt"),
 original_plan:B.I.plan_text,selected_plan:read("inputs/repair/closure-plan.json"),
 repair_record:read("inputs/repair/exact-correction.json"),original_inputs:B.I,
 selected_inputs:read("inputs/repair/complete-inputs.json"),original_review:whole,core_by_cases:B.official.byCases
};
const delta=new Function(read("core_cases_delta_checker.js")+";return reviewCoreCasesDelta;")()(D,pin);
need(same(delta,JSON.parse(read("core_cases_delta_review.json"))),"delta output");
need(delta.passed===81&&delta.failed===0,"selected repair result");
const final=JSON.parse(read("review.json"));
need(final.status==="PASS_SOURCE_API_MATH_NATIVE_PENDING"&&final.unresolved_findings.length===0,"final source-only result");
need(final.selected_source.git_blob===pin(D.selected).git_blob&&final.selected_plan.git_blob===pin(D.selected_plan).git_blob,"final selected identity");
process.stdout.write(JSON.stringify({status:"REPRODUCED_SOURCE_PEER_ONLY",original_whole:{passed:whole.passed,failed:whole.failed},selected_delta:{passed:delta.passed,failed:delta.failed},native_actions:0,accepted_provider_replays:0,actual_orbit_queries:0},null,2)+"\n");
