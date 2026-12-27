import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url));
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const D=Function(read("streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",read("hash_text.js")+"\nreturn hashText;")(D);
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const M=JSON.parse(read("INPUTS_MANIFEST.json"));
let whole="";
for(const p of M.parts){const s=read(p.path);if(!eq(H(s),p.pin))throw Error("Part pin "+p.path);whole+=s;}
if(!eq(H(whole),M.whole_pin))throw Error("Whole input pin");
const I=JSON.parse(whole);
const Q=Function(read("check_proof_source.js")+"\nreturn reviewZeroBranchWidth;")()(I.proof,H);
const printCheck=Function(read("check_print_binding.js")+"\nreturn reviewPrintOnly;")();
const W=printCheck(I.prints,"width",H),V=printCheck(I.prints,"v0",H);
for(const [r,p] of [[Q,"PROOF_SOURCE_CHECKS.json"],[W,"CURRENT_SOURCE_CHECKS.json"],[V,"v0-print-only/CURRENT_SOURCE_CHECKS.json"]]){
 if(r.checks_failed||!eq(r,JSON.parse(read(p))))throw Error("Review result mismatch "+p);
}
const checkContract=Function(read("check_report_contract.js")+"\nreturn checkCurrentWidthReports;")();
const CW=checkContract(JSON.parse(read("COMBINED_REVIEW.json")),I,Q,W,V,H,"width");
const CV=checkContract(JSON.parse(read("v0-print-only/COMBINED_REVIEW.json")),I,Q,W,V,H,"v0");
for(const [r,p] of [[CW,"REPORT_CONTRACT_CHECKS.json"],[CV,"v0-print-only/REPORT_CONTRACT_CHECKS.json"]]){
 if(r.checks_failed||!eq(r,JSON.parse(read(p))))throw Error("Report contract mismatch "+p);
}
const correction=JSON.parse(read("history/REVIEWER_CORRECTION.json"));
const before=read("history/check_proof_source_before.js").replace(/\n$/,""),after=read("check_proof_source.js").replace(/\n$/,"");
if(!eq(H(before),correction.before_checker_pin)||!eq(H(after),correction.after_checker_pin)||before.replace(correction.before,correction.after)!==after||after.replace(correction.after,correction.before)!==before)throw Error("Reviewer correction inverse");
const historical=JSON.parse(read("history/PROOF_SOURCE_CHECKS_147_1.json"));
if(historical.checks_passed!==147||historical.checks_failed!==1||historical.checks.filter(x=>!x.pass)[0].id!==correction.historical.failing_id)throw Error("Historical reviewer qualification");
process.stdout.write(JSON.stringify({width_source_checks:Q.checks_passed+W.checks_passed,width_report_contract:CW.checks_passed,v0_print_checks:V.checks_passed,v0_report_contract:CV.checks_passed,failed:Q.checks_failed+W.checks_failed+V.checks_failed+CW.checks_failed+CV.checks_failed,input_pin:H(whole),source_pin:W.source,audit_pin:W.audit,mode:"COMPLETE_STATIC_REVIEW_NO_LEAN_ORIGINAL_OR_NATIVE",historical_author_results:"ATTRIBUTED_NOT_EXECUTED"},null,2)+"\n");
