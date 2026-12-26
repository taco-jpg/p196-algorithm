import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url));
const read=n=>fs.readFileSync(path.join(root,n),"utf8"),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const U=Function("return "+read("hash_text.js"))(),H=s=>{const p=U.pin(s);return {bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob_sha1};};
const manifest=JSON.parse(read("REVIEW_INPUTS_MANIFEST.json"));let raw="";
for(const p of manifest.parts){const t=read(p.file);if(!eq(H(t),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}))throw Error("input part "+p.file);raw+=t;}
if(!eq(H(raw),manifest.whole)||raw.length!==manifest.characters)throw Error("complete input");
const input=JSON.parse(raw),sc=Function("return "+read("check_source_delta.js"))()(input,H),dc=Function("return "+read("check_documentary_bindings.js"))()(input,sc,H);
if(!eq(sc,JSON.parse(read("SOURCE_DELTA_CHECKS.json")))||!eq(dc,JSON.parse(read("DOCUMENTARY_CHECKS.json"))))throw Error("static reproduction");
const evidence=JSON.parse(read("EVIDENCE_MANIFEST.json")).files;for(const p of evidence){if(!eq(H(read(p.file)),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}))throw Error("evidence "+p.file);}
const report=Function("return "+read("make_report.js"))()(input,sc,dc,H,evidence,JSON.parse(read("MATHEMATICAL_AND_API_FINDINGS.json")));
const cc=Function("return "+read("check_report_contract.js"))()(report,input,sc,H);report.report_contract_checks=cc;
if(!eq(cc,JSON.parse(read("REPORT_CONTRACT_CHECKS.json")))||!eq(report,JSON.parse(read("COMBINED_REVIEW.json")))||sc.checks_failed||dc.checks_failed||cc.checks_failed)throw Error("report reproduction");
console.log(JSON.stringify({source_checks:sc.checks_passed,documentary_checks:dc.checks_passed,contract_checks:cc.checks_passed,native_acceptance:false}));
