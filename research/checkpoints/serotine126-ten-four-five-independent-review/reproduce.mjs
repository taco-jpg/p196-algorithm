import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url));
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const U=new Function("return "+read("hash_text_utilities.js"))();
const H=s=>{const p=U.pin(s);return{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob_sha1};};
const assert=(x,m)=>{if(!x)throw Error(m);};
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const manifest=JSON.parse(read("INPUT_MANIFEST.json"));
let raw="",offset=0;
for(const p of manifest.parts){const s=read(p.path);assert(p.char_start===offset&&p.char_end===offset+s.length,"part ordering");const h=H(s);assert(h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob,"part hash");raw+=s;offset=p.char_end;}
assert(same(H(raw),manifest.whole),"complete input hash");
const I=JSON.parse(raw),C=new Function("return "+read("check_review.js"))()(I,H);
assert(same(C,JSON.parse(read("STATIC_CHECKS.json"))),"independent static result");
const expected=JSON.parse(read("COMBINED_REVIEW.json"));
for(const p of expected.evidence_files){const h=H(read(p.path));assert(h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob,"evidence file "+p.path);}
const F=JSON.parse(read("MATHEMATICAL_FINDINGS.json"));
const R=new Function("return "+read("build_report.js"))()(I,C,F,expected.evidence_files);
const RC=new Function("return "+read("check_report_contract.js"))()(R,I,C);
assert(same(RC,JSON.parse(read("REPORT_CONTRACT_CHECKS.json"))),"report contract");
R.report_contract_checks=RC;
assert(same(R,expected),"complete report reconstruction");
assert(C.checks_failed===0&&RC.checks_failed===0,"review failed");
console.log(JSON.stringify({static_passed:C.checks_passed,contract_passed:RC.checks_passed,mathematical_findings:F.length,source_edits:0,native_invocations:0,scalar_census_invocations:0,binary_reads:0,original_requests:0,report_exact:true}));
