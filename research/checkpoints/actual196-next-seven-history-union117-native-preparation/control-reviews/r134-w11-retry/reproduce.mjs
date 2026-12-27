import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
const here=p=>readFileSync(new URL(p,import.meta.url),"utf8");
const D=Function(here("streaming_digests.js")+";return makeStreamingDigests();")();
const H=Function("D",here("hash_text.js")+";return hashText;")(D);
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=(s,p)=>["bytes","sha256","git_blob"].every(k=>H(s)[k]===p[k]);
const R=JSON.parse(here("INPUT_REFERENCES.json")),m=here("INPUT_METADATA.json");
if(!pin(m,R.metadata_pin))throw Error("Complete metadata input pin");
const I=JSON.parse(m);I.before={};I.after={};
for(const r of R.references){
 if(!["before","after"].includes(r.section)||Object.hasOwn(I[r.section],r.key))throw Error("Reference section or duplicate");
 const s=execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:16*1024*1024});
 if(!pin(s,r))throw Error("Complete reference pin "+r.path);
 I[r.section][r.key]=s;
}
if(Object.keys(I.before).length!==R.before_count||Object.keys(I.after).length!==R.after_count)throw Error("Reference counts");
const check=Function(here("check_current.js")+";return checkRetryIndependent;")();
const result=check(I,H);
if(result.checks_failed||!eq(result,JSON.parse(here("CHECKS.json"))))throw Error("Current check reproduction");
const report=JSON.parse(here("CONTROL_REVIEW.json")),contract=JSON.parse(I.bound_contract);
const checkReport=Function(here("check_report.js")+";return checkRetryReport;")();
const reportResult=checkReport(report,contract,result,I.root_report);
if(reportResult.checks_failed||!eq(reportResult,JSON.parse(here("REPORT_CONTRACT_CHECKS.json"))))throw Error("Current report contract");
console.log(JSON.stringify({schema:"p196-native117-retry-independent-reproduction-v1",checks_passed:result.checks_passed,checks_failed:result.checks_failed,report_contract_checks_passed:reportResult.checks_passed,report_contract_checks_failed:reportResult.checks_failed,ordinary_references:R.references.length,reviewed_commit:report.reviewed_commit,native_processes:0,original_requests:0,opaque_body_reads:0,ref_mutations:0}));
