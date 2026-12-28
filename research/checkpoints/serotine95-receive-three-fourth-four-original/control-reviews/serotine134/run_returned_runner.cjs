"use strict";
const {hashText}=require("./hash_runtime.cjs");
const {checkCurrent}=require("./check_current.cjs");
const {checkReport}=require("./check_report.cjs");
function run(read){
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const need=(ok,msg)=>{if(!ok)throw Error(msg);};
 const M=JSON.parse(read("INPUTS_MANIFEST.json"));
 const parts=M.parts.map((p,i)=>{const t=read(p.path);need(eq(hashText(t),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}),"Input part pin");const j=JSON.parse(t);need(j.index===i+1,"Input part order");return j.text;});
 const joined=parts.join("");need(eq(hashText(joined),M.complete_input_pin),"Whole input reconstruction pin");
 const I=JSON.parse(joined);need(I.references.length===M.reference_count,"Reference count");
 const artifacts=JSON.parse(read("ARTIFACT_BINDINGS.json"));let artifactChecks=0;
 for(const [n,p]of Object.entries(artifacts.files)){need(eq(hashText(read(n)),p),"Review artifact pin "+n);artifactChecks++;}
 const actual=checkCurrent(I,hashText),Q=JSON.parse(read("CONTROL_REVIEW.json"));
 const contract=checkReport(I,actual,Q,hashText);
 need(eq(actual,JSON.parse(read("CHECKS.json"))),"Exact current source result");
 need(eq(contract,JSON.parse(read("REPORT_CONTRACT_CHECKS.json"))),"Exact report contract result");
 need(actual.checks_failed===0&&contract.checks_failed===0,"Current failure");
 return {schema:"p196-serotine134-three-fourth-four-returned-review-v1",source_commit:I.identity.core,binding_commit:I.identity.binding,author_final:I.identity.author_final,source_checks_passed:actual.checks_passed,report_contract_checks_passed:contract.checks_passed,checks_failed:actual.checks_failed+contract.checks_failed,complete_references:I.references.length,reference_bytes:M.reference_bytes,input_parts:M.parts.length,artifact_checks:artifactChecks,operations:I.operations};
}
module.exports={run};
if(require.main===module){const fs=require("node:fs"),path=require("node:path");console.log(JSON.stringify(run(n=>fs.readFileSync(path.join(__dirname,n),"utf8"))));}
