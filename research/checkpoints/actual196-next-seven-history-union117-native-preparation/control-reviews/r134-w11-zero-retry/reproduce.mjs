import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
const here=p=>readFileSync(new URL(p,import.meta.url),"utf8");
const D=Function(here("streaming_digests.js")+";return makeStreamingDigests();")();
const H=Function("D",here("hash_text.js")+";return hashText;")(D);
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=(s,p)=>["bytes","sha256","git_blob"].every(k=>H(s)[k]===p[k]);
const refs=JSON.parse(here("INPUT_REFERENCES.json")),metadata=here("INPUT_METADATA.json");
if(!pin(metadata,refs.metadata_pin))throw Error("Complete input metadata pin");
const I=JSON.parse(metadata);I.before={};I.after={};let actual=0;
for(const r of refs.references){
 if(!["before","after","actual"].includes(r.section))throw Error("Reference section");
 const text=execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:16*1024*1024});
 if(!pin(text,r))throw Error("Complete ordinary reference pin "+r.path);
 if(r.section==="actual"){if(r.key!=="actual_parent_scope"||actual++)throw Error("One actual-parent scope");I.actual_parent_scope=text;}
 else{if(Object.hasOwn(I[r.section],r.key))throw Error("Duplicate ordinary reference");I[r.section][r.key]=text;}
}
if(Object.keys(I.before).length!==refs.before_count||Object.keys(I.after).length!==refs.after_count||actual!==1)throw Error("Complete reference counts");
const current=Function(here("check_current.js")+";return checkExplicitZeroRetryIndependent;")()(I,H);
const binding=Function(here("check_binding.js")+";return checkExplicitZeroBinding;")()(I,H);
if(current.checks_failed||!eq(current,JSON.parse(here("CHECKS.json"))))throw Error("Current source-check reproduction");
if(binding.checks_failed||!eq(binding,JSON.parse(here("BINDING_CHECKS.json"))))throw Error("Current binding-check reproduction");
const report=JSON.parse(here("CONTROL_REVIEW.json")),contract=JSON.parse(I.bound_contract);
const result=Function(here("check_report.js")+";return checkExplicitZeroReport;")()(report,contract,current,binding,I.root_report);
if(result.checks_failed||!eq(result,JSON.parse(here("REPORT_CONTRACT_CHECKS.json"))))throw Error("Current report contract reproduction");
console.log(JSON.stringify({schema:"p196-native117-explicit-zero-independent-reproduction-v1",source_checks:current.checks_passed,binding_checks:binding.checks_passed,checks_passed:current.checks_passed+binding.checks_passed,checks_failed:current.checks_failed+binding.checks_failed,report_contract_checks:result.checks_passed,ordinary_references:refs.references.length,reviewed_commit:report.reviewed_commit,native_processes:0,original_requests:0,opaque_body_reads:0,ref_mutations:0}));
