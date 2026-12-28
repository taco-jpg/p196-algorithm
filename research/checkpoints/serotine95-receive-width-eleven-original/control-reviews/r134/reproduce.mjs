import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
const here=p=>readFileSync(new URL(p,import.meta.url),"utf8");
const D=Function(here("streaming_digests.js")+";return makeStreamingDigests();")();
const H=Function("D",here("hash_text.js")+";return hashText;")(D);
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=(s,p)=>["bytes","sha256","git_blob"].every(k=>H(s)[k]===p[k]);
const refs=JSON.parse(here("INPUT_REFERENCES.json")),metadata=here("INPUT_METADATA.json");
if(!pin(metadata,refs.metadata_pin))throw Error("Complete input metadata pin");
const I=JSON.parse(metadata);I.current={};I.baseline={};I.evidence={};
for(const r of refs.references){
 if(!Object.hasOwn(refs.sections,r.section)||!Object.hasOwn(I,r.section))throw Error("Reference section");
 const text=execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:16*1024*1024});
 if(!pin(text,r))throw Error("Complete ordinary reference pin "+r.path);
 if(Object.hasOwn(I[r.section],r.key))throw Error("Duplicate ordinary reference");
 I[r.section][r.key]=text;
}
for(const [section,count] of Object.entries(refs.sections))if(Object.keys(I[section]).length!==count)throw Error("Complete section count");
const current=Function(here("check_current.js")+";return checkWidthElevenReceiver;")()(I,H);
if(current.checks_failed||!eq(current,JSON.parse(here("CHECKS.json"))))throw Error("Current source-check reproduction");
const B=JSON.parse(here("BINDING_INPUTS.json")),P=JSON.parse(here("CONTROL_REVIEW.json"));
if(!pin(here("BINDING_INPUTS.json"),P.binding_input_pin))throw Error("Complete current binding input pin");
const binding=Function(here("check_binding.js")+";return checkWidthElevenReceiverBinding;")()(I,B,H);
if(binding.checks_failed||!eq(binding,JSON.parse(here("BINDING_CHECKS.json"))))throw Error("Current binding reproduction");
const contract=Function(here("check_report.js")+";return checkWidthElevenReceiverReport;")()(P,I,B,current,binding,H);
if(contract.checks_failed||!eq(contract,JSON.parse(here("REPORT_CONTRACT_CHECKS.json"))))throw Error("Current report contract reproduction");
console.log(JSON.stringify({schema:"p196-r134-width-eleven-receiver-current-reproduction-v1",source_checks:current.checks_passed,binding_checks:binding.checks_passed,checks_passed:current.checks_passed+binding.checks_passed,checks_failed:current.checks_failed+binding.checks_failed,report_contract_checks:contract.checks_passed,ordinary_references:refs.references.length,current_documentary_bodies:6,source_commit:I.source_commit,receiver_executed:false,original_requests:0,opaque_body_reads:0,ref_mutations:0}));
