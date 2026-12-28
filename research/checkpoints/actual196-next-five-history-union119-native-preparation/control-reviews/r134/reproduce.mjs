import { readFileSync } from "node:fs";
import { execFileSync } from "node:child_process";
const directory=process.argv[2]||".",own=n=>readFileSync(directory+"/"+n,"utf8");
const I=JSON.parse(own("INPUTS.json")),E=JSON.parse(own("CHECKS.json"));
const D=Function(own("streaming_digests.js")+";return makeStreamingDigests;")()();
const H0=Function("D",own("hash_text.js")+";return hashText;")(D),memo=new Map(),H=s=>{if(!memo.has(s))memo.set(s,H0(s));return memo.get(s);},B={};
for(const r of I.references){
 B[r.id]=execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:67108864});
 const p=H(B[r.id]);if(p.bytes!==r.bytes||p.sha256!==r.sha256||p.git_blob!==r.git_blob)throw Error("input "+r.id);
}
const C=Function(own("check_review.js")+";return review;")()(I,B,H);
if(JSON.stringify(C)!==JSON.stringify(E)||C.checks_failed)throw Error("review differs");
const R=JSON.parse(own("CONTROL_REVIEW.json")),K=JSON.parse(B["bound:contract"]);
for(const [key,value]of Object.entries(K.required_literals))if(JSON.stringify(R[key])!==JSON.stringify(value))throw Error("required literal "+key);
for(const [key,value]of Object.entries(K.roles))if(JSON.stringify(R[key])!==JSON.stringify(value))throw Error("role "+key);
if(R.schema!==K.required_report_schema||R.status!==K.required_status||R.reviewed_commit!==I.source_core||R.checks_passed!==C.checks_passed||R.checks_failed!==0||R.native_acceptance!==false||R.new_module_count!==5||R.new_endpoint_count!==7||R.old_module_count!==119||R.new_native_stages!==15||R.target_descriptor_sha256!==K.target_descriptor_sha256)throw Error("report binding");
console.log(JSON.stringify({checks_passed:C.checks_passed,checks_failed:0,whole_references:I.references.length,whole_reference_bytes:I.access_boundary.ordinary_bytes,current_roles:Object.keys(K.roles).length,new_modules:5,full_types:7,native_stages:15,old_providers:119,report_contract:"PASS",native_acceptance:false}));
