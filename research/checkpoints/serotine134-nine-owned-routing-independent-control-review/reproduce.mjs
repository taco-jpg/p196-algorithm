import { readFileSync } from "node:fs";
import { execFileSync } from "node:child_process";
const base=new URL("./",import.meta.url);
const read=n=>readFileSync(new URL(n,base),"utf8");
const utility=read("evidence_utils.js");
const U=Function(utility+";return makeEvidenceUtilities();")(),G=Function(utility+";return defsGitBlob;")();
const H=t=>{const b=U.utf8encode(t);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
const same=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
const j=t=>JSON.stringify(t,null,2)+"\n";
const M=JSON.parse(read("REVIEW_INPUTS_MANIFEST.json"));
let serialized="";
for(const p of M.parts){const s=read(p.path);if(!same(H(s),p))throw Error("Input part mismatch "+p.path);serialized+=s;}
if(!same(H(serialized),M.complete))throw Error("Complete input mismatch");
const I=JSON.parse(serialized),texts={};
for(const ref of I.text_references){
 const t=execFileSync("git",["show",ref.commit+":"+ref.path],{encoding:"utf8",maxBuffer:16*1024*1024});
 if(!same(H(t),ref))throw Error("Complete immutable text mismatch "+ref.path);
 texts[ref.git_blob]=t;
}
const materialize=s=>Object.fromEntries(Object.entries(s).map(([n,g])=>{if(!(g in texts))throw Error("Missing body "+n);return[n,texts[g]];}));
const B=materialize(I.sets.baseline),C=materialize(I.sets.core),F=materialize(I.sets.final),P=materialize(I.sets.prepared_binding);
const source=Function(read("check_routing.js")+";return reviewRoutingCore;")();
const binding=Function(read("check_binding.js")+";return reviewRoutingBinding;")();
const build=Function(read("build_report.js")+";return buildRoutingReview;")();
const contract=Function(read("check_report.js")+";return reviewRoutingReport;")();
const S=source(B,C,I.preparation,I.core_evidence,H),T=binding(C,F,P,I.binding_evidence,H);
if(S.checks_failed||T.checks_failed)throw Error("Current source or binding check failure");
const R=build(I,C,F,S,T),Q=contract(R,I,C,F,S,T,H);
if(Q.checks_failed)throw Error("Report contract failure");
R.report_contract.checks_passed=Q.checks_passed;R.report_contract.checks_failed=Q.checks_failed;
for(const [n,v] of Object.entries({"CURRENT_ROUTING_CHECKS.json":S,"CURRENT_BINDING_CHECKS.json":T,"REPORT_CONTRACT_CHECKS.json":Q,"CONTROL_REVIEW.json":R})){
 if(read(n)!==j(v))throw Error("Exact generated document mismatch "+n);
}
let author=null;
if(process.argv.includes("--with-author")){
 const runA=Function(read("returned_author_adapter.js")+";return runRoutingAuthorReturned;")();
 const runB=Function(read("returned_binding_adapter.js")+";return runRoutingBindingReturned;")();
 const ac=runA(F[I.source_programs.author],F,C,B,I.preparation,I.core_commit);
 const ab=runB(F[I.source_programs.binding],F,C,B,I.preparation,I.core_commit);
 if(ac.external_processes!==0||ab.external_processes!==0)throw Error("Author adapter process boundary");
 author={core:ac.output,binding:ab.output,external_processes:0};
}
console.log(JSON.stringify({status:"PASS",current_routing:S.checks_passed,current_binding:T.checks_passed,report_contract:Q.checks_passed,failed:0,complete_immutable_texts:I.text_references.length,exact_generated_documents:4,author_reproduction_separate:author,python:0,Lean:0,native:0,original:0,artifact_payload:0,ref:0}));
