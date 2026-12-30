return function(H, sourceRaw){
"use strict";
const checks=[];function ck(ok,label){checks.push({label,pass:!!ok});if(!ok)throw Error("CHECK "+label);}
function same(a,b){if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return a===b;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>same(v,b[i]));const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return same(ak,bk)&&ak.every(k=>same(a[k],b[k]));}
const S=JSON.parse(sourceRaw),R={};for(const r of S.records){ck(!R[r.role],"unique "+r.role);ck(typeof r.complete_utf8==="string"&&same(H.pin(r.complete_utf8),r.identity),"whole "+r.role);R[r.role]=r;}
ck(S.schema==="p196.hosted-generation.N.source","current schema");
const priorRaw=R["history/previous-SOURCE.json"].complete_utf8,prior=JSON.parse(priorRaw),P=Object.fromEntries(prior.records.map(r=>[r.role,r]));
ck(H.pin(priorRaw).git_blob==="a34d57cc60829468fe7ae8c5315d876a9b31c378","exact predecessor");
for(const r of prior.records)ck(same(H.pin(r.complete_utf8),r.identity),"predecessor whole "+r.role);
const N=JSON.parse(R["evidence/current-candidate.json"].complete_utf8);
ck(R["evidence/current-candidate.json"].identity.git_blob==="d5faf9ed17a5112c30a469a98e77de16ff94c303","genuine N adoption");
ck(N.head.tree==="59bcad4272161dda842d21b1e0b1a3e2f0969d54"&&N.derived_regular_files===56437,"exact adopted N tree/count");
const built=new Function(R["author/prepare_N.js"].complete_utf8)()(H,priorRaw,R["evidence/current-candidate.json"].complete_utf8);
let inertRaw=sourceRaw;
if(S.status==="BOUND_N_VERIFICATION_CANDIDATE_PENDING_ROOT_SOURCE_AND_EXECUTION_APPROVAL"){
 const inert=JSON.parse(sourceRaw);inert.records=inert.records.filter(r=>r.role!=="evidence/current-verification-candidate.json");
 for(const role of ["controller/constants.json","controller/root-execution.template.json"]){const out=built.outputs[role];inert.records[inert.records.findIndex(r=>r.role===role)]={role,identity:out.identity,complete_utf8:out.raw};}
 inert.status="INERT_N_TREE_PENDING_REACHABLE_VERIFICATION_COMMIT";delete inert.candidate_binding;
 inertRaw=JSON.stringify(inert,null,2)+"\n";
 const actual=new Function(R["author/bind_candidate.js"].complete_utf8)()(H,inertRaw,R["evidence/current-verification-candidate.json"].complete_utf8);
 ck(actual.source.raw===sourceRaw,"complete current candidate binding reproduced");
}else ck(S.status==="INERT_N_TREE_PENDING_REACHABLE_VERIFICATION_COMMIT","explicit inactive source");
const inert=JSON.parse(inertRaw),IR=Object.fromEntries(inert.records.map(r=>[r.role,r]));
for(const [role,out]of Object.entries(built.outputs))ck(IR[role].complete_utf8===out.raw&&same(IR[role].identity,out.identity),"complete derived "+role);
const retained=["bundle/generation_runner.py","bundle/test_generation_runner.py","bundle/outercatalog_driver.py","bundle/generation-recipe.json","controller/bootstrap.py","author/hash.js","evidence/author-correction.json","evidence/literal-reuse.json"];
for(const role of retained)ck(R[role].complete_utf8===P[role].complete_utf8&&same(R[role].identity,P[role].identity),"literal retained "+role);
ck(R["history/previous-author-check.js"].complete_utf8===P["author/check.js"].complete_utf8,"old checker retained");
const corr=JSON.parse(R["evidence/current-metadata-correspondence.json"].complete_utf8);
ck(same(corr.pairs,built.pairs),"complete correspondence exact");
let spans=0;for(const p of corr.pairs){let forward=p.before.raw;for(const s of p.spans){ck(forward.slice(s.offset_utf16,s.offset_utf16+s.before.length)===s.before,"forward span "+p.role+" "+spans);forward=forward.slice(0,s.offset_utf16)+s.after+forward.slice(s.offset_utf16+s.before.length);spans++;}
 ck(forward===p.after.raw,"whole forward "+p.role);let inverse=p.after.raw;for(const s of [...p.spans].reverse()){ck(inverse.slice(s.offset_utf16,s.offset_utf16+s.after.length)===s.after,"inverse span "+p.role);inverse=inverse.slice(0,s.offset_utf16)+s.before+inverse.slice(s.offset_utf16+s.after.length);}ck(inverse===p.before.raw,"whole inverse "+p.role);}
ck(spans===10&&corr.pairs.length===5,"finite five-pair ten-span domain");
const C=JSON.parse(IR["controller/constants.json"].complete_utf8),T=JSON.parse(IR["controller/root-execution.template.json"].complete_utf8);
ck(C.candidate.commit===null&&C.candidate_actual===null&&C.candidate.tree===N.head.tree&&C.candidate.expected_tracked_files===56437,"commit remains unbound");
for(const name of ["limits","caps","aggregate_seconds","job_minutes","files","recipe","supervisor"])ck(same(C[name],JSON.parse(P["controller/constants.json"].complete_utf8)[name]),"unchanged "+name);
for(const name of ["source","source_review","main_before","ownership_at_issue","issued_at","expires_at"])ck(T[name]===null,"Root field unbound "+name);
ck(T.enabled===false&&S.execution===null&&S.activation===null&&S.native_acceptance===null,"no authority or runtime");
const tests=R["bundle/test_generation_runner.py"].complete_utf8;
ck([...tests.matchAll(/^    def test_/gm)].length===12,"twelve literal owned methods");
const recipe=JSON.parse(R["bundle/generation-recipe.json"].complete_utf8);
ck(R["bundle/generation-recipe.json"].identity.git_blob==="bdd09d36dd05585f523b9d937e8e08e47bb07dc8","exact thirteen-command recipe");
const render=new Function(R["author/render.js"].complete_utf8)(), unbound=render(H,inertRaw);
ck(unbound.enabled===false&&unbound.workflow.raw.includes("if: ${{ false }}"),"inactive rendered job");
ck(unbound.workflow.raw.includes("ref: null"),"inert checkout unbound");
ck(unbound.maximum_run_characters<=21000&&unbound.fragments.length<=32,"unchanged run/fragment fit");
const binder=new Function(R["author/bind_candidate.js"].complete_utf8)(),ownedPin=H.pin("owned synthetic publication receipt\n");
const input={schema:"p196.hosted-generation.N.candidate-publication-input.v1",status:"COMPLETE_SAME_TREE_VERIFICATION_ENVELOPE_PUBLICATION",adopted_N_root_receipt:R["evidence/current-candidate.json"].identity,expected_tracked_files:56437,root_publication_receipt:ownedPin,complete_commit_provider_utf8:JSON.stringify({sha:"1".repeat(40),tree:{sha:N.head.tree},parents:[{sha:"2".repeat(40)}]}),complete_before_main_ref_provider_utf8:JSON.stringify({ref:"refs/heads/main",object:{type:"commit",sha:"2".repeat(40)}}),complete_published_ref_provider_utf8:JSON.stringify({ref:"refs/heads/owned-synthetic-verification",object:{type:"commit",sha:"1".repeat(40)}}),generation_execution:null,native_acceptance:null};
const models=[];function rejected(label,change){const x=JSON.parse(JSON.stringify(input));change(x);let failed=false;try{binder(H,inertRaw,JSON.stringify(x)+"\n");}catch(_){failed=true;}ck(failed,"owned publication rejection "+label);models.push({name:label,pass:failed,kind:"pure-JavaScript owned model; no provider or authority call"});}
const candidate=binder(H,inertRaw,JSON.stringify(input)+"\n");
ck(candidate.candidate.commit==="1".repeat(40)&&candidate.candidate.tree===N.head.tree&&candidate.root_execution===null,"owned source binding only");
const bound=JSON.parse(candidate.source.raw),BR=Object.fromEntries(bound.records.map(r=>[r.role,r])),BT=JSON.parse(BR["controller/root-execution.template.json"].complete_utf8);
ck(BT.enabled===false&&BT.source===null&&BT.ownership_at_issue===null,"candidate fill does not issue authority");
for(const role of retained)ck(BR[role].complete_utf8===IR[role].complete_utf8,"binding literal "+role);
rejected("unbound status",x=>x.status="UNBOUND_PUBLICATION_INPUT");
rejected("wrong N receipt",x=>x.adopted_N_root_receipt=ownedPin);
rejected("wrong count",x=>x.expected_tracked_files=56436);
rejected("missing publication receipt",x=>x.root_publication_receipt=null);
rejected("wrong tree",x=>{const c=JSON.parse(x.complete_commit_provider_utf8);c.tree.sha="3".repeat(40);x.complete_commit_provider_utf8=JSON.stringify(c);});
rejected("two parents",x=>{const c=JSON.parse(x.complete_commit_provider_utf8);c.parents.push({sha:"3".repeat(40)});x.complete_commit_provider_utf8=JSON.stringify(c);});
rejected("unpublished main parent",x=>{const c=JSON.parse(x.complete_before_main_ref_provider_utf8);c.object.sha="3".repeat(40);x.complete_before_main_ref_provider_utf8=JSON.stringify(c);});
rejected("non-main parent observation",x=>{const c=JSON.parse(x.complete_before_main_ref_provider_utf8);c.ref="refs/heads/other";x.complete_before_main_ref_provider_utf8=JSON.stringify(c);});
rejected("wrong published target",x=>{const c=JSON.parse(x.complete_published_ref_provider_utf8);c.object.sha="3".repeat(40);x.complete_published_ref_provider_utf8=JSON.stringify(c);});
rejected("wrong ref kind",x=>{const c=JSON.parse(x.complete_published_ref_provider_utf8);c.object.type="tree";x.complete_published_ref_provider_utf8=JSON.stringify(c);});
rejected("invented native credit",x=>x.native_acceptance=true);
rejected("invented generation credit",x=>x.generation_execution={status:"passed"});
const before={commit:"4".repeat(40),tree:"5".repeat(40)},decision=JSON.parse(BR["controller/root-execution.template.json"].complete_utf8);
Object.assign(decision,{enabled:true,source:candidate.source.identity,source_review:ownedPin,main_before:before,ownership_at_issue:{agent_id:879,fences:{assembly:1,transport:2,organization:3},receipt:ownedPin},issued_at:"2026-01-01T00:00:00Z",expires_at:"2026-01-01T03:00:00Z"});
const enabled=render(H,candidate.source.raw,JSON.stringify(decision)+"\n",before);
ck(enabled.enabled===true&&enabled.candidate.commit==="1".repeat(40)&&enabled.maximum_run_characters<=21000,"owned bound renderer model");
let refused=false;const premature={...decision,source:H.pin(inertRaw),candidate:C.candidate};try{render(H,inertRaw,JSON.stringify(premature)+"\n",before);}catch(e){refused=String(e).includes("VERIFICATION_CANDIDATE_UNBOUND");}
ck(refused,"renderer rejects premature actual binding");
return {schema:"p196.hosted-generation.N.author-check-result.v1",status:"PASS_SOURCE_ONLY",source:H.pin(sourceRaw),conditions:checks.length,checks,whole_pairs:5,spans_each_direction:10,literal_Python_cases:12,recipe_commands:13,qualified_publication_models:models,renderer_models:{bound:true,premature_rejected:true,inert:true},inert_workflow:unbound.workflow.identity,synthetic_bound_workflow:enabled.workflow.identity,maximum_inert_run_characters:unbound.maximum_run_characters,maximum_bound_run_characters:enabled.maximum_run_characters,current_Python:null,current_generation:null,native_acceptance:null,actual_authority:null};
};