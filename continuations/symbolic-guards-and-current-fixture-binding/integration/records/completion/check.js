return function checkCompletedIntegration(H, inputs, out) {
"use strict";
const checks=[];
function check(ok,label,detail){checks.push({label,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(label);}
function sort(v){if(Array.isArray(v))return v.map(sort);if(v&&typeof v==="object"){let o={};for(const k of Object.keys(v).sort())o[k]=sort(v[k]);return o;}return v;}
const canon=v=>JSON.stringify(sort(v))+"\n",same=(a,b)=>canon(a)===canon(b),clone=v=>JSON.parse(JSON.stringify(v));
const C=JSON.parse(out.consumer_SOURCE.complete_utf8),F=JSON.parse(out.Final11_SOURCE.complete_utf8),I=JSON.parse(out.fixture_interface.complete_utf8);
const OC=JSON.parse(inputs.consumer_utf8),OF=JSON.parse(inputs.Final11_utf8),OI=JSON.parse(inputs.interface_utf8),P=JSON.parse(inputs.producer_utf8);
const old=Object.fromEntries([...OC.records.map(r=>["consumer/"+r.path,r]),...OF.records.map(r=>["final11/"+r.path,r])]);
const now=Object.fromEntries(out.leaf_records.map(r=>[r.path,r]));
check(Object.keys(now).length===49&&same(Object.keys(now),Object.keys(old)),"Exact49-role domain");
const changed=Object.keys(now).filter(p=>now[p].complete_utf8!==old[p].complete_utf8),unchanged=Object.keys(now).filter(p=>now[p].complete_utf8===old[p].complete_utf8);
check(changed.length===18&&unchanged.length===31&&same([...changed].sort(),[...out.changed_leaf_roles].sort()),"Exact18 metadata/pin successors and31 literal roles");
for(const [p,r]of Object.entries(now))check(same(H.pin(r.complete_utf8),r.identity),"Complete selected body "+p);
for(const path of unchanged)check(same(now[path].identity,old[path].identity),"Literal preserved identity "+path);
for(const r of [out.consumer_SOURCE,out.Final11_SOURCE,out.fixture_interface])check(same(H.pin(r.complete_utf8),r.identity),"Whole package "+r.path);
let forwardCount=0,inverseCount=0;
for(const pair of [...out.correspondence.leaf_pairs,...out.correspondence.package_pairs]){
check(same(H.pin(pair.before.complete_utf8),pair.before.identity)&&same(H.pin(pair.after.complete_utf8),pair.after.identity),"Complete paired bodies "+pair.path);
let v=pair.before.complete_utf8;
for(const s of pair.forward){check(v.slice(s.offset_utf16,s.offset_utf16+s.before_utf8.length)===s.before_utf8,"Forward old region "+pair.path+" #"+forwardCount);v=v.slice(0,s.offset_utf16)+s.after_utf8+v.slice(s.offset_utf16+s.before_utf8.length);forwardCount++;}
check(v===pair.after.complete_utf8,"Whole forward "+pair.path);
for(const s of pair.inverse){check(v.slice(s.offset_utf16,s.offset_utf16+s.before_utf8.length)===s.before_utf8,"Inverse current region "+pair.path+" #"+inverseCount);v=v.slice(0,s.offset_utf16)+s.after_utf8+v.slice(s.offset_utf16+s.before_utf8.length);inverseCount++;}
check(v===pair.before.complete_utf8,"Whole inverse "+pair.path);
}
function inlineReplace(body,before,after){const all=[...body.matchAll(/\{[^{}\r\n]*"git_blob"[^{}\r\n]*\}/g)].filter(m=>{try{const p=JSON.parse(m[0]);return same(p,before);}catch{return false;}});check(all.length===1,"Exact one typed inline current pin "+before.git_blob);const p=JSON.parse(all[0][0]);for(const key of ["bytes","sha256","git_blob"])p[key]=after[key];return body.replace(all[0][0],JSON.stringify(p));}
const planPath="final11/core/controls/final11-plan.json",corePath="final11/core/controls/final11.py",hostPath="final11/host/source/host_final11.py",workflowPath="final11/host/workflow/final-eleven-gates.yml";
check(now[corePath].complete_utf8===inlineReplace(old[corePath].complete_utf8,old[planPath].identity,now[planPath].identity),"Core changes only PLAN_PIN");
let host=old[hostPath].complete_utf8;for(const p of [corePath,planPath])host=inlineReplace(host,old[p].identity,now[p].identity);
check(host===now[hostPath].complete_utf8,"Host changes only CORE and PLAN header pins");
let workflow=old[workflowPath].complete_utf8;for(const p of [hostPath,corePath,planPath])workflow=inlineReplace(workflow,old[p].identity,now[p].identity);
check(workflow===now[workflowPath].complete_utf8,"Workflow changes only three authenticator pin literals");
function defs(s){const a=[...s.matchAll(/^def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)];const terminal=s.search(/^if __name__ ==/m);return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,i+1<a.length?a[i+1].index:terminal<0?s.length:terminal).trimEnd()]));}
let literalFunctions=0;
for(const p of Object.keys(now).filter(p=>p.endsWith(".py"))){
const od=defs(old[p].complete_utf8),nd=defs(now[p].complete_utf8);check(same(Object.keys(od),Object.keys(nd)),"Identical function domain "+p);
for(const k of Object.keys(od)){check(od[k]===nd[k],"Literal function "+p+"::"+k);literalFunctions++;}
if(![corePath,hostPath].includes(p))check(now[p].complete_utf8===old[p].complete_utf8,"Complete other executable literal "+p);
}
for(const p of Object.keys(now).filter(p=>/yml(\.in)?$/.test(p)&&p!==workflowPath))check(now[p].complete_utf8===old[p].complete_utf8,"Other workflow body literal "+p);
const fixturePaths=["consumer/author/test_continuation_consumer.py","final11/source-tests/test_final11_fresh_scope.py","final11/source-tests/test_final11_progress_admission.py"];
let fixtureCount=0;
for(let j=0;j<fixturePaths.length;j++){const p=fixturePaths[j];check(now[p].complete_utf8===old[p].complete_utf8,"Whole current fixture literal "+p);const names=[...now[p].complete_utf8.matchAll(/^    def (test_[A-Za-z0-9_]+)\(/gm)].map(m=>m[1]);check(names.length===[19,14,17][j]&&new Set(names).size===names.length,"Exact current method names "+p);fixtureCount+=names.length;}
check(fixtureCount===50,"Exactly50 current synthetic methods");
const CR=JSON.parse(now["consumer/consumer-recipe.json"].complete_utf8),OM=JSON.parse(now["consumer/outer-manifest.json"].complete_utf8),OR=JSON.parse(now["consumer/outer-recipe.json"].complete_utf8),CC=JSON.parse(now["consumer/consumer-contract.json"].complete_utf8);
const mappings={
"native-request.template.json":"consumer/baseline-only-native-request.template.json",
"baseline-only-native-request.template.json":"consumer/baseline-only-native-request.template.json",
"seed.template.json":"consumer/seed.template.json",
"helper-source-review.template.json":"consumer/helper-source-review.template.json",
"source-review.template.json":"consumer/source-review.template.json",
"helper-input-review.template.json":"consumer/consumer/helper-input-review.template.json",
"input-review.template.json":"consumer/consumer/input-review.template.json"};
for(const [alias,p]of Object.entries(mappings))check(same(CR.templates[alias],now[p].identity),"Every operative recipe template "+alias);
for(const pin of [CR.producer.recipe,OM.active_sources["producer-recipe"],OR.producer_recipe])check(same(pin,P.selection.recipe)&&pin.git_blob==="d232211e3aa7802c077714a37b09026e9db8bda5","Exact accepted producer recipe d232");
check(same(CR.runtime_contract,now["consumer/consumer-contract.json"].identity),"Current recipe contract");
check(same(OR.consumer_recipe,now["consumer/consumer-recipe.json"].identity)&&same(OR.current_consumer_recipe,now["consumer/consumer-recipe.json"].identity),"Both outer recipe references");
check(same(OR.source_manifest,now["consumer/outer-manifest.json"].identity),"Current outer recipe manifest");
const producerControls=Object.fromEntries(P.selection.controls.map(r=>[r.path,{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}]));
const expectedActive={
consumer:now["consumer/consumer/package_native_evidence.py"].identity,
"consumer-contract":now["consumer/consumer-contract.json"].identity,"consumer-manifest":now["consumer/consumer-manifest.json"].identity,"consumer-recipe":now["consumer/consumer-recipe.json"].identity,
"producer-authority-template":P.selection.authority_template,"producer-binding-template":P.selection.binding_template,
"producer-contract":P.selection.contract,"producer-gate":producerControls["final_full_gate.py"],"producer-manifest":P.selection.manifest,"producer-recipe":P.selection.recipe,"producer-role-interface":P.selection.roles,"producer-tests":producerControls["test_compiler_policy_transition.py"],"producer-workflow":producerControls["workflow.yml.in"],
policy:producerControls["compiler_policy_transition.py"],"literal-audits":producerControls["literal_audit_validation.py"],"report-validation":producerControls["report_validation.py"],progress:producerControls["compilation_progress.py"],"cache-metadata":producerControls["cache_metadata_preflight.py"]};
for(const key of Object.keys(OM.active_sources))if(key.startsWith("consumer/")){const relative=key.slice("consumer/".length);const path=relative==="native-request.template.json"?"consumer/baseline-only-native-request.template.json":now["consumer/"+relative]?"consumer/"+relative:"consumer/consumer/"+relative;check(!!now[path],"Resolve current active consumer role "+key);expectedActive[key]=now[path].identity;}
const OOM=JSON.parse(old["consumer/outer-manifest.json"].complete_utf8);
for(const key of ["canonical-verifier","current-census"])expectedActive[key]=OOM.active_sources[key];
check(same(Object.keys(expectedActive).sort(),Object.keys(OM.active_sources).sort()),"Complete operative outer selector domain");
for(const [key,pin]of Object.entries(expectedActive))check(same(pin,OM.active_sources[key]),"Every operative current outer selector "+key);
const clauses=[
["consumer contract",CC.final_source_binding_boundary,["producer20fd6112","741f","c25609"]],
["consumer scope0",CR.final_scope_rules[0],["producer20fd6112","063ec0"]],
["consumer scope2",CR.final_scope_rules[2],["failed52441574576","c25609"]],
["consumer step1",CR.steps[0].details,["producer20fd6112","77e524","741f"]],
["consumer step2",CR.steps[1].details,["failed52441574576","c25609"]],
["outer manifest0",OM.scope[0],["producer20fd6112","77e524","b764"]],
["outer manifest1",OM.scope[1],["failed52441574576","c25609"]],
["outer step2",OR.steps[1],["producer20fd6112","77e524","063ec0"]],
["outer step3",OR.steps[2],["741f","control_files","compiler_policy_execution"]],
["outer step4",OR.steps[3],["c25609","zero inherited replay credit"]]];
for(const [label,text,needles]of clauses)check(needles.every(n=>text.includes(n))&&!/current producer937856|Current producer937856|failed donor133a|donor133a|old d38e/.test(text),"Correct complete current clause "+label);
let currentTriples=0;
for(const r of Object.values(now)){
for(const changed of out.correspondence.leaf_pairs)check(!r.complete_utf8.includes(changed.before.identity.git_blob)&&!r.complete_utf8.includes(changed.before.identity.sha256),"No stale current identity "+r.path+" -> "+changed.path);
if(r.path.endsWith(".json")){const d=JSON.parse(r.complete_utf8);function scan(v,p){if(v&&typeof v==="object"&&!Array.isArray(v)&&v.git_blob&&v.sha256&&Number.isInteger(v.bytes)){const selected=Object.values(now).find(n=>n.identity.git_blob===v.git_blob);if(selected){check(v.bytes===selected.identity.bytes&&v.sha256===selected.identity.sha256,"Current selected tuple "+r.path+p);currentTriples++;}}if(v&&typeof v==="object")for(const k of Object.keys(v))scan(v[k],p+"/"+k);}scan(d,"");}
}
const plan=JSON.parse(now[planPath].complete_utf8),op=JSON.parse(old[planPath].complete_utf8);
const mutated=clone(op);let found=0,packageFound=0;const oldConsumerPackage=H.pin(inputs.consumer_utf8),oldFinal11Package=H.pin(inputs.Final11_utf8);
function replacePlanPins(v){if(v&&typeof v==="object"&&!Array.isArray(v)&&same(v,old["consumer/consumer-contract.json"].identity)){found++;return clone(now["consumer/consumer-contract.json"].identity);}if(v&&typeof v==="object"&&!Array.isArray(v)&&same(v,oldConsumerPackage)){packageFound++;return clone(out.consumer_SOURCE.identity);}if(Array.isArray(v))return v.map(replacePlanPins);if(v&&typeof v==="object"){const r={};for(const k of Object.keys(v))r[k]=replacePlanPins(v[k]);return r;}return v;}
check(same(replacePlanPins(mutated),plan)&&found===1&&packageFound===2,"Final11 plan changes only one contract and two exact current consumer-package tuples");
let completePackageSelectors=0;
for(const r of Object.values(now)){
 check(!r.complete_utf8.includes(oldConsumerPackage.git_blob)&&!r.complete_utf8.includes(oldConsumerPackage.sha256),"No obsolete consumer package in current leaf "+r.path);
 check(!r.complete_utf8.includes(oldFinal11Package.git_blob),"No obsolete Final11 package in current leaf "+r.path);
 if(r.path.endsWith(".json")){function s(v,p){if(v&&typeof v==="object"){if(v.git_blob===out.consumer_SOURCE.identity.git_blob){check(same(v,out.consumer_SOURCE.identity),"Complete current consumer package tuple "+r.path+p);completePackageSelectors++;}for(const[k,a]of Object.entries(v))s(a,p+"/"+k);}}s(JSON.parse(r.complete_utf8),"");}
}
check(completePackageSelectors===10,"All ten operative consumer-package selectors are current");
check(same(plan.maintenance,op.maintenance)&&plan.maintenance.test_count===1016,"Entire adopted1016 discovery identity literal");
check(same(F.frozen_native_counts,OF.frozen_native_counts)&&same(F.measured_discovery,OF.measured_discovery),"All native7492 and discovery populations unchanged");
check(same(C.producer_selection,OC.producer_selection)&&same(F.producer_selection,OF.producer_selection)&&same(C.donor_DATA_selection,OC.donor_DATA_selection),"Same genuine producer and donor selections");
check(same(F.consumer_SOURCE,out.consumer_SOURCE.identity),"Current Final11 package consumer selector");
check(same(I.component_sources,{consumer:out.consumer_SOURCE.identity,Final11:out.Final11_SOURCE.identity}),"Current fixture package identities");
const oldAliases=[...OI.fixture_aliases.consumer19,...OI.fixture_aliases.Final11],newAliases=[...I.fixture_aliases.consumer19,...I.fixture_aliases.Final11];
check(oldAliases.length===22&&newAliases.length===22,"Exact22 fixture aliases");
let changedAliases=0;
for(let j=0;j<newAliases.length;j++){const a=newAliases[j],b=oldAliases[j];check(a.destination===b.destination&&a.source_role===b.source_role,"Literal fixture layout "+a.destination);const role=now[a.source_role];if(role)check(same(a.identity,role.identity),"Current fixture role "+a.destination);else check(same(a.identity,b.identity),"Literal retained fixture reference "+a.destination);if(!same(a.identity,b.identity))changedAliases++;}
check(changedAliases===3,"Only core/host/plan subject identities change");
check(same(I.method_scope,OI.method_scope)&&same(I.commands,OI.commands)&&same(I.limits,OI.limits)&&I.actual_fixture_results===null,"Fixture methods/CLI/limits/pending results literal");
for(const [label,doc]of [["consumer",C],["Final11",F]])for(const [key,value]of Object.entries(doc).filter(([k])=>k.startsWith("actual_")))check(value===null,"No actual acceptance "+label+"/"+key);
for(const value of Object.values(out.current_actuals))check(value===null,"Current completion actuals null");
for(const p of out.correspondence.JSON_changes)check(p.path.endsWith(".json"),"All structured changes confined to metadata "+p.path);
check(C.metadata_completion.algorithm_changes===0&&F.metadata_completion.fixture_body_changes===0,"Explicit source-only qualification");
return{schema:"p196.current-integration.metadata-completion.author-checks.v1",status:"PASS_STATIC_SOURCE_ONLY",checks,totals:{checks:checks.length,failures:checks.filter(r=>!r.pass).length,leaf_pairs:18,package_pairs:3,forward_spans:forwardCount,inverse_spans:inverseCount,literal_function_bodies:literalFunctions,current_selector_tuples:currentTriples,fixture_methods:50},actual_Python:null,actual_fixture_results:null,actual_native:null,authority:null};
};