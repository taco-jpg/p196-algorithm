return function completeIntegrationMetadata(H, inputs) {
"use strict";
const need=(ok,m)=>{if(!ok)throw Error(m);};
function sort(v){if(Array.isArray(v))return v.map(sort);if(v&&typeof v==="object"){const r={};for(const k of Object.keys(v).sort())r[k]=sort(v[k]);return r;}return v;}
const canon=v=>JSON.stringify(sort(v))+"\n",pretty=v=>JSON.stringify(v,null,2)+"\n",clone=v=>JSON.parse(JSON.stringify(v)),same=(a,b)=>canon(a)===canon(b);
const pins={
consumer_utf8:"8bdb8d42631ba8f2d0802174ea782e78feb94f1e",
Final11_utf8:"b26582e14f6e6aa5e16da4f5c389733672a0182e",
producer_utf8:"20fd6112ccc22dc8e3d0f90e7a6dd5fa9e3f20f7",
interface_utf8:"447e578d8d103e1e060abae007f61279aef65f68",
finding_utf8:"6d670572560761000e2bf40df13b78dac978efae"};
need(same(Object.keys(inputs).sort(),Object.keys(pins).sort()),"Exact metadata-completion inputs");
for(const [key,sha]of Object.entries(pins))need(H.pin(inputs[key]).git_blob===sha,"Complete exact input "+key);
const C=JSON.parse(inputs.consumer_utf8),F=JSON.parse(inputs.Final11_utf8),P=JSON.parse(inputs.producer_utf8),I=JSON.parse(inputs.interface_utf8),finding=JSON.parse(inputs.finding_utf8);
const oldC=clone(C),oldF=clone(F),oldI=clone(I);
const records=new Map([...C.records.map(r=>["consumer/"+r.path,r]),...F.records.map(r=>["final11/"+r.path,r])]);
for(const [path,r]of records)need(same(H.pin(r.complete_utf8),r.identity),"Whole inherited current record "+path);
need(P.selection.recipe.git_blob==="d232211e3aa7802c077714a37b09026e9db8bda5","Exact current producer recipe");
const producerRecipe=P.records.find(r=>r.role==="recipe.json");
need(producerRecipe&&same(H.pin(producerRecipe.body),P.selection.recipe),"Whole accepted producer recipe");
need(C.producer_source.git_blob===pins.producer_utf8&&C.producer_selection.git_blob==="063ec0faa9325d5e25aa6b840efc3bcc43d3116f","Same accepted producer generation");
const changes=[],allJSONChanges=[];
function span(a,b,label){let start=0;while(start<a.length&&start<b.length&&a[start]===b[start])start++;if(start===a.length&&start===b.length)return null;let ae=a.length,be=b.length;while(ae>start&&be>start&&a[ae-1]===b[be-1]){ae--;be--;}return{offset_utf16:start,before_utf8:a.slice(start,ae),after_utf8:b.slice(start,be),label};}
function edit(path){
const original=records.get(path);need(original,"Current record exists "+path);let raw=original.complete_utf8,spans=[];
function update(next,label){const s=span(raw,next,label);if(s){spans.push(s);raw=next;}return api;}
const api={
json(pointer,value,label){const v=JSON.parse(raw),keys=pointer.split("/").slice(1).map(k=>k.replaceAll("~1","/").replaceAll("~0","~"));let t=v;for(const key of keys.slice(0,-1)){need(t&&key in t,"Pointer context "+path+pointer);t=t[key];}const last=keys.at(-1);need(t&&last in t,"Existing pointer "+path+pointer);const prior=clone(t[last]);need(!same(prior,value),"Actual pointer change "+path+pointer);t[last]=clone(value);allJSONChanges.push({path,pointer,before:prior,after:clone(value),label});return update(pretty(v),label);},
replace(a,b,label){const start=raw.indexOf(a);need(start>=0&&raw.indexOf(a,start+a.length)<0,"Exact one text region "+path+" "+label);return update(raw.slice(0,start)+b+raw.slice(start+a.length),label);},
pin(oldPin,newPin,label){let v=JSON.parse(raw),ptrs=[];function walk(x,p){if(x&&typeof x==="object"&&!Array.isArray(x)&&x.git_blob===oldPin.git_blob&&x.sha256===oldPin.sha256&&x.bytes===oldPin.bytes){ptrs.push(p);return;}if(x&&typeof x==="object")for(const key of Object.keys(x))walk(x[key],p+"/"+key.replaceAll("~","~0").replaceAll("/","~1"));}walk(v,"");for(const p of ptrs){v=JSON.parse(raw);let x=v;for(const k of p.split("/").slice(1).map(k=>k.replaceAll("~1","/").replaceAll("~0","~")))x=x[k];const next={...x,bytes:newPin.bytes,sha256:newPin.sha256,git_blob:newPin.git_blob};api.json(p,next,label);}return ptrs.length;},
inlinePin(oldPin,newPin,label){const candidates=[...raw.matchAll(/\{[^{}\r\n]*"git_blob"[^{}\r\n]*\}/g)].filter(m=>{try{const p=JSON.parse(m[0]);return p.git_blob===oldPin.git_blob&&p.sha256===oldPin.sha256&&p.bytes===oldPin.bytes;}catch{return false;}});need(candidates.length===1,"Exact one inline pin "+path+" "+label);const p=JSON.parse(candidates[0][0]);p.bytes=newPin.bytes;p.sha256=newPin.sha256;p.git_blob=newPin.git_blob;return api.replace(candidates[0][0],JSON.stringify(p),label);},
done(){const after={...original,complete_utf8:raw,identity:H.pin(raw)};
if(raw!==original.complete_utf8){let f=original.complete_utf8;for(const s of spans){need(f.slice(s.offset_utf16,s.offset_utf16+s.before_utf8.length)===s.before_utf8,"Forward "+path);f=f.slice(0,s.offset_utf16)+s.after_utf8+f.slice(s.offset_utf16+s.before_utf8.length);}need(f===raw,"Whole forward "+path);
const inverse=[...spans].reverse().map(s=>({offset_utf16:s.offset_utf16,before_utf8:s.after_utf8,after_utf8:s.before_utf8,label:s.label}));let back=raw;for(const s of inverse){need(back.slice(s.offset_utf16,s.offset_utf16+s.before_utf8.length)===s.before_utf8,"Inverse "+path);back=back.slice(0,s.offset_utf16)+s.after_utf8+back.slice(s.offset_utf16+s.before_utf8.length);}need(back===original.complete_utf8,"Whole inverse "+path);
changes.push({path,before:{identity:original.identity,complete_utf8:original.complete_utf8},after:{identity:after.identity,complete_utf8:after.complete_utf8},forward:spans,inverse});
records.set(path,after);}return after;}
};return api;
}
const oldPin=path=>[...oldC.records.map(r=>["consumer/"+r.path,r]),...oldF.records.map(r=>["final11/"+r.path,r])].find(r=>r[0]===path)[1].identity;
const now=path=>records.get(path).identity;
const contract=edit("consumer/consumer-contract.json");
contract.json("/final_source_binding_boundary","The frozen00e9/cf938 source and complete7492/8181/8185 maps remain exact. Current producer20fd6112, selected by genuine063ec0 with independent77e524 and Rootb764, permits only the reviewed control_files and compiler_policy_execution replacements of the fully retained741f binding. Adopted donor DATA c25609d39aa4bbeb5cdfdb26e99921c751760eb0 preserves failed52441574576 progress and its prior execution. The actual new byte identity, successful current FULL, request, Root SOURCE/INPUT, authority and output objects remain separately bound; no old byte identity or native acceptance transfers.","Current contract producer/donor boundary");
contract.done();
const cr=edit("consumer/consumer-recipe.json");
for(const row of finding.operative_finding.failed_selections){
const target=records.get(row.current_role);need(target&&same(target.identity,row.required_current),"Finding current template "+row.pointer);
cr.json(row.pointer,target.identity,"Exact current template "+row.pointer);
}
cr.pin(oldPin("consumer/consumer-contract.json"),now("consumer/consumer-contract.json"),"Current consumer contract");
cr.json("/producer/recipe",P.selection.recipe,"Current producer recipe d232");
cr.json("/final_scope_rules/0","The accepted frozen00e9/cf938 source/count constants remain byte-exact. Current producer20fd6112, selected by genuine063ec0, changes only the reviewed controller policy/control identities and chained build-progress admission. All genuine consumer controls and successful runtime evidence remain separately required.","Current producer scope");
cr.json("/final_scope_rules/2","Only the exact failed52441574576 donor DATA c25609d39aa4bbeb5cdfdb26e99921c751760eb0 build bytes may be restored after full marker/census authentication. All7492 current modules require fresh official kernel replay, every project and endpoint remains audited, inherited replay credit is0, and the optional extension route remains disabled. All old failed FULL and retained-R3 originals remain preserved.","Current failed donor scope");
cr.json("/steps/0/details","The candidate00e9/cf938 and7492/8181/8185 source populations stay literal. Bind current producer20fd6112 selected by genuine063ec0, with independent77e524 and Rootb764, and its exact reviewed two-field derivation from the complete retained741f binding. Complete source/runtime values are unchanged; the new binding has a distinct actual byte identity.","Current producer reproduction");
cr.json("/steps/1/details","Admit only the current failed52441574576 donor DATA c25609d39aa4bbeb5cdfdb26e99921c751760eb0 as preserved build progress after exact metadata/marker/file-census checks. It supplies zero inherited replay credit. Require actual successful current provider run/job, all7492 fresh official replays, all40 policy cases, allfive fresh literal audits and every unchanged complete-source/report/stream/standard-axiom predicate. A further timeout is failure/progress only.","Current donor reproduction");
cr.done();
const readme=edit("consumer/README.md");
for(const path of ["consumer/consumer-contract.json","consumer/consumer-recipe.json"])readme.replace(oldPin(path).git_blob,now(path).git_blob,"Current documented "+path);
readme.done();
const om=edit("consumer/outer-manifest.json");
for(const path of ["consumer/consumer-contract.json","consumer/consumer-recipe.json","consumer/README.md"])need(om.pin(oldPin(path),now(path),"Current outer selector "+path)===1,"Exact outer tuple occurrence "+path);
om.json("/active_sources/producer-recipe",P.selection.recipe,"Current active producer recipe");
om.json("/active_sources/producer-authority-template",P.selection.authority_template,"Current inert producer authority template");
om.json("/scope/0","Current producer20fd6112 remains a separately sealed SOURCE, independently reviewed under77e524 and Rootb764 and selected by genuine063ec0.","Current outer producer scope");
om.json("/scope/1","Bind the existing progress validator to adopted failed52441574576 donor DATA c25609d3 and the exact reviewed chained control/execution transition; require the current40-case policy gate.","Current outer donor scope");
om.done();
const or=edit("consumer/outer-recipe.json");
need(or.pin(oldPin("consumer/consumer-recipe.json"),now("consumer/consumer-recipe.json"),"Current consumer recipe")===2,"Two current consumer recipe selectors");
need(or.pin(oldPin("consumer/outer-manifest.json"),now("consumer/outer-manifest.json"),"Current outer manifest")===1,"Current outer manifest selector");
or.json("/producer_recipe",P.selection.recipe,"Current producer recipe");
or.json("/steps/1","Review this complete consumer successor and its whole before/after inverses. Current producer20fd6112 is independently accepted under77e524 and Rootb764 and selected by genuine063ec0. The producer may run first; consumer publication still requires its own genuine controls and one complete successful current FULL.","Current accepted producer");
or.json("/steps/2","Root alone derives the new binding from the fully retained741f progress binding by the accepted exact control_files and compiler_policy_execution replacements. Require its distinct actual byte identity and complete runtime readback. The complete prior execution preserves earlier failed history; no old indentation or byte identity is transferred.","Current exact prior741f");
or.json("/steps/3","Require adopted donor DATA c25609d39aa4bbeb5cdfdb26e99921c751760eb0 failure custody and authenticate restored cache key/ref metadata, marker and every file/mode/size/hash/directory at the new runtime. Admit only build bytes; retire old runtime/replay metadata and allow zero inherited replay credit. Cache availability and completion within one attempt remain unknown.","Current adopted failed donor");
or.done();
const packages=[];
function packagePair(path,beforeRaw,afterDoc){const afterRaw=pretty(afterDoc),s=span(beforeRaw,afterRaw,"Complete current package envelope propagation"),pair={path,before:{identity:H.pin(beforeRaw),complete_utf8:beforeRaw},after:{identity:H.pin(afterRaw),complete_utf8:afterRaw},forward:s?[s]:[],inverse:s?[{offset_utf16:s.offset_utf16,before_utf8:s.after_utf8,after_utf8:s.before_utf8,label:s.label}]:[]};packages.push(pair);return{path,identity:H.pin(afterRaw),complete_utf8:afterRaw};}
const completion={schema:"p196.current-integration.recipe-and-pin-completion.v1",blocked_predecessor_SOURCE:{bytes:2498947,git_blob:"5f850144fefd43b608ad41904165b713d1d3d4d4",sha256:"7354964f1d7467d817893fc9f4183f799c766c753b501696775768e68f51b537"},finding:H.pin(inputs.finding_utf8),status:"SOURCE_ONLY_PENDING_INDEPENDENT_AND_ROOT_REVIEW",algorithm_changes:0,fixture_body_changes:0,actual_Python:null,actual_fixture_results:null,current_authority:null};
C.records=C.records.map(r=>records.get("consumer/"+r.path));
C.metadata_completion={...completion,predecessor_package:H.pin(inputs.consumer_utf8)};
C.required_complete_external_records=[...C.required_complete_external_records,H.pin(inputs.consumer_utf8),H.pin(inputs.finding_utf8)];
const cPackage=packagePair("consumer/SOURCE.json",inputs.consumer_utf8,C);
let packageSelectorCount=0;
const plan=edit("final11/core/controls/final11-plan.json");
need(plan.pin(oldPin("consumer/consumer-contract.json"),now("consumer/consumer-contract.json"),"Exact current consumer contract in Final11 plan")===1,"One plan contract pin");
packageSelectorCount+=plan.pin(H.pin(inputs.consumer_utf8),cPackage.identity,"Current complete consumer package in Final11 plan");need(packageSelectorCount===2,"Two plan consumer-package selectors");plan.done();
const core=edit("final11/core/controls/final11.py");core.inlinePin(oldPin("final11/core/controls/final11-plan.json"),now("final11/core/controls/final11-plan.json"),"PLAN_PIN only");core.done();
const host=edit("final11/host/source/host_final11.py");
for(const path of ["final11/core/controls/final11.py","final11/core/controls/final11-plan.json"])host.inlinePin(oldPin(path),now(path),"Current header "+path);
host.done();
const wf=edit("final11/host/workflow/final-eleven-gates.yml");
for(const path of ["final11/host/source/host_final11.py","final11/core/controls/final11.py","final11/core/controls/final11-plan.json"])wf.inlinePin(oldPin(path),now(path),"Current workflow authenticator "+path);
wf.done();
const metadataOrder=["core/templates/source_review.json","core/templates/root_seed.json","core/templates/invocation.json","host/controller/SOURCE.json","host/templates/hosted-source-review.json","host/templates/authorization.json","core/source-manifest.json","host/contracts/runtime-contract.json","contracts/binding-recipe.json"];
for(const path of metadataOrder){
const e=edit("final11/"+path);
const live=[...changes];
for(const p of live)e.pin(p.before.identity,p.after.identity,"Dependent exact current identity "+p.path);
packageSelectorCount+=e.pin(H.pin(inputs.consumer_utf8),cPackage.identity,"Current complete consumer package in dependent metadata");
e.done();
}
need(changes.length===18,"Exact eighteen current leaf successors");
need(packageSelectorCount===10,"All ten operative consumer-package selectors");
const commonFunctions=(a,b)=>{const list=s=>[...s.matchAll(/^def [A-Za-z_][A-Za-z0-9_]*\(/gm)].map(m=>m.index);const starts=list(a),other=list(b);need(starts.length===other.length,"Top-level function domain");const extract=(s,at,i)=>s.slice(at[i],i+1<at.length?at[i+1]:s.search(/^if __name__ ==/m)).trimEnd();return starts.every((_,i)=>extract(a,starts,i)===extract(b,other,i));};
for(const path of ["final11/core/controls/final11.py","final11/host/source/host_final11.py"]){const p=changes.find(r=>r.path===path);need(commonFunctions(p.before.complete_utf8,p.after.complete_utf8),"Every exact runtime function body "+path);}
for(const [path,r]of records)if(/test_.*\.py$/.test(path))need(r.complete_utf8===[...oldC.records.map(x=>["consumer/"+x.path,x]),...oldF.records.map(x=>["final11/"+x.path,x])].find(x=>x[0]===path)[1].complete_utf8,"Every fixture body literal");
F.records=F.records.map(r=>records.get("final11/"+r.path));
F.consumer_SOURCE=cPackage.identity;F.metadata_completion={...completion,predecessor_package:H.pin(inputs.Final11_utf8)};
F.required_complete_external_records=F.required_complete_external_records.map(p=>p.git_blob===pins.consumer_utf8?cPackage.identity:p);
F.required_complete_external_records.push(H.pin(inputs.Final11_utf8),H.pin(inputs.finding_utf8));
const fPackage=packagePair("final11/SOURCE.json",inputs.Final11_utf8,F);
I.component_sources={consumer:cPackage.identity,Final11:fPackage.identity};
for(const group of Object.values(I.fixture_aliases))for(const alias of group)if(alias.source_role.startsWith("final11/"))alias.identity=records.get(alias.source_role).identity;
I.metadata_completion={...completion,predecessor_interface:H.pin(inputs.interface_utf8),unchanged_fixture_methods:50,changed_fixture_body_count:0,changed_subject_identities:["final11/core/controls/final11.py","final11/host/source/host_final11.py","final11/core/controls/final11-plan.json"],no_prior_runtime_transfer:true};
const iPackage=packagePair("fixture-interface.json",inputs.interface_utf8,I);
const correction={schema:"p196.current-integration.recipe-and-pin-whole-correspondence.v1",coordinate:"Sequential current-body UTF16 positions; complete UTF8 before/after retained.",leaf_pairs:changes,package_pairs:packages,JSON_changes:allJSONChanges,unchanged_roles:[...records].filter(([path])=>!changes.some(c=>c.path===path)).map(([path,r])=>({path,identity:r.identity})),qualification:"All18 leaf changes are current prose/templates or exact transitive pins. Both Python function domains and all fixture bodies remain literal. Prior generated5f850/f0e6 and all previous failures remain complete history."};
for(const pair of packages){let v=pair.before.complete_utf8;for(const s of pair.forward)v=v.slice(0,s.offset_utf16)+s.after_utf8+v.slice(s.offset_utf16+s.before_utf8.length);need(v===pair.after.complete_utf8,"Whole package forward "+pair.path);for(const s of pair.inverse)v=v.slice(0,s.offset_utf16)+s.after_utf8+v.slice(s.offset_utf16+s.before_utf8.length);need(v===pair.before.complete_utf8,"Whole package inverse "+pair.path);}
return{schema:"p196.current-integration.completed-metadata-components.v1",consumer_SOURCE:cPackage,Final11_SOURCE:fPackage,fixture_interface:iPackage,leaf_records:[...records].map(([path,r])=>({path,identity:r.identity,complete_utf8:r.complete_utf8})),correspondence:correction,changed_leaf_roles:changes.map(p=>p.path),unchanged_leaf_roles:correction.unchanged_roles,preserved_source_counts:F.frozen_native_counts,preserved_discovery:F.measured_discovery,current_actuals:{Python:null,fixtures50:null,consumer:null,Final11:null,authority:null,controller:null,run:null,native:null}};
};