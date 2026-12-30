return function(H,sourceRaw,externalByRole){
"use strict";
const S=JSON.parse(sourceRaw),R={},checks=[];
function need(v,n){checks.push({label:n,pass:!!v});if(!v)throw Error(n);}
function samePin(a,b){return a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;}
for(const r of S.records){need(!Object.hasOwn(R,r.role),"unique "+r.role);const raw=typeof r.complete_utf8==="string"?r.complete_utf8:externalByRole[r.role];need(typeof raw==="string"&&samePin(H.pin(raw),r.identity),"whole "+r.role);R[r.role]=raw;}
const prior=R["history/previous-SOURCE.json"],completion=R["history/previous-template-completion.json"],manifest=R["evidence/runtime-export-manifest.json"];
const built=new Function(R["author/build.js"])()(H,prior,completion,manifest);
for(const [role,v]of Object.entries(built.outputs))need(v.raw===R[role]&&samePin(v.identity,H.pin(R[role])),"generated "+role);
const corr=JSON.parse(R["source/correspondence.json"]);need(JSON.stringify(corr.pairs)===JSON.stringify(built.pairs),"all complete generated pairs");
const checked=new Function(R["author/check.js"])()(H,prior,completion,manifest,R["author/build.js"]);
const directRaw=JSON.stringify(checked,null,2)+"\n";need(directRaw===R["author/check-result.json"],"exact direct author result");
need(S.current_owned_cases===19&&S.actual_python===null&&S.actual_runtime===null&&S.actual_grant===null&&S.actual_controller===null&&S.native_acceptance===null,"inactive current authority");
const input=JSON.parse(R["hosted/inputs.json"]);need(samePin(input.files["runtime-export-manifest.json"],H.pin(manifest)),"full actual fixture input");need(samePin(JSON.parse(R["hosted/root-source-approval.template.json"]).input,H.pin(R["hosted/inputs.json"])),"current completed approval template");
return {schema:"p196.hosted-outercatalog.manifest-repair.packaged-replay.v1",status:"PASS_SOURCE_ONLY",source:H.pin(sourceRaw),records:S.records.length,package_conditions:checks.length,checks,author_result:H.pin(directRaw),author_conditions:checked.conditions,qualified_manifest_models:checked.qualified_manifest_models.length,qualified_binding_models:checked.qualified_binding_models.length,outputs:checked.outputs,full_correspondence:checked.full_correspondence,current_python:null,native_execution:null,authority:null};
};