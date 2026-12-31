return function reproduceBoundStrongController(H,sourceRaw,externalRawByExactRole,mode,partRawByGitBlob){
"use strict";if(externalRawByExactRole===undefined)externalRawByExactRole={};if(mode===undefined)mode="package";if(partRawByGitBlob===undefined)partRawByGitBlob={};const S=JSON.parse(sourceRaw),checks=[],ck=(id,v)=>{checks.push({id,pass:!!v});if(!v)throw Error("BOUND_STRONG_PACKAGE:"+id);};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),samePin=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256,dump=v=>JSON.stringify(v,null,2)+"\n",raws={};
ck("exact-source-schema",S.schema==="p196.strong-full-bound-controller.SOURCE.v1"&&S.status==="SOURCE_AND_ACTUAL_CONTROL_BOUND_EXECUTION_AUTHORITY_PENDING");
ck("finite-mode",["package","wire-inverse","complete-binding"].includes(mode));
ck("unique-bounded-records",S.records.length===S.record_count&&S.records.length<=48&&new Set(S.records.map(x=>x.role)).size===S.records.length);
for(const r of S.records){const raw=typeof r.complete_utf8==="string"?r.complete_utf8:externalRawByExactRole[r.role];ck("whole-record/"+r.role,typeof raw==="string"&&samePin(H.pin(raw),r.identity));raws[r.role]=raw;}
const get=r=>{ck("required-role/"+r,Object.hasOwn(raws,r));return raws[r];};
const accepted=JSON.parse(get("accepted/SOURCE.json")),C=JSON.parse(get("donor-config.json")),D=JSON.parse(get("binding-derivation.json")),P=JSON.parse(get("materialization-plan.json")),I=JSON.parse(get("current-input.json")),A=JSON.parse(get("Root-controller-ACTUAL.json")),PI=JSON.parse(get("current-binding-parts.INDEX.json")),W=JSON.parse(get("recovery/wire-index.json")),custody=JSON.parse(get("whole-binding-custody.json"));
ck("accepted-current-source",H.pin(raws["accepted/SOURCE.json"]).git_blob==="f1abc047d5d6b75ebace6c2b6ff6e7826f6c5e10");
ck("literal-template-from-accepted-source",accepted.records.find(r=>r.role==="workflow.strong.inert.yml").complete_utf8===get("workflow.strong.inert.yml"));
ck("literal-control-map-from-accepted-source",accepted.records.find(r=>r.role==="complete-control-map.json").complete_utf8===get("complete-control-map.json"));
ck("genuine-DATA-and-config",samePin(H.pin(get("Root-DATA.json")),C.original_DATA)&&samePin(H.pin(raws["donor-config.json"]),D.donor_configuration));
ck("exact-current-wire-pins",samePin(D.current_binding,PI.whole_identity)&&samePin(D.current_binding,A.current_binding)&&samePin(D.current_binding,I.current_binding));
ck("recorded-complete-binding-derivation",D.conditions===77&&D.checks.every(x=>x.pass===true)&&D.whole_binding_inverse===true&&D.complete_source_and_native_maps_literal===true);
ck("whole-blob-custody-qualification",custody.whole_connector_GET_attempted===false&&custody.whole_blob_creation_ack.structuredContent.sha===D.current_binding.git_blob&&samePin(custody.actual_controller_record,H.pin(raws["Root-controller-ACTUAL.json"]))&&custody.complete_part_count===18&&custody.every_part_whole_read_back===true);
const plan=new Function(get("materialization-planner.js"))()(H,P.complete_before_providers,P.complete_base_commit_provider.complete_utf8,raws["complete-control-map.json"],raws["donor-config.json"],raws["Root-DATA.json"],raws["binding-derivation.json"],custody.whole_blob_creation_ack);
plan.current_binding_parts_index=H.pin(raws["current-binding-parts.INDEX.json"]);
ck("exact-complete-plan-replay",dump(plan)===raws["materialization-plan.json"]&&plan.conditions===108);
const actual=new Function(get("check-actual.js"))()(H,raws["materialization-plan.json"],raws["Root-controller-ACTUAL.json"],get("Root-controller-plan.json"),raws["binding-derivation.json"],raws["current-input.json"]);
ck("exact-complete-actual-replay",dump(actual)===get("actual-check-result.json")&&actual.conditions===97);
const models=new Function(get("renderer-models.js"))()(H,get("render.js"),raws["workflow.strong.inert.yml"],raws["binding-derivation.json"],raws["donor-config.json"],get("Root-SOURCE-adoption.json"));
ck("exact-fourteen-renderer-models",dump(models)===get("renderer-model-result.json")&&models.models===14&&models.cases.every(x=>x.pass===true));
ck("actual-input-controller",eq(I.actual_controller,{commit:A.commit,tree:A.tree})&&eq(I.required_authority.fixed_fields.controller,I.actual_controller));
ck("fixed-strong-render-authority",I.required_authority.fixed_fields.mode==="same-strong-policy-build-progress"&&samePin(I.required_authority.fixed_fields.binding,D.current_binding)&&samePin(I.required_authority.fixed_fields.donor_DATA,C.original_DATA)&&eq(I.required_authority.fixed_fields.progress_donor,C));
ck("source-approval-input-join",samePin(I.genuine_Root_SOURCE_adoption,H.pin(raws["Root-SOURCE-adoption.json"]))&&samePin(I.required_authority.fixed_fields.root_source_approval,I.genuine_Root_SOURCE_adoption));
ck("fresh-root-fields-unbound",I.current_execution_authority===null&&I.current_rendered_active_workflow===null&&I.current_Python===null&&I.current_cache_census===null&&I.current_native===null&&I.ref_updates.length===0);
ck("owned-sixty-cases-and-full-native",I.required_current_cases.total===60&&I.required_native.complete_fresh_kernel_replays===7492&&I.required_native.accepted_unchanged_count===0&&I.required_native.complete_audits===5&&eq(I.required_native.compiler_argv_prefix,["-j1","-s65536","-DElab.async=false","-DwarningAsError=true"]));
const original=W.objects.filter(x=>x.logical_path==="final-binding.json"&&x.provenance==="immutable-control-git-blob");
ck("one-exact-original-wire-descriptor",original.length===1&&samePin(original[0].whole_identity,D.original_binding)&&original[0].utf8===true&&original[0].complete_forward_inverse===true);
for(const [kind,parts,pin]of [["original",original[0].parts,D.original_binding],["current",PI.parts,D.current_binding]]){let offset=0;ck(kind+"/eighteen-parts",parts.length===18);for(let i=0;i<parts.length;i++){const p=parts[i],id=p.identity||p.wire_identity;ck(kind+"/part-shape/"+i,p.sequence===i&&p.offset===offset&&id.bytes>0&&id.bytes<=700000&&/^[0-9a-f]{40}$/.test(id.git_blob)&&/^[0-9a-f]{64}$/.test(id.sha256)&&(kind!=="original"||(p.encoding==="utf-8"&&samePin(p.wire_identity,p.part_identity))));offset+=id.bytes;}ck(kind+"/complete-part-size",offset===pin.bytes);}
let wireResult=null,fullResult=null;
if(mode!=="package"){
 const assemble=(parts,pin)=>{const all=[];for(const p of parts){const id=p.identity||p.wire_identity,raw=partRawByGitBlob[id.git_blob];ck("supplied-whole-part/"+id.git_blob,typeof raw==="string"&&samePin(H.pin(raw),id));all.push(raw);}const raw=all.join("");ck("assembled-whole/"+pin.git_blob,samePin(H.pin(raw),pin));return raw;};
 const before=assemble(original[0].parts,D.original_binding),after=assemble(PI.parts,D.current_binding);
 wireResult=new Function(get("check-wire-inverse.js"))()(H,before,after,raws["binding-derivation.json"]);
 ck("exact-whole-wire-inverse-replay",dump(wireResult)===get("wire-inverse-result.json")&&wireResult.conditions===37);
 if(mode==="complete-binding"){
  const complete=new Function(get("binding-constructor.js"))()(H,get("binding-codec-model.js"),before,raws["donor-config.json"],raws["Root-DATA.json"],raws["complete-control-map.json"]);
  ck("fresh-full-binding-derivation",complete.wire===after&&dump(complete.result)===raws["binding-derivation.json"]);fullResult=H.pin(dump(complete.result));
 }
}
return{schema:"p196.strong-full-bound-controller-reproduction.v1",status:"PASS_EXACT_SELECTED_SOURCE_AND_ACTUAL_SCOPE",mode,source:H.pin(sourceRaw),records:S.records.length,conditions:checks.length,checks,plan_conditions:plan.conditions,actual_conditions:actual.conditions,qualified_renderer_models:models.models,recorded_prior_binding_conditions:77,fresh_wire_inverse:wireResult?H.pin(dump(wireResult)):null,fresh_complete_binding_derivation:fullResult,current_binding:D.current_binding,actual_controller:I.actual_controller,ref_updates:0,current_authority:null,current_Python:null,current_cache_census:null,current_native:null,qualification:mode==="package"?"Complete package/object/source replay only; the sealed whole binding77 and wire37 results are retained, not relabeled as fresh large-wire replay.":"Complete package and selected whole-wire source reproduction. No actual Python/native/cache/authority result is supplied."};
};