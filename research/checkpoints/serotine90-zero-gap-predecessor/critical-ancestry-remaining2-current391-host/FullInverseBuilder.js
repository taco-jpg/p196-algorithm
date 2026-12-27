function buildRemainingTwoCurrent391HostInverse(input,U){
"use strict";
const pool=input.pool, selected=input.selected, spec=JSON.parse(pool[selected.spec.computed_git_blob].body);
function id(r){return typeof r==="string"?r:r.computed_git_blob||r.git_blob;}
function get(r){const v=pool[id(r)];if(!v||typeof v.body!=="string")throw Error("Missing full inverse body "+id(r));return v;}
function rec(r){return get(r).record;}
const pairs=[];
function chain(role,path,refs,beforePath){
 const values=refs.map(r=>id(r)), stages=[];
 for(let j=1;j<values.length;j++){
  const a=get(values[j-1]),b=get(values[j]);
  stages.push({number:j,before_record:a.record,after_record:b.record,
   before_body_ref:values[j-1],after_body_ref:values[j],positions:exactLineEdits(a.body,b.body)});
 }
 pairs.push({role,path,before_path:beforePath||path,kind:values[0]===values[values.length-1]?"LITERAL_SOURCE_SELECTION":"DERIVED_SOURCE",
  before_record:rec(values[0]),after_record:rec(values[values.length-1]),before_body_ref:values[0],after_body_ref:values[values.length-1],stages});
}
chain("host",spec.workflow.controller_path,["53e42c027008371ea6428dce71867be309f89df0","2abd9b038caa51fbf57589fa1ac0d97e37c130f3","a0813981749b0d2f4685f9fde573ffc45a6a70c7","26242ace0866478c3ab5c42e5761224d6cd08c12",selected.host],
 "research/checkpoints/serotine90-zero-gap-predecessor/critical-ancestry3-recovery385-host/ancestry3_host.py");
chain("spec",spec.workflow.spec_path,["8d547cee32be8085cacaac0bd487c0607027f446","1e66a9fd560cb82898c28579b63a57ead28ad015","c9cdfbf53c7b2cb05a8f251f1a9de0aef51f1598",selected.spec],
 "research/checkpoints/serotine90-zero-gap-predecessor/critical-ancestry3-recovery385-host/host-spec.json");
chain("workflow",spec.workflow.inactive_path,["69007cc67d820603818f9594b749bb5922843d19","96ef9d84ee7081cc94a749312fd2c073626929b9","1c9c41d040e992ab3a34b0edc0e813bf056d76d2",selected.workflow],
 "research/checkpoints/serotine90-zero-gap-predecessor/critical-ancestry3-recovery385-host/workflow.inactive.yml");
chain("inactive",spec.workflow.activation_path,["ca22ae47bba096e929b7dc1ee1e60c94dd852870","8c0e35207a8b959a294a3cfd7e250061ae69f74e","956bc581d77665d7270f37c248c0d2da2a7dff93",selected.inactive],
 "research/checkpoints/serotine90-zero-gap-predecessor/critical-ancestry3-recovery385-host/run-activation.json");
for(const row of spec.source_files)chain("literal-selected-runtime",row.path,[row,row]);
const authorityBefore=get("dfcfc78fb3e1550d09cffb9eeb88121bf4d897a4"),authorityAfter=get("b6fe6400cfa719ab471bea1ef00a966f88e44662");
const authorityHistory={role:"ROOT_AUTHORED_PAST_AUTHORITY_HISTORY_NOT_A_HOST_EDIT",before_record:authorityBefore.record,
 after_record:authorityAfter.record,before_body_ref:authorityBefore.record.computed_git_blob,after_body_ref:authorityAfter.record.computed_git_blob,
 positions:exactLineEdits(authorityBefore.body,authorityAfter.body)};
const summary={pairs:pairs.length,derived_pairs:pairs.filter(x=>x.kind==="DERIVED_SOURCE").length,
 literal_pairs:pairs.filter(x=>x.kind==="LITERAL_SOURCE_SELECTION").length,
 stages:pairs.reduce((s,x)=>s+x.stages.length,0),positions:pairs.reduce((s,x)=>s+x.stages.reduce((a,y)=>a+y.positions.length,0),0),
 full_body_count:Object.keys(pool).length,all_before_after_bodies_complete:true};
return {schema:"p196-remaining2-current391-host-complete-source-inverse-v1",
 semantics:"COMPLETE_SOURCE_DERIVATION_WITH_LITERAL_REUSED_RUNTIME_INPUTS_NOT_A_COMMIT_PATCH",
 offset_unit:"ECMASCRIPT_UTF16_CODE_UNITS",selected,pairs,authority_history:authorityHistory,
 fragment_correction_history:input.fragment_correction_history,summary,
 no_selected_mathematical_source_or_native_component_edit:true,
 future_execution_unbound:true,actual_decoder_native_provider_invocations:0};
}
