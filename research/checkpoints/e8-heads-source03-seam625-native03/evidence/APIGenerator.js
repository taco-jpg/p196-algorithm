function buildHeadsNative03API(x,G,parse){
 const old=JSON.parse(x.baseline_API),source=JSON.parse(x.source_API),outer=JSON.parse(x.current_outer),plan=JSON.parse(x.frozen_plan),inv=JSON.parse(x.inverse),config=JSON.parse(x.config),controls=[];
 for(const role of["wrapper","packer","assembler","transport","diagnostic"]){
  const bt=x.before[role],at=x.after[role],before=parse(bt,G),after=parse(at,G);
  if(before.length!==after.length)throw Error("declaration count "+role);
  const definitions=before.map((d,i)=>{const e=after[i];if(d.name!==e.name||d.indent!==e.indent||d.header!==e.header)throw Error("header changed "+role+"."+d.name);return{name:d.name,indent:d.indent,before:d,after:e,header_unchanged:true,definition_unchanged:d.definition===e.definition};});
  controls.push({role,before:G.textPin(bt),after:G.textPin(at),definitions});
 }
 const tops=controls.flatMap(c=>c.definitions.filter(d=>d.indent===0).map(d=>({role:c.role,...d}))),all=controls.flatMap(c=>c.definitions.map(d=>({role:c.role,...d})));
 const changes=tops.filter(d=>!d.definition_unchanged).map(d=>d.role+"."+d.name);
 if(tops.length!==65||JSON.stringify(changes)!==JSON.stringify(["wrapper.common"]))throw Error("unexpected whole function delta");
 return{
 schema:"p196.e8-heads-source03-seam625-native03-complete-control-API.v1",status:"FULL_CURRENT_CONTROL_API_UNCOMPILED",
 span_convention:old.span_convention,parser:old.parser,controls,top_level_function_count:tops.length,all_definition_count:all.length,
 top_level_function_changes:changes,unchanged_top_level_function_count:tops.length-changes.length,all_headers_unchanged:true,
 unchanged_complete_helpers:old.unchanged_complete_helpers,
 full_global_bindings:{inverse:inv,derivation:{generator:x.pins.generator,inputs:x.pins.generator_inputs,config:x.pins.config,preseal_errata:x.pins.preseal_errata},selected_controls:x.pins.controls},
 source_contract:{source:x.pins.source,full_API:source,genuine:x.pins.source_genuine,genuine_handoff:x.pins.source_genuine_handoff,root_adoption:x.pins.source_root_adoption,imports:source.imports,options:source.options,public_types:source.public_types,printed_endpoints:source.printed_endpoints,current_declarations:source.declaration_count,public_types_preserved:3,current_source_exact_actual_freeze:true,source_proof_review_repeated:false,historical_native02_terminal:config.baseline.terminal},
 frozen_contract:{actual_source_admission:x.pins.actual_admission,actual_source_plan:x.pins.frozen_plan,actual_freeze:x.pins.freeze,actual_input_admission:x.pins.input_admission,required102:x.pins.required102,target_order:plan.target_order,endpoint_counts:[3],accepted_input:plan.native_input,helper_family:config.helper_family,source_control_installations:plan.heads_source03_seam625_staging.source_control_installations,identity_distinctions:outer.scope.source_identity_distinctions,original_source_graft:outer.scope.complete_original_source_subtree,original_guard:config.original_guard},
 scope:{single_new_module:1,public_endpoints:3,accepted_input_pairs:625,required_accepted_records:102,accepted_proof_rebuilds:0,accepted_proof_replays:0,current_native_result:null,current_native_acceptance:null,source_status:"SOURCE03_ACTUALLY_FROZEN_UNCOMPILED",separate_historical_failed_native02_preserved:true},
 audit_qualification:old.audit_qualification,limits:outer.limits,
 actions:{original_requests:0,ownlog_requests:0,opaque_body_reads:0,LOCAL_remote_GET:0,compiler:0,checker:0,accepted_rebuild:0,accepted_replay:0,runtime:0,refs:0}
 };
}
