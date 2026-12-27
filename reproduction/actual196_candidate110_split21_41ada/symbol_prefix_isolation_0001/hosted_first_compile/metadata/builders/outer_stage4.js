function buildOuterStage4(o,h) {
 const {cfg,dc,F,stage3,mappings}=o;
 const helpers=new Function(o.helperRaw+";return {baseRenameValue};")();
 const V=v=>helpers.baseRenameValue(v,mappings);
 function raw(p,s,origin="NEW_CURRENT_SOURCE_CONTROL"){F[p]={raw:s,pin:h.pinText(s),origin};try{F[p].value=JSON.parse(s)}catch(_){}return F[p];}
 const json=(p,v)=>raw(p,JSON.stringify(v,null,2)+"\n"),desc=p=>({path:p,...F[p].pin});
 const changes=[];
 function delta(path,a,b) {
  if(JSON.stringify(a)===JSON.stringify(b))return;
  if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)){
   for(const key of [...new Set([...Object.keys(a),...Object.keys(b)])])delta(path+"/"+key,a[key],b[key]);
  } else changes.push({field:path,before:a===undefined?{absent:true}:a,after:b===undefined?{absent:true}:b});
 }
 const rows=[];
 for(const [p,r]of Object.entries(F)){
  if(!dc[p]||!r.value||p==="source_manifest.json"||p==="review_request.json"||p==="owned_decoder/review_request.json")continue;
  const start=changes.length;delta(p,dc[p].value||JSON.parse(dc[p].raw),r.value);
  rows.push({path:p,before:dc[p].pin,after:r.pin,first_changed_field:start,changed_field_count:changes.length-start});
 }
 json("derivations/current_data_field_changes.json",{schema:"p196.fresh_symbol.current_data_field_changes.v1",donor_commit:o.donor.commit,files:rows,changes,scope:"Exact current metadata differences from the accepted donor; historical accepted proof records are retained byte-for-byte and not rerun.",subject_execution_calls:0});
 raw("metadata/builders/outer_stage4.js",o.builderRaw);
 const fileRows=Object.entries(F).map(([path,r])=>({path,mode:"100644",...r.pin})).sort((a,b)=>a.path.localeCompare(b.path));
 const index=F["checkout_payload_index.json"].value,plan=F["plan.json"].value;
 let manifest=V(dc["source_manifest.json"].value||JSON.parse(dc["source_manifest.json"].raw));
 Object.assign(manifest,{source:cfg.source,source_commit:cfg.source_commit,source_API:stage3.sourceAPI,Root_source_API:stage3.RootAPI,
 counts:{accepted_dependencies:13,target_closure:14,protected_paths:35,distinct_payloads:35,compile_protections:36,official_protections:58,checkout_count:20,checkout_bytes:index.total_payload_bytes,checkout_maximum:index.maximum_payload_bytes,checkout_tree:index.git_tree},files:fileRows,file_count:fileRows.length,
 retained_history:{accepted_NN22_packet_paths:o.donorRows.length,donor_commit:o.donor.commit,inert_preparation_checkpoint:o.checkpoint.commit,prepublication_advisory_count_correction:true,reviewer_namespace_projection_failure_and_resolution:true,accepted_proofs_or_validators_replayed:0}});
 json("source_manifest.json",manifest);
 let request=V(dc["review_request.json"].value||JSON.parse(dc["review_request.json"].raw));
 Object.assign(request,{source:stage3.source,source_API:stage3.sourceAPI,Root_source_API:stage3.RootAPI,
 source_manifest:desc("source_manifest.json"),plan:desc("plan.json"),coordinator:desc("run_first_compile.py"),requirements:desc("requirements.json"),dependency_guard:desc("require_actual_dependencies.py"),
 official_wrapper:desc("official/run_same_object.py"),official_helper:desc("official/replay_owned_module.py"),decoder:desc("owned_decoder/decode_owned_original.js"),decoder_contract:desc("owned_decoder/binding_contract.json"),
 exact_derivation:desc("derivations/summary.json"),current_metadata_comparisons:desc("validation/current_binding_rollup.json"),required_status:cfg.required_operations_status,required_compile_status:cfg.required_compile_status,required_decoder_status:cfg.required_decoder_status,
 review_scope:["Ten exact reversible literal derivatives of the accepted NN22 minimal Core combined pipeline; no donor programs or validators executed.",
 "Current exact source/API schemas, 13 accepted import pairs and 14-module closure, 35 restoration paths/payloads, 20 checkout bodies, 36 compile and 58 official protections.",
 "One new 60-second target compile, one 60-second check of that exact object, one 60-second fresh imported four-endpoint audit; 8GiB, j1, s262144, warnings fatal.",
 "All current source/status/count/sum/maximum/origin/hash gates and 27 actual dispatch selectors, including both root and helpers/ bootstrap aliases.",
 "The 37-role producer/decoder retain five byte helpers and the 566-byte complete UTF8 preparse gate. Actual intake binding remains a separate future Root-owned gate."]});
 const fields=request.required_review_fields;
 for(const key of Object.keys(fields))if(key in plan)fields[key]=plan[key];
 Object.assign(fields,{status:cfg.required_operations_status,compile_status:cfg.required_compile_status,decoder_status:cfg.required_decoder_status,
 module:cfg.module,namespace:cfg.namespace,source_sha256:cfg.source.sha256,source_bytes:cfg.source.bytes,source_git_blob:cfg.source.git_blob,
 endpoint_count:4,endpoints:cfg.endpoints,planned_fresh_endpoint_count:4,target_axiom_print_commands:4,source_api_review_commit:cfg.peer.commit,Root_source_API_commit:cfg.Root_API.commit,
 plan_sha256:F["plan.json"].pin.sha256,coordinator_sha256:F["run_first_compile.py"].pin.sha256,source_manifest_sha256:F["source_manifest.json"].pin.sha256,decoder_function_name:cfg.decoder_function,
 compiler_timeout_seconds:60,official_timeout_per_step:60,scheduled_proof_stage_budget_seconds:180,compile_child_outer_timeout_seconds:120,official_child_outer_timeout_seconds:180});
 request.required_review_fields_count=Object.keys(fields).length;
 request.required_typed_values=Object.fromEntries(Object.entries(fields).map(([a,v])=>[a,v===null?"null":Array.isArray(v)?"array":Number.isInteger(v)?"integer":typeof v]));
 json("review_request.json",request);
 let dr=V(dc["owned_decoder/review_request.json"].value||JSON.parse(dc["owned_decoder/review_request.json"].raw));
 Object.assign(dr,{required_status:cfg.required_decoder_status,source_manifest:desc("source_manifest.json"),plan:desc("plan.json"),decoder:desc("owned_decoder/decode_owned_original.js"),producer:desc("print_retained_diagnostics.py"),
 contract:desc("owned_decoder/binding_contract.json"),stdout_contract:desc("stdout_export_contract.json"),intake_contract:desc("original_intake_contract.json"),role_projection:desc("owned_decoder/role_projection.json"),
 exact_derivation:desc("derivations/owned_decoder__decode_owned_original.js.json"),unchanged_byte_spans:desc("validation/current_decoder_spans.json"),accepted_parent:stage3.acceptedDonor,
 review_scope:["Exact current name/path/protocol derivative from the accepted NN22 decoder; 37 ordered fixed roles shared with the producer.",
 "Five byte helpers and the 566-byte whole-UTF8 preparse gate are byte-identical. No decoder or fixture evaluation.",
 "4MiB per file,16MiB total,3072-byte chunks,64MiB complete original UTF8 input; complete order/duplicate/chunk/terminal protections are retained.",
 "Root must independently bind current source/run/job/attempt/workspace and whole saved raw before the later sole decoder invocation."]});
 Object.assign(dr.required_review_fields,{status:cfg.required_decoder_status,module:cfg.module,source_sha256:cfg.source.sha256,source_bytes:cfg.source.bytes,endpoint_count:4,decoder_function:cfg.decoder_function,decoder_function_name:cfg.decoder_function,
 decoder_sha256:F["owned_decoder/decode_owned_original.js"].pin.sha256,decoder_git_blob:F["owned_decoder/decode_owned_original.js"].pin.git_blob,decoder_bytes:F["owned_decoder/decode_owned_original.js"].pin.bytes,
 producer_sha256:F["print_retained_diagnostics.py"].pin.sha256,producer_git_blob:F["print_retained_diagnostics.py"].pin.git_blob,producer_bytes:F["print_retained_diagnostics.py"].pin.bytes,
 contract_sha256:F["owned_decoder/binding_contract.json"].pin.sha256,contract_bytes:F["owned_decoder/binding_contract.json"].pin.bytes,
 stdout_export_contract_sha256:F["stdout_export_contract.json"].pin.sha256,original_intake_contract_sha256:F["original_intake_contract.json"].pin.sha256,role_projection_sha256:F["owned_decoder/role_projection.json"].pin.sha256,
 plan_sha256:F["plan.json"].pin.sha256,source_manifest_sha256:F["source_manifest.json"].pin.sha256,accepted_donor_operations_commit:o.donor.commit});
 dr.required_review_fields_count=Object.keys(dr.required_review_fields).length;json("owned_decoder/review_request.json",dr);
 return {F,manifest,request,decoder_request:dr};
}