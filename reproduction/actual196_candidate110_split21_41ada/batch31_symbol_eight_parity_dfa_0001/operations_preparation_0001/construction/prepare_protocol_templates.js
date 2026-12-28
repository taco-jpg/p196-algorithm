function prepareCanonicalProtocol(s,d,H){
 const clone=x=>JSON.parse(JSON.stringify(x));
 const rename=x=>typeof x==="string"?x.replaceAll("Batch31SymbolEightParityPacking0001","Batch31SymbolEightParityDFA0001").replaceAll("batch31_symbol_eight_parity_packing_0001","batch31_symbol_eight_parity_dfa_0001").replaceAll("batch31-symbol-eight-parity-packing-0001","batch31-symbol-eight-parity-dfa-0001").replaceAll("BATCH31_SYMBOL_EIGHT_PARITY_PACKING_0001","BATCH31_SYMBOL_EIGHT_PARITY_DFA_0001"):Array.isArray(x)?x.map(rename):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[k,rename(v)])):x;
 const put=(p,data)=>{const raw=JSON.stringify(data,null,2)+"\n";s.files[p]={raw,pin:H.pinText(raw)};return s.files[p];};
 const cfg=s.cfg,producer={path:"print_retained_diagnostics.py",...s.programs["print_retained_diagnostics.py"].pin,materialized_runtime_path:"print_retained_diagnostics.py",evaluated:false};
 const decoder={path:"owned_decoder/decode_owned_original.js",...s.programs["owned_decoder/decode_owned_original.js"].pin,materialized_runtime_path:"owned_decoder/decode_owned_original.js",function_name:"decode"+cfg.name+"OwnedCompileAndOfficialDiagnostics",evaluated:false};
 const peer={...cfg.source_API,path:"compile_source/independent_source_API_review.json",canonical_source_bundle:cfg.source_commit};
 const root={...cfg.Root_source_API,path:"reference/current_Root_source_API_review.json",canonical_source_bundle:cfg.source_commit};
 const dependencies={accepted_now:15,required_before_activation:16,target_closure:17,GenericLength_FULL:cfg.GenericLength_FULL,Parity_FULL:cfg.genuine_Parity_FULL,Packing_FULL:null,Packing_object:null};
 const scope={module:cfg.module,source:cfg.source,endpoint_count:6,endpoints:cfg.endpoints,direct_imports:cfg.direct_imports,accepted_dependencies:15,required_dependencies:16,prospective_target_closure:17,pending_FULL_dependencies:1,dependency_binding_status:"INERT_PENDING_GENUINE_PACKING_FULL",required_final_dependency_status:cfg.proposed_strict_restoration_status};
 const projection=rename(JSON.parse(d.files["owned_decoder/role_projection.json"].raw));
 Object.assign(projection,{status:"INERT_CURRENT_ROLE_PATHS_PREPARED_NOT_ACTIVATED",producer,decoder,source_only:true,execution_authorized:false,actual_workspace:null,decoder_calls:0,producer_calls:0});
 const projectionFile=put("templates/owned_decoder/role_projection.json.inert",projection);
 const data={};
 for(const path of ["owned_decoder/binding_contract.json","original_intake_contract.json","stdout_export_contract.json"]){
  const value=rename(JSON.parse(d.files[path].raw));
  Object.assign(value,{status:"INERT_CURRENT_SOURCE_API_BOUND_PACKING_FULL_PENDING",producer,decoder,source_only:true,execution_authorized:false,source_commit:cfg.source_commit,source:cfg.source,endpoint_count:6,endpoints:cfg.endpoints,current_source_API:peer,current_Root_source_API:root,source_API_binding_status:"CURRENT_PEER_ROOT_BOUND_ONE_IMPORT_FULL_PENDING",current_genuine_FULL_dependencies:dependencies,dependency_binding_status:"INERT_PENDING_GENUINE_PACKING_FULL"});
  delete value.accepted_parity_FULL;
  if(path==="owned_decoder/binding_contract.json"){
   value.scope=scope;value.accepted_donor=clone(cfg.donor_operations);
   value.current_dependency_guard_sha256=s.programs["require_actual_dependencies.py"].pin.sha256;
   value.current_role_projection={path:"owned_decoder/role_projection.json",...projectionFile.pin};
   value.current_plan=null;value.current_source_manifest=null;
   value.current_operations_commit=null;value.current_plan_binding="Pending current Packing FULL/object; no plan, manifest or activation identity is finalized.";
  }
  if(path==="original_intake_contract.json"){
   value.sequence[5]="Independently review actual strict compile, same-object kernel, fresh six-endpoint audit and closed original counters. Do not infer mathematical success from provider metadata.";
   value.fixed_role_projection={path:"owned_decoder/role_projection.json",...projectionFile.pin};
   value.prior_subject_originals=0;value.current_operations_commit=null;
  }
  if(path==="stdout_export_contract.json"){
   value.success_obligations=rename(value.success_obligations);
   value.current_genuine_FULL_dependencies=dependencies;
  }
  data[path]=value;put("templates/"+path+".inert",value);
 }
 put("data/protocol_preparation_summary.json",{schema:"p196.canonical_DFA12184.inert_protocol_preparation.v1",module:cfg.module,source:cfg.source,endpoint_count:6,producer,decoder,role_count:37,role_projection:projectionFile.pin,maximum_original_utf8_bytes:data["owned_decoder/binding_contract.json"].maximum_original_utf8_bytes,maximum_file_bytes:data["owned_decoder/binding_contract.json"].maximum_file_bytes,maximum_total_bytes:data["owned_decoder/binding_contract.json"].maximum_total_bytes,bounded_headers:2,maximum_header_bytes:8192,actual_tuple:null,actual_original_binding:null,Packing_FULL:null,activation_authorized:false,all_subject_calls:0});
 s.pending_protocol={projection,...data};
 return s;
}