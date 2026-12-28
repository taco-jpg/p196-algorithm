function deriveSeventhAPI(I,G){
 const C=I.config,B=I.baseline_api.json,R=I.source_records,D=I.current_controls,X=I.executable_inverse;
 const roleMap={wrapper:"wrapper",packer:"packer",assembler:"assembler",restore:"transport",diagnostic:"diagnostic"},functions=[];
 for(const group of B.function_API.groups){
  const role=roleMap[group.file],before=I.baseline_controls[role],current=D[role],changes=X.files[role]?.groups||[];
  const defs=group.definitions.map(d=>{
   const old=d.current;if(before.text.slice(old.start_utf16,old.end_utf16)!==old.text||JSON.stringify(G.textPin(old.text))!==JSON.stringify(old.pin))throw Error("Baseline def "+group.file+"/"+d.name);
   if(old.header_end_utf16!==old.start_utf16+old.header.length||old.header_end_utf16>old.end_utf16||before.text.slice(old.start_utf16,old.header_end_utf16)!==old.header)throw Error("Baseline header "+d.name);
   let body=old.text;for(const ch of changes)body=body.split(ch.old).join(ch.new);
   const start=current.text.indexOf(body);if(start<0||current.text.indexOf(body,start+1)>=0)throw Error("Current body uniqueness "+group.file+"/"+d.name);
   if(!body.startsWith(old.header)||!/^def [A-Za-z_][A-Za-z0-9_]*\([\s\S]*\):$/.test(old.header))throw Error("Header shape "+d.name);
   const record={name:d.name,start_utf16:start,end_utf16:start+body.length,header_end_utf16:start+old.header.length,header:old.header,text:body,pin:G.textPin(body)};
   return{name:d.name,baseline:old,current:record,whole_bytes_unchanged:body===old.text,header_unchanged:true};
  });
  functions.push({file:group.file,baseline_source:before.pin,current_source:current.pin,definition_count:defs.length,definitions:defs,entrypoint_rule:group.entrypoint_rule});
 }
 const changed=functions.flatMap(g=>g.definitions.filter(d=>!d.whole_bytes_unchanged).map(d=>g.file+"."+d.name)),all=functions.reduce((s,g)=>s+g.definition_count,0);
 if(all!==65)throw Error("Full function count");
 function pythonBlocks(text){const blocks=[];const re=/python3 - <<'PY'\n([\s\S]*?)\n          PY/g;let m;while((m=re.exec(text))!==null){const start=m.index+m[0].indexOf(m[1]);blocks.push({start_utf16:start,end_utf16:start+m[1].length,text:m[1],pin:G.textPin(m[1])});}if(blocks.length!==3)throw Error("Workflow Python block count");return blocks;}
 const oldBlocks=pythonBlocks(I.baseline_workflow.text),newBlocks=pythonBlocks(I.current_workflow.text);
 if(JSON.stringify(oldBlocks)!==JSON.stringify(B.workflow_python_blocks.current))throw Error("Prior full block binding");
 const publicTypes=R.source_descriptor.json.targets[0].intended_types.map(d=>({name:d.endpoint,header:d.source_header,pin:G.textPin(d.source_header),start_utf16:d.start_utf16,type_end_utf16:d.type_end_utf16,statement:d.statement,statement_pin:d.statement_pin}));
 for(const d of publicTypes){if(R.source.text.slice(d.start_utf16,d.type_end_utf16).trim()!==d.statement)throw Error("Endpoint type span "+d.name);}
 return{
 schema:"p196.e8.seventh-carry625-native01.full-api.v1",status:"EXACT_CONTROL_DERIVATION_SOURCE_FROZEN_NATIVE_UNINVOKED",
 fixed_parent:{commit:C.parent,tree:C.parent_tree},executed_baseline:C.baseline,
 current:{wrapper:D.wrapper.pin,outer_plan:I.outer.pin,workflow:I.current_workflow.pin,packer:D.packer.pin,restore:D.transport.pin,assembler:D.assembler.pin,diagnostic:D.diagnostic.pin},
 function_API:{count:65,whole_unchanged:65-changed.length,changed,headers_unchanged:true,groups:functions},
 workflow_python_blocks:{baseline:oldBlocks,current:newBlocks,span_convention:"Exact indented Python body excluding the trailing LF before the PY delimiter; zero-based UTF-16 offsets.",changes:I.workflow_inverse.pin},
 pinned_runtime_descriptor_contract:B.pinned_runtime_descriptor_contract,
 first_attempt_contract:I.call.pin,source_contract:I.source_contract.pin,
 complete_source_API:R.source_api.pin,complete_public_types:publicTypes,current_required_dependency_closure:R.required105.pin,
 historical_source_dependencies:R.source_dependencies.pin,historical_source_obligation_resolution:R.input_bindings.json.historical_obligation_resolution,
 selected_input_validator:C.current_validator,mandatory_adjacent_historical_validators:R.input_bindings.json.mandatory_adjacent_providers,
 input_helper_control_review:I.input_control_peer.pin,input_helper_contract:I.helper_contract.pin,
 gate:B.gate,resources:I.outer.json.limits,runtime_artifact:I.outer.json.runtime_artifact,
 runtime_consumer_count:107,runtime_consumer_bindings:I.runtime.pin,direct_source_aliases:I.aliases,
 original_source_audit_reused:R.root_graft_audit.pin,full105_records_exact:true,uncreated_parent_packed_whole:{...C.input_archive,fetch_forbidden:true},
 actual_native_result:null,source_proof_changes:0,opaque_body_reads:0,original_requests:0,LOCAL_remote_gets:0,compiler:0,replay:0,ref_mutations:0,
 log_custody:I.call.json.original_state
 };
}
