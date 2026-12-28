function buildUpperTailNativeAPI(input,texts){
 const G=eval(load("RootGitObjectIntegrityUtilitiesSource"));const J=x=>JSON.stringify(x,null,2)+"\n";
 const get=p=>{const t=texts[p.git_blob];if(typeof t!=="string"||G.textPin(t).git_blob!==p.git_blob)throw Error("input "+p.git_blob);return t;},parse=p=>JSON.parse(get(p));
 const C=parse(input.config),A=parse(C.admission),D=parse(C.source_descriptor),old=parse(input.old_api);
 function definitions(s){
  const starts=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];
  return starts.map((m,i)=>{
   const start=m.index,end=i+1<starts.length?starts[i+1].index:s.length;
   let quote=null,escaped=false,depth=0,headerEnd=-1;
   for(let j=start;j<end;j++){const c=s[j];if(quote){if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c===quote)quote=null;continue;}if(c==="'"||c==='"'){quote=c;continue;}if("([{".includes(c))depth++;if(")]}".includes(c))depth--;if(c===":"&&depth===0){headerEnd=j+1;break;}}
   if(headerEnd<start||headerEnd>end)throw Error("signature "+m[1]);
   const text=s.slice(start,end),header=s.slice(start,headerEnd);
   return{name:m[1],start_utf16:start,end_utf16:end,header_end_utf16:headerEnd,header,text,pin:G.textPin(text),header_pin:G.textPin(header)};
  });
 }
 const nested=[];let whole=0,total=0;
 const groups=old.function_API.groups.map(g=>{
  const oldpin=g.current_source,newpin=g.file==="wrapper"?input.current.wrapper:oldpin;
  const before=get(oldpin),after=get(newpin),bdefs=definitions(before),adefs=definitions(after);
  if(bdefs.length!==g.definition_count||adefs.length!==g.definition_count)throw Error("declaration count "+g.file);
  const defs=bdefs.map((b,i)=>{const a=adefs[i];if(b.name!==a.name||b.header!==a.header)throw Error("header change "+g.file+"."+b.name);if(b.text===a.text)whole++;total++;return{name:b.name,baseline:b,current:a,whole_bytes_unchanged:b.text===a.text,header_unchanged:true};});
  for(const m of after.matchAll(/^([ \t]+)def ([A-Za-z_]\w*)\([^\n]*$/gm)){
   const owner=adefs.find(x=>x.start_utf16<m.index&&m.index<x.end_utf16);if(!owner)throw Error("nested owner");
   const line=m[0],colon=line.indexOf(":");if(colon<0)throw Error("nested signature");
   const header=line.slice(0,colon+1),start=m.index;
   nested.push({file:g.file,name:m[2],owner:owner.name,start_utf16:start,header_end_utf16:start+header.length,header,header_pin:G.textPin(header),enclosing_definition:owner.pin,body_bound_by_complete_owner:true});
  }
  return{file:g.file,baseline_source:oldpin,current_source:newpin,definition_count:defs.length,definitions:defs,entrypoint_rule:"All module entrypoint bytes are included in the final complete top-level definition slice; full file inverses also bind prelude and postlude."};
 });
 function blocks(s){const out=[];for(const m of s.matchAll(/^([ \t]*)python3 - <<'PY'\n([\s\S]*?)^\1PY[ \t]*$/gm)){const captured=m[2],text=captured.endsWith("\n")?captured.slice(0,-1):captured,start=m.index+m[0].indexOf(captured),dedented=text.split("\n").map(l=>l.startsWith(m[1])?l.slice(m[1].length):l).join("\n");out.push({start_utf16:start,end_utf16:start+text.length,text,pin:G.textPin(text),dedented_text:dedented,dedented_pin:G.textPin(dedented)});}return out;}
 const beforeBlocks=blocks(get(C.baseline.controls.workflow)),afterBlocks=blocks(get(input.current.workflow));
 if(beforeBlocks.length!==3||afterBlocks.length!==3)throw Error("three workflow blocks");
 return J({
  schema:"p196.e8.upper-tail-ten-sixth625-native01.complete-control-api.v1",status:"SOURCE_CONTROL_API_CLOSED_UNEXECUTED",coordinate_system:"UTF16 zero-based half-open. Headers end immediately after their signature colon; full definition text extends to the next top-level definition or EOF.",
  fixed_parent:C.fixed_parent,executed_baseline:C.baseline,current:input.current,
  function_API:{count:total,whole_unchanged:whole,changed:total-whole,headers_unchanged:true,groups},
  nested_definitions:{count:nested.length,definitions:nested,all_bodies_bound_by_complete_owners:true},
  workflow_python_blocks:{baseline:beforeBlocks,current:afterBlocks,changes:beforeBlocks.map((b,i)=>({index:i,whole_bytes_unchanged:b.text===afterBlocks[i].text,change_scope:"Exact workflow identity substitutions recorded by the full source inverse; all program logic retained."}))},
  pinned_runtime_descriptor_contract:{outer:input.current.outer,call:input.current.call_contract,input_helper:input.current.helper_contract},
  source_contract:input.current.source_contract,complete_source_API:C.source_api,complete_source_dependencies:C.source_dependencies,source_packet:C.source_packet,source_genuine:C.source_genuine,
  complete_public_types:D.targets[0].intended_types,current_required_dependency_closure:C.required105,required_dependency_count:105,logical_count_including_target:106,
  actual_source_admission:C.admission,actual_source_freeze:A.actual_freeze,selected_input_validator:C.selected_validator,mandatory_adjacent_historical_validators:C.mandatory_histories,matching_transport:C.matching_transport,
  gate:C.baseline.controls.gate,utility:C.baseline.controls.utility,resources:C.limits,runtime_artifact:parse(input.current.outer).runtime_artifact,
  runtime_consumer_count:parse(input.current.runtime).entries.length,runtime_consumer_bindings:input.current.runtime,
  direct_source_aliases:parse(input.current.runtime).entries.filter(e=>e.kind==="ordinary_frozen_receipt_fresh_alias"||e.kind==="existing_opaque_bundle_fresh_alias"),
  original_source_audit_reused:A.complete_original_graft.audit,original_source_graft:A.complete_original_graft,full105_records_exact:true,
  first_attempt_contract:parse(input.current.call_contract).first_attempt_guards,original_custody:parse(input.current.call_contract).original_state,
  imported_audit:{kind:"IMPORT_AND_PRINT_AXIOMS",full_type_print:false,exact_types_bound_by:"Frozen source, complete source API, and prospective strict Lean compilation"},
  diagnostic_qualification:"The unchanged diagnostic retains its historical carry624 display prefix. It is failure-display only, returns no acceptance, and any refusal leaves complete original archives and strict gate authoritative.",
  binding_correction:C.binding_correction,actual_native_result:null,source_proof_changes:0,opaque_body_reads:0,original_requests:0,LOCAL_remote_gets:0,compiler:0,replay:0,ref_mutations:0
 });
}
