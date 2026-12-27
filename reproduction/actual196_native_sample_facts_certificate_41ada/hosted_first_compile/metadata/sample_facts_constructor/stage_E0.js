function(S,F,H,make) {
 const {clone,need,check,json,rename}=make(S,F,H),C=S.constants,N=S.counts;
 const raw=p=>S.bodies[S.mapping[p]?.git_blob]??F.bodies[S.mapping[p]?.git_blob];
 need(S.completed_stages.at(-1)==="D_FROZEN_CURRENT_COORDINATOR_PLAN_AND_DISPATCH","Current plan precedes field and path requests");
 S.constructor_data_invocations++;
 const prior=JSON.parse(F.bodies[F.mapping["review_request.json"].git_blob]).required_review_fields;
 const fields=JSON.parse(rename(JSON.stringify(prior)));
 delete fields.source_Root_API_adoption_sha256;
 Object.assign(fields,{status:S.plan.required_review_status,compile_status:S.plan.required_compile_status,decoder_status:S.plan.required_decoder_status,
  module:C.module,endpoint_count:2,endpoints:clone(S.endpoints),accepted_dependencies:39,required_dependencies:39,target_closure:40,
  physical_import_paths:78,protected_paths:N.protected_paths,distinct_payloads:N.distinct_payloads,
  prospective_compile_protection_entries:N.compile_protections,prospective_official_protection_entries:N.official_protections,
  checkout_payload_count:N.checkout_payloads,checkout_payload_bytes:N.checkout_bytes,
  source_sha256:S.source_pin.sha256,source_bytes:S.source_pin.bytes,source_git_blob:S.source_pin.git_blob,
  source_api_review_commit:C.source_API_commit,source_api_review_sha256:S.api_pin.sha256,
  source_Root_API_review_sha256:S.Root_API_pin.sha256,planned_fresh_endpoint_count:2});
 for(const key of S.dispatch_keys)fields[key]=S.dispatch_bindings[key];
 need(Object.keys(fields).length===80,"Exactly 80 frozen current peer fields before final manifest binding");
 S.review_fields=fields;
 const programs=["run_first_compile.py","restore_inputs.py","install_new_source.py","require_actual_dependencies.py",
  "compile_source/harness/compile_new_module.py","official/run_same_object.py","print_retained_diagnostics.py","owned_decoder/decode_owned_original.js"];
 const literal=[];
 for(const program of programs){
  const text=raw(program);need(typeof text==="string","Exact current source for literal coverage: "+program);
  const patterns=[/\bpackage\s*\/\s*(['"])([^'"]+)\1/g,/\bread\(package,\s*(['"])([^'"]+)\1/g,/\bPACKAGE\s*\+\s*(['"])\/([^'"]+)\1/g];
  const rows=patterns.flatMap(pattern=>[...text.matchAll(pattern)].map(m=>({program,path:m[2],expression:m[0],offset:m.index}))).sort((a,b)=>a.offset-b.offset);
  for(const row of rows){
   let kind,identity=null;
   if(row.path==="source_manifest.json")kind="RUNTIME_BOUND_SELF_HASH_EXCLUDED";
   else if(["dispatch.json","independent_hosted_review.json"].includes(row.path))kind="ROOT_CANDIDATE_ADDITION";
   else if(row.path==="execution_evidence"||row.path.startsWith("execution_evidence/"))kind="FUTURE_ORIGINAL_EVIDENCE";
   else if(S.mapping[row.path]){kind="CURRENT_PACKAGE_FILE";identity=clone(S.mapping[row.path]);}
   else if(Object.keys(S.mapping).some(x=>x.startsWith(row.path+"/")))kind="CURRENT_PACKAGE_DIRECTORY";
   else kind="UNRESOLVED";
   literal.push({...row,kind,identity});
  }
 }
 const descriptor=[
  ...Object.entries(S.donor_descriptors).map(([name,pin])=>({consumer:"require_actual_dependencies.py",field:"DONOR."+name,path:pin.path,identity:clone(pin)})),
  ...S.fulls.map(pin=>({consumer:"require_actual_dependencies.py",field:"FULLS."+pin.module,path:pin.path,identity:{path:pin.path,mode:"100644",bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob}})),
  {consumer:"require_actual_dependencies.py",field:"SOURCE_API",path:S.api_pin.path,identity:clone(S.api_pin)},
  {consumer:"require_actual_dependencies.py",field:"ROOT_API",path:S.Root_API_pin.path,identity:clone(S.Root_API_pin)}
 ];
 const parent=JSON.parse(raw("history/parent_source_inventory.json")).files;
 S.coverage={schema:"p196-sample-facts-current-consumer-path-coverage-v1",source_only:true,literal_consumers:literal,descriptor_consumers:descriptor,
  compile_source_consumers:S.compile_paths.map(path=>({consumer:"run_first_compile.py",field:"plan.compile_source_files",path:"compile_source/"+path,identity:clone(S.mapping["compile_source/"+path])})),
  external_parent_source_consumers:parent.map(pin=>({consumer:"run_first_compile.py",kind:"FROZEN_EXTERNAL_PARENT_SOURCE_FILE",commit:C.source_commit,path:C.source_prefix+"/"+pin.path,identity:clone(pin),current_history_alias:"history/current_sample_facts_source/"+pin.path})),
  workflow:{path:C.workflow,source_draft:clone(S.workflow_pin),kind:"ROOT_CANDIDATE_ADDITION"},
  source_manifest_self_binding:{kind:"RUNTIME_BOUND_SELF_HASH_EXCLUDED",identity:null,rule:"Root and independent review bind the final immutable manifest; no embedded self-hash."},
  unresolved_paths:literal.filter(x=>x.kind==="UNRESOLVED"),subject_calls:0};
 check("new_current_peer_and_package_consumer_requests_complete",Object.keys(fields).length===80&&S.dispatch_keys.length===27&&literal.length===48&&descriptor.length===8&&parent.length===49&&S.coverage.unresolved_paths.length===0,
  {static_fields:80,dispatch_digests:27,literal_paths:literal.length,descriptor_paths:descriptor.length,parent_paths:parent.length});
 S.completed_stages.push("E0_CURRENT_PEER_FIELDS_AND_PATH_BINDINGS");return S;
}