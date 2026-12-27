function bindCanonicalRepairMetadata(S0,D,root,H){
 const S=JSON.parse(JSON.stringify(S0)),C=S.config,c=S.counts,clone=x=>JSON.parse(JSON.stringify(x));
 const rename=s=>S.renames.reduce((v,[a,b])=>v.split(a).join(b),s);
 const pin=p=>S.raws[p]?.pin||S.aliases[p];
 const putRaw=(p,raw,origin="NEW_CURRENT_METADATA")=>{delete S.aliases[p];S.raws[p]={raw,pin:H.pinText(raw),origin};};
 const put=(p,v)=>putRaw(p,JSON.stringify(v,null,2)+"\n");
 const desc=p=>({path:p,bytes:pin(p).bytes,sha256:pin(p).sha256});
 function mapped(x,key=""){
  if(typeof x==="string"){
   if(x===D["plan.json"].value.compile_preparation_commit)return C.source_commit;
   if(x===D["plan.json"].value.Root_source_API_commit)return C.Root_source_API_commit;
   for(const[p,row]of Object.entries(D)){const n=pin(p);if(n){if(x===row.pin.sha256)return n.sha256;if(x===row.pin.git_blob)return n.git_blob;}}
   return rename(x);
  }
  if(Array.isArray(x))return x.map(v=>mapped(v));
  if(x&&typeof x==="object"){
   const y={};for(const[k,v]of Object.entries(x))y[k]=mapped(v,k);
   if("source_bytes"in y&&x.source_bytes===D["plan.json"].value.source_bytes)y.source_bytes=C.source.bytes;
   for(const[p,row]of Object.entries(D)){const n=pin(p);if(n&&x.sha256===row.pin.sha256){if("bytes"in y)y.bytes=n.bytes;if("git_blob"in y)y.git_blob=n.git_blob;}}
   return y;
  }return x;
 }
 const currentDonor={commit:C.donor_commit,prefix:C.donor_package,source_manifest:D["source_manifest.json"].pin,
   Root_operations_review_commit:C.donor_root_review,accepted_operations_checks_adopted:998,
   target_proof_accepted:false,actual_failed_original:C.old_failed_original,old_validator_replays:0,old_proof_replays:0};
 S.current_donor=currentDonor;
 const transport=mapped(D["checkout_transport_contract.json"].value);
 Object.assign(transport,{original_reviewed_source_commit:C.source_commit,source_bytes:C.source.bytes,source_sha256:C.source.sha256,
   scope:"One materially repaired canonical target compile, same produced object kernel replay, and fresh ordered four-endpoint audit. The fourteen accepted imported pairs are unchanged.",
   donor:{commit:C.donor_commit,requirements:D["requirements.json"].pin,checkout:D["checkout_payload_index.json"].pin,accepted_pair_paths_unchanged:28,tool_paths_unchanged:2},
   checkout:{relative_directory:"checkout_payloads",git_tree:S.checkout_tree,unique_payloads:c.checkout,total_payload_bytes:c.checkout_bytes,
     maximum_payload_bytes:c.checkout_max,index:desc("checkout_payload_index.json")},
   current_records:{paths:c.restore,payloads:c.locators,prospective_compile_protection_entries:c.compile,prospective_official_protection_entries:c.official},
   requirements:{path:"requirements.json",...pin("requirements.json")}});
 put("checkout_transport_contract.json",transport);
 const contracts=mapped(D["acceptance_contracts.json"].value);
 contracts.source_api={required_status:root.value.status,required_subject_commit:C.source_commit,actual_review:desc("compile_source/independent_source_API_review.json"),required_fields:clone(S.source_API_required_fields)};
 contracts.Root_source_api={accepted_commit:C.Root_source_API_commit,actual_review:desc("reference/current_Root_source_API_review.json"),required_fields:clone(S.source_API_required_fields)};
 contracts.source_api_evidence=clone(D["acceptance_contracts.json"].value.source_api_evidence);
 contracts.accepted_residue=clone(D["acceptance_contracts.json"].value.accepted_residue);
 contracts.accepted_native_cnf=clone(D["acceptance_contracts.json"].value.accepted_native_cnf);
 put("acceptance_contracts.json",contracts);
 const binding=mapped(D["dependency_binding.json"].value);
 Object.assign(binding,{source_commit:C.source_commit,source_sha256:C.source.sha256,source_bytes:C.source.bytes,
  source_api_review:desc("compile_source/independent_source_API_review.json"),Root_source_api_review:desc("reference/current_Root_source_API_review.json"),
  Root_source_API_commit:C.Root_source_API_commit,current_Root_API_all_14_imports_FULL:true,
  prior_operations_commit:C.donor_commit,source_material_edit_count:3,actual_declaration_count:21});
 delete binding.historical_source_API_pending_slot_resolved_by_Residue_FULL;
 put("dependency_binding.json",binding);
 const co=mapped(D["compile_source/first_compile_contract.json"].value);
 Object.assign(co,{source_boundary_commit:C.source_commit,source_sha256:C.source.sha256,source_bytes:C.source.bytes,
  source_review_sha256:root.pin.sha256,source_review_status:root.value.status,Root_source_API_commit:C.Root_source_API_commit,
  Root_source_API_review_sha256:root.pin.sha256,source_API_evidence_sha256:pin("compile_source/independent_Lean_API_evidence.json").sha256,
  original_source_attempts:1,current_changed_source_compiles:0,prior_failed_original:C.old_failed_original});
 put("compile_source/first_compile_contract.json",co);
 function patch(p,before,after,expected=1,reason="Current exact dependent binding"){
  if(before===after)return;
  const raw=S.raws[p].raw,positions=[];for(let i=0;(i=raw.indexOf(before,i))>=0;i+=before.length)positions.push(i);
  if(positions.length!==expected)throw Error(p+" substitution count "+positions.length+" expected "+expected);
  let out="",cursor=0;for(const i of positions){out+=raw.slice(cursor,i)+after;cursor=i+before.length;}out+=raw.slice(cursor);
  S.derivations[p].operations.push({before,after,count:positions.length,positions,reason});putRaw(p,out,"EXACT_CURRENT_PROGRAM_DERIVATIVE");
 }
 patch("install_new_source.py",D["compile_source/first_compile_contract.json"].pin.sha256,pin("compile_source/first_compile_contract.json").sha256);
 for(const p of ["owned_decoder/role_projection.json","owned_decoder/binding_contract.json","stdout_export_contract.json","original_intake_contract.json","scope_and_acceptance_contract.json","source_only_boundary.json","metadata/first_attempt_budget.json"]){
  const v=mapped(D[p].value);
  if(v.accepted_donor)v.accepted_donor=clone(currentDonor);
  if(v.reviewed_immediate_template)v.reviewed_immediate_template=clone(currentDonor);
  if(v.reviewed_template)v.reviewed_template=clone(currentDonor);
  if(v.source_API)v.source_API={source_commit:C.source_commit,independent_Root_review:root.pin,API_evidence:pin("compile_source/independent_Lean_API_evidence.json"),old_evidence_adopted_without_replay:true,current_accepted_imports:14,current_pending_imports:0,source_status:"UNCOMPILED"};
  if(v.Root_source_API)v.Root_source_API={commit:C.Root_source_API_commit,record:root.pin,current_resolved_comparisons:88,legacy_46_source_comparisons_adopted:true,old_validator_replays:0};
  if("checkout_bytes"in v)v.checkout_bytes=c.checkout_bytes;
  if("source_unchanged"in v){delete v.source_unchanged;v.accepted_current_source_unchanged=true;v.material_edits_from_failed_source=3;}
  if("no_prior_target_execution"in v){delete v.no_prior_target_execution;v.current_repaired_source_execution_count=0;v.prior_failed_source_execution_count=1;}
  if(p==="metadata/first_attempt_budget.json")v.rationale="Exact current Root source/API resource proposal for the repaired 13283-byte canonical bridge. This fresh material-source attempt preserves the original 120/120/60-second limits and 8GiB cap. The old failed compiler attempt is closed; no profiling, accepted proof, finite predicate or source execution occurred in preparation.";
  if("source_commit"in v)v.source_commit=C.source_commit;
  if("Root_source_API_commit"in v)v.Root_source_API_commit=C.Root_source_API_commit;
  if("donor_operations_commit"in v)v.donor_operations_commit=C.donor_commit;
  if("old_target_attempts"in v)v.old_target_attempts=1;
  if(p==="source_only_boundary.json"){v.prior_failed_original=C.old_failed_original;v.source=C.source;v.actual_declaration_count=21;v.all_21_declaration_headers_unchanged=true;}
  if(p==="original_intake_contract.json")v.prior_original_scope=C.old_failed_original;
  put(p,v);
 }
 const plan=mapped(D["plan.json"].value);
 Object.assign(plan,{package:C.package,branch:C.branch,workflow_path:C.workflow,source_sha256:C.source.sha256,source_git_blob:C.source.git_blob,source_bytes:C.source.bytes,
  compile_preparation_commit:C.source_commit,parent_source_prefix:C.source_prefix,parent_source_files:c.parent_source_files,
  parent_source_inventory_sha256:pin("history/parent_source_inventory.json").sha256,Root_source_API_commit:C.Root_source_API_commit,
  source_api_review_commit:C.Root_source_API_commit,source_api_review_sha256:root.pin.sha256,
  source_preparation_review_sha256:root.pin.sha256,source_Root_API_adoption_sha256:root.pin.sha256,Root_source_api_review_sha256:root.pin.sha256,
  source_API_roles_alias_one_exact_Root_record:true,source_api_evidence_commit:"2afc447ad839002e2111a5cceb61e949bf44ee43",
  source_api_evidence_sha256:pin("compile_source/independent_Lean_API_evidence.json").sha256,
  donor_operations:clone(currentDonor),reviewed_immediate_template:clone(currentDonor),prior_failed_original:C.old_failed_original,
  old_target_attempts:1,prior_target_compile_calls:1,planned_new_target_compiles:1,actual_declaration_count:21,
  all_21_declaration_headers_unchanged:true,material_source_edit_count:3,source_proof_status:"UNCOMPILED",
  prospective_compile_protection_entries:c.compile,prospective_official_protection_entries:c.official,
  checkout_payload_tree:S.checkout_tree,checkout_payload_count:c.checkout,checkout_payload_bytes:c.checkout_bytes,checkout_maximum_payload_bytes:c.checkout_max,
  current_Root_API_all_14_imports_FULL:true});
 delete plan.source_API_snapshot_pending_imports_resolved_by_genuine_Residue_FULL;
 delete plan.new_accepted_dependency;
 plan.accepted_imports_unchanged_from_donor=true;
 for(const row of plan.compile_source_files){const p="compile_source/"+row.path;Object.assign(row,{bytes:pin(p).bytes,sha256:pin(p).sha256,git_blob:pin(p).git_blob});}
 plan.stdout_diagnostic.sha256=pin("print_retained_diagnostics.py").sha256;
 plan.owned_stdout_decoder={path:"owned_decoder/decode_owned_original.js",...pin("owned_decoder/decode_owned_original.js"),function_name:rename(D["plan.json"].value.owned_stdout_decoder.function_name)};
 put("plan.json",plan);
 patch("run_first_compile.py",D["plan.json"].pin.sha256,pin("plan.json").sha256);
 const fields=clone(D["metadata/named_dispatch_fields.json"].value.fields);
 for(const row of fields)row.expected_value=row.field==="plan_sha256"?pin("plan.json").sha256:row.field==="coordinator_sha256"?pin("run_first_compile.py").sha256:row.field==="source_manifest_sha256"?"EXACT_FINAL_SOURCE_MANIFEST_SHA256_FROM_OUTER_REVIEW_REQUEST":plan[row.field];
 if(fields.some(x=>typeof x.expected_value!=="string"))throw Error("Unbound current dispatch field");
 put("metadata/named_dispatch_fields.json",{schema:"p196-canonical-bridge-repair1-named-dispatch-fields-v1",source_path:"run_first_compile.py",source:pin("run_first_compile.py"),field_count:fields.length,fields,actual_dispatch:null});
 const dispatch=mapped(D["activation_dispatch_contract.json"].value);dispatch.named_digest_fields=fields;dispatch.required_independent_status=plan.required_review_status;dispatch.required_compile_status=plan.required_compile_status;dispatch.required_decoder_status=plan.required_decoder_status;
 put("activation_dispatch_contract.json",dispatch);
 S.program_derivation_pending=[];
 return S;
}
