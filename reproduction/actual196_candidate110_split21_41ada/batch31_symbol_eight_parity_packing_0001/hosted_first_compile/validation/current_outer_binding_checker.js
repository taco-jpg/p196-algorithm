return function inspectOuter(s,H) {
 const f=s.files,p=s.plan,c=s.cfg,rows=[];
 const C=x=>JSON.stringify(x&&typeof x==="object"?Array.isArray(x)?x.map(v=>JSON.parse(C(v))):Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(C(x[k]))])):x===undefined?{undefined:true}:x);
 const compact=x=>{const t=C(x);return t.length>400?{serialized:H.pinText(t)}:x;};
 const eq=(id,a,b)=>rows.push({id,pass:C(a)===C(b),actual:compact(a),expected:compact(b)});
 const desc=path=>({path,...f[path].pin});
 try {
 const manifest=JSON.parse(f["source_manifest.json"].raw),op=JSON.parse(f["review_request.json"].raw),dec=JSON.parse(f["owned_decoder/review_request.json"].raw);
 eq("manifest_schema",manifest.schema,"p196-hosted-rolling-pair-residue-memory-0001-source-manifest-v1");
 eq("manifest_scope",[manifest.module,manifest.source_commit,manifest.parent_source_prefix,manifest.parent_source_files],[c.module,c.source_commit,c.source_prefix,8]);
 const excluded=["source_manifest.json","review_request.json","owned_decoder/review_request.json"];
 eq("manifest_exclusions",manifest.excluded_self_and_outer_requests,excluded);
 eq("manifest_complete_paths",manifest.files.map(x=>x.path).sort(),Object.keys(f).filter(x=>!excluded.includes(x)).sort());
 eq("manifest_file_count",manifest.file_count,manifest.files.length);
 for(const row of manifest.files)eq("manifest_file/"+row.path,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},f[row.path].pin);
 for(const [label,req]of [["operations",op],["decoder",dec]]){
  eq(label+"_source",req.source,c.source);eq(label+"_module",req.module,c.module);eq(label+"_source_commit",req.source_commit,c.source_commit);
  eq(label+"_manifest",req.source_manifest,desc("source_manifest.json"));eq(label+"_plan",req.plan,desc("plan.json"));eq(label+"_coordinator",req.coordinator,desc("run_first_compile.py"));
  eq(label+"_field_count",req.required_review_fields_count,Object.keys(req.required_review_fields).length);
  eq(label+"_required_status",req.required_status,req.required_review_fields.status);
  eq(label+"_required_manifest_SHA",req.required_review_fields.source_manifest_sha256,f["source_manifest.json"].pin.sha256);
  eq(label+"_required_plan_SHA",req.required_review_fields.plan_sha256,f["plan.json"].pin.sha256);
  eq(label+"_API",req.source_API,desc("compile_source/independent_source_API_review.json"));eq(label+"_Root_API",req.Root_source_API,desc("reference/current_Root_source_API_review.json"));
  eq(label+"_actual_null",[req.actual_source_commit,req.actual_run_id,req.actual_job_id,req.actual_object],[null,null,null,null]);
  eq(label+"_source_only",[req.source_only,req.execution_authorized,req.current_source_status],[true,false,"UNCOMPILED"]);
  eq(label+"_author_summary",req.author_checks,desc("validation/current_resolved_summary.json"));
 }
 const r=op.required_review_fields;
 const expected={status:p.required_review_status,compile_status:p.required_compile_status,decoder_status:p.required_decoder_status,module:c.module,namespace:c.namespace,module_count:1,endpoint_count:10,endpoints:c.endpoints,accepted_dependencies:14,required_dependencies:14,pending_full_dependencies:0,target_closure:15,physical_import_paths:28,protected_paths:38,distinct_payloads:38,prospective_compile_protection_entries:39,prospective_official_protection_entries:61,source_sha256:c.source.sha256,source_bytes:8116,source_git_blob:c.source.git_blob,checkout_payload_count:23,checkout_payload_bytes:1643229,checkout_maximum_payload_bytes:800836,checkout_payload_tree:s.counts.checkout_payload_tree,parent_source_files:8,parent_source_inventory_commit:c.source_commit,parent_source_inventory_prefix:c.source_prefix,planned_fresh_endpoint_count:10,target_axiom_print_commands:10,source_api_review_commit:c.source_commit,Root_source_API_commit:c.source_commit,current_Root_source_API_schema:c.Root_source_API.schema,current_Root_source_API_status:c.Root_source_API.status,current_independent_source_API_schema:c.source_API.schema,current_independent_source_API_status:c.source_API.status,source_manifest_sha256:f["source_manifest.json"].pin.sha256,coordinator_sha256:f["run_first_compile.py"].pin.sha256,parity_FULL_commit:c.parity_FULL.commit,parity_FULL_review_sha256:c.parity_FULL.record.sha256,parity_dependency_source_sha256:c.parity_source.sha256,parity_dependency_object_sha256:c.parity_object.sha256,parity_dependency_source_bytes:4595,parity_dependency_object_bytes:328512,operative_import_source_object_paths:28,requirements_status:s.inputs.requirements.status,decoder_function_name:JSON.parse(f["owned_decoder/binding_contract.json"].raw).function_name,compiler_timeout_seconds:120,same_object_kernel_timeout_seconds:120,fresh_imported_axiom_timeout_seconds:60,warning_as_error:true,lean_threads:1,stack_kib:262144,address_space_limit_bytes:8589934592};
 for(const [k,v]of Object.entries(expected))eq("required_operations/"+k,r[k],v);
 for(const [k,path]of Object.entries(s.plan_field_files))eq("required_operations_digest/"+k,r[k],f[path].pin.sha256);
 const d=dec.required_review_fields;
 for(const [prefix,path]of [["decoder","owned_decoder/decode_owned_original.js"],["producer","print_retained_diagnostics.py"]])for(const k of ["sha256","git_blob","bytes"])eq("required_decoder/"+prefix+"_"+k,d[prefix+"_"+k],f[path].pin[k]);
 for(const [key,path]of Object.entries({contract_sha256:"owned_decoder/binding_contract.json",stdout_export_contract_sha256:"stdout_export_contract.json",original_intake_contract_sha256:"original_intake_contract.json",role_projection_sha256:"owned_decoder/role_projection.json"}))eq("required_decoder_digest/"+key,d[key],f[path].pin.sha256);
 eq("decoder_required_current_scope",[d.status,d.module,d.source_sha256,d.source_bytes,d.endpoint_count,d.accepted_dependencies,d.target_closure,d.accepted_donor_operations_commit],[p.required_decoder_status,c.module,c.source.sha256,8116,10,14,15,c.donor.commit]);
 eq("decoder_required_endpoints",d.ordered_endpoints,c.endpoints);eq("decoder_genuine_FULL",[d.parity_FULL_commit,d.parity_FULL_review_sha256],[c.parity_FULL.commit,c.parity_FULL.record.sha256]);
 eq("operations_review_scope_ten",op.review_scope.some(x=>x.includes("ten ordered endpoints")),true);
 eq("decoder_review_scope_ten",dec.review_scope.some(x=>x.includes("ten endpoint")),true);
 eq("decoder_review_scope_current_donor",dec.review_scope[0].includes("Parity4595 operations 08a9ba3c"),true);
 eq("unchanged_target_source",f["compile_source/"+c.name+".lean.txt"].pin,c.source);
 }catch(error){rows.push({id:"outer_checker_exception",pass:false,error:String(error)});}
 return {schema:"p196.packing8116.outer_source_binding_checks.v1",checks:rows,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,retained_prior_author_checks:755,old_checks_replayed:0,subject_calls:0};
};