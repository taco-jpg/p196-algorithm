function buildNN22NilData(input,H,T) {
 const clone=x=>JSON.parse(JSON.stringify(x)),j=x=>JSON.stringify(x,null,2)+"\n",c=input.config,d=input.donor,oldPlan=JSON.parse(d["plan.json"]),files={},raw={};
 const oldD="/workspace/scratch/41adaf5a294f/candidate110_new_negative22/first_compile",D="/workspace/scratch/41adaf5a294f/"+c.runtime_relative;
 const pin=f=>({bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob});
 function alias(path,f){files[path]={path,mode:"100644",...pin(f)};}
 function put(path,text){raw[path]=text;files[path]={path,mode:"100644",...H.pinText(text)};return files[path];}
 const desc=path=>({path,bytes:files[path].bytes,sha256:files[path].sha256});
 for(const f of Object.values(input.donor_files))alias("history/accepted_NN22_first_compile_packet/"+f.path,f);
 for(const path of ["accepted_imports.json","reference/native_cnf_verification.json","reference/native_cnf_canonical_summary.json","reference/current_custody_inventory.json","download_bootstrap_artifacts.py","restore_runtime_portable.py","helpers/download_bootstrap_artifacts.py","helpers/restore_runtime_portable.py","metadata/hash.js","metadata/git_tree.js"])alias(path,input.donor_files[path]);
 put("compile_source/"+c.target.short_name+".lean.txt",input.source.raw);
 put("compile_source/independent_source_API_review.json",input.peer.raw);
 put("reference/current_Root_source_API_review.json",input.root.raw);
 put("reference/current_source_API_request.json",input.request.raw);
 put("reference/current_source_delta.json",input.delta.raw);
 put("reference/prior_closed_compiler_failure.json",input.failure.raw);
 put("reference/prior_failed_compiler_receipt.json",input.failed_receipt.raw);
 put("reference/prior_failed_compiler_log.txt",input.failed_log.raw);
 put("reference/accepted_NN22_operations_peer.json",input.donor_ops_peer);
 put("reference/accepted_NN22_decoder_peer.json",input.donor_decoder_peer);
 const priorSource=input.failure.value.source;
 alias("history/prior_failed_source.lean.txt",priorSource);
 const sourceInv=JSON.parse(d["reference/accepted_source_inventory.json"]);
 sourceInv.source_sha256=c.target.source.sha256;sourceInv.source_bytes=c.target.source.bytes;
 sourceInv.source_review_commit=c.independent_source_API.commit;sourceInv.Root_source_API_commit=c.Root_source_API.commit;
 put("reference/accepted_source_inventory.json",j(sourceInv));
 const inv=JSON.parse(d["compile_source/harness/import_inventory.json"]);
 if("source_sha256" in inv)inv.source_sha256=c.target.source.sha256;
 if("source_bytes" in inv)inv.source_bytes=c.target.source.bytes;
 put("compile_source/harness/import_inventory.json",j(inv));
 const endpoint=JSON.parse(d["compile_source/harness/endpoint_plan.json"]);endpoint.source=c.target.source;
 put("compile_source/harness/endpoint_plan.json",j(endpoint));
 const req=JSON.parse(d["requirements.json"]),oldReq=clone(req),evidence=[
 ["accepted_imports.json","accepted_imports.json"],
 ["accepted_dependencies/accepted_source_inventory.json","reference/accepted_source_inventory.json"],
 ["accepted_dependencies/native_cnf_verification.json","reference/native_cnf_verification.json"],
 ["accepted_dependencies/native_cnf_canonical_summary.json","reference/native_cnf_canonical_summary.json"],
 ["source_api_review.json","compile_source/independent_source_API_review.json"],
 ["source_Root_API_review.json","reference/current_Root_source_API_review.json"],
 ["reviewed_input/"+c.target.short_name+".lean.txt","compile_source/"+c.target.short_name+".lean.txt"],
 ["prior_closed_compiler_failure.json","reference/prior_closed_compiler_failure.json"]
 ];
 const common=oldReq.destinations.filter(r=>!r.path.startsWith(oldD+"/")),contents={};
 for(const r of common)contents[r.content_key]=clone(oldReq.contents[r.content_key]);
 const dest=common.map(clone);
 for(const [destRel,packagePath]of evidence){const f=files[packagePath];if(!f)throw Error("missing current protected body "+packagePath);
  dest.push({path:D+"/"+destRel,sha256:f.sha256,bytes:f.bytes,content_key:f.sha256});
  const existing=oldReq.contents[f.sha256];
  contents[f.sha256]=existing?clone(existing):{kind:"git_blob",repository:c.repository,blob:f.git_blob,bytes:f.bytes,sha256:f.sha256,origin:"EXACT_CURRENT_REVIEWED_NN22_FINAL_NIL_REPAIR1_METADATA",package_path:packagePath};
 }
 req.compile_preparation_commit=c.target.source_commit;req.destinations=dest;req.contents=contents;
 req.required_paths=dest.length;req.distinct_payloads=Object.keys(contents).length;
 req.required_bytes=dest.reduce((a,x)=>a+x.bytes,0);req.unique_bytes=Object.values(contents).reduce((a,x)=>a+x.bytes,0);
 req.new_runtime_destination=D+"/hosted_runtime";req.replaced_target_specific_evidence_count=7;
 req.prior_failed_attempt_protected=true;req.material_changed_source_repair=true;
 put("requirements.json",j(req));
 const fixture=JSON.parse(d["compile_source/harness/execution_inputs.json"]);
 fixture.source_sha256=c.target.source.sha256;fixture.source_bytes=c.target.source.bytes;
 fixture.import_inventory_sha256=files["compile_source/harness/import_inventory.json"].sha256;fixture.requirements_sha256=files["requirements.json"].sha256;
 fixture.protected_files=dest.map(({path,sha256,bytes})=>({path,sha256,bytes}));
 put("compile_source/harness/execution_inputs.json",j(fixture));
 const entries=Object.values(contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 for(const e of entries)alias("checkout_payloads/"+e.sha256,e);
 const checkoutTree=T(entries.map(e=>({path:e.sha256,mode:"100644",git_blob:e.git_blob})),H).tree;
 const index=JSON.parse(d["checkout_payload_index.json"]);
 index.entries=entries;index.entry_count=entries.length;index.git_tree=checkoutTree;
 index.total_payload_bytes=entries.reduce((a,x)=>a+x.bytes,0);index.maximum_payload_bytes=Math.max(...entries.map(x=>x.bytes));
 index.direct_content_rows=entries.length;index.direct_content_bytes=index.total_payload_bytes;
 index.origin_requirements=desc("requirements.json");index.requirements_sha256=files["requirements.json"].sha256;
 put("checkout_payload_index.json",j(index));
 const transport=JSON.parse(d["checkout_transport_contract.json"]);
 transport.source_bytes=c.target.source.bytes;transport.source_sha256=c.target.source.sha256;transport.original_reviewed_source_commit=c.target.source_commit;
 transport.scope="Changed-source final nil-branch repair: one strict compile followed by same-object kernel and fresh three-endpoint audit, without replaying accepted dependencies.";
 transport.checkout={relative_directory:"checkout_payloads",git_tree:checkoutTree,unique_payloads:entries.length,total_payload_bytes:index.total_payload_bytes,maximum_payload_bytes:index.maximum_payload_bytes,index:desc("checkout_payload_index.json")};
 transport.current_records={paths:req.required_paths,payloads:req.distinct_payloads,prospective_compile_protection_entries:req.required_paths+1,prospective_official_protection_entries:req.required_paths+23};
 transport.requirements={path:"requirements.json",...pin(files["requirements.json"])};transport.prior_closed_attempt=c.prior_failed_attempt;
 put("checkout_transport_contract.json",j(transport));
 const peer=input.peer.value,root=input.root.value,fail=input.failure.value,contracts=JSON.parse(d["acceptance_contracts.json"]);
 const selected=(o,keys)=>Object.fromEntries(keys.map(k=>{if(!Object.prototype.hasOwnProperty.call(o,k))throw Error("missing current selector "+k);return[k,clone(o[k])];}));
 contracts.source_api={required_status:peer.status,required_subject_commit:c.target.source_commit,actual_review:desc("compile_source/independent_source_API_review.json"),required_fields:selected(peer,["status","source_commit","module","namespace","source","source_bytes","source_sha256","source_git_blob","endpoints","endpoint_count","direct_imports","accepted_imports","total_closure","exact_delta_forward","exact_delta_inverse","changed_proofs","changed_data_rows","added_imports","unchanged_public_statements","unchanged_other_proof_bytes","unchanged_physical_rows","unchanged_bounded_data","unchanged_audit_order","no_new_assumptions","unjustified_axioms","explicit_sorry_or_admit","compiler_calls","compile_status","compiled","full_kernel_acceptance","execution_authorized","actual_compile","actual_object"])};
 contracts.Root_source_api={accepted_commit:c.Root_source_API.commit,actual_review:desc("reference/current_Root_source_API_review.json"),required_fields:clone(root)};
 contracts.source_inventory=desc("reference/accepted_source_inventory.json");
 contracts.closed_failed_attempt={commit:c.prior_failed_attempt.verification_commit,record:desc("reference/prior_closed_compiler_failure.json"),required_fields:selected(fail,["schema","status","actual","compiler_returncode","compile_helper_invocations","official_helper_invocations","protected_paths","protected_unchanged","accepted_endpoints","full_acceptance","original_requests","decoder_invocations","archive_requests","original_scope_closed","decoder_scope_closed","P196"]),failed_source:{bytes:priorSource.bytes,sha256:priorSource.sha256,git_blob:priorSource.git_blob},new_source:c.target.source,prior_receipt:desc("reference/prior_failed_compiler_receipt.json"),prior_log:desc("reference/prior_failed_compiler_log.txt")};
 put("acceptance_contracts.json",j(contracts));
 const binding=JSON.parse(d["dependency_binding.json"]);
 Object.assign(binding,{source_commit:c.target.source_commit,source_sha256:c.target.source.sha256,source_bytes:c.target.source.bytes,source_api_review:desc("compile_source/independent_source_API_review.json"),Root_source_api_review:desc("reference/current_Root_source_API_review.json"),Root_source_API_commit:c.Root_source_API.commit,protected_paths:req.required_paths,distinct_payloads:req.distinct_payloads,original_source_inventory_sha256:files["reference/accepted_source_inventory.json"].sha256,runtime_inventory_sha256:files["compile_source/harness/import_inventory.json"].sha256,closed_failed_attempt:contracts.closed_failed_attempt});
 put("dependency_binding.json",j(binding));
 const parentInventory={schema:"p196-NN22-final-nil-repair1-parent-source-inventory-v1",commit:c.target.source_commit,prefix:c.target.source_prefix,files:clone(input.source_inventory_rows),file_count:input.source_inventory_rows.length,source_only:true,source_proofs_replayed:0};
 put("history/parent_source_inventory.json",j(parentInventory));
 const shape=JSON.parse(d["expected_official_protection_shape.json"]);
 function rename(value){if(typeof value==="string")return value.split(oldD).join(D).split(c.donor.prefix).join(c.new_prefix).split("/tmp/p196_candidate110_new_negative22_first_compile_staging").join(c.staging);if(Array.isArray(value))return value.map(rename);if(value&&typeof value==="object")return Object.fromEntries(Object.entries(value).map(([k,v])=>[k,rename(v)]));return value;}
 const officialShape=rename(shape);officialShape.original_fixed_files=clone(fixture.protected_files);officialShape.original_fixed_count=req.required_paths;officialShape.expected_complete_count=req.required_paths+officialShape.newly_bound_paths.length;
 put("expected_official_protection_shape.json",j(officialShape));
 const budget={schema:"p196-NN22-final-nil-repair1-bounded-proof-stage-budget-v1",status:"SOURCE_ONLY_UNMEASURED_REPAIRED_SOURCE",compiler_seconds:600,kernel_seconds:180,fresh_imported_axiom_seconds:180,total_scheduled_proof_stage_seconds:960,maximum_per_attempt_seconds:1200,compiler_outer_seconds:660,official_outer_seconds:420,virtual_memory_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,unchanged_from_accepted_failed_source_attempt:true,prior_actual_compiler_seconds:fail.compiler_seconds,prior_actual_max_rss_kib:fail.max_rss_kib,prior_failure_was_ordinary_elaboration_error:true,source_changes:"Only two accepted edits discharge the final empty-list membership branch. Physical data, 601 edge reductions, 146 propagation statements and bounded-prefix data are unchanged.",resource_success_claimed:false,profiling_calls:0,source_or_physics_replays:0,planned_new_target_compiles:1,planned_same_object_kernel_replays:1,planned_fresh_imported_axiom_audits:1,planned_fresh_endpoint_count:3};
 put("metadata/first_attempt_budget.json",j(budget));put("metadata/current_configuration.json",j(c));
 const counts={accepted_dependencies:13,target_closure:14,protected_paths:req.required_paths,distinct_payloads:req.distinct_payloads,compile_protections:req.required_paths+1,official_protections:officialShape.expected_complete_count,checkout_count:entries.length,checkout_bytes:index.total_payload_bytes,checkout_maximum:index.maximum_payload_bytes,checkout_tree:checkoutTree,parent_source_files:parentInventory.file_count};
 return {files,raw,counts,requirements:req,fixture,index,transport,source_inventory:sourceInv,inventory:inv,endpoint,contracts,binding,parent_inventory:parentInventory,official_shape:officialShape,evidence,budget,program_derivations:[],config:c};
}
return {buildNN22NilData};