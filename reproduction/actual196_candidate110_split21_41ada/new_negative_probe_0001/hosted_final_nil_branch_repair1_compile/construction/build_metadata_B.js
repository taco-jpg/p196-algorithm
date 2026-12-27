function buildNN22NilMetadataB(state, donor, H) {
 const s=JSON.parse(JSON.stringify(state)),c=s.config,f=s.files;
 const j=x=>JSON.stringify(x,null,2)+"\n";
 function put(path,raw){s.raw[path]=raw;f[path]={path,mode:"100644",...H.pinText(raw)};return f[path];}
 function desc(path){const p=f[path];return {path,bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob};}
 const oldPlan=JSON.parse(donor["plan.json"]);
 function rename(x){
  if(typeof x==="string")return x.split(c.donor.prefix).join(c.new_prefix).split(oldPlan.parent_source_prefix).join(c.target.source_prefix)
    .split("candidate110_new_negative22/first_compile").join(c.runtime_relative)
    .split("/tmp/p196_candidate110_new_negative22_first_compile_staging").join(c.staging)
    .split("candidate110-new-negative22-first-compile").join("candidate110-new-negative22-final-nil-branch-repair1-compile")
    .split(oldPlan.stdout_diagnostic.schema).join(c.protocol);
  if(Array.isArray(x))return x.map(rename);
  if(x&&typeof x==="object")return Object.fromEntries(Object.entries(x).map(([k,v])=>[k,rename(v)]));
  return x;
 }
 const contract=rename(JSON.parse(donor["compile_source/first_compile_contract.json"]));
 Object.assign(contract,{
  source_boundary_commit:c.target.source_commit,source_sha256:c.target.source.sha256,source_bytes:c.target.source.bytes,
  source_review_sha256:c.independent_source_API.record.sha256,source_review_status:s.contracts.source_api.required_status,
  harness_sha256:f["compile_source/harness/compile_new_module.py"].sha256,execution_inputs_sha256:f["compile_source/harness/execution_inputs.json"].sha256,
  inventory_sha256:f["compile_source/harness/import_inventory.json"].sha256,endpoint_plan_sha256:f["compile_source/harness/endpoint_plan.json"].sha256,
  requirements_sha256:f["requirements.json"].sha256,protected_paths:s.counts.protected_paths,
  prospective_compile_protection_entries:s.counts.compile_protections,prospective_official_protection_entries:s.counts.official_protections,
  Root_source_API_commit:c.Root_source_API.commit,Root_source_API_review_sha256:c.Root_source_API.record.sha256,
  prior_closed_failure:c.prior_failed_attempt,current_source_target_compilations:0,
  repair_scope:"Exactly the accepted final empty-list branch repair; the prior failed source and its original/decoder allowances remain permanently closed.",
  actual_compile:null,actual_object:null
 });
 s.compile_contract=contract;put("compile_source/first_compile_contract.json",j(contract));
 const producer=desc("print_retained_diagnostics.py"),decoder=desc("owned_decoder/decode_owned_original.js");
 const projection=rename(JSON.parse(donor["owned_decoder/role_projection.json"]));
 Object.assign(projection,{protocol:c.protocol,producer,decoder,current_donor_commit:c.donor.commit,current_algorithm_unchanged:true});
 s.role_projection=projection;put("owned_decoder/role_projection.json",j(projection));
 const dc=rename(JSON.parse(donor["owned_decoder/binding_contract.json"])),ancestor=dc.accepted_donor;
 Object.assign(dc,{function_name:c.decoder_function,decoder,producer,protocol:c.protocol,
  scope:{...dc.scope,source:c.target.source},
  accepted_donor:{commit:c.donor.commit,source:H.pinText(donor["owned_decoder/decode_owned_original.js"]),source_review:desc("reference/accepted_NN22_decoder_peer.json"),source_review_commit:c.donor.independent_review_commit,operations_review:desc("reference/accepted_NN22_operations_peer.json"),readback_commit:c.donor.readback_commit,accepted_checks_replayed:0,earlier_provenance:ancestor},
  branch:c.branch,workflow_path:c.workflow_path,package:c.new_prefix,runtime:"/workspace/scratch/41adaf5a294f/"+c.runtime_relative,staging:c.staging,
  prior_failed_scope:c.prior_failed_attempt,material_source_repair_commit:c.target.source_commit,
  current_role_projection:desc("owned_decoder/role_projection.json"),current_dependency_guard_sha256:f["require_actual_dependencies.py"].sha256
 });
 s.decoder_contract=dc;put("owned_decoder/binding_contract.json",j(dc));
 const out=rename(JSON.parse(donor["stdout_export_contract.json"]));
 Object.assign(out,{protocol:c.protocol,producer,source:c.target.source,current_source_commit:c.target.source_commit,prior_failed_scope:c.prior_failed_attempt});
 s.stdout_contract=out;put("stdout_export_contract.json",j(out));
 const intake=rename(JSON.parse(donor["original_intake_contract.json"]));
 Object.assign(intake,{decoder,producer,protocol:c.protocol,branch:c.branch,workflow_path:c.workflow_path,source:c.target.source,
  source_commit:c.target.source_commit,prior_failed_scope:c.prior_failed_attempt,prior_allowances_reopened:false,
  fixed_role_projection:desc("owned_decoder/role_projection.json")});
 s.intake_contract=intake;put("original_intake_contract.json",j(intake));
 const scope=rename(JSON.parse(donor["scope_and_acceptance_contract.json"]));
 Object.assign(scope,{source:c.target.source,source_commit:c.target.source_commit,source_API:c.independent_source_API,Root_source_API:c.Root_source_API,
  restored_paths:s.counts.protected_paths,payload_locators:s.counts.distinct_payloads,compile_protections:s.counts.compile_protections,official_protections:s.counts.official_protections,
  known_source_correction:"Two accepted edits handle the final impossible empty-list membership branch. All physical data and public statements remain unchanged.",
  no_prior_target_execution:false,current_source_has_no_prior_execution:true,prior_failed_scope:c.prior_failed_attempt,
  source_unchanged_from_current_accepted_API:true,resource_bounds_unchanged_from_failed_attempt:true,
  mathematical_scope:"The current corrected source checks 601 physical edges and derives 22 finite negative-word rejections under the same supplied Closed and Safe DFA. Its bounded-prefix endpoint covers only eight explicit 64-step prefixes. It constructs no closed seed-accepting invariant, authenticates no native execution, proves no unbounded orbit property and does not resolve P196."
 });
 s.scope=scope;put("scope_and_acceptance_contract.json",j(scope));
 const boundary=rename(JSON.parse(donor["source_only_boundary.json"]));
 Object.assign(boundary,{schema:"p196.new_negative22.final_nil_repair1.source_only_boundary.v1",source:c.target,source_API:c.independent_source_API,Root_source_API:c.Root_source_API,
  restoration_paths:s.counts.protected_paths,payload_locators:s.counts.distinct_payloads,prospective_compile_protections:s.counts.compile_protections,prospective_official_protections:s.counts.official_protections,
  checkout_payloads:s.counts.checkout_count,checkout_bytes:s.counts.checkout_bytes,checkout_maximum_payload_bytes:s.counts.checkout_maximum,
  source_unchanged_from_current_accepted_API:true,source_unchanged:false,material_source_change_from_closed_attempt:true,
  current_source_workload_unmeasured:true,prior_failed_scope:c.prior_failed_attempt,old_allowances_reopened:false,
  immediate_donor_operations_commit:c.donor.commit,old_accepted_source_checks_replayed:0
 });
 s.boundary=boundary;put("source_only_boundary.json",j(boundary));
 return s;
}
return {buildNN22NilMetadataB};
