function finalizeStructural32PreflightRepair1(I,H){
  "use strict";
  const clone=x=>JSON.parse(JSON.stringify(x)),jraw=x=>JSON.stringify(x,null,2)+"\n",old=I.raws,texts=clone(I.core.texts),aliases=[];
  const oldManifest=JSON.parse(old["source_manifest.json"]),oldQ=JSON.parse(old["review_request.json"]),oldD=JSON.parse(old["owned_decoder/review_request.json"]);
  const oldPins=Object.fromEntries(oldManifest.files.map(x=>[x.path,x]));for(const [p,r]of Object.entries(old))oldPins[p]={path:p,...H.pinText(r)};
  const desc=p=>({path:p,...(texts[p]===undefined?oldPins[p]:H.pinText(texts[p]))});
  const addAlias=(path,pin)=>aliases.push({...pin,path,mode:"100644"});
  for(const d of I.core.deltas)addAlias("history/before_preflight_repair1/"+d.path,d.before);
  for(const p of ["source_manifest.json","review_request.json","owned_decoder/review_request.json"])addAlias("history/before_preflight_repair1/"+p,H.pinText(old[p]));
  for(const [path,pin] of Object.entries(I.custody_aliases))addAlias("history/preflight_failure_52157447028/"+path,pin);
  for(const r of I.prior_review.records)addAlias("history/preflight_failure_52157447028/accepted_source_review/"+r.path,r);
  texts["construction/preflight_repair1.js"]=I.constructor_source;
  texts["construction/finalize_preflight_repair1.js"]=I.finalizer_source;
  texts["validation/check_preflight_repair1_current_bindings.js"]=I.core_checker_source;
  texts["validation/check_preflight_repair1_outer_fields.js"]=I.outer_checker_source;
  texts["validation/preflight_repair1_current_bindings.json"]=I.core_checker_result_raw;
  texts["validation/preflight_repair1_construction_comparisons.json"]=jraw({schema:"p196.structural32.preflight_repair1.construction_comparisons.v1",status:"PASS",checks:I.core.new_checks,pass:I.core.new_checks.length,fail:0,subject_calls:0});
  texts["derivation/preflight_repair1/exact_deltas.json"]=jraw({schema:"p196.structural32.preflight_repair1.exact_source_and_metadata_deltas.v1",donor:I.scope.donor_commit,operations:I.exact_deltas,source_programs_executed:0,exact_inverse_rule:"Each exact_text_patch reverses by swapping remove and insert at the same UTF16 offset; complete UTF8 bytes/SHA256/Git identities bind both sides.",historical_program_derivation:oldQ.exact_derivation});
  texts["derivation/preflight_repair1/metadata_constructor_invocation.json"]=jraw(I.constructor_invocation);
  texts["derivation/preflight_repair1/current_comparison_invocation.json"]=jraw(I.core_checker_invocation);
  texts["derivation/preflight_repair1/input_custody.json"]=jraw({schema:"p196.structural32.preflight_repair1.exact_input_custody.v1",donor_commit:I.scope.donor_commit,donor_prefix:I.scope.donor_prefix,raw_inputs:I.input_pins,prior_review:I.prior_review,complete_failure_custody:I.core.closed_scope.complete_custody,full_input_bundle_duplicated:false,history_aliases_preserve_changed_raws:true});
  texts["history/preflight_repair1_authoring/uninvoked_append_descriptor_draft.js"]=I.constructor_uninvoked_draft;
  texts["history/preflight_repair1_authoring/uninvoked_append_descriptor_correction.json"]=jraw(I.constructor_draft_correction);
  const historicalFields=[
    {file:"plan.json",fields:["donor_operations","reviewed_immediate_template"],meaning:"Retained original Generic16-to-Structural32 source-template lineage. Current immediate operations donor is plan.preflight_repair.donor_operations_commit."},
    {file:"owned_decoder/binding_contract.json",fields:["accepted_donor","reviewed_immediate_template"],meaning:"Retained byte-identical decoder ancestry. Current branch/workflow and prior closed actual scope are the current binding."},
    {file:"source_only_boundary.json",fields:["reviewed_template"],meaning:"Retained original source-template ancestry; current_operations_parent binds the present metadata repair."},
    {file:"metadata/current_construction_config.json",fields:["donor"],meaning:"Original author constructor lineage; current_preflight_repair identifies this immutable metadata derivative."},
    {paths:["construction/assemble_current_metadata.js","construction/assemble_evidence.js","construction/bind_program_templates.js","construction/correct_checkout_index_projection.js","construction/correct_current_coordinator_literals.js","construction/correct_workflow_concurrency.js","construction/derive_additional_FULL_guard.js","construction/prepare_current_inputs.js","validation/"],meaning:"Existing donor author scripts and old comparison reports are retained as uninvoked historical evidence. Only the explicitly named new preflight_repair1 metadata constructor and new delta comparison source were evaluated."}
  ];
  texts["metadata/preflight_repair1_history_classification.json"]=jraw({schema:"p196.structural32.preflight_repair1.history_classification.v1",historical_fields:historicalFields,old_accepted_comparisons_replayed:0,new_current_sources:["construction/preflight_repair1.js","construction/finalize_preflight_repair1.js","validation/check_preflight_repair1_current_bindings.js","validation/check_preflight_repair1_outer_fields.js"],actual_prior_scope:I.core.closed_scope,unchanged_Lean_source:oldManifest.source,source_API:oldManifest.source_API,Root_source_API:oldManifest.Root_source_API,source_proof_status:"UNCOMPILED",P196:"UNRESOLVED"});
  const map=new Map(oldManifest.files.map(r=>[r.path,clone(r)]));
  for(const a of aliases){if(map.has(a.path))throw Error("History path collision "+a.path);map.set(a.path,a);}
  for(const [path,raw]of Object.entries(texts))map.set(path,{path,mode:"100644",...H.pinText(raw)});
  const manifest=clone(oldManifest);
  manifest.status="INERT_STRUCTURAL32_PREFLIGHT_REPAIR1_PENDING_CURRENT_INDEPENDENT_REVIEW";
  manifest.files=[...map.values()].sort((a,b)=>a.path.localeCompare(b.path));manifest.file_count=manifest.files.length;
  manifest.current_scope="STRUCTURAL32_PREFLIGHT_REPAIR1_NOT_ACTIVATED";
  manifest.current_branch=I.scope.new_branch;manifest.current_workflow=I.scope.new_workflow;
  manifest.current_preflight_repair=desc("metadata/preflight_repair1_diagnosis.json");
  manifest.current_delta_comparisons=desc("validation/preflight_repair1_current_bindings.json");
  manifest.historical_descriptor_classification=desc("metadata/preflight_repair1_history_classification.json");
  manifest.prior_accepted_operations=I.prior_review;
  manifest.retained_history="Every donor package path remains present; changed donor bytes and both outer requests are additionally preserved under history/before_preflight_repair1. The closed actual preflight failure and prior 1787 accepted comparisons remain exact, with the omitted parent_inventory.commit check explicitly recorded. No old comparison or proof was replayed.";
  texts["source_manifest.json"]=jraw(manifest);
  const plan=JSON.parse(texts["plan.json"]);
  const currentParent={commit:I.scope.donor_commit,tree:I.donor_tree,prefix:I.scope.donor_prefix,manifest:H.pinText(old["source_manifest.json"]),request:H.pinText(old["review_request.json"]),accepted_operations:I.prior_review.commit,accepted_current_checks:I.prior_review.accepted_checks,accepted_checks_replayed:0,known_actual_preflight_failure:I.core.closed_scope};
  const q=clone(oldQ);
  for(const [k,v]of Object.entries(q))if(v&&typeof v==="object"&&!Array.isArray(v)&&typeof v.path==="string"&&texts[v.path]!==undefined)q[k]=desc(v.path);
  q.accepted_parent=currentParent;q.historical_accepted_grandparent=oldQ.accepted_parent;
  q.exact_derivation=desc("derivation/preflight_repair1/exact_deltas.json");
  q.historical_derivation=oldQ.exact_derivation;
  q.current_metadata_comparisons=desc("validation/preflight_repair1_current_bindings.json");
  q.construction_comparisons=desc("validation/preflight_repair1_construction_comparisons.json");
  q.validation_adoption=desc("metadata/current_validation_adoption.json");
  Object.assign(q.required_review_fields,I.core.required_ops_extra);
  for(const b of JSON.parse(texts["activation_dispatch_contract.json"]).bindings)q.required_review_fields[b.field]=(b.path==="source_manifest.json"?H.pinText(texts["source_manifest.json"]):desc(b.path)).sha256;
  q.required_review_fields_count=Object.keys(q.required_review_fields).length;
  q.required_reviewed_commit_rule="The exact immutable current preflight-repair1 operations commit; all source fields and changed dependent pins must bind the current packet. No earlier operations review can authorize this new branch.";
  q.review_scope=[
    "Adopt the 1787 previously accepted source comparisons without replay; retain the missed consumed parent_inventory.commit field and the actual closed failure.",
    "Review only the exact current canonical commit-field insertion, seven verified parent-source paths, unchanged prefix/file rows, distinct workflow labels and dependent current pins.",
    "Check the exact forward/inverse coordinator plan-digest and descriptive seven-file label changes; no other coordinator predicate or subject program body changes.",
    "Bind all 27 current dispatch fields, current request/manifest descriptors, and byte-identical producer/decoder source with the new branch and current intake contract.",
    "Retain the 9311-byte Lean source, current API records, 14 FULL imports/15 closure, 38 restoration paths, 39/61 protections, seven endpoints and 60-second/8-GiB/one-thread/stack-262144 limits.",
    "No source, compiler, kernel, producer, decoder, original, archive or activation call is authorized by this packet. Root owns later activation and all genuine actual intake."
  ];
  q.author_current_data_checks=I.core.new_checks.length+I.core_checker_result.pass;
  q.historical_author_data_checks=oldQ.author_current_data_checks;
  q.resolved_current_selector_failures=0;q.historical_resolved_selector_failures=oldQ.resolved_current_selector_failures;
  q.current_closed_failure=I.core.closed_scope;
  q.publication_readback_and_outer_checks="Separate immutable companion; no current activation or proof acceptance is inferred.";
  texts["review_request.json"]=jraw(q);
  const dq=clone(oldD);
  for(const [k,v]of Object.entries(dq))if(v&&typeof v==="object"&&!Array.isArray(v)&&typeof v.path==="string"&&texts[v.path]!==undefined)dq[k]=desc(v.path);
  dq.accepted_parent=currentParent;dq.historical_accepted_grandparent=oldD.accepted_parent;
  dq.exact_derivation=desc("derivation/preflight_repair1/exact_deltas.json");dq.historical_derivation=oldD.exact_derivation;
  dq.current_data_checks=desc("validation/preflight_repair1_current_bindings.json");
  Object.assign(dq.required_review_fields,I.core.required_decoder_extra,{branch:I.scope.new_branch,workflow_path:I.scope.new_workflow,contract_sha256:desc("owned_decoder/binding_contract.json").sha256,contract_bytes:desc("owned_decoder/binding_contract.json").bytes,original_intake_contract_sha256:desc("original_intake_contract.json").sha256,plan_sha256:desc("plan.json").sha256,source_manifest_sha256:desc("source_manifest.json").sha256,accepted_donor_operations_commit:I.scope.donor_commit});
  dq.required_review_fields_count=Object.keys(dq.required_review_fields).length;
  dq.review_scope="Adopt the unchanged 37-role producer/decoder and previous byte-helper review without replay. Independently bind only the new preflight-repair1 branch/workflow, current contract/plan/manifest/intake identities and permanent closure of the prior 52157447028 scope. All future actual tuple/workspace/log bindings remain null and require Root's new actual gate.";
  dq.current_closed_failure=I.core.closed_scope;
  texts["owned_decoder/review_request.json"]=jraw(dq);
  const currentRows=manifest.files.concat(["source_manifest.json","review_request.json","owned_decoder/review_request.json"].map(path=>({path,mode:"100644",...H.pinText(texts[path])}))).sort((a,b)=>a.path.localeCompare(b.path));
  const changedExisting=[...I.core.deltas.map(d=>d.path),"source_manifest.json","review_request.json","owned_decoder/review_request.json"];
  return{schema:"p196.structural32.preflight_repair1.final_source_packet.v1",texts,aliases,current_rows:currentRows,changed_existing:changedExisting,unchanged_existing:oldManifest.files.map(x=>x.path).filter(p=>!changedExisting.includes(p)),new_text_count:Object.keys(texts).length,new_alias_count:aliases.length,required_ops_count:q.required_review_fields_count,required_decoder_count:dq.required_review_fields_count,current_source_pins:{request:H.pinText(texts["review_request.json"]),manifest:H.pinText(texts["source_manifest.json"]),decoder_request:H.pinText(texts["owned_decoder/review_request.json"]),plan:H.pinText(texts["plan.json"]),coordinator:H.pinText(texts["run_first_compile.py"])},all_subject_calls:0,execution_authorized:false,actual_source_commit:null,actual_run_id:null,actual_job_id:null,P196:"UNRESOLVED"};
}
