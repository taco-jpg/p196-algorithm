function prepareCanonicalInertData(s,d,peer,root,H) {
 const clone=x=>JSON.parse(JSON.stringify(x));
 const emit=(path,value)=>{const raw=JSON.stringify(value,null,2)+"\n";s.files[path]={raw,pin:H.pinText(raw)};return s.files[path];};
 const rename=x=>typeof x==="string"?x.replaceAll("Batch31SymbolEightParityPacking0001","Batch31SymbolEightParityDFA0001").replaceAll("BATCH31_SYMBOL_EIGHT_PARITY_PACKING_0001","BATCH31_SYMBOL_EIGHT_PARITY_DFA_0001").replaceAll("batch31_symbol_eight_parity_packing_0001","batch31_symbol_eight_parity_dfa_0001").replaceAll("batch31-symbol-eight-parity-packing-0001","batch31-symbol-eight-parity-dfa-0001"):Array.isArray(x)?x.map(rename):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[k,rename(v)])):x;
 const cfg=s.cfg,base="/workspace/scratch/41adaf5a294f/",known=s.readiness.accepted_modules;
 const generic=known.find(x=>x.module.endsWith(".GenericLengthModuloMemory0001"));
 const parity=known.find(x=>x.module.endsWith(".Batch31SymbolEightParity0001"));
 const packing=s.readiness.pending_modules[0];
 const genericFull=JSON.parse(s.files["reference/accepted_GenericLength_FULL.json"].raw);
 const genericRecord=s.files["reference/accepted_GenericLength_FULL.json"].pin;
 const genericContract={
  module:generic.module,accepted_commit:cfg.GenericLength_FULL.commit,
  actual_review:{path:"reference/accepted_generic_length_FULL.json",bytes:genericRecord.bytes,sha256:genericRecord.sha256},
  review_git_blob:genericRecord.git_blob,
  required_schema:genericFull.schema,required_status:genericFull.status,
  full_acceptance_selector:["full_kernel_acceptance"],module_selector:["module"],
  required_selectors:["full_kernel_acceptance","accepted_imports","total_closure","complete_closure","endpoints","ordered_axioms","original_requests","decoder_invocations","archive_requests","original_and_decoder_permanently_closed","new_target_compilations","same_object_kernel_replays","fresh_imported_axiom_audits","fresh_endpoint_audits","accepted_import_compiles","source_recompiles","old_proof_replays"].map(k=>({path:[k],value:genericFull[k]})),
  source_identity_selectors:{bytes:["source_bytes"],sha256:["source_sha256"],git_blob:["source_git_blob"]},
  object_identity_selectors:{bytes:["object_bytes"],sha256:["object_sha256"],git_blob:["object_git_blob"]},
  accepted_row:clone(generic)
 };
 for(const role of ["actual_compiler","actual_kernel","actual_fresh_axiom_audit"]) genericContract.required_selectors.push({path:[role,"returncode"],value:0});
 const parityContract=clone(d.contracts.accepted_parity);
 parityContract.module=parity.module;parityContract.review_git_blob=cfg.genuine_Parity_FULL.record.git_blob;
 const peerKeys=Object.keys(peer).slice(0,Object.keys(peer).indexOf("reviewer"));
 const rootKeys=["schema","status","module","namespace","source","subject","independent_publication","review","ordered_endpoints","dependent_import_boundary","pending","concrete_numeric_hdelta_supplier_established","global_Closed_Safe_labeling_established","seed_reachability_established","proof_status","full_kernel_acceptance","observed_axioms","original_calls","observer_calls","decoder_calls","compiler_calls","finite_evaluations","physical_predicate_calls","search_calls","P196"];
 const peerDescriptor={path:"compile_source/independent_source_API_review.json",bytes:cfg.source_API.bytes,sha256:cfg.source_API.sha256};
 const rootDescriptor={path:"reference/current_Root_source_API_review.json",bytes:cfg.Root_source_API.bytes,sha256:cfg.Root_source_API.sha256};
 const publication={commit:cfg.source_commit,tree:cfg.source_tree,owned_tree:s.parent.owned_tree,prefix:cfg.source_prefix,source_path:cfg.name+".lean",source:clone(cfg.source),source_bundle_files:22,peer_commit:cfg.source_API.commit,Root_commit:cfg.Root_source_API.commit};
 const contracts={
  schema:"p196-"+cfg.dash+"-first-compile-acceptance-contracts-v1",
  preparation_status:"INERT_ONE_PACKING_FULL_CONTRACT_PENDING",
  source_api:{required_status:peer.status,required_subject_commit:cfg.source_commit,actual_review:peerDescriptor,required_fields:Object.fromEntries(peerKeys.map(k=>[k,peer[k]]))},
  Root_source_api:{accepted_commit:cfg.Root_source_API.commit,actual_review:rootDescriptor,required_fields:Object.fromEntries(rootKeys.map(k=>[k,root[k]]))},
  accepted_native_cnf:clone(d.contracts.accepted_native_cnf),
  custody_inventory:clone(d.contracts.custody_inventory),
  source_inventory:null,current_publication:publication,
  source_API_roles_alias_one_exact_Root_record:false,
  source_API_alias_interpretation:"Distinct accepted peer and Root source/API records.",
  accepted_extra_imports:[genericContract,parityContract,null],
  pending_contract_module:packing.module,new_module_compiled:false,source_only:true,execution_authorized:false
 };
 const extraBindings={};
 for(const c of [genericContract,parityContract])extraBindings[c.module]={commit:c.accepted_commit,review:c.actual_review,git_blob:c.review_git_blob};
 extraBindings[packing.module]=null;
 const binding={
  schema:"p196-"+cfg.dash+"-first-compile-accepted-import-binding-v1",
  status:"INERT_ONE_PACKING_FULL_IMPORT_PENDING",
  required_final_status:"BOUND_ACCEPTED_CORE_GENERIC_LENGTH_PARITY_AND_PACKING_IMPORTS",
  source_commit:cfg.source_commit,module:cfg.module,source_sha256:cfg.source.sha256,source_bytes:cfg.source.bytes,
  source_api_review:peerDescriptor,Root_source_api_review:rootDescriptor,Root_source_API_commit:cfg.Root_source_API.commit,
  source_api_review_pending:false,accepted_dependencies_now:15,required_dependencies:16,target_closure:17,
  protected_paths:44,distinct_payloads:44,source_path_aliases:[],
  accepted_module_pins:Object.fromEntries(known.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}])),
  pending_module:packing.module,pending_object:null,pending_FULL:null,
  extra_FULL_reviews:extraBindings,current_publication:publication,
  source_API_roles_alias_one_exact_Root_record:false,artifact_ids:clone(d.binding.artifact_ids),
  old_import_compiles:0,old_proof_replays:0,compiler_calls:0,checker_calls:0,restoration_calls:0,
  execution_authorized:false,actual_target_object:null,source_only:true
 };
 const pairLayout=known.flatMap(row=>["source","object"].map(role=>({path:base+row[role],bytes:row[role+"_bytes"],sha256:row[role+"_sha256"],git_blob:row[role+"_git_blob"]||null,origin:"ACCEPTED_UNCHANGED_CUSTODY"})));
 pairLayout.push({path:base+packing.source,bytes:packing.source_bytes,sha256:packing.source_sha256,git_blob:packing.source_git_blob,origin:"SOURCE_API_ACCEPTED_OBJECT_AND_FULL_PENDING"});
 pairLayout.push({path:base+packing.source.replace(/\.lean$/,".olean"),bytes:null,sha256:null,git_blob:null,origin:"PENDING_GENUINE_PACKING_OBJECT_CUSTODY_AND_FULL"});
 const tools=d.inputs.requirements.destinations.filter(x=>x.path.includes("/toolchain/")).map(x=>({path:x.path,bytes:x.bytes,sha256:x.sha256,origin:"ACCEPTED_RUNTIME_TOOL"}));
 const evidence=[
  ["accepted_imports.json",null],["accepted_dependencies/accepted_source_inventory.json",null],
  ["accepted_dependencies/native_cnf_verification.json",d.files["reference/native_cnf_verification.json"].pin],
  ["accepted_dependencies/native_cnf_canonical_summary.json",d.files["reference/native_cnf_canonical_summary.json"].pin],
  ["source_api_review.json",cfg.source_API],["source_Root_API_review.json",cfg.Root_source_API],
  ["reviewed_input/"+cfg.name+".lean.txt",cfg.source],
  ["accepted_dependencies/parity_FULL_acceptance.json",cfg.genuine_Parity_FULL.record],
  ["accepted_dependencies/generic_length_FULL_acceptance.json",genericRecord],
  ["accepted_dependencies/packing_FULL_acceptance.json",null]
 ].map(([path,pin])=>({path:cfg.runtime_root+"/"+path,bytes:pin?.bytes??null,sha256:pin?.sha256??null,git_blob:pin?.git_blob??null,origin:pin?"CURRENT_EXACT_EVIDENCE":"PENDING_FINAL_PACKING_BOUND_METADATA"}));
 const fixed=[...pairLayout,...tools,...evidence];
 const protection={schema:"p196.canonical_DFA12184.pending_protection_layout.v1",status:"INERT_LAYOUT_IDENTITIES_INCOMPLETE",module:cfg.module,fixed_files:fixed,fixed_count:44,compile_target:{path:base+"anchored_successor_normalization/native/lean/"+cfg.module.replaceAll(".","/")+".lean",...cfg.source},compile_count:45,new_official_paths:rename(d.official_shape.newly_bound_paths),new_official_count:23,official_count:67,workspace_is_symbolic_until_actual_predecode_binding:true,complete:false,execution_authorized:false};
 const plan=rename(d.plan);
 for(const k of Object.keys(plan))if(k.endsWith("_sha256"))plan[k]=null;
 for(const k of ["source_API_Page_binding","Root_source_API_Page_binding","parity_FULL_commit","parity_FULL_review_sha256","parity_dependency_source","parity_dependency_object","additional_accepted_Parity_pair","accepted_source_object_pairs_unchanged"])delete plan[k];
 Object.assign(plan,{
  status:"INERT_CANONICAL_DFA_PREPARATION_PENDING_PACKING_FULL",required_final_status:cfg.proposed_plan_status,
  source_sha256:cfg.source.sha256,source_git_blob:cfg.source.git_blob,source_bytes:cfg.source.bytes,
  compile_preparation_commit:cfg.source_commit,parent_source_prefix:cfg.source_prefix,parent_source_files:clone(s.parent.files),
  parent_source_inventory_sha256:s.files["history/parent_source_inventory.json"].pin.sha256,
  source_api_review_commit:cfg.source_API.commit,Root_source_API_commit:cfg.Root_source_API.commit,
  source_api_review_sha256:cfg.source_API.sha256,source_preparation_review_sha256:cfg.source_API.sha256,
  source_Root_API_adoption_sha256:cfg.Root_source_API.sha256,Root_source_api_review_sha256:cfg.Root_source_API.sha256,
  current_source_API_schema:peer.schema,current_Root_source_API_schema:root.schema,
  current_source_API_required_status:peer.status,current_Root_source_API_required_status:root.status,
  prospective_current_source_API_required_status:peer.status,
  endpoint_count:6,endpoints:clone(cfg.endpoints),planned_fresh_endpoint_count:6,target_axiom_print_commands:6,
  accepted_dependencies:15,required_dependencies:16,pending_full_dependencies:1,mathematical_pending_imports:1,
  target_closure:17,physical_import_paths:32,protected_paths:44,distinct_payloads:44,
  prospective_compile_protection_entries:45,prospective_official_protection_entries:67,
  checkout_payload_count:29,checkout_payload_bytes:null,checkout_maximum_payload_bytes:null,checkout_payload_tree:null,
  source_api_review_pending:false,direct_full_acceptance_pending:true,extra_FULL_reviews:extraBindings,
  source_API_git_publication_pending:false,source_API_unique_authority_count:2,
  source_API_distinct_peer_and_Root_records:true,source_API_roles_alias_one_exact_Root_record:false,
  current_mathematical_scope:{
   kind:"CANONICAL_FINITE_DFA_PARITY_ADAPTER_WITH_CONDITIONAL_NUMERIC_CORRESPONDENCE",
   arbitrary_Nat_labels:true,old_finite_coordinate_preserved:true,copied_base_final_labels:true,
   numeric_base_agreement_hdelta_explicit:true,canonical_indexed_history_premise_explicit:true,
   independent_terminal_starts:true,output_extra_applied_once:true,Option_centers_preserved:true,
   concrete_numeric_hdelta_supplier_established:false,global_Closed_Safe_labeling_established:false,
   seed_reachability_established:false,P196:"UNRESOLVED"
  },
  current_source_attempts:0,old_target_attempts:0,prior_target_execution_known:false,prior_target_failure_claimed:false,
  source_only:true,execution_authorized:false,target_compiled:false,full_kernel_acceptance:false,
  materialized_remaining_controls:{immediate_donor:cfg.donor_operations.commit,programs:10,official_helper_unchanged:true,donor_independent_review_pending:true,old_control_executions:0},
  donor_operations:clone(cfg.donor_operations),resource_measurements:null
 });
 for(const [field,path]of Object.entries(d.plan_field_files))if(s.programs[path])plan[field]=s.programs[path].pin.sha256;
 plan.endpoint_plan_sha256=s.files["data/endpoint_plan.json"].pin.sha256;
 const compileContract=rename(d.compile_contract);
 for(const k of Object.keys(compileContract))if(k.endsWith("_sha256"))compileContract[k]=null;
 Object.assign(compileContract,{status:"INERT_PENDING_GENUINE_PACKING_FULL",required_final_status:"BOUND_16_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION",source_boundary_commit:cfg.source_commit,module:cfg.module,source_sha256:cfg.source.sha256,source_bytes:cfg.source.bytes,source_review_sha256:cfg.source_API.sha256,source_review_status:peer.status,Root_source_API_commit:cfg.Root_source_API.commit,Root_source_API_review_sha256:cfg.Root_source_API.sha256,accepted_dependencies_now:15,accepted_dependencies:16,target_closure:17,protected_paths:44,prospective_compile_protection_entries:45,prospective_official_protection_entries:67,endpoint_count:6,endpoints:clone(cfg.endpoints),planned_fresh_endpoint_count:6,target_axiom_print_commands:6,actual_object:null,source_only:true,execution_authorized:false,source_api_review_pending:false});
 delete compileContract.additional_parity_FULL;
 compileContract.additional_import_FULL_contracts={GenericLength:genericContract.accepted_commit,Parity:parityContract.accepted_commit,Packing:null};
 emit("data/accepted_extra_FULL_contracts.pending.json",{schema:"p196.canonical_DFA12184.additional_FULL_preparation.v1",status:"TWO_FULL_CONTRACTS_BOUND_ONE_PENDING",ordered_modules:[generic.module,parity.module,packing.module],contracts:contracts.accepted_extra_imports,subject_calls:0});
 emit("templates/acceptance_contracts.json.inert",contracts);
 emit("templates/dependency_binding.json.inert",binding);
 emit("templates/compile_source/first_compile_contract.json.inert",compileContract);
 emit("templates/plan.json.inert",plan);
 emit("data/protection_layout.pending.json",protection);
 emit("data/restoration_transport.pending.json",{schema:"p196.canonical_DFA12184.restoration_transport_preparation.v1",status:"INERT_IDENTITIES_INCOMPLETE",required_final_status:cfg.proposed_strict_restoration_status,workspace_root:base.slice(0,-1),required_paths:44,distinct_payloads:44,layout:fixed,artifacts:clone(d.inputs.requirements.artifacts),runtime:clone(d.inputs.requirements.runtime),inherited_content_locators:clone(d.inputs.requirements.contents),checkout_payload_count:29,checkout_total_bytes:null,checkout_maximum_bytes:null,checkout_tree:null,source_api_review_pending:false,dependency_FULL_pending:true,execution_authorized:false,subject_calls:0});
 for(const path of ["reference/native_cnf_verification.json","reference/native_cnf_canonical_summary.json","reference/current_custody_inventory.json"])s.files[path]=clone(d.files[path]);
 s.files["reference/accepted_generic_length_FULL.json"]=clone(s.files["reference/accepted_GenericLength_FULL.json"]);
 s.files["reference/accepted_parity_FULL.json"]=clone(s.files["reference/accepted_Parity_FULL.json"]);
 s.files["compile_source/independent_source_API_review.json"]=clone(s.files["reference/current_independent_source_API_review.json"]);
 s.files["reference/current_Root_source_API_review.json"]=clone(s.files["reference/current_Root_source_API_adoption.json"]);
 s.files["compile_source/"+cfg.name+".lean.txt"]=clone(s.files["source/"+cfg.name+".lean"]);
 emit("data/source_API_binding.json",{schema:"p196.canonical_DFA12184.current_source_API_binding.v1",source:cfg.source,source_publication:publication,peer:cfg.source_API,Root:cfg.Root_source_API,historical_readiness:root.dependent_import_boundary,current_readiness:{accepted:15,pending:1,prospective:16,closure:17},prior_source_API_checks_adopted_without_replay:true});
 emit("metadata/program_source_derivations.json",{schema:"p196.canonical_DFA12184.inert_program_derivations.v1",status:"INERT_PROGRAM_TEMPLATES_CURRENT_DEPENDENCY_DIGESTS_PENDING",donor:cfg.donor_operations,records:s.derivations,operations:s.derivations.reduce((a,r)=>a+r.stages.reduce((b,x)=>b+x.operation_count,0),0),substitutions:s.derivations.reduce((a,r)=>a+r.stages.reduce((b,x)=>b+x.substitution_count,0),0),subject_calls:0});
 const tokens=Object.entries(s.programs).flatMap(([path,x])=>[...x.raw.matchAll(/__PENDING_[A-Z0-9_]+__/g)].map(m=>({path,token:m[0]})));
 emit("data/pending_materializations.json",{schema:"p196.canonical_DFA12184.pending_materializations.v1",status:"BLOCKED_ON_GENUINE_PACKING_OBJECT_AND_ROOT_FULL",source_unchanged:true,Packing_object:null,Packing_FULL:null,program_tokens:tokens,token_count:tokens.length,unbound_data:["complete 16-row inventory and 32-path accepted receipt","44-path exact requirements and execution inputs","29-payload checkout tree, index, total and maximum bytes","three complete FULL import contracts","final plan/contract/program digests and independent review requests"],no_placeholder_acceptance:true,activation_authorized:false});
 s.pending_data={contracts,binding,plan,compile_contract:compileContract,protection,extra_contracts:contracts.accepted_extra_imports};
 s.phase="COMPLETE_INERT_CANONICAL_PREPARATION_ONE_DEPENDENCY_PENDING";
 return s;
}