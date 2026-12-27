function(S,F,H,make) {
 const {clone,need,check,json,rename,derive,py}=make(S,F,H),C=S.constants,N=S.counts;
 const old=p=>JSON.parse(F.bodies[F.mapping[p].git_blob]),raw=F.bodies[F.mapping["require_actual_dependencies.py"].git_blob];
 need(S.completed_stages.at(-1)==="C1_EXACT_CURRENT_OPERATION_SOURCE_DERIVATIVES","C1 current operational sources required");
 S.constructor_data_invocations++;
 const renamed=rename(raw),constants={
  MODULE:C.module,SOURCE_PIN:{bytes:S.source_pin.bytes,sha256:S.source_pin.sha256,git_blob:S.source_pin.git_blob},
  SOURCE_COMMIT:C.source_commit,SOURCE_API:S.api_pin,ROOT_API:S.Root_API_pin,
  SOURCE_API_COMMIT:C.source_API_commit,ROOT_API_COMMIT:C.Root_API_commit,
  DONOR_MODULE:S.pending_module.module,DONOR_COMMIT:C.donor_commit,DONOR:S.donor_descriptors,
  FULLS:S.fulls,DIRECT:S.direct,ENDPOINTS:S.endpoints,COUNTS:N};
 const constantPairs=Object.entries(constants).map(([key,value])=>{
  const matches=renamed.split("\n").filter(line=>line.startsWith(key+" = "));
  need(matches.length===1,"One exact current guard constant: "+key);
  return[matches[0],key+" = "+py(value),1];
 });
 const start=renamed.indexOf("    api = pinned(package, SOURCE_API)");
 const end=renamed.indexOf("    inventory = read(package, ",start);
 need(start>=0&&end>start,"Exact existing source API gate span");
 const clause=S.bodies[S.guard_API_clause_pin.git_blob];
 S.guard_pin=derive("require_actual_dependencies.py",[
  ...S.naming_pairs,...constantPairs,[renamed.slice(start,end),clause,1],
  ["Bind exact accepted NativeFiniteLabel and CacheTrace FULL records for the current three sample endpoints.",
   "Bind the genuine SampleUnit FULL record and the independent Root source API for the current two sample-facts endpoints.",1],
  ["All 38 current imports and both genuine direct FULL records required","All 39 current imports and the genuine direct SampleUnit FULL record required",1],
  ["donor_plan['protected_paths'] == 111","donor_plan['protected_paths'] == 117",1],
  ["donor_plan['distinct_payloads'] == 109","donor_plan['distinct_payloads'] == 115",1],
  ["donor_plan['checkout_payload_count'] == 79","donor_plan['checkout_payload_count'] == 85",1],
  ["Exact accepted FiniteTrace operations metadata","Exact accepted SampleUnit operations metadata",1],
  ["Both exact genuine direct FULL records are current plan and dispatch inputs","The exact genuine direct FULL record is a current plan and dispatch input",1],
  ["Exact two direct imports in source order","Exact one direct import in source order",1],
  ["Exact current 38-import inventory","Exact current 39-import inventory",1],
  ["len(by_name) == len(inventory['modules']) == 38 and len(old_by_name) == 38",
   "len(by_name) == len(inventory['modules']) == 39 and len(old_by_name) == 38",1],
  ["set(by_name) == set(old_by_name) and set(DIRECT) <= set(by_name)",
   "set(by_name) == set(old_by_name) | set(DIRECT) and set(DIRECT).isdisjoint(old_by_name)",1],
  ["All 38 accepted donor rows retained exactly; no imported pair changed",
   "All 38 accepted donor rows retained exactly; only the actual SampleUnit pair is added",1],
  ["FROZEN_38_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS","FROZEN_39_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS",1],
  ["accepted['accepted_dependency_modules'] == accepted['required_dependency_modules'] == 38",
   "accepted['accepted_dependency_modules'] == accepted['required_dependency_modules'] == 39",1],
  ["accepted['target_closure_modules'] == 39","accepted['target_closure_modules'] == 40",1],
  ["len(expected_imports) == 76","len(expected_imports) == 78",1],
  ["Exactly 76 accepted source/object paths","Exactly 78 accepted source/object paths",1],
  ["requirements['accepted_dependencies'] == requirements['required_dependencies'] == 38",
   "requirements['accepted_dependencies'] == requirements['required_dependencies'] == 39",1],
  ["requirements['target_closure'] == 39","requirements['target_closure'] == 40",1],
  ["len(old_paths) == 111","len(old_paths) == 117",1],
  ["len(old_requirements['contents']) == 109","len(old_requirements['contents']) == 115",1],
  ["All 111 prior destinations and 109 payload locators unchanged","All 117 prior destinations and 115 payload locators unchanged",1],
  ["inputs['dependency_count'] == 38","inputs['dependency_count'] == 39",1],
  ["inputs['complete_closure_count'] == 39","inputs['complete_closure_count'] == 40",1],
  ["len(old_index['entries']) == 79","len(old_index['entries']) == 85",1],
  ["All 79 inherited checkout payloads","All 85 inherited checkout payloads",1],
  ["PASS_EXACT_ACCEPTED_NATIVE_LABEL_AND_CACHE_FULL_SAMPLE_FACTS_IMPORT_BINDING","PASS_EXACT_ACCEPTED_SAMPLE_UNIT_FULL_SAMPLE_FACTS_IMPORT_BINDING",1],
  ["'accepted_dependency_modules':38,'complete_target_closure':39","'accepted_dependency_modules':39,'complete_target_closure':40",1],
  ["'source_Root_API_adoption_sha256':ROOT_API['sha256']","'source_Root_API_review_sha256':ROOT_API['sha256']",1],
  ["'native_finite_label_full_acceptance_sha256':plan['native_finite_label_full_acceptance_sha256'],",
   "'native_finite_label_full_acceptance_sha256':plan['native_finite_label_full_acceptance_sha256'],\n            'native_sample_unit_full_acceptance_sha256':plan['native_sample_unit_full_acceptance_sha256'],",1]
 ],{tag:"dependency_guard"});
 S.guard_composition_pin=json("metadata/sample_facts_guard_composition.json",{
  schema:"p196-sample-facts-current-guard-composition-v1",source:S.guard_pin,source_API:S.api_pin,Root_review_alias:S.Root_API_pin,
  one_independent_Root_source_review:true,frozen_source_inventory_status:{accepted:38,pending:1,review_preserved_exact:true},
  current_operations_inventory:{accepted:39,pending:0,closure:40,genuine_SampleUnit_FULL:S.fulls[0].commit},
  old_117_paths_and_115_locators_preserved:true,old_proof_or_validator_replays:0,guard_invocations:0,source_only:true});
 const clean=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const decoderContract=JSON.parse(rename(JSON.stringify(old("owned_decoder/binding_contract.json"))));
 decoderContract.decoder={path:S.decoder_pin.path,...clean(S.decoder_pin)};
 decoderContract.producer={path:S.producer_pin.path,...clean(S.producer_pin)};
 decoderContract.scope={module:C.module,source:clean(S.source_pin),endpoint_count:2,endpoints:clone(S.endpoints),accepted_dependencies:39,total_closure:40};
 decoderContract.parent_decoder={commit:F.commit,source:clean(F.mapping["owned_decoder/decode_owned_original.js"]),contract:clean(F.mapping["owned_decoder/binding_contract.json"]),historical_prior_parent:old("owned_decoder/binding_contract.json").parent_decoder,source_retained_without_evaluation:true};
 S.decoder_contract=decoderContract;S.decoder_contract_pin=json("owned_decoder/binding_contract.json",decoderContract);
 const stdout=JSON.parse(rename(JSON.stringify(old("stdout_export_contract.json"))));
 stdout.producer={path:S.producer_pin.path,...clean(S.producer_pin)};
 stdout.source_stages={target_compiler:1,same_object_kernel:1,fresh_imported_axiom_invocation:1,endpoint_count:2};
 S.stdout_pin=json("stdout_export_contract.json",stdout);
 const intake=JSON.parse(rename(JSON.stringify(old("original_intake_contract.json"))));
 intake.decoder={path:S.decoder_pin.path,...clean(S.decoder_pin),function:decoderContract.function_name};
 intake.producer={path:S.producer_pin.path,...clean(S.producer_pin)};
 S.intake_pin=json("original_intake_contract.json",intake);
 const budget=JSON.parse(rename(JSON.stringify(old("stdout_budget.json"))));
 budget.schema="p196-sample-facts-certificate-original-stdout-budget-v1";
 S.budget_pin=json("stdout_budget.json",budget);
 const scope=JSON.parse(rename(JSON.stringify(old("scope_and_acceptance_contract.json"))));
 Object.assign(scope,{schema:"p196-sample-facts-first-compile-and-official-scope-v1",module:C.module,source:clean(S.source_pin),source_commit:C.source_commit,
  source_api:{commit:C.source_API_commit,...clean(S.api_pin)},endpoints:clone(S.endpoints),dependency_count:39,closure_count:40,physical_import_paths:78,
  prior_paths:N.protected_paths,original_prior_rows_preserved:117,original_payloads_preserved:115,distinct_payloads:N.distinct_payloads,
  prospective_compile_protections:N.compile_protections,prospective_official_protections:N.official_protections,
  Root_source_API:{commit:C.Root_API_commit,...clean(S.Root_API_pin),role:"THE_SAME_SINGLE_INDEPENDENT_ROOT_SOURCE_REVIEW"},
  genuine_direct_FULL:{commit:S.fulls[0].commit,...clean(S.fulls[0])},
  chain_induction_reproved:false,actual_capture_authenticity_derived:false,integer_fold_correspondence_claimed:false});
 scope.steps=scope.steps.map(x=>x.stage==="fresh_imported_axiom_audit"?{...x,endpoint_count:2}:x);
 scope.actual_receipt_requirements=[
  "Genuine provider source/run/job/attempt and exact workspace binding.",
  "One strict first compile of the unchanged "+S.source_pin.bytes+"-byte reviewed source, exact raw source snapshot and object.",
  "All "+N.protected_paths+" prior inputs plus target source unchanged in the "+N.compile_protections+"-entry compile map.",
  "Exactly 39 accepted imported pairs and the identical new object in the 40-module closure.",
  "One original checker command for the new target and one fresh two-endpoint imported axiom audit.",
  "Separate original kernel and fresh-audit receipts bound to the original compile/helper receipt.",
  "Only propext, Classical.choice and Quot.sound in exact ordered endpoint output.",
  "All "+N.official_protections+" original/source verification protections unchanged.",
  "Complete raw original diagnostic custody and independent actual acceptance followed by Root adoption."
 ];
 scope.semantic_limits=[
  "Closed M, Safe M and acceptance of the exact original seed remain explicit.",
  "FactsSound is derived only from the checked finite ordered certificate for the same supplied Facts and typed request words.",
  "Actual successful Python trace capture and integer-to-fold conversion remain external.",
  "Authenticity of the supplied pool, entry caches and caller label remains external.",
  "The same supplied assignment is preserved; satisfaction of the old CNF remains an explicit theorem premise.",
  "No accepting closed/safe DFA existence, whole native encoder equivalence, native enablement or P196 resolution is claimed."
 ];
 S.scope_pin=json("scope_and_acceptance_contract.json",scope);
 check("new_guard_adopts_one_current_Root_record_and_real_direct_FULL",S.bodies[S.guard_pin.git_blob].includes("Two exact custody aliases of one independent Root source review")&&
  S.bodies[S.guard_pin.git_blob].includes("'accepted_dependency_modules':39,'complete_target_closure':40")&&
  S.bodies[S.guard_pin.git_blob].includes(S.fulls[0].sha256),{guard:S.guard_pin,review_count:1,current_imports:39,current_closure:40,guard_invocations:0});
 S.completed_stages.push("C2_CURRENT_DEPENDENCY_GUARD_AND_PROTOCOL_SOURCE");return S;
}