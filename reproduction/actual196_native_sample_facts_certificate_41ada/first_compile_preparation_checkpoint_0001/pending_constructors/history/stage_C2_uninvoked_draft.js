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
 const decoderContract=JSON.parse(rename(JSON.stringify(old("owned_decoder/binding_contract.json"))));
 decoderContract.source_sha256=S.decoder_pin.sha256;
 for(const key of ["decoder_source","decoder"]){if(decoderContract[key]&&typeof decoderContract[key]==="object")decoderContract[key]={...decoderContract[key],bytes:S.decoder_pin.bytes,sha256:S.decoder_pin.sha256,git_blob:S.decoder_pin.git_blob};}
 S.decoder_contract=decoderContract;S.decoder_contract_pin=json("owned_decoder/binding_contract.json",decoderContract);
 for(const [field,path]of [["stdout_pin","stdout_export_contract.json"],["intake_pin","original_intake_contract.json"],["budget_pin","stdout_budget.json"],["scope_pin","scope_and_acceptance_contract.json"]]){
  const value=JSON.parse(rename(JSON.stringify(old(path))));
  if(path==="scope_and_acceptance_contract.json"){
   value.accepted_dependencies=39;value.target_closure=40;value.endpoint_count=2;value.endpoints=clone(S.endpoints);
   value.explicit_semantic_premises=["Closed M","Safe M","Acceptance of the exact original seed","checkSampleFacts facts certificate = true","The existing same-assignment old CNF and cache/trace checks"];
   value.chain_induction_reproved=false;value.actual_capture_authenticity_derived=false;value.integer_fold_correspondence_claimed=false;
  }
  S[field]=json(path,value);
 }
 check("new_guard_adopts_one_current_Root_record_and_real_direct_FULL",S.bodies[S.guard_pin.git_blob].includes("Two exact custody aliases of one independent Root source review")&&
  S.bodies[S.guard_pin.git_blob].includes("'accepted_dependency_modules':39,'complete_target_closure':40")&&
  S.bodies[S.guard_pin.git_blob].includes(S.fulls[0].sha256),{guard:S.guard_pin,review_count:1,current_imports:39,current_closure:40,guard_invocations:0});
 S.completed_stages.push("C2_CURRENT_DEPENDENCY_GUARD_AND_PROTOCOL_SOURCE");return S;
}