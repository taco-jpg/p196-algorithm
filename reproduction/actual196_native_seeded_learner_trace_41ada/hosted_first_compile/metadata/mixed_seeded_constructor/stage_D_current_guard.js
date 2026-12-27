function(S,D,make,H) {
 const {clone,need,check,raw,json,derive,py}=make(S,D,H),C=S.constants,clean=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const donorRaw=D.bodies[D.mapping["require_actual_dependencies.py"].git_blob];
 const renamed=S.naming_pairs.reduce((r,[a,b])=>r.split(a).join(b),donorRaw);
 const header=(name,value)=>{const old=renamed.split("\n").find(x=>x.startsWith(name+" = "));need(!!old,"Exact inherited guard constant "+name);return[old,name+" = "+value,1];};
 const donor={
  plan:S.mapping["reference/frozen_seeded_repair1_operations_metadata/plan.json"],
  inventory:S.mapping["reference/frozen_seeded_repair1_operations_metadata/inventory.json"],
  requirements:S.mapping["reference/frozen_seeded_repair1_operations_metadata/requirements.json"],
  checkout_index:S.mapping["reference/frozen_seeded_repair1_operations_metadata/checkout_index.json"],
  source_manifest:S.mapping["reference/frozen_seeded_repair1_operations_metadata/source_manifest.json"]
 };
 const apiExtra={reviewed_commit:C.source_commit,reviewed_tree:C.source_tree,current_passes:S.source_API.current_passes,current_failures:S.source_API.current_failures,all_checks_pass:S.source_API.all_checks_pass};
 const sample=clone(S.available_direct_FULL);sample.plan_sha_field="sample_unit_full_acceptance_sha256";
 const headers=[
  header("MODULE",py(C.module)),header("SOURCE_PIN",py(clean(S.source_pin))),header("SOURCE_COMMIT",py(C.source_commit)),
  header("SOURCE_API",py({path:S.api_pin.path,...clean(S.api_pin)})),header("SOURCE_API_COMMIT",py(C.source_API_commit)),
  header("SOURCE_API_GATE",py(S.source_request.required_status)),
  header("CURRENT_SOURCE_API_REQUIRED_FIELDS",py(S.source_request.required_fields)),
  header("CURRENT_SOURCE_API_ADDITIONAL_FIELDS",py(apiExtra)),
  header("CURRENT_ROOT_API_REQUIRED_FIELDS",py(S.Root_API)),
  header("HISTORICAL_UNION_SOURCE_COMMIT",py(C.source_commit)),
  header("ROOT_API",py({path:S.Root_API_pin.path,...clean(S.Root_API_pin)})),header("ROOT_API_COMMIT",py(C.Root_API_commit)),
  header("UNION",py(S.prospective_inventory_pin)),header("DONOR",py(donor)),header("DONOR_COMMIT",py(C.donor_commit)),
  header("DIRECT",py(S.direct)),header("ENDPOINTS",py(S.endpoints)),
  header("FULLS","[__MIXED_SEEDED_FULL_DESCRIPTOR__, "+py(sample)+"]"),
  header("COUNTS","__MIXED_COUNTS__")
 ];
 const oldRoot="         root_api['endpoints'] == ENDPOINTS and\n         root_api['independent_review']['commit'] == SOURCE_API_COMMIT and";
 const newRoot="         root_api['independent_review_commit'] == SOURCE_API_COMMIT and\n         root_api['prospective_imports'] == 42 and root_api['prospective_closure'] == 43 and\n         root_api['live_dependency_state_separate'] is True and";
 const start=renamed.indexOf("    need(union['source_commit'] == HISTORICAL_UNION_SOURCE_COMMIT and");
 const end=renamed.indexOf("    inventory = read(package, 'compile_source/harness/import_inventory.json'",start);
 need(start>=0&&end>start,"Exact frozen historical union block");
 const oldUnion=renamed.slice(start,end);
 const newUnion="    need(plan['historical_dependency_union_source_commit'] == HISTORICAL_UNION_SOURCE_COMMIT and\n"+
 "         union['schema'] == 'p196-mixed-seeded-current-incomplete-import-inventory-v1' and\n"+
 "         union['status'] == '41_GENUINE_FULL_IMPORTS_ONE_PENDING_NO_ACTIVATION' and\n"+
 "         union['module'] == MODULE and union['direct_p196_imports'] == DIRECT and\n"+
 "         union['genuine_FULL_imports'] == 41 and union['pending_FULL_imports'] == 1 and\n"+
 "         union['prospective_imports'] == 42 and union['total_closure'] == 43 and\n"+
 "         len(union['modules']) == 41 and len(union['pending_modules']) == 1 and\n"+
 "         union['pending_modules'][0]['module'] == DIRECT[0] and\n"+
 "         union['pending_modules'][0]['actual_FULL'] is None and\n"+
 "         union['source_freeze_history'] == {'genuine_FULL_imports':40,\n"+
 "             'pending_FULL_imports':['NativeSeededEdgeTrace','NativeSampleUnitContinuation'],\n"+
 "             'records_unchanged':True} and\n"+
 "         plan['dependency_union_sha256'] == UNION['sha256'],\n"+
 "         'Exact historical 41-plus-one preparation inventory; current FULLs are checked separately')\n";
 const pairs=[
  ...S.naming_pairs,...headers,
  ["Bind genuine Constructor and FiniteTrace FULL records","Bind genuine Seeded and SampleUnit FULL records",1],
  ["All 40 current imports and both genuine direct FULL records required","All 42 current imports and both genuine direct FULL records required",1],
  ["donor_plan['module'] == DIRECT[1]","donor_plan['module'] == DIRECT[0]",1],
  ["donor_plan['accepted_dependencies'] == 38","donor_plan['accepted_dependencies'] == 40",1],
  ["donor_plan['required_dependencies'] == 38","donor_plan['required_dependencies'] == 40",1],
  ["donor_plan['target_closure'] == 39","donor_plan['target_closure'] == 41",1],
  ["donor_plan['protected_paths'] == 111","donor_plan['protected_paths'] == 123",1],
  ["donor_plan['distinct_payloads'] == 109","donor_plan['distinct_payloads'] == 120",1],
  ["donor_plan['checkout_payload_count'] == 79","donor_plan['checkout_payload_count'] == 90",1],
  ["Exact accepted FiniteTrace operations metadata; no historical validator invocation","Exact inherited Seeded operations metadata; target acceptance comes only from the separate current FULL",1],
  [oldRoot,newRoot,1],[oldUnion,newUnion,1],
  ["Exact current 40-import inventory","Exact current 42-import inventory",1],
  ["len(inventory['modules']) == 40 and len(old_by_name) == 38","len(inventory['modules']) == 42 and len(old_by_name) == 40",1],
  ["All 38 accepted donor rows retained exactly; only two imported targets appended","All 40 accepted donor rows retained exactly; only two current FULL targets appended",1],
  ["FROZEN_40_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS","FROZEN_42_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS",1],
  ["accepted['required_dependency_modules'] == 40","accepted['required_dependency_modules'] == 42",1],
  ["accepted['target_closure_modules'] == 41","accepted['target_closure_modules'] == 43",1],
  ["len(expected_imports) == 80","len(expected_imports) == 84",1],["Exactly 80 accepted source/object paths","Exactly 84 accepted source/object paths",1],
  ["requirements['required_dependencies'] == 40","requirements['required_dependencies'] == 42",1],
  ["requirements['target_closure'] == 41","requirements['target_closure'] == 43",1],
  ["len(old_paths) == 111 and len(old_requirements['contents']) == 109","len(old_paths) == 123 and len(old_requirements['contents']) == 120",1],
  ["All 111 prior destinations and 109 payload locators unchanged","All 123 inherited destinations and 120 payload locators unchanged",1],
  ["inputs['dependency_count'] == 40","inputs['dependency_count'] == 42",1],
  ["inputs['complete_closure_count'] == 41","inputs['complete_closure_count'] == 43",1],
  ["len(old_index['entries']) == 79","len(old_index['entries']) == 90",1],
  ["All 79 inherited checkout payloads plus exact current additions and derived byte totals","All 90 inherited checkout payloads plus exact current additions and derived byte totals",1],
  ["PASS_EXACT_ACCEPTED_CONSTRUCTOR_AND_FINITE_TRACE_FULL_SEEDED_EDGE_IMPORT_BINDING","PASS_EXACT_ACCEPTED_SEEDED_AND_SAMPLE_UNIT_FULL_MIXED_LEARNER_IMPORT_BINDING",1],
  ["'accepted_dependency_modules':40,'complete_target_closure':41","'accepted_dependency_modules':42,'complete_target_closure':43",1],
  ["'constructor_full_acceptance_sha256':plan['constructor_full_acceptance_sha256']","'seeded_full_acceptance_sha256':plan['seeded_full_acceptance_sha256']",1],
  ["'finite_trace_full_acceptance_sha256':plan['finite_trace_full_acceptance_sha256']","'sample_unit_full_acceptance_sha256':plan['sample_unit_full_acceptance_sha256']",1]
 ];
 S.pending_guard_pin=derive("templates/require_actual_dependencies.py",pairs,{baseRaw:donorRaw,basePin:D.mapping["require_actual_dependencies.py"],tag:"new_current_mixed_guard_schema"});
 const note={schema:"p196-mixed-seeded-inert-dependency-guard-preparation-v1",source:S.pending_guard_pin,current_source:S.source_pin,current_source_API:S.api_pin,current_Root_API:S.Root_API_pin,
   historical_source_freeze:{genuine_FULL:40,pending:2,unchanged:true},historical_preparation_inventory:{genuine_FULL:41,pending:1,identity:S.prospective_inventory_pin},
   prospective_imports:42,target_closure:43,donor_imports:40,donor_destinations:123,donor_payload_locators:120,donor_checkout_payloads:90,
   future_FULLs_order:S.direct,available_SampleUnit_FULL:S.available_direct_FULL.commit,
   pending_Seeded_FULL:null,inert_tokens:{__MIXED_SEEDED_FULL_DESCRIPTOR__:null,__MIXED_COUNTS__:null},
   source_program_calls:0,old_comparisons_replayed:0,activation_authorized:false,preparation_complete:false,P196:"UNRESOLVED"};
 S.pending_guard_metadata_pin=json("metadata/mixed_seeded_current_guard_preparation.json",note);
 S.completed_stages.push("D_CURRENT_SOURCE_API_AND_DEPENDENCY_GUARD_TEMPLATE_PENDING_GENUINE_FULL");
 return S;
}