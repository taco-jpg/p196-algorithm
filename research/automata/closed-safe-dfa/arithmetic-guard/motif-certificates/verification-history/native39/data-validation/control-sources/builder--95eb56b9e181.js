function buildNative39DataGate(d,H) {
  const assert=(x,m)=>{if(!x)throw Error(m);};
  const pin=p=>{assert(p&&/^[0-9a-f]{40}$/.test(p.git_blob)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{64}$/.test(p.sha256),"Complete exact pin");return {git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256};};
  const old=d.prior_input.data??JSON.parse(d.prior_input.raw), m=d.manifest.data??JSON.parse(d.manifest.raw);
  const authority=d.authority_input_map.data??JSON.parse(d.authority_input_map.raw);
  const rows=[], by=new Map();
  const add=(p,roles)=>{p=pin(p);let row=by.get(p.git_blob);if(row){assert(H.equal(row.pin,p),"Same Git identity has the same complete identity");for(const r of roles)if(!row.roles.includes(r))row.roles.push(r);}else{row={pin:p,roles:[...roles]};rows.push(row);by.set(p.git_blob,row);}};
  assert(old.schema==="P196_COMPLETE_VALIDATE_INPUTS_DATA_ONLY_SPEC_V1"&&old.mode==="EXACT_FUNCTION_OFFLINE_PINNED_DATA_ONLY","Closed exact predecessor gate interface");
  assert(old.documents.length===334&&old.document_bytes===38285113,"Exact complete predecessor catalog");
  for(const row of old.documents)add(row.pin,row.roles);
  for(const [role,p] of Object.entries(authority.documents))add(p,["native39_authority_"+role]);
  for(const t of m.build_order){add(t.source,["native39_source_"+t.index]);add(t.public_type_audit.source,["native39_driver_"+t.index]);add(t.api,["native39_API_"+t.index]);add(t.peer,["native39_peer_"+t.index]);}
  for(const [role,w] of Object.entries(d.extras))add(w.pin,["native39_"+role]);
  add(d.controller.pin,["native39_controller"]);add(d.manifest.pin,["native39_manifest"]);
  add(d.prior_actual_receipt.pin,["historical_native38_complete_validation_receipt"]);
  const requires=[...d.controller.raw.matchAll(/get_blob\(m\["baseline"\]\["([^"]+)"\]\)/g)].map(x=>x[1]);
  for(const role of new Set(requires)){const p=m.baseline[role];assert(p&&by.has(p.git_blob)&&H.equal(by.get(p.git_blob).pin,p),"Catalog covers exact baseline role "+role);}
  assert(rows.length<=400&&rows.reduce((n,x)=>n+x.pin.bytes,0)<=80*1024*1024,"Explicit bounded complete data-only catalog");
  assert(m.counts.copied_providers===203&&m.counts.new_sources===6&&m.counts.public_types===11&&m.current_consumption.count===1146,"Exact independent six-source current203 intake");
  const spec={
    schema:"P196_COMPLETE_VALIDATE_INPUTS_DATA_ONLY_SPEC_V1",
    mode:"EXACT_FUNCTION_OFFLINE_PINNED_DATA_ONLY",
    qualification:"One fresh complete CPython data-only validation of every historical and current Native39 validate_inputs predicate. Root alone owns entry and original output. No controller main, source, type, provider restore, runtime, observer, adopter or ref entry.",
    documents:rows,document_count:rows.length,document_bytes:rows.reduce((n,x)=>n+x.pin.bytes,0),
    cases:[{name:"fresh_native39_full_validation",controller:d.controller.pin,manifest:d.manifest.pin,expected_counts:m.counts,expected_consumed_count:1146,expected:{outcome:"RETURNED"}}],
    relations:[],
    historical_actual_complete_validation_receipt:d.prior_actual_receipt.pin,
    historical_catalog_input:d.prior_input.pin,
    prior_closed_failed_data_gate:old.prior_closed_failed_data_gate,
    whole_controller_inverse:d.extras.controls_inverse.pin,
    current_authority_component:d.extras.authority_component.pin,
    actual_execution_owner:"Root only; this specification is prepared and uninvoked.",
    automatic_retry:false,
    expected_actual_helper_invocations:1,
    expected_extracted_validation_calls:1,
    large_input_policy:"All complete immutable payloads hydrate individually by exact Git/SHA256/byte pins; no concatenated historical helper input transport.",
    current_authority:{providers:203,current_exclusions:1146,held205_required:false},
    fresh_gate_route:{workflow:".github/workflows/research-494839-native39-data-validation-once.yml",checkpoint:"research/checkpoints/494839-native39-data-validation"},
    original_closed_routes_reentered:false
  };
  const inputRaw=JSON.stringify(spec,null,2)+"\n", inputPin=H.textPin(inputRaw);
  let workflow=d.prior_workflow.raw;
  const inputOld="INPUT_PIN = "+JSON.stringify(d.prior_input.pin);
  assert(workflow.split(inputOld).length===2,"One exact predecessor input binding");
  workflow=workflow.replace(inputOld,"INPUT_PIN = "+JSON.stringify(inputPin));
  workflow=workflow.replaceAll("Native38 custody repair","Native39").replaceAll("native38-custody-validation","native39-data-validation").replaceAll("NATIVE38_CUSTODY_VALIDATION","NATIVE39_DATA_VALIDATION");
  assert(workflow.includes('spec["document_count"] <= 400'),"Predecessor bounded catalog shape");
  assert(workflow.includes("CHECKER_PIN = "+JSON.stringify(d.checker.pin)),"Exact literal qualified checker source");
  assert(!workflow.includes("native38-custody-validation")&&!workflow.includes("NATIVE38_CUSTODY_VALIDATION"),"Fresh gate route only");
  const workflowPin=H.textPin(workflow);
  const inverse={schema:"P196_NATIVE39_DATA_GATE_WORKFLOW_INVERSE_V1",before:d.prior_workflow.pin,after:workflowPin,before_utf8:d.prior_workflow.raw,after_utf8:workflow,changes:["Exact input pin","Fresh Native39 data-only workflow/checkpoint/result names"],checker_unchanged:d.checker.pin,subject_execution_authorized:false};
  const iface={
    schema:"P196_NATIVE39_COMPLETE_PYTHON_VALIDATION_INTERFACE_V1",status:"PREPARED_UNINVOKED_ROOT_OWNED",
    source:d.checker.pin,input:inputPin,workflow:workflowPin,controller:d.controller.pin,manifest:d.manifest.pin,
    invoke:"python3 ValidateInputsOnly.py INPUT.json DOCUMENT_DIRECTORY OUTPUT.json",
    document_directory:"One file named by each exact Git blob SHA; all complete bytes are verified before any extracted function is installed.",
    expected_status:"PASS_COMPLETE_PINNED_VALIDATION",expected_cases:1,
    required_success:{all_predicate_sites_evaluated:true,require_failures:0,cache_misses:0,findings:0,returned_providers:203,returned_frozen_sources:6,full_public_types:11,ordered_audits:11,current_exclusion_count:1146},
    expected_documents:rows.length,expected_document_bytes:spec.document_bytes,
    extraction:["require","sha","blobsha","check","save","imports_of","get_blob","select_path","validate_inputs"],
    actual_execution_owner:"Root",automatic_retry:false,
    forbidden_entries:{whole_controller_module:0,main:0,Lean:0,source:0,type:0,provider_restore:0,runtime_install:0,observer:0,adopter:0,refs:0},
    historical_actual_complete_validation_receipt:d.prior_actual_receipt.pin,
    distinct_fresh_gate_route:spec.fresh_gate_route,
    activation_contract:{path:spec.fresh_gate_route.checkpoint+"/ACTIVATE.json",fields:["schema","checker","input","workflow","controller","manifest","independent_root_peer","one_data_only_call"],actual_origin:"Unassigned until Root publishes and observes the real gate."}
  };
  return {spec,input:{raw:inputRaw,pin:inputPin},workflow:{raw:workflow,pin:workflowPin},inverse,interface:iface,coverage:{baseline_roles:new Set(requires).size,predecessor_documents:334,documents:rows.length,document_bytes:spec.document_bytes,held205_required:false}};
}