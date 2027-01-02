
const NATIVE48_RECOVERY_EVIDENCE_CHECKER={"git_blob":"a687f311d709536c191d5ca3f0c417e14effdfda","bytes":28207,"sha256":"18b30191f4adc851b06497316ce30e20b76609a68136398c38b6ee9149ab0be9"};

function reconcileNative48SpentUnknownAdopter(I,H,X){
  const evidence=checkNative48SpentUnknownRecoveryEvidence(I,H);
  const checks=[];
  const require=(ok,label)=>{checks.push({label,pass:!!ok});if(!ok)throw Error("Native48 separate reconciliation: "+label);};
  const exact=(a,b,label)=>require(H.equal(a,b),label);
  const copy=x=>JSON.parse(JSON.stringify(x));
  const wrap=data=>{const raw=JSON.stringify(data,null,2)+"\n";return{pin:H.textPin(raw),raw};};
  const D=I.documents,j=k=>JSON.parse(D[k].raw),S=JSON.parse(I.input_map.raw);
  const P=j("prior_providers"),L=j("prior_current"),A=j("prior_adoption"),R=j("prior_ratification"),B=j("bindings");
  const O=j("observation"),OR=j("observer_receipt"),C=j("custody"),V=j("inventory"),U=j("unknown_record");
  const M=j("manifest"),original=p=>j("original/"+p),files=new Map(V.files.map(r=>[r.path,r.pin]));
  exact(Object.keys(X).sort(),["entry","peer","source"],"exact new recovery execution envelope");
  for(const name of["source","peer","entry"]){
    require(X[name]&&typeof X[name].raw==="string","complete new "+name+" wrapper");
    exact(H.textPin(X[name].raw),X[name].pin,"complete new "+name+" identity");
  }
  const peer=JSON.parse(X.peer.raw),entry=JSON.parse(X.entry.raw);
  exact(peer.status,"CLOSED_NATIVE48_SPENT_UNKNOWN_RECOVERY_STATIC_REVIEW","new independent recovery peer status");
  exact(peer.findings,[],"new independent recovery peer findings");
  const subject={source:X.source.pin,input_map:NATIVE48_RECOVERY_INPUT_MAP,evidence_checker:NATIVE48_RECOVERY_EVIDENCE_CHECKER,
    unknown_entry:D.unknown_entry.pin,unknown_record:D.unknown_record.pin,prior_providers:D.prior_providers.pin,
    prior_current:D.prior_current.pin,prior_adoption:D.prior_adoption.pin,prior_ratification:D.prior_ratification.pin};
  for(const k of Object.keys(subject))exact(peer.subject[k],subject[k],"new reviewed subject "+k);
  exact(entry.schema,"P196_ROOT_NATIVE48_SPENT_UNKNOWN_RECOVERY_ENTRY_V1","new Root recovery entry schema");
  exact(entry.status,"ROOT_AUTHORIZED_SINGLE_BOUNDED_RECOVERY","new Root recovery entry status");
  exact(entry.entry,"reconcileNative48SpentUnknownAdopter(I,H,X)","new distinct callable entry");
  for(const k of Object.keys(subject))exact(entry[k],subject[k],"new Root entry fixed "+k);
  exact(entry.peer,X.peer.pin,"new Root entry distinct peer pin");
  exact([entry.authorized,entry.automatic_retry_allowed,entry.original_or_retained_validator_builder_calls_authorized,
    entry.original_endpoint_calls_authorized,entry.source_type_or_native_calls_authorized],
    [true,false,0,0,0],"one separate authorized reconciliation with no replay grants");
  exact(entry.original_adopter_outcome,"UNKNOWN","Root entry preserves spent original UNKNOWN");
  require(!/^function\s+buildFinite196Native48Adoption\s*\(/m.test(X.source.raw),"original builder is not installed");
  require(!/^function\s+validateFinite196Native48Adoption\s*\(/m.test(X.source.raw),"original current validator is not installed");
  exact(H.textPin(X.source.raw.slice(0,X.source.raw.indexOf("\nconst NATIVE48_RECOVERY_EVIDENCE_CHECKER="))),
    NATIVE48_RECOVERY_EVIDENCE_CHECKER,"new source retains the entire reviewed current evidence checker");

  const states=copy(O.source_dispositions),passed=evidence.derived_partition.passed;
  const consumed=states.filter(s=>s.consumed===true),rejected=states.filter(s=>s.status==="SOURCE_REJECTED");
  const uninvoked=states.filter(s=>s.status==="EXPLICIT_UNINVOKED"),admissions=[];
  const p=(path)=>{require(files.has(path),"required original member "+path);return copy(files.get(path));};
  for(const i of passed){
    const t=M.build_order[i],dir="source_"+i,pub=dir+"_public_types";
    const r=original(dir+"/RECEIPT.json"),tr=original(pub+"/RECEIPT.json");
    const objectPath=dir+"/"+t.module.split(".").pop()+".olean";
    admissions.push({
      index:i,module:t.module,source:copy(t.source),object:copy(r.candidate_object),
      status:"ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS",original_run:copy(S.origin),
      public_types:tr.public_type_count,ordered_source_audits:copy(t.audits),
      ordered_type_audits:copy(t.public_type_audit.audits),printed_axioms:copy(r.printed_axioms),
      driver:copy(t.public_type_audit.source),
      evidence:{consumed:p(dir+"/SOURCE_CONSUMED.json"),started:p(dir+"/PROCESS_STARTED.json"),
        source_receipt:p(dir+"/RECEIPT.json"),qualified_receipt:p(dir+"/QUALIFIED_RECEIPT.json"),
        source_stdout:p(dir+"/STDOUT.txt"),source_stderr:p(dir+"/STDERR.txt"),
        type_entry:p(pub+"/AUDIT_ENTRY.json"),type_receipt:p(pub+"/RECEIPT.json"),
        type_stdout:p(pub+"/STDOUT.txt"),type_stderr:p(pub+"/STDERR.txt")},
      object_member:{path:objectPath,pin:p(objectPath)},
      type_object_member:{path:pub+"/Audit.olean",pin:p(pub+"/Audit.olean")},
      scope:"Actual original Lean4.19 source and exact imported complete-type PASS; no proof, type or binary checker replay.",
      source_peer:copy(t.peer),source_API:copy(t.api),imports:copy(t.imports)
    });
  }
  const selectedEvidence=M.build_order.map(t=>{
    const dir="source_"+t.index,pub=dir+"_public_types",admission=admissions.find(a=>a.index===t.index);
    const members=V.files.filter(r=>r.path.startsWith(dir+"/")||r.path.startsWith(pub+"/"));
    return{index:t.index,module:t.module,source:copy(t.source),driver:copy(t.public_type_audit.source),
      source_API:copy(t.api),source_peer:copy(t.peer),imports:copy(t.imports),original_run:copy(S.origin),
      required_public_types:t.public_type_audit.public_type_count,ordered_source_audits:copy(t.audits),
      ordered_type_audits:copy(t.public_type_audit.audits),disposition:copy(states.find(s=>s.index===t.index)),
      original_members:copy(members),original_object:admission?{...copy(admission.object_member),admitted:true}:null};
  });
  const ids=[...new Set([...L.excluded_source_ids,...consumed.map(s=>s.source.git_blob)])].sort();
  const providers=[...copy(P.providers),...copy(admissions)],newBytes=admissions.reduce((n,r)=>n+r.object.bytes,0);
  exact(admissions.map(r=>r.index),[0,3,4],"only the three independently reconciled original passes");
  exact(consumed.map(r=>r.index),[0,1,3,4,6],"only five actual original source entries");
  exact(rejected.map(r=>r.index),[1,6],"both failed original sources remain consumed and excluded");
  exact(uninvoked.map(r=>r.index),[2,5,7,8],"four never-entered sources remain uninvoked");
  exact(providers.slice(0,233),P.providers,"all complete first233 provider rows remain literal");
  require(new Set(providers.map(r=>r.module)).size===providers.length,"no qualified module replacement");
  require(new Set(providers.map(r=>r.source.git_blob)).size===providers.length,"no qualified source replacement");
  exact({providers:providers.length,exclusions:ids.length,object_bytes:providers.reduce((n,r)=>n+r.object.bytes,0)},
    S.prospective_only,"exact236/1194/135957416 union");
  exact(newBytes,1880120,"exact three new original object bytes");
  const histories=Object.fromEntries(S.history_keys.map(k=>[k,copy(A[k])]));
  const spentUnknown={record:D.unknown_record.pin,record_value:copy(U),entry:D.unknown_entry.pin,
    entry_record:copy(j("unknown_entry")),preentry_review:D.unknown_preentry_review.pin,hydration:D.unknown_hydration.pin,
    physical_readback:D.unknown_physical_readback.pin,result_pin_returned:false,result:null,outcome:"UNKNOWN",
    entry_spent:true,automatic_retry_allowed:false,original_builder_pass_claimed:false,
    data_function_entry_added_to_lean_consumption:false};
  const recovery={schema:"P196_NATIVE48_SEPARATE_SPENT_UNKNOWN_RECONCILIATION_PROVENANCE_V1",
    source:X.source.pin,entry:X.entry.pin,peer:X.peer.pin,input_map:NATIVE48_RECOVERY_INPUT_MAP,
    evidence_checker:NATIVE48_RECOVERY_EVIDENCE_CHECKER,prior_authority:copy(S.prior_authority),
    original_spent_unknown:spentUnknown,
    basis:"Independent current original source/type receipts, complete imported examples and audits, closed original whole-member readbacks, actual observer48, and already-ratified233.",
    original_or_retained_validator_builder_calls:0,original_observer_calls:0,
    original_native_source_type_calls:0,original_endpoint_calls:0,
    historical_verifier_reexecution:false,original_current_builder_result_reconstructed:false,
    binary_bytes_reread_by_reconciliation:false,
    binary_evidence_scope:"The six exact original binary identities are joined to Root's closed whole-byte readback; no new binary checker or compiler is executed.",
    automatic_retry_allowed:false,root_ratification_required:true};
  const counts={original_runtime_providers:233,prior_providers:233,admitted:3,providers:236,entered:5,
    rejected:2,source_rejected:2,held_source_objects:0,held_source_object_bytes:0,uninvoked:4,
    unresolved:0,no_source_entry:0,exclusions:1194,new_public_types:7,new_ordered_audits:7,
    total_object_bytes:135957416,held_source_consumption_delta:0};
  const priorReceipt=B.records.prior_adopter_receipt;
  const adoption={
    schema:"P196_FINITE196_NATIVE48_ROOT_RECONCILIATION_V1",
    status:"INDEPENDENT_NATIVE48_EVIDENCE_RECONCILED_PENDING_ROOT_RATIFICATION",
    ...histories,
    reconciliation:recovery,original_adopter_entry_outcome:"UNKNOWN",original_adopter_result:null,
    original_adopter_replay_authorized:false,origin:copy(S.origin),inventory:D.inventory.pin,custody:D.custody.pin,
    observer:OR.source,observer_plan:OR.plan,observer_input:OR.input,observer_result:D.observation.pin,
    observer_peer:D.observer_peer.pin,actual_observer_entry:D.observer_entry.pin,actual_observer_receipt:D.observer_receipt.pin,
    observer_postcheck:D.observer_postcheck.pin,actual_observer_invocations:1,complete_results:1,valid_results:1,
    original_job_log_requests:1,observer_execution:copy(B.observer_execution),
    prior_actual233:D.prior_providers.pin,prior_current1189:D.prior_current.pin,
    prior_native47_adoption:D.prior_adoption.pin,prior_native47_ratification:D.prior_ratification.pin,
    prior_native47_ratification_record:copy(R),prior_native47_observer_execution:copy(A.observer_execution),
    prior_native47_observer_result:A.observer_result,prior_native47_actual_observer_entry:A.actual_observer_entry,
    prior_native47_actual_observer_receipt:A.actual_observer_receipt,
    prior_native47_data_adopter_history:{source:priorReceipt.source,bindings:priorReceipt.bindings,
      input_map:priorReceipt.input_map,entry:priorReceipt.entry,result:priorReceipt.result,
      receipt:R.actual_adopter_receipt,peer:priorReceipt.full_peer,postcheck:priorReceipt.root_postcheck,
      actual_invocations:1,complete_results:1,qualification:"Already-ratified history, not reexecuted by recovery."},
    prior_native47_publication_history:copy(A.current_native47_publication_history),
    prior_native47_complete_validation_preflight:copy(A.complete_validation_preflight),
    prior_native47_syntax_only_preflight:copy(A.syntax_only_preflight),
    prior_native47_original_execution_authority:copy(A.original_execution_authority),
    historical_native47_source:B.historical_native47_source,historical_native47_bindings:B.historical_native47_bindings,
    historical_native47_input_map:B.historical_native47_input_map,
    original_execution_authority:{...copy(S.prior_authority),provider_count:233,total_object_bytes:134077296,manifest:D.manifest.pin},
    complete_validation_preflight:copy(B.actual_complete_validation_preflight),syntax_only_preflight:copy(B.actual_syntax_preflight),
    current_native48_publication_history:copy(B.current_native48_publication_history),
    native42_transport_history:copy(A.native42_transport_history),
    current_native48_transport_history:copy(B.current_transport_history),
    frozen_manifest_identity:copy(B.frozen_manifest_identity),current_native48_manifest_identity:D.manifest.pin,
    no_native41_adoption_invented:true,no_native44_adoption_invented:true,
    current_native48_activation_consumer_reuse:copy(B.current_activation_consumer_reuse),
    prior_native47_activation_consumer_reuse:copy(A.current_native47_activation_consumer_reuse),
    companion_physical_checkpoint:copy(B.actual_companion_checkpoint),
    companion_physical_readback:D.observer_companion_readback.pin,
    physical_checkpoint:copy(C.physical_checkpoint),physical_readback:D.physical_readback.pin,
    whole_member_readback:D.readback.pin,binary_full_readback:D.readback.pin,
    original_raw_tree:V.raw_tree,original_raw_tree_record:D.raw_tree_metadata.pin,
    comparisons:evidence.comparisons,findings:[],complete_batch:true,complete_partition:true,
    source_and_type_admissions:admissions,rejected_sources:copy(rejected),source_rejected_only:copy(rejected),
    consumed:copy(consumed),uninvoked:copy(uninvoked),unresolved_sources:[],no_source_entry:[],
    source_dispositions:states,selected_source_evidence:selectedEvidence,held_source_objects:[],
    original_uninvoked_records:uninvoked.map(s=>({pin:p("source_"+s.index+"/UNINVOKED.json"),
      record:copy(original("source_"+s.index+"/UNINVOKED.json"))})),
    held_source_recompilation_authorized:false,original_provider_count:233,admission_base_provider_count:233,
    provider_count_after_admission:236,prior_provider_scopes_unchanged:true,first233_complete_rows_literal:true,
    new_original_object_bytes:newBytes,provider_recompilations:0,original_failed_held_driver_credit:0,
    held_source_consumption_delta:0,counts,
    global_status:copy(A.global_status),closed_original_routes:copy(A.closed_original_routes),
    additional_prior_closed_routes:copy(A.additional_prior_closed_routes),
    current_closed_routes:{original_native48:true,original_job_log:true,original_observer48:true,
      original_adopter48:{entry:D.unknown_entry.pin,spent:true,outcome:"UNKNOWN",replay_allowed:false}},
    qualification:"All233 prior complete qualification rows and240 historical fields remain literal. Only original Native48 source plus full imported-type PASS records0/3/4 are appended. This separate reconciliation does not claim that the spent original data adopter returned or passed.",
    native48_route_owner:"Root owns this separate reconciliation entry and ratification. All original native, observer, log and spent-adopter routes remain closed."
  };
  for(const k of S.history_keys)exact(adoption[k],A[k],"complete retained historical field "+k);
  exact(adoption.reconciliation.original_spent_unknown.record_value,U,"whole UNKNOWN record retained literally");
  exact(adoption.original_adopter_entry_outcome,"UNKNOWN","no original builder completion fabricated");
  exact(adoption.source_and_type_admissions.map(r=>r.source),passed.map(i=>M.build_order[i].source),"only original successful source identities admitted");
  exact(adoption.consumed,states.filter(s=>s.consumed),"source consumption never reset");
  const adoptionDoc=wrap(adoption);
  const current={
    schema:"P196_CURRENT_ORIGINAL1194_CONSUMPTION_V1",
    status:"INDEPENDENT_NATIVE48_SOURCE_CONSUMPTION_UNION_PENDING_ROOT_RATIFICATION",
    prior_context:D.prior_current.pin,prior_count:1189,
    retained_held_type_qualification:A.prior_held_type_adoption,held_source_consumption_delta:0,
    native48_adoption:adoptionDoc.pin,native48_reconciliation:adoptionDoc.pin,
    native48_observation:D.observation.pin,native48_inventory:D.inventory.pin,
    recovery_entry:X.entry.pin,spent_unknown_adopter_entry:D.unknown_entry.pin,
    entered_native48:copy(consumed),entered_native48_count:5,native48_uninvoked:copy(uninvoked),
    native48_unresolved:[],native48_no_source_entry:[],excluded_source_ids:ids,count:1194,
    ordering:"SORTED_UNION_PRIOR1189_AND_EXACT_NATIVE48_SOURCE_CONSUMED_MARKERS",
    data_function_entry_added_to_source_ledger:false,source_or_provider_or_audit_execution_by_reconciliation:0,
    historical_registry_or_ledger_writes:0,original_endpoint_requests:0
  };
  exact(current.excluded_source_ids,[...new Set([...L.excluded_source_ids,...consumed.map(r=>r.source.git_blob)])].sort(),
    "exact source-only ledger union");
  exact(current.excluded_source_ids.filter(x=>!L.excluded_source_ids.includes(x)),consumed.map(r=>r.source.git_blob).sort(),
    "only five actual Lean source identities newly excluded");
  const currentDoc=wrap(current);
  const pool={
    schema:"P196_ACTUAL236_QUALIFIED_PROVIDER_TABLE_V1",
    status:"INDEPENDENT_NATIVE48_QUALIFIED_OBJECT_UNION_PENDING_ROOT_RATIFICATION",
    retained_actual233:D.prior_providers.pin,retained_native47_adoption:D.prior_adoption.pin,
    retained_held_type_adoption:A.prior_held_type_adoption,
    adoption:adoptionDoc.pin,reconciliation:adoptionDoc.pin,current1194:currentDoc.pin,
    recovery_entry:X.entry.pin,spent_unknown_adopter_entry:D.unknown_entry.pin,
    providers,
    counts:{prior_qualified:233,original_runtime_qualified:233,new_source_and_type_admissions:3,providers:236,
      total_object_bytes:135957416,new_object_bytes:newBytes,new_public_types:7,new_ordered_audits:7,
      held_source_consumption_delta:0,held_source_recompilations:0},
    binary_full_readback:{prior233:copy(P.binary_full_readback),native48:D.readback.pin},
    qualification:"First233 provider rows are literal. Three original48 source and imported-type passes are independently reconciled. The original data-adopter outcome remains UNKNOWN; no old source, type, observer, validator or builder is replayed."
  };
  exact(pool.providers.slice(0,233),P.providers,"output first233 complete rows literal");
  exact(pool.providers.reduce((n,r)=>n+r.object.bytes,0),135957416,"output complete object-byte sum");
  exact(pool.providers.slice(233),admissions,"output exactly three additions");
  const poolDoc=wrap(pool);
  return{
    schema:"P196_NATIVE48_SPENT_UNKNOWN_RECONCILIATION_RESULT_V1",
    status:"INDEPENDENT_DATA_ONLY_RECORDS_FOR_ROOT_RATIFICATION",
    documents:{adoption:adoptionDoc,current:currentDoc,providers:poolDoc},
    counts,complete_batch:true,original_adopter_outcome:"UNKNOWN",original_adopter_result:null,
    original_entry_spent:true,original_entry_replay_authorized:false,
    recovery_entry:X.entry.pin,recovery_peer:X.peer.pin,recovery_source:X.source.pin,
    evidence_validation:evidence,output_construction:{comparisons:checks.length,checks,findings:[]},
    execution:{original_or_retained_validators:0,original_or_retained_builders:0,observer:0,native:0,
      provider:0,source:0,driver:0,binary_checker:0,original_endpoints:0,refs:0,external_writes:0},
    root_action_required:"Publish these exact returned documents, independently check their rows and source-only union, and ratify the separate recovery. Do not relabel or retry the original UNKNOWN entry."
  };
}
