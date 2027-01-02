
/* Root alone invokes this pure data builder after distinct source review.
   The validation function above is separately callable without constructing adoption documents. */
function buildHeldNative38Type1Adoption(input){
 const verified=checkHeldNative38Type1AdoptionInputs(input),d=verified.documents,D=input.documents,B=verified.bindings;
 const clone=x=>JSON.parse(JSON.stringify(x));
 const pack=x=>{const raw=JSON.stringify(x,null,2)+"\n";return{raw,pin:textPin(raw)};};
 const must=(x,label)=>{if(!x)throw Error(label);};
 const prior=d.prior_providers,current=d.prior_consumption,o=d.observation;
 const admitted=clone(o.qualification_candidates);
 const rows=clone(prior.providers).concat(admitted);
 must(equal(rows.slice(0,203),prior.providers),"First203 complete provider rows remain literal");
 must(equal(rows.slice(203),o.qualification_candidates),"Only the two complete actual observer candidates are appended");
 must(rows.length===205&&new Set(rows.map(x=>x.module)).size===205,"Exact disjoint205 provider union");
 must(rows.reduce((n,x)=>n+x.object.bytes,0)===116076432,"Exact existing source-object byte total");
 const histories={};
 for(const [key,value]of Object.entries(d.prior_adoption))if(key.endsWith("_history"))histories[key]=clone(value);
 const dualProvenance=admitted.map(x=>({module:x.module,source:x.source,object:x.object,
   original_source_API:x.original_source_API,original_source_peer:x.original_source_peer,
   original_source_run:x.original_run,original_source_receipt:x.original_source_receipt,
   original_failed_type_receipt:x.original_failed_type_receipt,
   corrected_driver:x.driver,corrected_type_contract:x.corrected_type_contract,
   corrected_type_run:x.imported_type_original_run,corrected_type_receipt:x.corrected_type_receipt,
   source_consumption_delta:0,source_recompilations:0,old_failed_driver_credit:0}));
 const adoption={
   schema:"P196_HELD_NATIVE38_TYPE1_ROOT_ADOPTION_V1",
   status:"VERIFIED_COMPLETE_HELD_SOURCE_AND_CORRECTED_TYPE_UNION",
   prior_actual203:D.prior_providers.pin,prior_current1146:D.prior_consumption.pin,
   prior_adoption:D.prior_adoption.pin,prior_ratification:D.prior_ratification.pin,
   manifest:D.manifest.pin,contract:D.contract.pin,dependencies:D.dependencies.pin,
   observer:D.observer_source.pin,observer_plan:D.observer_plan.pin,observer_input:D.observer_input.pin,
   observation:D.observation.pin,observer_entry:D.observer_entry.pin,
   observer_receipt:D.observer_receipt.pin,observer_peer:D.observer_peer.pin,
   original_source_authority:clone(d.manifest.original_authority),
   corrected_type_origin:clone(B.type_origin),
   original_provider_count:203,provider_count_after_admission:205,
   newly_qualified_existing_source_object_bytes:2528296,
   total_original_source_object_bytes:116076432,
   source_and_type_admissions:admitted,
   exact_observer_candidate_rows_retained:true,
   source_and_type_provenance:dualProvenance,
   source_type_API_policy:"The original whole source API and source peer remain under original_source_API/original_source_peer. The separate corrected_type_contract binds the exact complete type, repaired driver, driver inverse and peer. No fabricated replacement source API or credit for the old failed driver is introduced.",
   type_dispositions:clone(o.type_dispositions),
   rejected:clone(o.rejected),uninvoked:clone(o.uninvoked),unresolved:clone(o.unresolved),
   complete_batch:true,complete_partition:true,
   comparisons:verified.comparisons,findings:[],
   current_source_consumption:{before:D.prior_consumption.pin,after:D.prior_consumption.pin,count:1146,delta:0,raw_bytes_unchanged:true},
   original_held_records_retained:clone(d.prior_adoption.held_source_objects),
   retained_prior_histories:histories,
   retained_native38_execution:clone(d.prior_ratification.execution),
   current_type_original_documents:{run:D.run.pin,jobs:D.jobs.pin,result:D.result.pin,
     inventory:D.inventory.pin,activation:D.activation.pin,custody:D.custody.pin,
     whole_member_readback:D.member_readback.pin,physical_path_readback:D.physical_path_readback.pin,
     checkpoint:clone(B.physical_checkpoint)},
   binary_full_readback:{prior203:clone(prior.binary_full_readback),held_native38_type1:D.member_readback.pin},
   original196:d.prior_ratification.original196,
   unrestricted_all_N_DFA:d.prior_ratification.unrestricted_all_N_DFA,
   prior_provider_scopes_unchanged:true,source_recompilations:0,provider_recompilations:0,
   imported_driver_reexecutions_by_builder:0,original_endpoint_requests:0,
   original_failed_driver_credit:0,
   actual_observer_history:{entry:D.observer_entry.pin,result:D.observation.pin,
     receipt:D.observer_receipt.pin,peer:D.observer_peer.pin,
     invocations:d.observer_receipt.observer_invocations,complete_results:1,valid_results:1},
   original_type_execution:{source_invocations:d.custody.source_compiler_invocations,
     corrected_type_invocations:d.custody.type_compiler_invocations,
     accepted_provider_invocations:d.custody.prior_provider_compiler_invocations,
     original_job_log_requests:d.custody.original_log_requests,
     additional_source_consumptions:d.custody.source_consumption_delta},
   qualification:"Exact original Native38 source proofs and held source objects plus the distinct actual corrected complete imported-type run. Both historical failed type receipts remain literal. First203 whole rows and current1146 raw bytes are unchanged. This data-only result requires separate Root ratification; it does not enlarge any prior source, type or mathematical scope."
 };
 const adoptionDocument=pack(adoption);
 const providerTable={
   schema:"P196_ACTUAL205_QUALIFIED_PROVIDER_TABLE_V1",
   status:"ACTUAL_COMPLETE_HELD_NATIVE38_TYPE1_PARTITION_ADOPTED",
   retained_actual203:D.prior_providers.pin,
   retained_native38_adoption:D.prior_adoption.pin,
   adoption:adoptionDocument.pin,current1146:D.prior_consumption.pin,
   providers:rows,
   counts:{prior_qualified:203,new_held_source_and_corrected_type_admissions:2,
     providers:205,total_object_bytes:116076432,newly_qualified_existing_object_bytes:2528296,
     new_source_objects:0,new_public_types:2,new_ordered_audits:2,new_source_consumptions:0},
   binary_full_readback:clone(adoption.binary_full_readback),
   qualification:"First203 full provider rows are literal. The two appended full observer candidate rows preserve original source/object/API/failure history and the distinct corrected type contract. No source replay, new source consumption, or speculative source API replacement occurs."
 };
 const providersDocument=pack(providerTable);
 const currentDocument={raw:D.prior_consumption.raw,pin:clone(D.prior_consumption.pin)};
 must(equal(textPin(currentDocument.raw),D.prior_consumption.pin),"Current1146 bytes and pin remain unchanged");
 must(equal(JSON.parse(currentDocument.raw),current),"No source ledger mutation");
 must(equal(providerTable.providers.slice(0,203),prior.providers),"Serialized provider prefix stays literal");
 must(equal(providerTable.providers.slice(203),o.qualification_candidates),"Serialized appended rows are exactly measured candidates");
 must(equal(adoption.original_held_records_retained,d.prior_adoption.held_source_objects),"Original held/failure records remain literal");
 for(const [key,value]of Object.entries(histories))must(equal(value,d.prior_adoption[key]),"Literal retained history "+key);
 return{
   schema:"P196_HELD_NATIVE38_TYPE1_ADOPTION_DOCUMENT_RESULT_V1",
   status:"COMPLETE_DATA_ONLY_HELD_TYPE_ADOPTION_DOCUMENTS_BUILT",
   documents:{adoption:adoptionDocument,current:currentDocument,providers:providersDocument},
   counts:{prior_providers:203,admitted:2,providers:205,consumed:0,exclusions:1146,
     source_entries:0,corrected_type_entries:2,public_types:2,ordered_audits:2,
     newly_qualified_existing_object_bytes:2528296,total_object_bytes:116076432,
     rejected:0,uninvoked:0,unresolved:0},
   complete_batch:true,
   execution:{observer:0,native:0,provider:0,source:0,driver:0,original_endpoints:0,refs:0,writes:0},
   root_action_required:"Root must independently review this data-only builder, invoke it once, verify the exact documents and unchanged current1146, then ratify/publish. Its return does not perform external adoption or mutate refs."
 };
}
