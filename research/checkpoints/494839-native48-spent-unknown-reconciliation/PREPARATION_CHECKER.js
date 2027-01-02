"use strict";
function checkNative48SpentUnknownRecoveryPreparation(I,H){
  const checks=[],test=(ok,label)=>{checks.push({label,pass:!!ok});if(!ok)throw Error("Native48 recovery preparation: "+label);},
    exact=(a,b,label)=>test(H.equal(a,b),label);
  exact(I.schema,"P196_NATIVE48_SPENT_UNKNOWN_RECOVERY_PREPARATION_INPUT_V1","separate preparation schema");
  const required=["composition","constructor","evidence_checker","evidence_checks","hydration_checks","hydrator","input_map","interface","preparation_history","source"];
  exact(Object.keys(I.documents).sort(),required,"complete preparation artifact roles");
  const D=I.documents;
  for(const k of required){test(typeof D[k].raw==="string","whole "+k);exact(H.textPin(D[k].raw),D[k].pin,"whole identity "+k);}
  const map=JSON.parse(D.input_map.raw),F=JSON.parse(D.interface.raw),C=JSON.parse(D.composition.raw),
    E=JSON.parse(D.evidence_checks.raw),Y=JSON.parse(D.hydration_checks.raw),P=JSON.parse(D.preparation_history.raw);
  exact(D.source.raw,D.evidence_checker.raw+D.constructor.raw,"complete source forward composition");
  exact(D.source.raw.slice(0,D.evidence_checker.raw.length),D.evidence_checker.raw,"whole evidence prefix retained");
  exact(D.source.raw.slice(D.evidence_checker.raw.length),D.constructor.raw,"whole constructor suffix retained");
  exact(D.source.raw.slice(0,D.source.raw.indexOf("\nconst NATIVE48_RECOVERY_EVIDENCE_CHECKER=")),D.evidence_checker.raw,"actual caller prefix slice is exact");
  exact(C.source,D.source.pin,"composition whole source");
  exact(C.parts,[{offset_utf16:0,role:"new_independent_current_evidence_checker",pin:D.evidence_checker.pin},
    {offset_utf16:D.evidence_checker.raw.length,role:"new_root_only_output_constructor",pin:D.constructor.pin}],"complete two-part composition and inverse");
  exact(C.declared_functions,["checkNative48SpentUnknownRecoveryEvidence","reconcileNative48SpentUnknownAdopter"],"two distinct new function names");
  exact([...D.source.raw.matchAll(/^function\s+([A-Za-z0-9_]+)\(/gm)].map(m=>m[1]),C.declared_functions,"only two function declarations");
  exact([...D.constructor.raw.matchAll(/^function\s+([A-Za-z0-9_]+)\(/gm)].map(m=>m[1]),["reconcileNative48SpentUnknownAdopter"],"only new constructor declaration in suffix");
  for(const pattern of[/\bfetch\s*\(/,/\beval\s*\(/,/\bFunction\s*\(/,/\btools\s*\./,/\bIO\s*\./,/\bspawn\s*\(/])
    test(!pattern.test(D.source.raw),"source contains no external/dynamic call "+String(pattern));
  exact([C.original_source_included,C.retained_validator_source_included,C.constructor_invocations_by_author],[false,false,0],"no historical executable prefix or constructor entry");
  const bindings={source:"source",input_map:"input_map",evidence_checker:"evidence_checker",
    evidence_checks:"evidence_checks",source_composition:"composition",constructor_part:"constructor",
    hydrator:"hydrator",hydrator_cached_checks:"hydration_checks",preparation_history:"preparation_history"};
  for(const [field,role]of Object.entries(bindings))exact(F[field],D[role].pin,"interface exact "+field);
  exact(F.entry,"reconcileNative48SpentUnknownAdopter(I,H,X)","only intended new constructor entry");
  exact(F.evidence_only_entry,"checkNative48SpentUnknownRecoveryEvidence(I,H)","metadata evidence callable named separately");
  exact(F.hydration_entry,"await hydrateNative48SpentUnknownRecovery(readWrapper,H)","bounded read-only hydrator named separately");
  exact(F.peer_contract.status,"CLOSED_NATIVE48_SPENT_UNKNOWN_RECOVERY_STATIC_REVIEW","exact constructor peer token");
  exact(F.peer_contract.findings,[],"exact empty peer findings");
  const expectedSubject={source:D.source.pin,input_map:D.input_map.pin,evidence_checker:D.evidence_checker.pin,
    unknown_entry:map.documents.unknown_entry,unknown_record:map.documents.unknown_record,
    prior_providers:map.prior_authority.providers,prior_current:map.prior_authority.current,
    prior_adoption:map.prior_authority.adoption,prior_ratification:map.prior_authority.ratification};
  exact(F.peer_contract.subject,expectedSubject,"every required reviewed subject pin");
  for(const k of Object.keys(expectedSubject))exact(F.root_entry_template[k],expectedSubject[k],"exact Root entry template "+k);
  exact(F.root_entry_template.entry,F.entry,"entry spelling matches actual constructor");
  exact([F.root_entry_template.schema,F.root_entry_template.status],
    ["P196_ROOT_NATIVE48_SPENT_UNKNOWN_RECOVERY_ENTRY_V1","ROOT_AUTHORIZED_SINGLE_BOUNDED_RECOVERY"],"literal Root entry schema/status");
  exact([F.root_entry_template.peer,F.root_entry_template.authorized,F.root_entry_template_is_not_an_actual_entry],[null,false,true],"template cannot authorize or masquerade as an actual entry");
  exact([F.root_entry_template.automatic_retry_allowed,F.root_entry_template.original_or_retained_validator_builder_calls_authorized,
    F.root_entry_template.original_endpoint_calls_authorized,F.root_entry_template.source_type_or_native_calls_authorized],[false,0,0,0],"no old or native execution grants");
  exact(F.execution_envelope.keys,["entry","peer","source"],"exact three whole envelope wrappers");
  exact(F.current_authority,map.prior_authority,"current233 remains the input authority");
  exact(F.prospective_counts,map.prospective_only,"236 union remains prospective in preparation");
  exact(F.partition,map.expected_partition,"exact original mixed partition");
  exact(F.original_spent_event.entry,map.documents.unknown_entry,"exact spent historical entry");
  exact(F.original_spent_event.record,map.documents.unknown_record,"exact saved UNKNOWN record");
  exact([F.original_spent_event.outcome,F.original_spent_event.result,F.original_spent_event.entry_spent,F.original_spent_event.replay_authorized],
    ["UNKNOWN",null,true,false],"unknown entry remains permanently spent");
  exact(E.input_map,D.input_map.pin,"whole current evidence report fixed input");
  exact([E.comparisons,E.findings,E.topic_count,E.outputs_created],[2875,[],8,0],"existing metadata check created no admission outputs");
  exact(E.derived_partition,{passed:[0,3,4],rejected:[1,6],uninvoked:[2,5,7,8],entered:[0,1,3,4,6],full_types:7,ordered_audits:7,new_object_bytes:1880120},"independent actual current partition");
  exact(E.original_adopter_outcome,"UNKNOWN","evidence report does not infer original success");
  exact(Y.source,D.hydrator.pin,"cached hydration check exact source");
  exact([Y.roles,Y.unique_documents,Y.unique_document_bytes,Y.whole_wrapper_reads,Y.whole_wrapper_bytes,Y.callback_reads,Y.maximum_parallel_reads],
    [100,92,3673178,93,3706535,93,4],"exact bounded hydration dimensions");
  exact(Y.adoption_outputs_created,0,"cached hydration creates no admission documents");
  exact(Y.findings,[],"cached hydration no findings");
  const literal=/const NATIVE48_RECOVERY_HYDRATION_MAP=(\{[^\n]+\});/.exec(D.hydrator.raw);
  test(!!literal,"hydrator has a literal immutable map");exact(JSON.parse(literal[1]),D.input_map.pin,"hydrator exact map literal");
  for(const pattern of[/\bfetch\s*\(/,/\beval\s*\(/,/\bFunction\s*\(/,/\btools\s*\./,/\bIO\s*\./])
    test(!pattern.test(D.hydrator.raw),"hydrator contains only supplied immutable read callback "+String(pattern));
  exact(P.final_checker,D.evidence_checker.pin,"preparation history final checker");
  exact(P.final_checks,D.evidence_checks.pin,"preparation history final checks");
  exact([P.original_or_retained_entries,P.admission_outputs_created],[0,0],"preparation correction never entered historical functions");
  exact(F.invocation_by_author.reconciliation_constructor,0,"constructor remains uninvoked by author");
  return{schema:"P196_NATIVE48_SPENT_UNKNOWN_RECOVERY_PREPARATION_CHECKS_V1",
    status:"COMPLETE_SOURCE_INTERFACE_HYDRATION_COMPOSITION_CHECKED_NO_CONSTRUCTOR_ENTRY",
    source:D.source.pin,input_map:D.input_map.pin,interface:D.interface.pin,comparisons:checks.length,checks,findings:[],
    actual_reconciliation_invocations:0,original_or_retained_function_invocations:0,admission_outputs_created:0};
}
