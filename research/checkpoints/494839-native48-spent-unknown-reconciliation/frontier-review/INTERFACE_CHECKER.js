"use strict";
function checkRecoveryFinalInterface(I,W,H){
  const checks=[],check=(v,name)=>checks.push({name,pass:!!v}),eq=(a,b,name)=>check(H.equal(a,b),name);
  for(const [k,w] of Object.entries(W))eq(H.textPin(w.raw),w.pin,"whole "+k);
  const F=JSON.parse(W.interface.raw),M=JSON.parse(I.input_map.raw),Y=JSON.parse(W.hydration_checks.raw);
  const subject={source:W.source.pin,input_map:I.input_map.pin,evidence_checker:W.evidence_checker.pin,
    unknown_entry:I.documents.unknown_entry.pin,unknown_record:I.documents.unknown_record.pin,
    prior_providers:I.documents.prior_providers.pin,prior_current:I.documents.prior_current.pin,
    prior_adoption:I.documents.prior_adoption.pin,prior_ratification:I.documents.prior_ratification.pin};
  eq(F.peer_contract.subject,subject,"exact complete subject object");
  eq(Object.keys(F.peer_contract.subject).sort(),Object.keys(subject).sort(),"all nine actual interface fields");
  eq(F.peer_contract.status,"CLOSED_NATIVE48_SPENT_UNKNOWN_RECOVERY_STATIC_REVIEW","final peer token");
  eq(F.peer_contract.findings,[],"peer findings required empty");
  for(const [k,v]of Object.entries(subject))eq(F.root_entry_template[k],v,"template exact "+k);
  eq([F.root_entry_template.authorized,F.root_entry_template.peer,F.root_entry_template_is_not_an_actual_entry],
    [false,null,true],"unbound template is not an authorization");
  eq([F.root_entry_template.automatic_retry_allowed,F.root_entry_template.original_or_retained_validator_builder_calls_authorized,
    F.root_entry_template.original_endpoint_calls_authorized,F.root_entry_template.source_type_or_native_calls_authorized],
    [false,0,0,0],"template grants no replay or native execution");
  eq(F.execution_envelope.keys,["entry","peer","source"],"only exact three whole wrappers");
  eq(F.current_authority,M.prior_authority,"only actual233 authority");
  eq(F.prospective_counts,M.prospective_only,"prospective counts remain separate");
  eq(F.partition,M.expected_partition,"actual mixed partition");
  eq([F.original_spent_event.outcome,F.original_spent_event.result,F.original_spent_event.entry_spent,F.original_spent_event.replay_authorized],
    ["UNKNOWN",null,true,false],"permanent spent UNKNOWN");
  for(const [k,role]of Object.entries({entry:"unknown_entry",record:"unknown_record",preentry_review:"unknown_preentry_review",hydration:"unknown_hydration",physical_readback:"unknown_physical_readback"}))
    eq(F.original_spent_event[k],I.documents[role].pin,"whole incident "+k);
  eq(F.output_contract.schema,"P196_NATIVE48_SPENT_UNKNOWN_RECONCILIATION_RESULT_V1","output schema exact");
  check(F.output_contract.ratification.includes("Root must independently check"),"separate Root ratification");
  check(F.output_contract.original_result.includes("UNKNOWN")&&F.output_contract.original_result.includes("null"),"no original outcome inferred");
  eq(F.closed_route_constraints,{original_or_retained_validator_builder_calls:0,observer_calls:0,native_source_type_calls:0,
    original_endpoint_calls:0,ref_calls:0,source_recompilations:0,automatic_retry:false},"all original routes closed");
  const hy=W.hydrator.raw;
  for(const [name,clause]of Object.entries({
    bound_reads:"require(reads<=93",bound_bytes:"require(bytes<=3706535",
    wrapper_hash:"H.equal(H.textPin(w.raw),pin)",role_count:"Object.keys(map.documents).length===100&&unique.size===92",
    byte_count:"reduce((n,p)=>n+p.bytes,0)===3673178",parallel:"i+=4",final:"reads===93&&bytes===3706535",
    input_return:"input:{schema:map.input_schema,input_map:mapWrapper,documents}"}))
    check(hy.includes(clause),"hydrator "+name);
  eq(Y.input_map,I.input_map.pin,"cached hydration exact bounded map");
  eq([Y.roles,Y.unique_documents,Y.whole_wrapper_reads,Y.whole_wrapper_bytes,Y.callback_reads,Y.maximum_parallel_reads],
    [100,92,93,3706535,93,4],"cached hydration limits");
  eq([Y.original_or_retained_validator_builder_calls,Y.observer_calls,Y.native_source_type_calls,Y.original_endpoint_calls,Y.ref_calls,Y.adoption_outputs_created],
    [0,0,0,0,0,0],"cached read-only hydration");
  check(!/\b(?:eval|Function|fetch)\s*\(|\btools\s*\./.test(hy),"hydrator has no dynamic or external calls");
  const R=JSON.parse(W.primary.raw);
  for(const[k,w]of Object.entries({source:W.source,input_map:I.input_map,interface:W.interface,constructor:W.constructor,
    evidence_checker:W.evidence_checker,preparation_checker:W.preparation_checker,preparation_input:W.preparation_input,preparation_checks:W.preparation_checks}))
    eq(R[k],w.pin,"primary exact "+k);
  eq([R.actual_reconciliation_entries,R.admission_outputs_created,R.original_adopter_outcome],[0,0,"UNKNOWN"],"primary remains uninvoked");
  const A=JSON.parse(W.author_map.raw),B=JSON.parse(W.author_append.raw),entries=[...A.entries,...B.entries];
  eq([A.entries.length,B.entries.length],[14,1],"exact author placement counts");
  eq(new Set(entries.map(x=>x.path)).size,entries.length,"unique author paths");
  const byPin=new Map(Object.values(W).map(w=>[w.pin.git_blob,w]));byPin.set(I.input_map.pin.git_blob,I.input_map);
  for(const e of entries){const w=byPin.get(e.pin.git_blob);check(!!w&&H.equal(w.pin,e.pin)&&H.equal(H.textPin(w.raw),e.pin),"whole delivery "+e.path);}
  return{schema:"P196_NATIVE48_RECOVERY_FINAL_INTERFACE_REVIEW_CHECKS_V1",comparisons:checks.length,checks,
    findings:checks.filter(x=>!x.pass),subject,actual_reconciliation_entries:0,hydrator_invocations:0,
    original_or_retained_validator_builder_calls:0,adoption_outputs_created:0};
}

