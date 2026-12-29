// @exec: {"yield_time_ms": 1000, "max_output_tokens": 1200}
"use strict";
/* Root launches this exact body after current source adoption, reservation and
 * durable preentry, then supervises the actual exec cell using top-level
 * functions.wait <= 1000 ms and termination at the armed absolute deadline.
 * No generic supervisor or tools.* wait is an execution substitute. */
const KEY="rootOriginal196CurrentBaseRecurrentPermutationTrial0001";
const FROZEN={"adapter":{"bytes":40257,"sha256":"c721e8b790e1cb369a4132ac9f84578a01a8e1cd4d18d90945e76123236919b2","git_blob":"d4e0f2d7c5da5f5e04c58cf99208bb849299e60d"},"hash":{"bytes":3397,"sha256":"30ad54e9d0ef632f4b36ccd1ac4f1225b951ff998bcff2ec6c0121c2e8e831d0","git_blob":"35c36f23cc7ee9bffedbfbd0263d22cd693dc44f"},"policy":{"maxResultBytes":2097152,"maxFiniteStates":17496,"maxBuildTransitions":332424,"maxActions":250000,"maxProductRows":100000,"maxSafetyRows":50000,"maxImplications":100000,"maxForcedSlots":20000,"maxForbiddenSlots":100000,"maxWallMilliseconds":15000,"maxOutputBytes":33554432,"maxConflictSupportRows":10000,"maxRefinementRequests":512},"admission_scope":"rootOriginal196RecurrentPermutationInputAdmission0001","outer_deadline_cap_ms":20000};

if(load(KEY+"Entered"))throw new Error("Current product scope is permanently closed");
store(KEY+"Entered",true);
store(KEY+"Entry",{scope:KEY,closed_before_validation:true,factory_calls:0,
  run_calls:0,input_reads:0,input_parses:0,old_scope_entries:0});
let factoryCalls=0,runCalls=0;
try{
  const p=load(KEY+"Prepared"),hex=/^[0-9a-f]{40}$/;
  if(!p || p.scope!==KEY ||
    p.status!=="ROOT_PREPARED_ONCE_CURRENT_BASE_RECURRENT_PERMUTATION" ||
    p.source_and_review_readback_pass!==true || p.preentry_readback_pass!==true ||
    !hex.test(p.Root_source_adoption_commit) || !hex.test(p.Root_reservation_commit) ||
    !hex.test(p.preentry_commit) || !p.outerControl ||
    p.outerControl.reservation_commit!==p.Root_reservation_commit ||
    p.binding?.reservation_commit!==p.Root_reservation_commit ||
    p.outerControl.outer_termination_armed!==true)
    throw new Error("Genuine separately reviewed and reserved product preparation");
  const hashRaw=load(KEY+"HashSourceRaw");
  if(typeof hashRaw!=="string")throw new Error("Authenticated hash helper absent");
  // Root independently authenticates this helper before launch. This self-readback
  // is a consistency check, not a substitute for that source authority.
  const H=eval(hashRaw+";({describe})");
  const same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
  const exact=(raw,pin,label)=>{
    if(typeof raw!=="string" || !same(H.describe(raw),pin))
      throw new Error("Exact source identity: "+label);
    return raw;
  };
  exact(hashRaw,FROZEN.hash,"metadata hash helper");
  const adapterRaw=exact(load(KEY+"AdapterSourceRaw"),FROZEN.adapter,"current product adapter");
  exact(load(KEY+"LaunchSourceRaw"),p.outerControl.controller_source,"actual top-level launch");
  if(!same(p.outerControl.trial_adapter_source,FROZEN.adapter) ||
    JSON.stringify(p.policy)!==JSON.stringify(FROZEN.policy) ||
    p.outerControl.cooperative_wall_limit_ms!==FROZEN.policy.maxWallMilliseconds)
    throw new Error("Exact bounded current source and policy");
  const now=Date.now();
  if(!Number.isSafeInteger(now) ||
    !Number.isSafeInteger(p.outerControl.absolute_deadline_epoch_ms) ||
    p.outerControl.absolute_deadline_epoch_ms<=now ||
    p.outerControl.absolute_deadline_epoch_ms-now>FROZEN.outer_deadline_cap_ms)
    throw new Error("Actually armed bounded absolute deadline");
  const admission=load(FROZEN.admission_scope+":accepted_admission");
  const progress=load(FROZEN.admission_scope+":progress");
  if(!admission || !progress || progress.phase!=="CLOSED_PASS" ||
    progress.closed!==true || progress.counts?.immutable_reads_completed!==4 ||
    progress.counts?.whole_identities_verified!==4 ||
    progress.counts?.payload_parses_completed!==4 ||
    progress.counts?.metadata_publications_completed!==2 ||
    admission.Root_admission_commit!==p.binding.input_admission_commit ||
    !same(admission.Root_admission_record,p.binding.input_admission_record))
    throw new Error("Exact retained accepted current DATA capability");
  store(KEY+"PreparedSnapshot",{scope:KEY,Root_source_adoption_commit:p.Root_source_adoption_commit,
    Root_reservation_commit:p.Root_reservation_commit,preentry_commit:p.preentry_commit,
    adapter:FROZEN.adapter,controller:p.outerControl.controller_source,
    policy:p.policy,input_admission_commit:admission.Root_admission_commit,
    input_admission_record:admission.Root_admission_record,
    absolute_deadline_epoch_ms:p.outerControl.absolute_deadline_epoch_ms});
  const factory=eval(adapterRaw+";makeOriginal196CurrentBaseRecurrentPermutationTrial");
  factoryCalls=1;
  store(KEY+"FactoryClosedBeforeEntry",{factory_calls:factoryCalls,run_calls:0});
  const trial=factory({admission,outerControl:p.outerControl});
  runCalls=1;
  store(KEY+"RunClosedBeforeEntry",{factory_calls:factoryCalls,run_calls:runCalls});
  const out=trial.runOnce(p.binding,p.policy);
  if(!out || typeof out.canonical_raw!=="string" ||
    !Number.isSafeInteger(out.bytes) || out.bytes<0 ||
    out.bytes>FROZEN.policy.maxOutputBytes ||
    out.independent_whole_output_hash_required!==true ||
    out.immutable_output_custody_required_before_semantic_parse!==true ||
    out.trial_instance_closed!==true || out.proofAcceptance!==false)
    throw new Error("Complete returned canonical output required");
  store(KEY+"OutputRaw",out.canonical_raw);
  store(KEY+"ReturnedEnvelope",out);
  store(KEY+"Completed",{scope:KEY,status:"RETURNED_COMPLETE_BYTES_PENDING_WHOLE_CUSTODY",
    declared_output_bytes:out.bytes,factory_calls:factoryCalls,run_calls:runCalls,
    output_parse_count:0,whole_output_hash_count:0,scope_closed:true,
    input_reads:0,input_parses:0,old_scope_entries:0,proofAcceptance:false});
  text({scope:KEY,status:"RETURNED_COMPLETE_BYTES_PENDING_WHOLE_CUSTODY",
    declared_output_bytes:out.bytes,scope_closed:true,output_parse_count:0,
    whole_output_custody_required:true,proofAcceptance:false});
}catch(error){
  store(KEY+"Failure",{scope:KEY,scope_closed:true,
    name:String(error?.name??"Error"),message:String(error?.message??error).slice(0,1200),
    factory_calls:factoryCalls,run_calls:runCalls,input_reads:0,input_parses:0,
    old_scope_entries:0,automatic_retry:false,retained_values_are_not_cleared:true,
    proofAcceptance:false});
  throw error;
}
