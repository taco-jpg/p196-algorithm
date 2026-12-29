/* SOURCE ONLY: distinct hosted recurrent-product scope0002.
 * Four current-job input parses follow exact local whole-byte custody.
 * Root_scope_commit names the current reservation checkpoint, not a claim
 * that this local parsed capability has external immutable acceptance.
 * Mathematical product, safety and Horn queues retain their reviewed source.
 */
export function makeOriginal196HostedRecurrentPermutationTrial0002(capabilities) {
  "use strict";
  function ownRecord(value, keys, name) {
    if (value === null || typeof value !== "object" || Array.isArray(value))
      throw new TypeError(name + ": plain record required");
    const proto = Object.getPrototypeOf(value);
    if (proto !== Object.prototype && proto !== null) throw new TypeError(name + ": prototype");
    const descriptors = Object.getOwnPropertyDescriptors(value);
    const actual = Reflect.ownKeys(descriptors);
    if (actual.length !== keys.length ||
        actual.some(k => typeof k !== "string" || !keys.includes(k)))
      throw new TypeError(name + ": exact keys");
    for (const key of keys) if (!Object.hasOwn(descriptors[key], "value"))
      throw new TypeError(name + ": data properties required");
    return value;
  }
  function sourcePin(value, name) {
    ownRecord(value, ["bytes","sha256","git_blob"], name);
    if (!Number.isSafeInteger(value.bytes) || value.bytes <= 0 ||
        typeof value.sha256 !== "string" || !/^[0-9a-f]{64}$/.test(value.sha256) ||
        typeof value.git_blob !== "string" || !/^[0-9a-f]{40}$/.test(value.git_blob))
      throw new TypeError(name + ": exact source pin required");
    return Object.freeze({...value});
  }
const SCOPE = "original196-recurrent-product-hosted-0002";
const ADMISSION_SCOPE = "original196-recurrent-product-hosted-inputs-0002";
const DATA_AUTHORITY = Object.freeze({
  "commit": "ea8e260133a4c7c75f118e8caf7f405e973b94e3",
  "tree": "5fac3aefaa1aa4f6795506c67f62b3564a0c7c84",
  "manifest": {
    "bytes": 3800,
    "sha256": "f641a7009b97539644f06faf28793217f3575c584cb33bc6a7a9aa7bdb0cbde0",
    "git_blob": "4820c2a5d9425e526565a7fe0bbd13e9bc59ffb2"
  }
});
const FACTOR_SOURCE = Object.freeze({
  "commit": "b1b522211045285ca1a3f83c7da57023f5c5d0c4",
  "bytes": 4087,
  "sha256": "368a46a59da7f8852e3832ee70739f963d649b0a91747e584cb90e9103a9718d",
  "git_blob": "2690f6b2196d0404bd9c25478a06f7185e576b82"
});
const INPUT_FILES = Object.freeze([
  {
    "path": "reachable_transition_table.json",
    "bytes": 275858,
    "sha256": "3f72d4bad4b016d114c32a9f6ea8be7dec03cefb3068fd3677f726fffbf40232",
    "git_blob": "5fee9e97660c8cf1d92d93f831d547dac7619ab5"
  },
  {
    "path": "reachable_observed_cells.json",
    "bytes": 329545,
    "sha256": "4a2b9a0d309ec38520a287598abce5d8b6aae6c11c9418fe8898ae69237d8bf3",
    "git_blob": "d84b7c13a89b55e04abdc8f3f0578444e9a780e1"
  },
  {
    "path": "reachable_state_origins.json",
    "bytes": 700560,
    "sha256": "ff338ca3b9081fa1a3f3fa9aa3c6657e73b4c49ae04e0f8468530886735efcea",
    "git_blob": "be3b3ff98affdbde0cc5cb0c8eff2de719074d83"
  },
  {
    "path": "physical.json",
    "bytes": 93758,
    "sha256": "de8865837b158a2eb06bc0c634e6a8c73c6f298460bda78f5ac2fac0889a50e0",
    "git_blob": "95689103424b6400e1a01219aaee900cfab26aed"
  }
]);
const POLICY_CEILINGS = Object.freeze({
  "maxResultBytes": 2097152,
  "maxFiniteStates": 17496,
  "maxBuildTransitions": 332424,
  "maxActions": 250000,
  "maxProductRows": 100000,
  "maxSafetyRows": 50000,
  "maxImplications": 100000,
  "maxForcedSlots": 20000,
  "maxForbiddenSlots": 100000,
  "maxWallMilliseconds": 15000,
  "maxOutputBytes": 33554432,
  "maxConflictSupportRows": 10000,
  "maxRefinementRequests": 512
});
const HARD = Object.freeze({...POLICY_CEILINGS});
const OUTPUT_SCHEMA = "p196.original196.current_base_recurrent_permutation_hosted_trial0002.v1";
const TRIAL_CLOSED = "FINITE_COMPLETION_CLOSED_UNVERIFIED";
const COMPLETION_BINDINGS = Object.freeze({
  schema: "p196.original196.current_base_recurrent_permutation.hosted_source0002.v1",
  dataAuthority: DATA_AUTHORITY, factorSource: FACTOR_SOURCE,
  saturationDonor: "88ce96c37ff9c9819ceec139e2e62903e9bb85b4",
  saturationDonorGit: "2e62b46cbc20b6df16c0e95566084d72d4edce7d",
  sinkFULL: "023186ff7743e390dc3a20433770ff30a8e489b5",
  currentBaseStates: 2916, phaseStates: 6, fullProductStates: 17496,
  alphabet: 19, legalTransitionCells: 332424,
  construction: "code(q,g)=6*q+g; delta(code(q,g),a)=code(savedDelta(q,a),phaseStep(g,a))",
  originalNumericSupplierInvocations: 0, oldRelationsRestored: false,
  freshFinalLabelsRequired: true, filterMasksUsedAsConstraints: false,
  proofAcceptance: false, original196Resolved: false
});
const ACTION_A = Object.freeze([1,0,3,2,5,4]);
const ACTION_B = Object.freeze([2,4,0,5,1,3]);
function phaseStep(g, symbol) {
  return symbol === 1 || symbol === 10 ? ACTION_A[g] :
    symbol === 4 || symbol === 6 || symbol === 12 || symbol === 13 ?
      ACTION_B[g] : g;
}
function fail(message) { throw new TypeError(message); }
function need(value, message) { if (!value) fail(message); }
function record(value, keys, name) {
  need(value !== null && typeof value === "object" && !Array.isArray(value),
    name + ": plain object required");
  const proto = Object.getPrototypeOf(value);
  need(proto === Object.prototype || proto === null, name + ": prototype");
  const ds = Object.getOwnPropertyDescriptors(value), actual = Reflect.ownKeys(ds);
  need(actual.length === keys.length &&
    actual.every(k => typeof k === "string" && keys.includes(k)),
    name + ": exact keys");
  for (const k of keys) need(Object.hasOwn(ds[k], "value"), name + ": data property");
  return value;
}
function nat(value, maximum, name) {
  need(typeof value === "number" && Number.isSafeInteger(value) &&
    !Object.is(value, -0) && value >= 0 && value <= maximum, name + ": natural bound");
  return value;
}
function pin(value, name) {
  record(value, ["bytes", "sha256", "git_blob"], name);
  nat(value.bytes, HARD.maxResultBytes, name + ".bytes");
  need(typeof value.sha256 === "string" && typeof value.git_blob === "string" &&
    /^[0-9a-f]{64}$/.test(value.sha256) && /^[0-9a-f]{40}$/.test(value.git_blob),
    name + ": digest syntax");
  return value;
}
function equalPin(actual, expected, name) {
  for (const k of ["bytes", "sha256", "git_blob"])
    need(actual[k] === expected[k], name + ": " + k);
}
function constants(actual, expected, name) {
  record(actual, Object.keys(expected), name);
  for (const k of Object.keys(expected))
    need(actual[k] === expected[k], name + "." + k);
}
function centered(c) {
  if (c === null) return 0;
  nat(c, 18, "center"); need(c % 2 === 0, "even center required");
  return c / 2 + 1;
}
function centerOf(slot) { return slot === 0 ? null : 2 * (slot - 1); }
function nextMonitor(m, q) {
  nat(m, 3, "monitor"); nat(q, 18, "pair symbol");
  if (m === 0) return q <= 9 ? 1 : q === 11 ? 2 : 3;
  if (m === 1) return q <= 9 ? 1 : 3;
  if (m === 2) return q === 0 || q === 11 ? 2 : 3;
  return 3;
}
function badTerminal(m, c) {
  const applicable = !(m === 0 && (c === null || c === 0));
  return applicable && (((m === 0 || m === 1) && (c === null || c <= 9)) ||
    (m === 2 && (c === null || c === 0)));
}

  ownRecord(capabilities, ["admission","outerControl"], "product capabilities");
  const a = ownRecord(capabilities.admission, [
    "schema","kind","scope","Root_scope_commit","local_admission_record",
    "data_publication","files","input_parse_counts","whole_identity_verified",
    "no_input_mutation","semantic_acceptance"
  ], "Root-owned current DATA admission");
  const ctl = ownRecord(capabilities.outerControl, [
    "schema","status","scope","reservation_commit","attempt","controller_source",
    "trial_adapter_source","absolute_deadline_epoch_ms","cooperative_wall_limit_ms",
    "outer_termination_armed","unknown_outcome_closes_scope","automatic_retry",
    "claims_hosted_address_space_limit"
  ], "outer termination control");
  if(a.schema !== "p196.original196.recurrent_permutation.hosted_local_data_admission.v1" ||
     a.kind !== "CURRENT_JOB_WHOLE_VERIFIED_ONCE_PARSED_DATA" ||
     a.scope !== ADMISSION_SCOPE || a.whole_identity_verified !== true ||
     a.no_input_mutation !== true || a.semantic_acceptance !== false ||
     typeof a.Root_scope_commit !== "string" ||
     !/^[0-9a-f]{40}$/.test(a.Root_scope_commit))
    throw new TypeError("Genuine distinct whole-data admission required");
  sourcePin(a.local_admission_record, "input admission record");
  ownRecord(a.data_publication, ["commit","tree","manifest"], "input DATA publication");
  if(a.data_publication.commit !== DATA_AUTHORITY.commit ||
     a.data_publication.tree !== DATA_AUTHORITY.tree)
    throw new TypeError("Exact saved DATA publication");
  sourcePin(a.data_publication.manifest,"DATA manifest");
  for(const key of ["bytes","sha256","git_blob"])
    if(a.data_publication.manifest[key] !== DATA_AUTHORITY.manifest[key])
      throw new TypeError("Exact DATA manifest identity");
  if(!Array.isArray(a.files) || a.files.length !== INPUT_FILES.length)
    throw new TypeError("Four exact current inputs required");
  ownRecord(a.input_parse_counts, INPUT_FILES.map(x=>x.path), "current input parse counts");
  const admitted = Object.create(null);
  for(let i=0;i<INPUT_FILES.length;i++){
    const expected=INPUT_FILES[i], supplied=ownRecord(a.files[i],
      ["path","identity","value"], "parsed input capability");
    if(supplied.path !== expected.path || a.input_parse_counts[expected.path] !== 1)
      throw new TypeError("Ordered one-parse input capability");
    sourcePin(supplied.identity,"parsed input identity");
    for(const key of ["bytes","sha256","git_blob"])
      if(supplied.identity[key] !== expected[key])
        throw new TypeError("Exact parsed input identity");
    admitted[expected.path]=supplied.value;
  }
  if(ctl.schema !== "p196.original196.recurrent_permutation.hosted_outer_control.v1" ||
     ctl.status !== "ROOT_RESERVED_CURRENT_BASE_RECURRENT_PERMUTATION_HOSTED_WITH_ARMED_TERMINATION" ||
     ctl.scope !== SCOPE || ctl.attempt !== 1 ||
     ctl.outer_termination_armed !== true || ctl.unknown_outcome_closes_scope !== true ||
     ctl.automatic_retry !== false || ctl.claims_hosted_address_space_limit !== true ||
     typeof ctl.reservation_commit !== "string" ||
     !/^[0-9a-f]{40}$/.test(ctl.reservation_commit) ||
     !Number.isSafeInteger(ctl.absolute_deadline_epoch_ms) ||
     !Number.isSafeInteger(ctl.cooperative_wall_limit_ms) ||
     ctl.cooperative_wall_limit_ms < 1 || ctl.cooperative_wall_limit_ms > 15000)
    throw new TypeError("Distinct reviewed bounded outer controller required");
  const control=Object.freeze({...ctl,
    controller_source:sourcePin(ctl.controller_source,"controller source"),
    trial_adapter_source:sourcePin(ctl.trial_adapter_source,"adapter source")});
  const admission=Object.freeze({...a,
    local_admission_record:sourcePin(a.local_admission_record,"input admission record")});
  // The separately reviewed hosted caller verifies all exact source and DATA
  // bytes, owns these newly parsed local objects, and excludes mutation.
  const dateNow = Date.now.bind(Date);
  let lastClock = null, entered = false, capturedRaw = null, capturedBytes = null;
  let outputSerializationCalls = 0;
  const performance = Object.freeze({
    now() {
      const value = dateNow();
      if (!Number.isSafeInteger(value) || value < 0 ||
          (lastClock !== null && value < lastClock))
        throw new Error("Wall clock unavailable or moved backwards; no accepted trial result");
      if (value >= control.absolute_deadline_epoch_ms)
        throw new Error("Outer absolute deadline reached; no accepted trial result");
      lastClock = value;
      return value;
    }
  });
  const Buffer = Object.freeze({
    byteLength(text, encoding) {
      if (!entered || typeof text !== "string" || encoding !== "utf8")
        throw new TypeError("Exact UTF-8 output measurement only");
      outputSerializationCalls++;
      if (outputSerializationCalls !== 1)
        throw new Error("Unexpected repeated output serialization");
      let bytes = 0;
      for (const ch of text) {
        const point = ch.codePointAt(0);
        bytes += point < 0x80 ? 1 : point < 0x800 ? 2 : point < 0x10000 ? 3 : 4;
      }
      // Capture the exact JSON.stringify text measured by the unchanged core.
      // It still needs independent whole-byte hashing and immutable custody.
      capturedRaw = text; capturedBytes = bytes;
      return bytes;
    }
  });

function policyOf(raw) {
  record(raw,Object.keys(POLICY_CEILINGS),"current product policy");
  const out={};
  for(const key of Object.keys(POLICY_CEILINGS)){
    out[key]=nat(raw[key],POLICY_CEILINGS[key],"policy."+key);
    need(out[key]>0,"positive allowance");
  }
  need(out.maxProductRows>=2 && out.maxResultBytes>=1399721,
    "two physical roots and complete admitted input allowance");
  return Object.freeze(out);
}
function authorityOf(raw) {
  record(raw,["schema","status","scope","reservation_commit","attempt",
    "Root_input_scope_commit","local_input_admission_record","source_data_commit",
    "source_data_manifest","factor_source","semantic_acceptance",
    "automatic_refinement_queries"],"current trial binding");
  need(raw.schema==="p196.original196.current_base_recurrent_permutation.hosted_binding0002.v1" &&
    raw.status==="ROOT_RESERVED_ONCE_CURRENT_BASE_RECURRENT_PERMUTATION_HOSTED0002" &&
    raw.scope===SCOPE && raw.reservation_commit===control.reservation_commit &&
    raw.attempt===1,"exact separately reserved current trial");
  need(raw.Root_input_scope_commit===admission.Root_scope_commit &&
    raw.source_data_commit===DATA_AUTHORITY.commit,"current input receipt and DATA authority");
  pin(raw.local_input_admission_record,"bound admission record");
  equalPin(raw.local_input_admission_record,admission.local_admission_record,"admission record");
  pin(raw.source_data_manifest,"bound DATA manifest");
  equalPin(raw.source_data_manifest,DATA_AUTHORITY.manifest,"DATA manifest");
  pin(raw.factor_source,"bound factor source");
  equalPin(raw.factor_source,FACTOR_SOURCE,"exact coordinate source");
  need(raw.semantic_acceptance===false && raw.automatic_refinement_queries===false,
    "source trial is not a proof or a query authorization");
  return {
    schema:raw.schema,status:raw.status,scope:raw.scope,
    reservation_commit:raw.reservation_commit,attempt:1,
    Root_input_scope_commit:raw.Root_input_scope_commit,
    local_input_admission_record:{...raw.local_input_admission_record},
    source_data_commit:raw.source_data_commit,
    source_data_manifest:{...raw.source_data_manifest},
    factor_source:{...raw.factor_source},
    semantic_acceptance:false,automatic_refinement_queries:false
  };
}
function readCurrentInputs(policy,started) {
  const table=admitted["reachable_transition_table.json"];
  const observed=admitted["reachable_observed_cells.json"];
  const states=admitted["reachable_state_origins.json"];
  const physical=admitted["physical.json"];
  const checkClock=()=>{
    need(performance.now()-started<policy.maxWallMilliseconds,
      "bounded DATA admission exceeded cooperative wall allowance");
  };
  need(Array.isArray(table) && table.length===2916*19 &&
    Array.isArray(observed) && observed.length===2916*19 &&
    Array.isArray(states) && states.length===2916,"exact saved current DFA dimensions");
  for(let i=0;i<table.length;i++){
    if((i&127)===0)checkClock();
    nat(table[i],2915,"current delta");
    need(typeof observed[i]==="boolean","current observed-cell provenance");
  }
  const pairKeys=new Set();
  for(let i=0;i<states.length;i++){
    if((i&127)===0)checkClock();
    const s=record(states[i],["finiteState","baseFiniteState","filterState",
      "originKind","originalStateKey","baseDecimal","bit","originalIndexDecimal"],
      "exact saved state origin");
    need(s.finiteState===i,"current finite-state order");
    nat(s.baseFiniteState,2882,"original base projection");
    nat(s.filterState,35,"historical filter projection");
    const key=s.baseFiniteState+","+s.filterState;
    need(!pairKeys.has(key),"unique current saved coordinate pair");pairKeys.add(key);
    if(s.baseFiniteState===2882){
      need(s.originKind==="FRESH_BASE_COMPLETION" && s.originalStateKey===null &&
        s.baseDecimal===null && s.bit===null && s.originalIndexDecimal===null,
        "completion coordinate is not an original numerical state");
    }else{
      need(s.originKind==="WITNESSED_ORIGINAL_STATE" &&
        typeof s.originalStateKey==="string" && s.originalStateKey.length<=128 &&
        typeof s.baseDecimal==="string" && /^(0|[1-9][0-9]*)$/.test(s.baseDecimal) &&
        s.baseDecimal.length<=16 &&
        typeof s.originalIndexDecimal==="string" &&
        /^(0|[1-9][0-9]*)$/.test(s.originalIndexDecimal) &&
        s.originalIndexDecimal.length<=17 && (s.bit===0||s.bit===1),
        "bounded witnessed-state metadata");
    }
  }
  need(states[0].baseFiniteState===0 && states[0].filterState===0 &&
    observed[7]===true,"exact saved start and observed actual seed");
  need(physical!==null && typeof physical==="object" && !Array.isArray(physical) &&
    Array.isArray(physical.states) && physical.states.length===46 &&
    Array.isArray(physical.edges) && physical.edges.length<=4096 &&
    Array.isArray(physical.terminalRows) && physical.terminalRows.length<=4096,
    "exact physical input shape");
  need(JSON.stringify(physical.states.slice(0,2))===
    '[{"overflow":0,"low":0,"high":0,"delay":-1,"started":false},{"overflow":1,"low":0,"high":1,"delay":1,"started":false}]',
    "both frozen physical starts");
  for(let i=0;i<physical.edges.length;i++){
    if((i&127)===0)checkClock();
    const e=physical.edges[i];
    nat(e.source,45,"physical edge source");nat(e.target,45,"physical edge target");
    nat(e.input,18,"physical input");nat(e.output,18,"physical output");
  }
  for(let i=0;i<physical.terminalRows.length;i++){
    if((i&127)===0)checkClock();
    const t=physical.terminalRows[i];
    nat(t.source,45,"physical terminal source");centered(t.center);centered(t.outputCenter);
    if(t.extra!==null)nat(t.extra,18,"terminal extra");
  }
  checkClock();
  return {base:{stateCount:2916,startState:0,table,observed,states},physical};
}
function buildCurrentBasePermutationProduct(base,policy,started) {
  const fullN=2916*6,states=[],table=[],observedCells=[];
  const currentBaseStateByFinite=[],originalBaseStateByFinite=[];
  const filterStateByFinite=[],phaseStateByFinite=[],completionStates=[];
  let phase="STATES",stateCursor=0,symbolCursor=0;
  const elapsed=()=>performance.now()-started>=policy.maxWallMilliseconds;
  function finish(complete,stopReason){
    const projection={
      schema:"p196.original196.current_base_permutation.candidate_projection.v1",
      allocatedStateCount:states.length,declaredFullStateCount:fullN,
      currentBaseStateCount:2916,originalBaseStateCount:2883,
      filterStateCount:36,phaseStateCount:6,
      currentBaseStateByFinite,originalBaseStateByFinite,filterStateByFinite,phaseStateByFinite,
      allocationComplete:states.length===fullN,
      completeForEveryAllocatedState:true,transitionTableComplete:complete,
      transitionsProcessed:table.length,stateCursor,symbolCursor,phase,
      coding:"6*currentBaseState+phaseState",fullCartesianAllocationUsed:true,
      allAllocatedStatesClaimedSeedReachable:false
    };
    need(states.length===currentBaseStateByFinite.length &&
      states.length===originalBaseStateByFinite.length &&
      states.length===filterStateByFinite.length &&
      states.length===phaseStateByFinite.length &&
      table.length===observedCells.length,"complete allocated-coordinate projection");
    if(complete)need(states.length===fullN && table.length===fullN*19 &&
      stateCursor===fullN && symbolCursor===0,"total full Cartesian carrier");
    const fragment={
      schema:"p196.original196.current_base_permutation_fragment.v1",
      candidateKind:"FULL_SAVED_CURRENT_BASE_TIMES_RECURRENT_PERMUTATION6",
      stateCount:states.length,declaredFullStateCount:fullN,startState:0,
      states,completionState:null,completionStates,
      completionStatesAreNewDFACoordinates:true,completionStatesAreBadMonitorM3:false,
      originalProjectionDefinedOnCompletionStates:false,
      transitionTable:table,observedCells,candidate_projection:projection,
      reachableClosureComplete:complete,transitionTableComplete:complete,
      allAllocatedStatesClaimedSeedReachable:false,
      closureMeaning:"All allocated carrier states have all 19 successors; no BFS-minimality claim.",
      inputDATA:DATA_AUTHORITY,factorSource:FACTOR_SOURCE,
      inputCandidateSemanticAcceptance:false,
      equalityWithLegacyOutsideWitnessedFragment:false,
      filterMasksUsedAsConstraints:false,existingEmitterCompatible:false,
      seed:complete?{pairs:[7],center:18,finiteState:table[7],
        currentBaseFiniteState:base.table[7],phaseState:phaseStep(0,7)}:null
    };
    if(complete)need(observedCells[7]===true &&
      states[table[7]].currentBaseFiniteState===base.table[7] &&
      states[table[7]].phaseState===phaseStep(0,7),"preserved actual seed coordinate");
    return {complete,stopReason,fragment,candidate_projection:projection};
  }
  for(let q=0;q<2916;q++)for(let g=0;g<6;g++){
    if(elapsed())return finish(false,"maxWallMilliseconds");
    if(states.length>=policy.maxFiniteStates)return finish(false,"maxFiniteStates");
    const s=base.states[q],id=6*q+g;
    need(id===states.length,"exact full product coding");
    states.push({finiteState:id,currentBaseFiniteState:q,phaseState:g,
      baseFiniteState:s.baseFiniteState,filterState:s.filterState,originKind:s.originKind,
      originalStateKey:s.originalStateKey,baseDecimal:s.baseDecimal,bit:s.bit,
      originalIndexDecimal:s.originalIndexDecimal});
    currentBaseStateByFinite.push(q);originalBaseStateByFinite.push(s.baseFiniteState);
    filterStateByFinite.push(s.filterState);phaseStateByFinite.push(g);
    if(s.originalStateKey===null)completionStates.push(id);
    stateCursor=states.length;
  }
  phase="TRANSITIONS";stateCursor=0;
  while(stateCursor<fullN){
    while(symbolCursor<19){
      if((table.length&127)===0 && elapsed())return finish(false,"maxWallMilliseconds");
      if(table.length>=policy.maxBuildTransitions)return finish(false,"maxBuildTransitions");
      const s=states[stateCursor],cell=s.currentBaseFiniteState*19+symbolCursor;
      const q=base.table[cell],g=phaseStep(s.phaseState,symbolCursor),to=6*q+g;
      need(table.length===stateCursor*19+symbolCursor && to>=0 && to<fullN,
        "ordered total product transition");
      table.push(to);observedCells.push(base.observed[cell]);symbolCursor++;
    }
    stateCursor++;symbolCursor=0;
  }
  phase="COMPLETE";
  return finish(true,null);
}
function preserveBuildPartial(build,authority,policy,started) {
  const output={
    schema:OUTPUT_SCHEMA,status:"FINITE_PRODUCT_BUILD_PARTIAL_UNVERIFIED",
    stopReason:build.stopReason,contradiction:null,sourceBindings:COMPLETION_BINDINGS,
    authority,policy,fragment:build.fragment,candidate_projection:build.candidate_projection,
    candidate:null,freshSaturationEntered:false,productRows:[],safetyRows:[],
    implications:[],forcedSlots:[],forbiddenSlots:[],conflictSupport:null,
    elapsedMilliseconds:performance.now()-started,
    inputReads:0,inputParses:0,originalNumericSupplierInvocations:0,
    oldInputRelationsRestored:false,existingEmitterCompatible:false,
    generatedLeanCompiled:false,kernelAccepted:false,proofAcceptance:false,
    original196Resolved:false,
    outputEncoding:"JSON.stringify of the complete returned record, without a trailing LF."
  };
  need(Buffer.byteLength(JSON.stringify(output),"utf8")<=policy.maxOutputBytes,
    "Complete partial output exceeds bound; no accepted partial result");
  return output;
}
function runCurrentProduct(rawBinding,rawPolicy) {
  const started=performance.now(),policy=policyOf(rawPolicy),authority=authorityOf(rawBinding);
  need(policy.maxWallMilliseconds<=control.cooperative_wall_limit_ms,
    "current cooperative resource allowance");
  const inputs=readCurrentInputs(policy,started);
  const build=buildCurrentBasePermutationProduct(inputs.base,policy,started);
  if(!build.complete)return preserveBuildPartial(build,authority,policy,started);
  return saturateFiniteCompletion(build.fragment,inputs.physical,authority,policy,started);
}
function saturateFiniteCompletion(fragment, physical, authority, policy, started) {
  need(fragment.reachableClosureComplete === true && fragment.seed !== null,
    "fresh saturation requires complete reachable transition closure");
  const table = fragment.transitionTable, observed = fragment.observedCells;
  const N = fragment.stateCount, bottom = fragment.completionState;
  const delta = (q, symbol) => table[q * 19 + symbol];
  const usedCompletion = (q, symbol) => !observed[q * 19 + symbol];
  const slotKey = (q, c) => q * 11 + c; // Finite coordinates are bounded, not huge legacy indices.
  const productKey = (t, a, b) => t + "," + a + "," + b;
  const bySource = Array.from({length: 46}, () => []);
  const terminalsBySource = Array.from({length: 46}, () => []);
  physical.edges.forEach((e, i) => bySource[e.source].push(i));
  physical.terminalRows.forEach((t, i) => terminalsBySource[t.source].push(i));
  const R = [], S = [], implications = [], forced = [], forbidden = [];
  const rIndex = new Map(), sIndex = new Map(), impIndex = new Map();
  const forcedIndex = new Map(), forbiddenIndex = new Map(), successors = new Map();
  const cursors = {product: 0, productPhase: "terminals", productSub: 0,
    safety: 0, safetyPhase: "terminals", safetySub: 0, force: 0, forceSub: 0, channel: 0};
  const counts = {actions: 0, productEdges: 0, productTerminals: 0,
    safetyEdges: 0, skippedMonitorSinkEdges: 0, safetyTerminals: 0,
    hornPropagations: 0, completedTransitionUses: 0};
  let status = "RUNNING", stopReason = null, contradiction = null;
  function reject(fi, bi) {
    if (contradiction !== null) return;
    contradiction = {forcedIndex: fi, forbiddenIndex: bi, slot: forced[fi].slot,
      interpretation: "Conflict in this completed finite machine; not an integer orbit counterexample."};
    status = "FINITE_COMPLETION_LABEL_CONFLICT_UNVERIFIED";
  }
  function addR(t, a, b, parent, edge) {
    const key = productKey(t, a, b);
    if (rIndex.has(key)) return;
    rIndex.set(key, R.length);
    R.push({physicalState: t, input: a, output: b, parent, edge});
  }
  function addS(state, monitor, parent, symbol) {
    const key = state + "," + monitor;
    if (sIndex.has(key)) return;
    sIndex.set(key, S.length); S.push({state, monitor, parent, symbol});
  }
  function force(slot, parentForced, implication) {
    if (forcedIndex.has(slot)) return;
    const i = forced.length;
    forcedIndex.set(slot, i); forced.push({slot, parentForced, implication});
    if (forbiddenIndex.has(slot)) reject(i, forbiddenIndex.get(slot));
  }
  function forbid(slot, safetyRow, centerSlot) {
    if (forbiddenIndex.has(slot)) return;
    const i = forbidden.length;
    forbiddenIndex.set(slot, i); forbidden.push({slot, safetyRow, centerSlot});
    if (forcedIndex.has(slot)) reject(forcedIndex.get(slot), i);
  }
  function imply(from, to, productRow, terminalIndex) {
    const key = from + "," + to;
    if (impIndex.has(key)) return;
    const i = implications.length;
    impIndex.set(key, i); implications.push({from, to, productRow, terminalIndex});
    if (!successors.has(from)) successors.set(from, []);
    successors.get(from).push(i);
    if (forcedIndex.has(from)) force(to, forcedIndex.get(from), i);
  }
  addR(0, 0, 0, -1, -1); addR(1, 0, 0, -1, -1); addS(0, 0, -1, -1);
  const seedState = delta(0, 7);
  need(seedState === fragment.seed.finiteState && observed[7] === true,
    "witnessed seed transition preserved");
  force(slotKey(seedState, 10), -1, -1);
  function runProduct() {
    if (cursors.product >= R.length) return false;
    const rowIndex = cursors.product, row = R[rowIndex];
    if (cursors.productPhase === "terminals") {
      const ids = terminalsBySource[row.physicalState];
      if (cursors.productSub < ids.length) {
        const ti = ids[cursors.productSub++], t = physical.terminalRows[ti];
        counts.productTerminals++;
        const output = t.extra === null ? row.output : delta(row.output, t.extra);
        if (t.extra !== null && usedCompletion(row.output, t.extra)) counts.completedTransitionUses++;
        imply(slotKey(row.input, centered(t.center)),
          slotKey(output, centered(t.outputCenter)), rowIndex, ti);
      } else { cursors.productPhase = "edges"; cursors.productSub = 0; }
      return true;
    }
    const ids = bySource[row.physicalState];
    if (cursors.productSub < ids.length) {
      const ei = ids[cursors.productSub++], e = physical.edges[ei];
      counts.productEdges++;
      if (usedCompletion(row.input, e.input)) counts.completedTransitionUses++;
      if (usedCompletion(row.output, e.output)) counts.completedTransitionUses++;
      addR(e.target, delta(row.input, e.input), delta(row.output, e.output), rowIndex, ei);
    } else { cursors.product++; cursors.productPhase = "terminals"; cursors.productSub = 0; }
    return true;
  }
  function runSafety() {
    if (cursors.safety >= S.length) return false;
    const i = cursors.safety, row = S[i];
    if (cursors.safetyPhase === "terminals") {
      if (cursors.safetySub < 11) {
        const c = cursors.safetySub++;
        counts.safetyTerminals++;
        if (badTerminal(row.monitor, centerOf(c))) forbid(slotKey(row.state, c), i, c);
      } else { cursors.safetyPhase = "edges"; cursors.safetySub = 0; }
      return true;
    }
    if (cursors.safetySub < 19) {
      const symbol = cursors.safetySub++;
      if (row.monitor === 0 && symbol === 0) return true;
      counts.safetyEdges++;
      const monitor = nextMonitor(row.monitor, symbol);
      if (monitor === 3) counts.skippedMonitorSinkEdges++;
      else {
        if (usedCompletion(row.state, symbol)) counts.completedTransitionUses++;
        addS(delta(row.state, symbol), monitor, i, symbol);
      }
    } else { cursors.safety++; cursors.safetyPhase = "terminals"; cursors.safetySub = 0; }
    return true;
  }
  function runForce() {
    if (cursors.force >= forced.length) return false;
    const i = cursors.force, ids = successors.get(forced[i].slot) || [];
    if (cursors.forceSub < ids.length) {
      const ii = ids[cursors.forceSub++]; counts.hornPropagations++;
      force(implications[ii].to, i, ii);
    } else { cursors.force++; cursors.forceSub = 0; }
    return true;
  }
  function limit() {
    const pairs = [["maxActions", counts.actions], ["maxProductRows", R.length],
      ["maxSafetyRows", S.length], ["maxImplications", implications.length],
      ["maxForcedSlots", forced.length], ["maxForbiddenSlots", forbidden.length]];
    for (const [name, used] of pairs) if (used >= policy[name]) return name;
    if (performance.now() - started >= policy.maxWallMilliseconds) return "maxWallMilliseconds";
    return null;
  }
  const channels = [runProduct, runSafety, runForce];
  while (status === "RUNNING") {
    const exhausted = limit();
    if (exhausted !== null) { status = "FINITE_COMPLETION_PARTIAL_UNVERIFIED"; stopReason = exhausted; break; }
    let acted = false;
    for (let offset = 0; offset < 3; offset++) {
      const c = (cursors.channel + offset) % 3;
      if (channels[c]()) {
        counts.actions++; cursors.channel = (c + 1) % 3; acted = true; break;
      }
    }
    if (!acted) {
      status = TRIAL_CLOSED;
      stopReason = "Every fresh product, live safety and Horn queue is exhausted.";
    }
  }
  const finalBits = Array(N * 11).fill(false);
  for (const row of forced) finalBits[row.slot] = true;
  const conflictSupport = contradiction === null ? null :
    collectConflictSupport(contradiction, fragment, physical, R, S, implications,
      forced, forbidden, policy);
  const output = {
    schema: OUTPUT_SCHEMA, status, stopReason, contradiction,
    sourceBindings: COMPLETION_BINDINGS, authority, policy,
    adoptedInputStatus: "COMPLETE_EXACT_DATA_PROJECTION_ONLY",
    oldInputRelationsRestored: false, originalNumericSupplierInvocations: 0,
    fragment, candidate_projection: fragment.candidate_projection,
    adoptedCurrentBase: DATA_AUTHORITY, factorSource: FACTOR_SOURCE,
    freshSaturationEntered: true, physicalStates: physical.states,
    candidate: {stateCount: N, startState: 0, completionState: bottom,
      completionStates: fragment.completionStates,
      candidateKind: "FULL_SAVED_CURRENT_BASE_TIMES_RECURRENT_PERMUTATION6",
      pairAlphabet: 19, centerSlots: 11, transitionTable: table, finalBits},
    seed: {pairs: [7], center: 18, finiteState: seedState, slot: slotKey(seedState, 10)},
    productRows: R, safetyRows: S, implications, forcedSlots: forced, forbiddenSlots: forbidden,
    counts, cursors, conflictSupport,
    elapsedMilliseconds: performance.now() - started,
    resourceContract: {
      cooperativeWallOnly: true, externalHardDeadlineRequired: true,
      preparationIncludedInWallAllowance: true,
      atMostOneNewRowPerSectionPerAction: true,
      exactLimitCanStopBeforeClosureRecognition: true,
      outputCapFailureDoesNotYieldAnAcceptedPartialResult: true
    },
    filterMasksUsedAsConstraints: false, filterCenterSlotMapping: null,
    existingEmitterCompatible: false,
    exportedCertificate: null, generatedLeanCompiled: false, kernelAccepted: false,
    proofAcceptance: false, original196Resolved: false,
    outputEncoding: "JSON.stringify of the complete returned record, without a trailing LF."
  };
  need(Buffer.byteLength(JSON.stringify(output), "utf8") <= policy.maxOutputBytes,
    "complete trial output exceeds bound; preserve process diagnostics, never infer closure");
  return output;
}

function collectConflictSupport(conflict, fragment, physical, R, S, implications,
  forced, forbidden, policy) {
  const productIds = new Set(), forceIds = new Set(), implicationIds = new Set(),
    safetyIds = new Set(), requests = new Map(), completions = new Map();
  let visited = 0, supportTruncated = false, requestsTruncated = false;
  function visit() {
    if (visited >= policy.maxConflictSupportRows) { supportTruncated = true; return false; }
    visited++; return true;
  }
  function completion(from, symbol, where) {
    const cell = from * 19 + symbol;
    if (fragment.observedCells[cell]) return;
    const to = fragment.transitionTable[cell];
    const origin = fragment.states[from], targetOrigin = fragment.states[to];
    need(origin !== undefined && targetOrigin !== undefined,
      "actual reachable completion transition and exact projections");
    const key = from + "," + symbol;
    if (!completions.has(key)) completions.set(key,
      {fromFinite: from, symbol, toFinite: to, firstUse: where,
        fromBaseFinite: origin.baseFiniteState, fromFilterState: origin.filterState,
        toBaseFinite: targetOrigin.baseFiniteState, toFilterState: targetOrigin.filterState,
        fromCurrentBaseFinite: origin.currentBaseFiniteState, fromPhaseState: origin.phaseState,
        toCurrentBaseFinite: targetOrigin.currentBaseFiniteState, toPhaseState: targetOrigin.phaseState,
        originalStateKey: origin.originalStateKey,
        targetOriginalStateKey: targetOrigin.originalStateKey,
        sourceIsCompletion: origin.originalStateKey === null,
        targetIsCompletion: targetOrigin.originalStateKey === null});
    if (origin.originalStateKey === null) return;
    const requestKey = origin.originalStateKey + "|" + symbol;
    if (requests.has(requestKey)) return;
    if (requests.size >= policy.maxRefinementRequests) { requestsTruncated = true; return; }
    requests.set(requestKey, {originalStateKey: origin.originalStateKey,
      originalIndexDecimal: origin.originalIndexDecimal,
      finiteState: from, baseFiniteState: origin.baseFiniteState,
      filterState: origin.filterState, currentBaseFiniteState: origin.currentBaseFiniteState,
      phaseState: origin.phaseState, symbol, actualCompletedTarget: to, firstUse: where,
      status: "SEPARATE_QUERY_AUTHORIZATION_REQUIRED"});
  }
  function productPath(index) {
    while (index >= 0 && !productIds.has(index)) {
      if (!visit()) return;
      productIds.add(index);
      const row = R[index];
      if (row.parent < 0) break;
      const p = R[row.parent], e = physical.edges[row.edge];
      completion(p.input, e.input, {kind: "product_input", row: index, edge: row.edge});
      completion(p.output, e.output, {kind: "product_output", row: index, edge: row.edge});
      index = row.parent;
    }
  }
  let fi = conflict.forcedIndex;
  while (fi >= 0 && !forceIds.has(fi)) {
    if (!visit()) break;
    forceIds.add(fi);
    const f = forced[fi];
    if (f.implication >= 0) {
      const ii = f.implication, imp = implications[ii], p = R[imp.productRow];
      implicationIds.add(ii); productPath(imp.productRow);
      const t = physical.terminalRows[imp.terminalIndex];
      if (t.extra !== null)
        completion(p.output, t.extra, {kind: "terminal_extra", implication: ii});
    }
    fi = f.parentForced;
  }
  let si = forbidden[conflict.forbiddenIndex].safetyRow;
  while (si >= 0 && !safetyIds.has(si)) {
    if (!visit()) break;
    safetyIds.add(si);
    const row = S[si];
    if (row.parent < 0) break;
    const p = S[row.parent];
    completion(p.state, row.symbol, {kind: "safety", row: si});
    si = row.parent;
  }
  const order = set => [...set].sort((a, b) => a - b);
  const complete = !supportTruncated;
  const usesCompletion = completions.size > 0;
  return {
    schema: "p196.original196.finite_completion.conflict_support.v1",
    supportComplete: complete, supportRowsVisited: visited,
    productRows: order(productIds), safetyRows: order(safetyIds),
    forcedSlots: order(forceIds), implications: order(implicationIds),
    forbiddenIndex: conflict.forbiddenIndex,
    completionEdges: [...completions.values()],
    refinementRequests: [...requests.values()], requestsTruncated,
    classification: !complete ? "CONFLICT_SUPPORT_TRUNCATED_NO_REFINEMENT_CONCLUSION" :
      usesCompletion ? "COMPLETION_EDGES_PRESENT_SEPARATE_REFINEMENT_MAY_CHANGE_MACHINE" :
      "FIXED_WITNESSED_FRAGMENT_CONFLICT_REQUIRES_CHANGED_IDENTIFICATIONS_OR_CONSTRAINTS",
    numericQueryInvocations: 0, automaticRetry: false,
    fullSourceQueryLedgerClaimed: false, integerOrbitCounterexample: false
  };
}

  return Object.freeze({
    schema:"p196.original196.current_base_recurrent_permutation.hosted_trial_adapter0002.v1",
    runOnce(rawBinding,rawPolicy){
      if(entered)throw new Error("This distinct product trial is permanently closed");
      entered=true;
      const result=runCurrentProduct(rawBinding,rawPolicy);
      if(outputSerializationCalls!==1 || typeof capturedRaw!=="string" ||
        !Number.isSafeInteger(capturedBytes) || capturedBytes<0 ||
        capturedBytes>rawPolicy.maxOutputBytes)
        throw new Error("Complete canonical output unavailable");
      return Object.freeze({
        schema:"p196.original196.current_base_recurrent_permutation.hosted_raw_output0002.v1",
        status:result.status,canonical_raw:capturedRaw,bytes:capturedBytes,
        output_encoding:"Exact current JSON.stringify; no trailing LF.",
        summary:{schema:"p196.original196.recurrent_product_hosted0002.summary.v1",
          status:result.status,stopReason:result.stopReason??null,
          counts:result.counts??null,cursors:result.cursors??null,
          contradiction:result.contradiction??null,
          elapsedMilliseconds:result.elapsedMilliseconds??null,
          freshSaturationEntered:result.freshSaturationEntered===true,
          expectedProductStates:17496,proofAcceptance:false,original196Resolved:false},
        result_identity:null,independent_whole_output_hash_required:true,
        immutable_output_custody_required_before_semantic_parse:true,
        Root_input_scope_commit:admission.Root_scope_commit,
        local_input_admission_record:admission.local_admission_record,
        new_input_reads:0,new_input_parses:0,numeric_supplier_invocations:0,
        old_scope_invocations:0,reservation_commit:control.reservation_commit,
        actual_adapter_source:control.trial_adapter_source,
        actual_controller_source:control.controller_source,
        trial_instance_closed:true,proofAcceptance:false,original196Resolved:false
      });
    }
  });
}
