/* SOURCE ONLY: distinct hosted marker-1-3-11-15-parity product0001.
 * Two exact current-job inputs follow whole-byte custody and one parse each.
 * Only the admitted17496-state transition/projection data is inherited.
 * R/S, implications, labels, counters and cursors are initialized fresh.
 * Full bounded output preserves all mutable sections for a separately reviewed continuation.
 */
export function makeOriginal196HostedMarker1_3_11_15ParityTrial0001(capabilities) {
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
const SCOPE = "original196-marker-1-3-11-15-parity-product-hosted-0001";
const ADMISSION_SCOPE = "original196-marker-1-3-11-15-parity-product-inputs-0001";
const DATA_AUTHORITY = Object.freeze({
  "commit": "03ddf2f9a6c58628dd40e2ec3ba07a47ad334574",
  "tree": "90af1c3ebbb5b0f8bf3a39f6f988e514bd73cb02",
  "manifest": {
    "bytes": 176699,
    "git_blob": "465cfaaaf16088a291a5edd57d39c1c35a98d594",
    "sha256": "5db859d745ab234d8cdc63e2757ae7d1fbe4f4fa960c6b8c5e4b64cb5e6af810"
  }
});
const ROOT_DATA_AUTHORITY = Object.freeze({
  "commit": "713540575565f8cfead6665fbe10daadb4597666",
  "tree": "6ee0ef5c5775e522b62a7f4460e76c06087e6860",
  "source": {
    "bytes": 36194,
    "sha256": "980281985ffdd00a7326c53a9244d8917643ce924b6acef262a07eebb99fa867",
    "git_blob": "6206b2508174e6ca00b84d591cdfb7e9c1c2d793"
  },
  "schema": "p196.root.original196.recurrent_continuation0001.actual_DATA_adoption.v1",
  "status": "ROOT_ACCEPTED_EXACT_CURRENT_DATA_AND_COMPLETE_CONFLICT_WITNESS"
});
const FACTOR_SOURCE = Object.freeze({
  "commit": "b1b522211045285ca1a3f83c7da57023f5c5d0c4",
  "bytes": 4087,
  "sha256": "368a46a59da7f8852e3832ee70739f963d649b0a91747e584cb90e9103a9718d",
  "git_blob": "2690f6b2196d0404bd9c25478a06f7185e576b82"
});
// The current-candidate Git value is its computed whole-byte identity, not an uploaded blob locator.
const INPUT_FILES = Object.freeze([
  {
    "path": "current_candidate.json",
    "bytes": 16778407,
    "sha256": "3e84fe02afebd278b4c3c19cd801f56bbf3ade76ca699ba3763bdaf0982f66b4",
    "git_blob": "12bcc17437b7480109f2429508543cb73b32befb"
  },
  {
    "path": "physical.json",
    "bytes": 93758,
    "sha256": "de8865837b158a2eb06bc0c634e6a8c73c6f298460bda78f5ac2fac0889a50e0",
    "git_blob": "95689103424b6400e1a01219aaee900cfab26aed"
  }
]);
const POLICY_CEILINGS = Object.freeze({
  "maxResultBytes": 33554432,
  "maxFiniteStates": 34992,
  "maxBuildTransitions": 664848,
  "maxActions": 1000000,
  "maxProductRows": 100000,
  "maxSafetyRows": 50000,
  "maxImplications": 100000,
  "maxForcedSlots": 20000,
  "maxForbiddenSlots": 100000,
  "maxWallMilliseconds": 15000,
  "maxOutputBytes": 67108864,
  "maxConflictSupportRows": 10000,
  "maxRefinementRequests": 512
});
const HARD = Object.freeze({...POLICY_CEILINGS});
const OUTPUT_SCHEMA = "p196.original196.marker_1_3_11_15_parity_hosted_trial0001.v1";
const TRIAL_CLOSED = "FINITE_COMPLETION_CLOSED_UNVERIFIED";
const COMPLETION_BINDINGS = Object.freeze({
  schema:"p196.original196.marker_1_3_11_15_parity.hosted_source0001.v1",
  dataAuthority:DATA_AUTHORITY,RootCurrentDATA:ROOT_DATA_AUTHORITY,
  inheritedSixStateFactorSource:FACTOR_SOURCE,
  saturationDonor:"19e04c0faa2b0f384421748151ea4718b33bb2df",
  saturationDonorGit:"1b87205a90660e03b8d1e1247a832eaac34aeccf",
  sinkFULL:"023186ff7743e390dc3a20433770ff30a8e489b5",
  oldFiniteStates:17496,parityStates:2,fullProductStates:34992,
  currentBaseStates:2916,phaseStates:6,alphabet:19,legalTransitionCells:664848,
  construction:"code(s,b)=2*s+b; delta(code(s,b),q)=2*oldDelta(s,q)+(b XOR [q in {1,3,11,15}])",
  oldFiniteMachinePreservedByProjection:true,
  oldInputFinalLabelsRestored:false,oldInputRelationsRestored:false,
  originalNumericSupplierInvocations:0,freshFinalLabelsRequired:true,
  filterMasksUsedAsConstraints:false,proofAcceptance:false,original196Resolved:false
});
const PARITY_FACTOR = Object.freeze({
  "kind": "MARKER_1_3_11_15_OCCURRENCE_PARITY",
  "states": 2,
  "start": 0,
  "symbols": [
    1,
    3,
    11,
    15
  ],
  "step": "bit XOR ((symbol===1 || symbol===3 || symbol===11 || symbol===15) ? 1 : 0)",
  "oldFiniteMachineProjection": "floor(newState/2)",
  "oldFiniteMachineStates": 17496,
  "newFiniteMachineStates": 34992,
  "newLegalCells": 664848,
  "separation_targets": [
    {
      "left": [
        5,
        10,
        7,
        4
      ],
      "right": [
        7,
        1,
        13
      ],
      "oldState": 6160,
      "leftParity": 0,
      "rightParity": 1,
      "leftNewState": 12320,
      "rightNewState": 12321
    },
    {
      "left": [
        14,
        3,
        7
      ],
      "right": [
        5,
        17,
        5
      ],
      "oldState": 6156,
      "leftParity": 1,
      "rightParity": 0,
      "leftNewState": 12313,
      "rightNewState": 12312
    },
    {
      "left": [
        11,
        14,
        11
      ],
      "right": [
        11,
        11,
        0,
        11
      ],
      "oldState": 16650,
      "leftParity": 0,
      "rightParity": 1,
      "leftNewState": 33300,
      "rightNewState": 33301
    },
    {
      "left": [
        5,
        10,
        7,
        4
      ],
      "right": [
        8,
        1,
        12
      ],
      "oldState": 6160,
      "leftParity": 0,
      "rightParity": 1,
      "leftNewState": 12320,
      "rightNewState": 12321
    },
    {
      "left": [
        16,
        3,
        5
      ],
      "right": [
        5,
        17,
        9
      ],
      "oldState": 6156,
      "leftParity": 1,
      "rightParity": 0,
      "leftNewState": 12313,
      "rightNewState": 12312
    },
    {
      "left": [
        11,
        15,
        0
      ],
      "right": [
        11,
        0,
        0,
        0
      ],
      "oldState": 16584,
      "leftParity": 0,
      "rightParity": 1,
      "leftNewState": 33168,
      "rightNewState": 33169
    }
  ],
  "Lean_compiled": false,
  "positive_certificate_accepted": false
});
function parityStep(bit,symbol) { return bit ^ ((symbol === 1 || symbol === 3 || symbol === 11 || symbol === 15) ? 1 : 0); }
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
    "data_publication","Root_DATA_authority","files","input_parse_counts","whole_identity_verified",
    "no_input_mutation","semantic_acceptance"
  ], "Root-owned current DATA admission");
  const ctl = ownRecord(capabilities.outerControl, [
    "schema","status","scope","reservation_commit","attempt","controller_source",
    "trial_adapter_source","absolute_deadline_epoch_ms","cooperative_wall_limit_ms",
    "outer_termination_armed","unknown_outcome_closes_scope","automatic_retry",
    "claims_hosted_address_space_limit"
  ], "outer termination control");
  if(a.schema !== "p196.original196.marker_1_3_11_15_parity.hosted_local_data_admission.v1" ||
     a.kind !== "CURRENT_JOB_WHOLE_VERIFIED_ONCE_PARSED_PARITY_INPUTS" ||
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
  ownRecord(a.Root_DATA_authority,["commit","tree","source","schema","status"],"Root current DATA authority");
  sourcePin(a.Root_DATA_authority.source,"Root current DATA record");
  for(const key of ["commit","tree","schema","status"])
    if(a.Root_DATA_authority[key]!==ROOT_DATA_AUTHORITY[key])
      throw new TypeError("Exact accepted current Root DATA authority");
  for(const key of ["bytes","sha256","git_blob"])
    if(a.Root_DATA_authority.source[key]!==ROOT_DATA_AUTHORITY.source[key])
      throw new TypeError("Exact accepted Root DATA body identity");
  if(!Array.isArray(a.files) || a.files.length !== INPUT_FILES.length)
    throw new TypeError("Two exact current inputs required");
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
  if(ctl.schema !== "p196.original196.marker_1_3_11_15_parity.hosted_outer_control.v1" ||
     ctl.status !== "ROOT_RESERVED_MARKER_1_3_11_15_PARITY_HOSTED_WITH_ARMED_TERMINATION" ||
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
  need(out.maxProductRows>=2 && out.maxResultBytes>=16778407+93758,
    "two physical roots and complete admitted input allowance");
  return Object.freeze(out);
}
function authorityOf(raw) {
  record(raw,["schema","status","scope","reservation_commit","attempt",
    "Root_input_scope_commit","local_input_admission_record","source_data_commit",
    "source_data_manifest","Root_DATA_authority","semantic_acceptance",
    "automatic_refinement_queries"],"current parity trial binding");
  need(raw.schema==="p196.original196.marker_1_3_11_15_parity.hosted_binding0001.v1" &&
    raw.status==="ROOT_RESERVED_ONCE_MARKER_1_3_11_15_PARITY_HOSTED0001" &&
    raw.scope===SCOPE && raw.reservation_commit===control.reservation_commit &&
    raw.attempt===1,"distinct reserved parity trial");
  need(raw.Root_input_scope_commit===admission.Root_scope_commit &&
    raw.source_data_commit===DATA_AUTHORITY.commit,"exact current input and DATA publication");
  pin(raw.local_input_admission_record,"bound admission record");
  equalPin(raw.local_input_admission_record,admission.local_admission_record,"admission record");
  pin(raw.source_data_manifest,"bound DATA manifest");
  equalPin(raw.source_data_manifest,DATA_AUTHORITY.manifest,"DATA manifest");
  record(raw.Root_DATA_authority,["commit","tree","source","schema","status"],"bound Root DATA");
  for(const key of ["commit","tree","schema","status"])
    need(raw.Root_DATA_authority[key]===ROOT_DATA_AUTHORITY[key],"exact Root DATA selector");
  pin(raw.Root_DATA_authority.source,"bound Root DATA record");
  equalPin(raw.Root_DATA_authority.source,ROOT_DATA_AUTHORITY.source,"Root DATA record");
  need(raw.semantic_acceptance===false && raw.automatic_refinement_queries===false,
    "new finite trial is not proof or numerical-query authority");
  return {
    schema:raw.schema,status:raw.status,scope:raw.scope,
    reservation_commit:raw.reservation_commit,attempt:1,
    Root_input_scope_commit:raw.Root_input_scope_commit,
    local_input_admission_record:{...raw.local_input_admission_record},
    source_data_commit:raw.source_data_commit,
    source_data_manifest:{...raw.source_data_manifest},
    Root_DATA_authority:{...ROOT_DATA_AUTHORITY,source:{...ROOT_DATA_AUTHORITY.source}},
    semantic_acceptance:false,automatic_refinement_queries:false
  };
}
function readCurrentInputs(policy,started) {
  const saved=admitted["current_candidate.json"],physical=admitted["physical.json"];
  const checkClock=()=>{
    need(performance.now()-started<policy.maxWallMilliseconds,
      "bounded current-candidate admission exceeded cooperative wall allowance");
  };
  need(saved!==null && typeof saved==="object" && !Array.isArray(saved) &&
    saved.schema==="p196.original196.current_base_recurrent_permutation_hosted_continuation0001.v1" &&
    saved.status==="FINITE_COMPLETION_LABEL_CONFLICT_UNVERIFIED" &&
    saved.stopReason===null && saved.counts.actions===344692 &&
    saved.contradiction.forcedIndex===112 && saved.contradiction.forbiddenIndex===6228 &&
    saved.contradiction.slot===183150,"exact admitted current finite conflict DATA");
  const candidate=saved.candidate,fragment=saved.fragment,projection=saved.candidate_projection;
  need(candidate.stateCount===17496 && candidate.startState===0 &&
    candidate.pairAlphabet===19 && candidate.centerSlots===11 &&
    fragment.stateCount===17496 && fragment.startState===0 &&
    fragment.transitionTableComplete===true && fragment.reachableClosureComplete===true,
    "complete old finite machine only; old relations and final bits are ignored");
  const table=candidate.transitionTable,observed=fragment.observedCells,states=fragment.states;
  need(Array.isArray(table)&&table.length===17496*19 &&
    Array.isArray(fragment.transitionTable)&&fragment.transitionTable.length===17496*19 &&
    Array.isArray(observed)&&observed.length===17496*19 &&
    Array.isArray(states)&&states.length===17496,"exact old candidate arrays");
  need(projection.allocatedStateCount===17496 && projection.declaredFullStateCount===17496 &&
    projection.currentBaseStateCount===2916 && projection.originalBaseStateCount===2883 &&
    projection.filterStateCount===36 && projection.phaseStateCount===6 &&
    projection.transitionTableComplete===true &&
    projection.coding==="6*currentBaseState+phaseState","exact old coordinate declaration");
  for(const key of ["currentBaseStateByFinite","originalBaseStateByFinite",
      "filterStateByFinite","phaseStateByFinite"])
    need(Array.isArray(projection[key])&&projection[key].length===17496,
      "complete old projection array");
  for(let i=0;i<table.length;i++){
    if((i&127)===0)checkClock();
    nat(table[i],17495,"old candidate delta");
    need(fragment.transitionTable[i]===table[i],"both complete saved delta copies agree");
    need(typeof observed[i]==="boolean","old observed-cell provenance");
  }
  for(let i=0;i<states.length;i++){
    if((i&127)===0)checkClock();
    const s=record(states[i],["finiteState","currentBaseFiniteState","phaseState",
      "baseFiniteState","filterState","originKind","originalStateKey",
      "baseDecimal","bit","originalIndexDecimal"],"exact old finite-state origin");
    need(s.finiteState===i,"old finite-state order");
    nat(s.currentBaseFiniteState,2915,"saved current-base state");
    nat(s.phaseState,5,"saved six-state phase");
    nat(s.baseFiniteState,2882,"original base state");
    nat(s.filterState,35,"saved filter coordinate");
    need(i===6*s.currentBaseFiniteState+s.phaseState &&
      projection.currentBaseStateByFinite[i]===s.currentBaseFiniteState &&
      projection.originalBaseStateByFinite[i]===s.baseFiniteState &&
      projection.filterStateByFinite[i]===s.filterState &&
      projection.phaseStateByFinite[i]===s.phaseState,"old state/projection joins");
    if(s.baseFiniteState===2882){
      need(s.originKind==="FRESH_BASE_COMPLETION" && s.originalStateKey===null &&
        s.baseDecimal===null && s.bit===null && s.originalIndexDecimal===null,
        "old completion has no numerical state identity");
    }else{
      need(s.originKind==="WITNESSED_ORIGINAL_STATE" &&
        typeof s.originalStateKey==="string" && s.originalStateKey.length<=128 &&
        typeof s.baseDecimal==="string" && /^(0|[1-9][0-9]*)$/.test(s.baseDecimal) &&
        s.baseDecimal.length<=16 &&
        typeof s.originalIndexDecimal==="string" &&
        /^(0|[1-9][0-9]*)$/.test(s.originalIndexDecimal) &&
        s.originalIndexDecimal.length<=17 && (s.bit===0||s.bit===1),
        "bounded inherited origin metadata");
    }
  }
  need(states[0].currentBaseFiniteState===0 && states[0].phaseState===0 &&
    table[7]===48 && observed[7]===true,"exact saved actual196 start and seed");
  need(saved.proofAcceptance===false && saved.original196Resolved===false &&
    saved.generatedLeanCompiled===false && saved.kernelAccepted===false,
    "input finite conflict has no positive certificate authority");
  need(physical!==null && typeof physical==="object" && !Array.isArray(physical) &&
    Array.isArray(physical.states)&&physical.states.length===46 &&
    Array.isArray(physical.edges)&&physical.edges.length<=4096 &&
    Array.isArray(physical.terminalRows)&&physical.terminalRows.length<=4096,
    "exact physical input shape");
  need(JSON.stringify(physical.states.slice(0,2))===
    '[{"overflow":0,"low":0,"high":0,"delay":-1,"started":false},{"overflow":1,"low":0,"high":1,"delay":1,"started":false}]',
    "both frozen physical starts");
  for(let i=0;i<physical.edges.length;i++){
    if((i&127)===0)checkClock();
    const e=physical.edges[i];nat(e.source,45,"physical source");
    nat(e.target,45,"physical target");nat(e.input,18,"physical input");
    nat(e.output,18,"physical output");
  }
  for(let i=0;i<physical.terminalRows.length;i++){
    if((i&127)===0)checkClock();
    const t=physical.terminalRows[i];nat(t.source,45,"physical terminal source");
    centered(t.center);centered(t.outputCenter);
    if(t.extra!==null)nat(t.extra,18,"terminal extra");
  }
  checkClock();
  return {base:{stateCount:17496,startState:0,table,observed,states},physical};
}
function buildCurrentMarker1_3_11_15ParityProduct(base,policy,started) {
  const fullN=17496*2,states=[],table=[],observedCells=[];
  const oldFiniteStateByFinite=[],marker1_3_11_15ParityByFinite=[];
  const currentBaseStateByFinite=[],originalBaseStateByFinite=[];
  const filterStateByFinite=[],phaseStateByFinite=[],completionStates=[];
  let phase="STATES",stateCursor=0,symbolCursor=0;
  const elapsed=()=>performance.now()-started>=policy.maxWallMilliseconds;
  function finish(complete,stopReason){
    const projection={
      schema:"p196.original196.marker_1_3_11_15_parity.candidate_projection.v1",
      allocatedStateCount:states.length,declaredFullStateCount:fullN,
      oldFiniteStateCount:17496,marker1_3_11_15ParityStateCount:2,
      currentBaseStateCount:2916,originalBaseStateCount:2883,
      filterStateCount:36,phaseStateCount:6,
      oldFiniteStateByFinite,marker1_3_11_15ParityByFinite,currentBaseStateByFinite,
      originalBaseStateByFinite,filterStateByFinite,phaseStateByFinite,
      allocationComplete:states.length===fullN,completeForEveryAllocatedState:true,
      transitionTableComplete:complete,transitionsProcessed:table.length,
      stateCursor,symbolCursor,phase,coding:"2*oldFiniteState+marker1_3_11_15Parity",
      fullCartesianAllocationUsed:true,allAllocatedStatesClaimedSeedReachable:false
    };
    for(const array of [oldFiniteStateByFinite,marker1_3_11_15ParityByFinite,
        currentBaseStateByFinite,originalBaseStateByFinite,
        filterStateByFinite,phaseStateByFinite])
      need(array.length===states.length,"complete allocated coordinate projection");
    need(table.length===observedCells.length,"complete transition provenance flags");
    if(complete)need(states.length===fullN && table.length===fullN*19 &&
      stateCursor===fullN && symbolCursor===0,"total parity product carrier");
    const fragment={
      schema:"p196.original196.marker_1_3_11_15_parity_fragment.v1",
      candidateKind:"SAVED_COMPLETED_17496_TIMES_MARKER_1_3_11_15_PARITY",
      stateCount:states.length,declaredFullStateCount:fullN,startState:0,
      states,completionState:null,completionStates,
      completionStatesAreNewDFACoordinates:true,completionStatesAreBadMonitorM3:false,
      originalProjectionDefinedOnCompletionStates:false,
      transitionTable:table,observedCells,candidate_projection:projection,
      reachableClosureComplete:complete,transitionTableComplete:complete,
      allAllocatedStatesClaimedSeedReachable:false,
      closureMeaning:"Every allocated state has19 successors; no BFS-minimality claim.",
      inputDATA:DATA_AUTHORITY,RootCurrentDATA:ROOT_DATA_AUTHORITY,
      factorSource:FACTOR_SOURCE,parityFactor:PARITY_FACTOR,
      inputCandidateSemanticAcceptance:false,
      equalityWithLegacyOutsideWitnessedFragment:false,
      oldFiniteMachinePreservedByProjection:true,
      observedCellMeaning:"Inherited original observed/default provenance only; no new numerical query.",
      filterMasksUsedAsConstraints:false,existingEmitterCompatible:false,
      seed:complete?{pairs:[7],center:18,finiteState:table[7],
        oldFiniteState:base.table[7],marker1_3_11_15Parity:0}:null
    };
    if(complete)need(observedCells[7]===true &&
      states[table[7]].oldFiniteState===base.table[7] &&
      states[table[7]].marker1_3_11_15Parity===0,"preserved actual196 seed projection");
    return {complete,stopReason,fragment,candidate_projection:projection};
  }
  for(let q=0;q<17496;q++)for(let bit=0;bit<2;bit++){
    if(elapsed())return finish(false,"maxWallMilliseconds");
    if(states.length>=policy.maxFiniteStates)return finish(false,"maxFiniteStates");
    const s=base.states[q],id=2*q+bit;
    need(id===states.length,"exact parity product coding");
    states.push({finiteState:id,oldFiniteState:q,marker1_3_11_15Parity:bit,
      currentBaseFiniteState:s.currentBaseFiniteState,phaseState:s.phaseState,
      baseFiniteState:s.baseFiniteState,filterState:s.filterState,
      originKind:s.originKind,originalStateKey:s.originalStateKey,
      baseDecimal:s.baseDecimal,bit:s.bit,originalIndexDecimal:s.originalIndexDecimal});
    oldFiniteStateByFinite.push(q);marker1_3_11_15ParityByFinite.push(bit);
    currentBaseStateByFinite.push(s.currentBaseFiniteState);
    originalBaseStateByFinite.push(s.baseFiniteState);
    filterStateByFinite.push(s.filterState);phaseStateByFinite.push(s.phaseState);
    if(s.originalStateKey===null)completionStates.push(id);
    stateCursor=states.length;
  }
  phase="TRANSITIONS";stateCursor=0;
  while(stateCursor<fullN){
    while(symbolCursor<19){
      if((table.length&127)===0 && elapsed())return finish(false,"maxWallMilliseconds");
      if(table.length>=policy.maxBuildTransitions)return finish(false,"maxBuildTransitions");
      const s=states[stateCursor],cell=s.oldFiniteState*19+symbolCursor;
      const oldTarget=base.table[cell],bit=parityStep(s.marker1_3_11_15Parity,symbolCursor);
      const to=2*oldTarget+bit;
      need(table.length===stateCursor*19+symbolCursor && to>=0 && to<fullN &&
        Math.floor(to/2)===oldTarget,"ordered total parity product and old projection");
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
  const build=buildCurrentMarker1_3_11_15ParityProduct(inputs.base,policy,started);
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
    RootCurrentDATA:ROOT_DATA_AUTHORITY,parityFactor:PARITY_FACTOR,
    freshSaturationEntered: true, physicalStates: physical.states,
    candidate: {stateCount: N, startState: 0, completionState: bottom,
      completionStates: fragment.completionStates,
      candidateKind: "SAVED_COMPLETED_17496_TIMES_MARKER_1_3_11_15_PARITY",
      pairAlphabet: 19, centerSlots: 11, transitionTable: table, finalBits},
    seed: {pairs: [7], center: 18, finiteState: seedState, slot: slotKey(seedState, 10)},
    productRows: R, safetyRows: S, implications, forcedSlots: forced, forbiddenSlots: forbidden,
    counts, cursors, conflictSupport,
    resumableState:{
      completeMutableSectionsPresent:true,
      sections:["productRows","safetyRows","implications","forcedSlots","forbiddenSlots"],
      countersAndCursorsComplete:true,derivedMapsMayBeRebuiltInOrdinalOrder:true,
      completedActionReplayAuthorized:false,automaticContinuationAuthorized:false,
      distinctFutureContinuationReviewAndReservationRequired:true,
      snapshotIsPositiveCertificate:false
    },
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
        fromOldFiniteState:origin.oldFiniteState,fromMarker1_3_11_15Parity:origin.marker1_3_11_15Parity,
        toOldFiniteState:targetOrigin.oldFiniteState,toMarker1_3_11_15Parity:targetOrigin.marker1_3_11_15Parity,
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
      phaseState: origin.phaseState,oldFiniteState:origin.oldFiniteState,
      marker1_3_11_15Parity:origin.marker1_3_11_15Parity,symbol,actualCompletedTarget:to,firstUse:where,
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
    schema:"p196.original196.marker_1_3_11_15_parity.hosted_trial_adapter0001.v1",
    runOnce(rawBinding,rawPolicy){
      if(entered)throw new Error("This distinct product trial is permanently closed");
      entered=true;
      const result=runCurrentProduct(rawBinding,rawPolicy);
      if(outputSerializationCalls!==1 || typeof capturedRaw!=="string" ||
        !Number.isSafeInteger(capturedBytes) || capturedBytes<0 ||
        capturedBytes>rawPolicy.maxOutputBytes)
        throw new Error("Complete canonical output unavailable");
      return Object.freeze({
        schema:"p196.original196.marker_1_3_11_15_parity.hosted_raw_output0001.v1",
        status:result.status,canonical_raw:capturedRaw,bytes:capturedBytes,
        output_encoding:"Exact current JSON.stringify; no trailing LF.",
        summary:{schema:"p196.original196.marker_1_3_11_15_parity_hosted0001.summary.v1",
          status:result.status,stopReason:result.stopReason??null,
          counts:result.counts??null,cursors:result.cursors??null,
          contradiction:result.contradiction??null,
          elapsedMilliseconds:result.elapsedMilliseconds??null,
          freshSaturationEntered:result.freshSaturationEntered===true,
          expectedProductStates:34992,proofAcceptance:false,original196Resolved:false},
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
