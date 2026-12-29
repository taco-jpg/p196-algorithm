/* SOURCE ONLY: distinct saved-state recurrent-product continuation0001.
 * The hosted caller authenticates the complete predecessor and physical input
 * before two new, explicitly counted parses. No old trial is re-entered.
 * Saved rows, insertion order, cursors and cumulative counters are retained.
 * Only derived indexes are rebuilt; product construction and seed insertion
 * are absent. The prior PARTIAL result remains unverified mathematics.
 */
export function makeOriginal196HostedRecurrentPermutationContinuation0001(capabilities) {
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
const SCOPE = "original196-recurrent-product-continuation-hosted-0001";
const ADMISSION_SCOPE = "original196-recurrent-product-continuation-inputs-0001";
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
const PREDECESSOR = Object.freeze({
  "publication": {
    "commit": "474b25e8b7918bf7a02ed96de745a0b93f762aa8",
    "tree": "d833497cd16c70202d7eb347fcc620b23f4f1562"
  },
  "identity": {
    "bytes": 16209278,
    "sha256": "738dd7700b7ee978db8eeaddbcbc0d0cf6045cc8fb61e45bb9d60c6cba4dc5b5",
    "computed_git_blob": "41c0e5cb254774ec012de17d1cbcb35cfe79ab50"
  },
  "representation": "ORDERED_GIT_PARTS",
  "part_count": 62,
  "whole_git_blob": null,
  "status": "FINITE_COMPLETION_PARTIAL_UNVERIFIED",
  "stopReason": "maxActions",
  "actions": 250000,
  "counts": {
    "actions": 250000,
    "productEdges": 155234,
    "productTerminals": 44941,
    "safetyEdges": 19873,
    "skippedMonitorSinkEdges": 9501,
    "safetyTerminals": 11506,
    "hornPropagations": 2,
    "completedTransitionUses": 316733
  },
  "cursors": {
    "product": 8170,
    "productPhase": "edges",
    "productSub": 6,
    "safety": 1046,
    "safetyPhase": "terminals",
    "safetySub": 0,
    "force": 10,
    "forceSub": 0,
    "channel": 1
  },
  "lengths": {
    "productRows": 18646,
    "safetyRows": 1046,
    "implications": 37150,
    "forcedSlots": 10,
    "forbiddenSlots": 6230
  },
  "inventory": {
    "commit": "46e1200ac4ec35db91e2410b3dfbce950accbd42",
    "source": {
      "bytes": 4994,
      "sha256": "f929fe2f4a725ee0cbb1f7a3ac4f9bcda5e33df87714150526f7dd21b13d0c7b",
      "git_blob": "c083b3072c565a18e4e4b02574f36c939240f97a"
    }
  },
  "Root_DATA": {
    "commit": "3feceeed9ea977815493e4b4ee5e3a5c546e07e1",
    "tree": "dc36b641d5e33b4b7a907bd6712610ddb91372fa",
    "source": {
      "bytes": 29043,
      "git_blob": "a0ed23f09771395eb2d3e001d593b336fa03f4be",
      "sha256": "a19c48a0eb0849c9979dc8f6419fb5c0fa38ca4bfe280a3f9351c3f14c2eefca"
    },
    "schema": "p196.root.original196.recurrent_product_hosted0002.actual_partial_DATA.v1",
    "status": "ROOT_ACCEPTED_EXACT_PARTIAL_DATA_FOR_DISTINCT_CONTINUATION"
  },
  "adapter": {
    "bytes": 40704,
    "sha256": "088bf81934e3ea5965d86a414112c2bae74b0d1c6e6210ed01b4d4235cc563dd",
    "git_blob": "1b87205a90660e03b8d1e1247a832eaac34aeccf"
  },
  "proofAcceptance": false
});
const INPUT_FILES = Object.freeze([
  {
    "path": "predecessor.json",
    "bytes": 16209278,
    "sha256": "738dd7700b7ee978db8eeaddbcbc0d0cf6045cc8fb61e45bb9d60c6cba4dc5b5",
    "computed_git_blob": "41c0e5cb254774ec012de17d1cbcb35cfe79ab50"
  },
  {
    "path": "physical.json",
    "bytes": 93758,
    "sha256": "de8865837b158a2eb06bc0c634e6a8c73c6f298460bda78f5ac2fac0889a50e0",
    "computed_git_blob": "95689103424b6400e1a01219aaee900cfab26aed"
  }
]);
const PREDECESSOR_POLICY = Object.freeze({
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
const POLICY_CEILINGS = Object.freeze({
  "maxResultBytes": 33554432,
  "maxFiniteStates": 17496,
  "maxBuildTransitions": 332424,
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
const OUTPUT_SCHEMA = "p196.original196.current_base_recurrent_permutation_hosted_continuation0001.v1";
const TRIAL_CLOSED = "FINITE_COMPLETION_CLOSED_UNVERIFIED";
const PREDECESSOR_SOURCE_BINDINGS = Object.freeze({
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
const COMPLETION_BINDINGS = Object.freeze({
  schema:"p196.original196.current_base_recurrent_permutation.hosted_continuation_source0001.v1",
  predecessor:PREDECESSOR,
  retainedCandidateSourceBindings:PREDECESSOR_SOURCE_BINDINGS,
  candidateRebuilt:false,seedInitializationRepeated:false,completedActionsReplayed:0,
  savedRelationsRestored:true,savedForcedAndForbiddenSlotsRestored:true,
  freshFinalLabelsRequired:false,
  finalLabelsDerivedFromSavedAndNewForcedSlots:true,
  cumulativeActionFloor:250000,
  originalNumericSupplierInvocations:0,filterMasksUsedAsConstraints:false,
  proofAcceptance:false,original196Resolved:false
});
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
function contentPin(value, expected, name) {
  record(value, ["bytes","sha256","computed_git_blob"], name);
  nat(value.bytes,HARD.maxResultBytes,name+".bytes");
  need(value.bytes>0 && typeof value.sha256==="string" &&
    /^[0-9a-f]{64}$/.test(value.sha256) &&
    typeof value.computed_git_blob==="string" &&
    /^[0-9a-f]{40}$/.test(value.computed_git_blob),name+": complete content identity");
  for(const k of ["bytes","sha256","computed_git_blob"])
    need(value[k]===expected[k],name+": "+k);
  return value;
}
function publication(value, expected, name) {
  record(value,["commit","tree"],name);
  need(value.commit===expected.commit && value.tree===expected.tree,name+": exact publication");
}
function sourceAuthority(value, expected, name) {
  record(value,["commit","tree","source"],name);
  need(value.commit===expected.commit && value.tree===expected.tree,name+": exact authority");
  sourcePin(value.source,name+" source");equalPin(value.source,expected.source,name+" source");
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

  ownRecord(capabilities, ["admission","outerControl"], "continuation capabilities");
  const a = ownRecord(capabilities.admission, [
    "schema","kind","scope","Root_scope_commit","local_admission_record",
    "Root_DATA_authority","predecessor_publication","predecessor_identity",
    "state_inventory","files","input_parse_counts","whole_identity_verified",
    "no_input_mutation","semantic_acceptance"
  ], "current saved-state input admission");
  const ctl = ownRecord(capabilities.outerControl, [
    "schema","status","scope","reservation_commit","attempt","controller_source",
    "trial_adapter_source","absolute_deadline_epoch_ms","cooperative_wall_limit_ms",
    "outer_termination_armed","unknown_outcome_closes_scope","automatic_retry",
    "claims_hosted_address_space_limit"
  ], "outer termination control");
  need(a.schema==="p196.original196.recurrent_permutation.hosted_continuation_input_admission.v1" &&
    a.kind==="CURRENT_JOB_WHOLE_VERIFIED_ONCE_PARSED_CONTINUATION_INPUTS" &&
    a.scope===ADMISSION_SCOPE && a.whole_identity_verified===true &&
    a.no_input_mutation===true && a.semantic_acceptance===false &&
    typeof a.Root_scope_commit==="string" && /^[0-9a-f]{40}$/.test(a.Root_scope_commit),
    "distinct complete saved-state admission");
  sourcePin(a.local_admission_record,"input admission record");
  sourceAuthority(a.Root_DATA_authority,PREDECESSOR.Root_DATA,"genuine Root DATA");
  publication(a.predecessor_publication,PREDECESSOR.publication,"saved predecessor publication");
  contentPin(a.predecessor_identity,PREDECESSOR.identity,"whole predecessor");
  record(a.state_inventory,["commit","source"],"state inventory authority");
  need(a.state_inventory.commit===PREDECESSOR.inventory.commit,"exact state inventory commit");
  sourcePin(a.state_inventory.source,"inventory source");
  equalPin(a.state_inventory.source,PREDECESSOR.inventory.source,"exact state inventory source");
  need(Array.isArray(a.files) && a.files.length===INPUT_FILES.length,"two exact saved inputs");
  ownRecord(a.input_parse_counts,INPUT_FILES.map(x=>x.path),"current input parse counts");
  const admitted=Object.create(null);
  for(let i=0;i<INPUT_FILES.length;i++){
    const expected=INPUT_FILES[i],supplied=ownRecord(a.files[i],
      ["path","identity","value"],"parsed input capability");
    need(supplied.path===expected.path && a.input_parse_counts[expected.path]===1,
      "ordered and separately counted current one-parse inputs");
    contentPin(supplied.identity,expected,"exact parsed input content");
    admitted[expected.path]=supplied.value;
  }
  need(ctl.schema==="p196.original196.recurrent_permutation.hosted_continuation_outer_control.v1" &&
    ctl.status==="ROOT_RESERVED_CURRENT_RECURRENT_CONTINUATION_WITH_ARMED_TERMINATION" &&
    ctl.scope===SCOPE && ctl.attempt===1 &&
    ctl.outer_termination_armed===true && ctl.unknown_outcome_closes_scope===true &&
    ctl.automatic_retry===false && ctl.claims_hosted_address_space_limit===true &&
    typeof ctl.reservation_commit==="string" && /^[0-9a-f]{40}$/.test(ctl.reservation_commit) &&
    Number.isSafeInteger(ctl.absolute_deadline_epoch_ms) &&
    Number.isSafeInteger(ctl.cooperative_wall_limit_ms) &&
    ctl.cooperative_wall_limit_ms>=1 && ctl.cooperative_wall_limit_ms<=15000,
    "distinct reviewed bounded continuation controller");
  const control=Object.freeze({...ctl,
    controller_source:sourcePin(ctl.controller_source,"controller source"),
    trial_adapter_source:sourcePin(ctl.trial_adapter_source,"continuation adapter source")});
  const admission=Object.freeze({...a,
    local_admission_record:sourcePin(a.local_admission_record,"input admission record")});
  // The authenticated caller owns both freshly parsed inputs. This module
  // copies mutable containers and never mutates their saved predecessor rows.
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
  record(raw,Object.keys(POLICY_CEILINGS),"continuation policy");
  const out={};
  for(const key of Object.keys(POLICY_CEILINGS)){
    out[key]=nat(raw[key],POLICY_CEILINGS[key],"policy."+key);
    need(out[key]>0,"positive allowance");
  }
  need(out.maxActions>PREDECESSOR.actions &&
    out.maxResultBytes>=PREDECESSOR.identity.bytes &&
    out.maxFiniteStates===17496 && out.maxBuildTransitions===332424,
    "strictly increased cumulative allowance and unchanged complete carrier");
  for(const [cap,key] of [["maxProductRows","productRows"],["maxSafetyRows","safetyRows"],
    ["maxImplications","implications"],["maxForcedSlots","forcedSlots"],
    ["maxForbiddenSlots","forbiddenSlots"]])
    need(out[cap]>=PREDECESSOR.lengths[key],"saved rows fit the new cumulative cap");
  return Object.freeze(out);
}
function authorityOf(raw) {
  record(raw,["schema","status","scope","reservation_commit","attempt",
    "Root_input_scope_commit","local_input_admission_record",
    "Root_DATA_authority","predecessor_publication","predecessor_identity",
    "predecessor_actions","product_rebuild_authorized","completed_action_replay_authorized",
    "semantic_acceptance","automatic_refinement_queries"],"continuation binding");
  need(raw.schema==="p196.original196.current_recurrent_permutation.hosted_continuation_binding0001.v1" &&
    raw.status==="ROOT_RESERVED_ONCE_CURRENT_RECURRENT_SAVED_STATE_CONTINUATION0001" &&
    raw.scope===SCOPE && raw.reservation_commit===control.reservation_commit &&
    raw.attempt===1,"exact separately reserved continuation");
  need(raw.Root_input_scope_commit===admission.Root_scope_commit,
    "current input reservation checkpoint");
  sourcePin(raw.local_input_admission_record,"bound admission record");
  equalPin(raw.local_input_admission_record,admission.local_admission_record,"admission record");
  sourceAuthority(raw.Root_DATA_authority,PREDECESSOR.Root_DATA,"bound Root DATA");
  publication(raw.predecessor_publication,PREDECESSOR.publication,"bound predecessor publication");
  contentPin(raw.predecessor_identity,PREDECESSOR.identity,"bound predecessor identity");
  need(raw.predecessor_actions===PREDECESSOR.actions &&
    raw.product_rebuild_authorized===false && raw.completed_action_replay_authorized===false &&
    raw.semantic_acceptance===false && raw.automatic_refinement_queries===false,
    "resume only; no rebuilding, replay, proof or query authorization");
  return {
    schema:raw.schema,status:raw.status,scope:raw.scope,
    reservation_commit:raw.reservation_commit,attempt:1,
    Root_input_scope_commit:raw.Root_input_scope_commit,
    local_input_admission_record:{...raw.local_input_admission_record},
    Root_DATA_authority:{commit:raw.Root_DATA_authority.commit,tree:raw.Root_DATA_authority.tree,
      source:{...raw.Root_DATA_authority.source}},
    predecessor_publication:{...raw.predecessor_publication},
    predecessor_identity:{...raw.predecessor_identity},
    predecessor_actions:PREDECESSOR.actions,
    product_rebuild_authorized:false,completed_action_replay_authorized:false,
    semantic_acceptance:false,automatic_refinement_queries:false
  };
}
function sameMetadata(actual,expected) {
  if(actual===expected)return true;
  if(actual===null || expected===null || typeof actual!==typeof expected ||
    typeof actual!=="object" || Array.isArray(actual)!==Array.isArray(expected))return false;
  const a=Object.keys(actual).sort(),b=Object.keys(expected).sort();
  return a.length===b.length && a.every((key,i)=>key===b[i] && sameMetadata(actual[key],expected[key]));
}
function readSavedContinuationInputs(policy,started) {
  const saved=admitted["predecessor.json"],physical=admitted["physical.json"];
  const checkClock=()=>need(performance.now()-started<policy.maxWallMilliseconds,
    "saved-state admission exceeded current cooperative wall allowance");
  record(saved,["schema","status","stopReason","contradiction","sourceBindings","authority","policy",
    "adoptedInputStatus","oldInputRelationsRestored","originalNumericSupplierInvocations",
    "fragment","candidate_projection","adoptedCurrentBase","factorSource","freshSaturationEntered",
    "physicalStates","candidate","seed","productRows","safetyRows","implications","forcedSlots",
    "forbiddenSlots","counts","cursors","conflictSupport","elapsedMilliseconds","resourceContract",
    "filterMasksUsedAsConstraints","filterCenterSlotMapping","existingEmitterCompatible",
    "exportedCertificate","generatedLeanCompiled","kernelAccepted","proofAcceptance",
    "original196Resolved","outputEncoding"],"exact saved predecessor record");
  need(saved.schema==="p196.original196.current_base_recurrent_permutation_hosted_trial0002.v1" &&
    saved.status===PREDECESSOR.status && saved.stopReason===PREDECESSOR.stopReason &&
    saved.contradiction===null && saved.conflictSupport===null &&
    saved.adoptedInputStatus==="COMPLETE_EXACT_DATA_PROJECTION_ONLY" &&
    saved.oldInputRelationsRestored===false && saved.freshSaturationEntered===true &&
    saved.originalNumericSupplierInvocations===0 && saved.filterMasksUsedAsConstraints===false &&
    saved.filterCenterSlotMapping===null && saved.existingEmitterCompatible===false &&
    saved.exportedCertificate===null && saved.generatedLeanCompiled===false &&
    saved.kernelAccepted===false && saved.proofAcceptance===false &&
    saved.original196Resolved===false,"exact PARTIAL predecessor without proof claims");
  need(sameMetadata(saved.sourceBindings,PREDECESSOR_SOURCE_BINDINGS) &&
    sameMetadata(saved.adoptedCurrentBase,DATA_AUTHORITY) &&
    sameMetadata(saved.factorSource,FACTOR_SOURCE),"unchanged candidate source provenance");
  constants(saved.policy,PREDECESSOR_POLICY,"actual predecessor policy");
  constants(saved.counts,PREDECESSOR.counts,"actual cumulative counters");
  constants(saved.cursors,PREDECESSOR.cursors,"actual retained cursors");
  for(const key of Object.keys(PREDECESSOR.counts))
    nat(saved.counts[key],Number.MAX_SAFE_INTEGER,"saved counter."+key);
  nat(saved.elapsedMilliseconds,PREDECESSOR_POLICY.maxWallMilliseconds,"prior elapsed segment");
  for(const key of Object.keys(PREDECESSOR.lengths))
    need(Array.isArray(saved[key]) && saved[key].length===PREDECESSOR.lengths[key],
      "complete saved "+key);
  const fragment=saved.fragment;
  need(fragment!==null && typeof fragment==="object" && !Array.isArray(fragment) &&
    fragment.schema==="p196.original196.current_base_permutation_fragment.v1" &&
    fragment.candidateKind==="FULL_SAVED_CURRENT_BASE_TIMES_RECURRENT_PERMUTATION6" &&
    fragment.stateCount===17496 && fragment.declaredFullStateCount===17496 &&
    fragment.startState===0 && fragment.completionState===null &&
    fragment.reachableClosureComplete===true && fragment.transitionTableComplete===true &&
    fragment.allAllocatedStatesClaimedSeedReachable===false &&
    fragment.filterMasksUsedAsConstraints===false && fragment.existingEmitterCompatible===false,
    "same complete fixed candidate, not a rebuilt product");
  need(Array.isArray(fragment.states) && fragment.states.length===17496 &&
    Array.isArray(fragment.transitionTable) && fragment.transitionTable.length===332424 &&
    Array.isArray(fragment.observedCells) && fragment.observedCells.length===332424 &&
    Array.isArray(fragment.completionStates) && fragment.completionStates.length<=17496,
    "complete fixed carrier and transition arrays");
  const projection=fragment.candidate_projection,duplicate=saved.candidate_projection;
  const projectionNames=["currentBaseStateByFinite","originalBaseStateByFinite",
    "filterStateByFinite","phaseStateByFinite"];
  for(const p of [projection,duplicate]){
    need(p!==null && typeof p==="object" && !Array.isArray(p) &&
      p.schema==="p196.original196.current_base_permutation.candidate_projection.v1" &&
      p.allocatedStateCount===17496 && p.declaredFullStateCount===17496 &&
      p.currentBaseStateCount===2916 && p.originalBaseStateCount===2883 &&
      p.filterStateCount===36 && p.phaseStateCount===6 &&
      p.allocationComplete===true && p.transitionTableComplete===true &&
      p.completeForEveryAllocatedState===true && p.transitionsProcessed===332424 &&
      p.stateCursor===17496 && p.symbolCursor===0 && p.phase==="COMPLETE" &&
      p.fullCartesianAllocationUsed===true && p.allAllocatedStatesClaimedSeedReachable===false,
      "complete retained coordinate projection");
    for(const name of projectionNames)
      need(Array.isArray(p[name]) && p[name].length===17496,"complete projection array");
  }
  for(let i=0;i<17496;i++){
    if((i&127)===0)checkClock();
    const s=fragment.states[i];
    record(s,["finiteState","currentBaseFiniteState","phaseState","baseFiniteState","filterState",
      "originKind","originalStateKey","baseDecimal","bit","originalIndexDecimal"],"retained state origin");
    need(s.finiteState===i && s.currentBaseFiniteState===Math.floor(i/6) &&
      s.phaseState===i%6,"unchanged product state ordinal");
    nat(s.baseFiniteState,2882,"base projection");nat(s.filterState,35,"filter projection");
    const values=[s.currentBaseFiniteState,s.baseFiniteState,s.filterState,s.phaseState];
    for(let k=0;k<4;k++)need(projection[projectionNames[k]][i]===values[k] &&
      duplicate[projectionNames[k]][i]===values[k],"unchanged duplicated projection");
  }
  const candidate=saved.candidate;
  record(candidate,["stateCount","startState","completionState","completionStates","candidateKind",
    "pairAlphabet","centerSlots","transitionTable","finalBits"],"retained candidate");
  need(candidate.stateCount===17496 && candidate.startState===0 && candidate.completionState===null &&
    candidate.candidateKind===fragment.candidateKind && candidate.pairAlphabet===19 &&
    candidate.centerSlots===11 && Array.isArray(candidate.transitionTable) &&
    candidate.transitionTable.length===332424 && Array.isArray(candidate.finalBits) &&
    candidate.finalBits.length===192456 &&
    sameMetadata(candidate.completionStates,fragment.completionStates),"retained candidate dimensions");
  for(let i=0;i<332424;i++){
    if((i&127)===0)checkClock();
    nat(fragment.transitionTable[i],17495,"retained delta");
    need(typeof fragment.observedCells[i]==="boolean" &&
      candidate.transitionTable[i]===fragment.transitionTable[i],"exact retained transition duplicate");
  }
  for(let i=0;i<192456;i++){
    if((i&127)===0)checkClock();
    need(typeof candidate.finalBits[i]==="boolean","retained label bit");
  }
  const completionSet=new Set();
  for(const q of fragment.completionStates){
    nat(q,17495,"completion coordinate");
    need(!completionSet.has(q),"unique completion coordinate");completionSet.add(q);
  }
  for(let q=0;q<17496;q++){
    if((q&127)===0)checkClock();
    need(completionSet.has(q)===(fragment.states[q].originalStateKey===null),
      "complete saved completion-state enumeration");
  }
  record(saved.seed,["pairs","center","finiteState","slot"],"retained seed");
  need(Array.isArray(saved.seed.pairs) && saved.seed.pairs.length===1 &&
    saved.seed.pairs[0]===7 && saved.seed.center===18 &&
    saved.seed.finiteState===fragment.transitionTable[7] &&
    saved.seed.slot===saved.seed.finiteState*11+10 &&
    fragment.seed!==null && fragment.seed.finiteState===saved.seed.finiteState &&
    fragment.observedCells[7]===true,"retained actual seed; no repeated force");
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
  need(sameMetadata(saved.physicalStates,physical.states),"exact retained physical-state identities");
  checkClock();
  return {predecessor:saved,fragment,physical};
}
function runSavedContinuation(rawBinding,rawPolicy) {
  const started=performance.now(),policy=policyOf(rawPolicy),authority=authorityOf(rawBinding);
  need(policy.maxWallMilliseconds<=control.cooperative_wall_limit_ms,
    "current continuation cooperative allowance");
  const inputs=readSavedContinuationInputs(policy,started);
  return saturateFiniteCompletion(inputs.fragment,inputs.physical,authority,policy,started,inputs.predecessor);
}
function saturateFiniteCompletion(fragment, physical, authority, policy, started, predecessor) {
  need(fragment.reachableClosureComplete === true && fragment.seed !== null,
    "saved-state continuation requires the complete fixed transition closure");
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
  const R = predecessor.productRows.slice(), S = predecessor.safetyRows.slice();
  const implications = predecessor.implications.slice(), forced = predecessor.forcedSlots.slice(),
    forbidden = predecessor.forbiddenSlots.slice();
  const rIndex = new Map(), sIndex = new Map(), impIndex = new Map();
  const forcedIndex = new Map(), forbiddenIndex = new Map(), successors = new Map();
  const cursors = {...predecessor.cursors}, counts = {...predecessor.counts};
  const restoreClock = i => {
    if((i&127)===0)need(performance.now()-started<policy.maxWallMilliseconds,
      "saved-index reconstruction exceeded cooperative wall allowance");
  };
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
  // Reconstruct indexes in the original array order. Do not call addR, addS,
  // force, forbid or imply for retained rows: those functions perform new work.
  for(let i=0;i<R.length;i++){
    restoreClock(i);const row=record(R[i],
      ["physicalState","input","output","parent","edge"],"retained product row");
    nat(row.physicalState,45,"retained physical state");
    nat(row.input,N-1,"retained product input");nat(row.output,N-1,"retained product output");
    if(i<2)need(row.physicalState===i && row.input===0 && row.output===0 &&
      row.parent===-1 && row.edge===-1,"exact two retained physical roots");
    else {nat(row.parent,i-1,"product parent");nat(row.edge,physical.edges.length-1,"product edge");}
    const key=productKey(row.physicalState,row.input,row.output);
    need(!rIndex.has(key),"unique retained product row");rIndex.set(key,i);
  }
  for(let i=0;i<S.length;i++){
    restoreClock(i);const row=record(S[i],["state","monitor","parent","symbol"],"retained safety row");
    nat(row.state,N-1,"retained safety state");nat(row.monitor,2,"retained live monitor");
    if(i===0)need(row.state===0 && row.monitor===0 && row.parent===-1 &&
      row.symbol===-1,"exact retained safety root");
    else {nat(row.parent,i-1,"safety parent");nat(row.symbol,18,"safety symbol");}
    const key=row.state+","+row.monitor;
    need(!sIndex.has(key),"unique retained safety row");sIndex.set(key,i);
  }
  for(let i=0;i<implications.length;i++){
    restoreClock(i);const row=record(implications[i],
      ["from","to","productRow","terminalIndex"],"retained implication");
    nat(row.from,N*11-1,"implication from");nat(row.to,N*11-1,"implication to");
    nat(row.productRow,R.length-1,"implication product row");
    nat(row.terminalIndex,physical.terminalRows.length-1,"implication terminal");
    const key=row.from+","+row.to;
    need(!impIndex.has(key),"unique retained implication");impIndex.set(key,i);
    if(!successors.has(row.from))successors.set(row.from,[]);
    successors.get(row.from).push(i);
  }
  for(let i=0;i<forced.length;i++){
    restoreClock(i);const row=record(forced[i],["slot","parentForced","implication"],"retained forced slot");
    nat(row.slot,N*11-1,"retained forced slot bound");
    if(i===0)need(row.slot===predecessor.seed.slot && row.parentForced===-1 &&
      row.implication===-1,"exact retained seed; no seed insertion");
    else {
      nat(row.parentForced,i-1,"forced parent");nat(row.implication,implications.length-1,"forced implication");
      const imp=implications[row.implication];
      need(imp.from===forced[row.parentForced].slot && imp.to===row.slot,"retained force provenance");
    }
    need(!forcedIndex.has(row.slot),"unique retained forced slot");forcedIndex.set(row.slot,i);
  }
  for(let i=0;i<forbidden.length;i++){
    restoreClock(i);const row=record(forbidden[i],["slot","safetyRow","centerSlot"],"retained forbidden slot");
    nat(row.slot,N*11-1,"retained forbidden slot bound");
    nat(row.safetyRow,S.length-1,"forbidden safety row");nat(row.centerSlot,10,"forbidden center");
    need(row.slot===slotKey(S[row.safetyRow].state,row.centerSlot),"retained forbidden coordinates");
    need(!forbiddenIndex.has(row.slot) && !forcedIndex.has(row.slot),
      "unique retained forbidden slot and no predecessor conflict");
    forbiddenIndex.set(row.slot,i);
  }
  for(let slot=0;slot<N*11;slot++){
    restoreClock(slot);
    need(predecessor.candidate.finalBits[slot]===forcedIndex.has(slot),
      "exact saved label bits; no reseeding or relabeling");
  }
  const seedState=predecessor.seed.finiteState;
  need(seedState===delta(0,7) && seedState===fragment.seed.finiteState &&
    observed[7]===true,"same retained witnessed seed");
  nat(cursors.product,R.length,"retained product cursor");
  nat(cursors.safety,S.length,"retained safety cursor");nat(cursors.force,forced.length,"retained force cursor");
  nat(cursors.channel,2,"retained channel");
  need(cursors.productPhase==="terminals" || cursors.productPhase==="edges","product cursor phase");
  need(cursors.safetyPhase==="terminals" || cursors.safetyPhase==="edges","safety cursor phase");
  if(cursors.product===R.length)need(cursors.productPhase==="terminals" && cursors.productSub===0,
    "completed product cursor boundary");
  else nat(cursors.productSub,(cursors.productPhase==="terminals"?terminalsBySource:bySource)[
    R[cursors.product].physicalState].length,"retained product subcursor");
  if(cursors.safety===S.length)need(cursors.safetyPhase==="terminals" && cursors.safetySub===0,
    "completed safety cursor boundary");
  else nat(cursors.safetySub,cursors.safetyPhase==="terminals"?11:19,"retained safety subcursor");
  if(cursors.force===forced.length)need(cursors.forceSub===0,"completed force cursor boundary");
  else nat(cursors.forceSub,(successors.get(forced[cursors.force].slot)||[]).length,"retained force subcursor");
  constants(counts,PREDECESSOR.counts,"unmodified cumulative counters before new work");
  constants(cursors,PREDECESSOR.cursors,"unmodified queue positions before new work");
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
  const elapsedMilliseconds = performance.now() - started;
  const output = {
    schema: OUTPUT_SCHEMA, status, stopReason, contradiction,
    sourceBindings: COMPLETION_BINDINGS, authority, policy,
    adoptedInputStatus: "COMPLETE_EXACT_SAVED_PARTIAL_STATE_ONLY",
    oldInputRelationsRestored: true, originalNumericSupplierInvocations: 0,
    fragment, candidate_projection: fragment.candidate_projection,
    adoptedCurrentBase: DATA_AUTHORITY, factorSource: FACTOR_SOURCE,
    freshSaturationEntered: false, resumedSaturationEntered: true, physicalStates: physical.states,
    candidate: {stateCount: N, startState: 0, completionState: bottom,
      completionStates: fragment.completionStates,
      candidateKind: "FULL_SAVED_CURRENT_BASE_TIMES_RECURRENT_PERMUTATION6",
      pairAlphabet: 19, centerSlots: 11, transitionTable: table, finalBits},
    seed: {pairs: [7], center: 18, finiteState: seedState, slot: slotKey(seedState, 10)},
    productRows: R, safetyRows: S, implications, forcedSlots: forced, forbiddenSlots: forbidden,
    counts, cursors, conflictSupport,
    elapsedMilliseconds,
    continuation: {
      schema:"p196.original196.recurrent_product_saved_state_continuation0001.receipt.v1",
      predecessorPublication:PREDECESSOR.publication,
      predecessorIdentity:PREDECESSOR.identity,
      predecessorRootDATA:PREDECESSOR.Root_DATA,
      predecessorStatus:predecessor.status,predecessorStopReason:predecessor.stopReason,
      priorElapsedMilliseconds:predecessor.elapsedMilliseconds,
      currentSegmentElapsedMilliseconds:elapsedMilliseconds,
      countsBefore:{...predecessor.counts},cursorsBefore:{...predecessor.cursors},
      rowsBefore:{...PREDECESSOR.lengths},
      cumulativeActions:counts.actions,newActions:counts.actions-PREDECESSOR.actions,
      candidateRebuilt:false,seedInitializationRepeated:false,completedActionsReplayed:0,
      restoredArrayContainers:5,retainedRowObjectsUnmodified:true,
      derivedIndexesRebuiltInOriginalOrder:true,
      independentWholeSuccessorCustodyRequired:true,proofAcceptance:false
    },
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
    "complete continuation output exceeds bound; preserve process diagnostics, never infer closure");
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
    schema:"p196.original196.current_base_recurrent_permutation.hosted_continuation_adapter0001.v1",
    resumeOnce(rawBinding,rawPolicy){
      if(entered)throw new Error("This distinct saved-state continuation is permanently closed");
      entered=true;
      const result=runSavedContinuation(rawBinding,rawPolicy);
      if(outputSerializationCalls!==1 || typeof capturedRaw!=="string" ||
        !Number.isSafeInteger(capturedBytes) || capturedBytes<0 ||
        capturedBytes>rawPolicy.maxOutputBytes)
        throw new Error("Complete canonical output unavailable");
      return Object.freeze({
        schema:"p196.original196.current_base_recurrent_permutation.hosted_continuation_raw_output0001.v1",
        status:result.status,canonical_raw:capturedRaw,bytes:capturedBytes,
        output_encoding:"Exact current JSON.stringify; no trailing LF.",
        summary:{schema:"p196.original196.recurrent_product_continuation0001.summary.v1",
          status:result.status,stopReason:result.stopReason??null,
          counts:result.counts??null,cursors:result.cursors??null,
          contradiction:result.contradiction??null,
          elapsedMilliseconds:result.elapsedMilliseconds??null,
          freshSaturationEntered:false,resumedSaturationEntered:result.resumedSaturationEntered===true,
          predecessorActions:PREDECESSOR.actions,newActions:result.continuation.newActions,
          predecessorIdentity:PREDECESSOR.identity,
          expectedProductStates:17496,proofAcceptance:false,original196Resolved:false},
        result_identity:null,independent_whole_output_hash_required:true,
        immutable_output_custody_required_before_semantic_parse:true,
        Root_input_scope_commit:admission.Root_scope_commit,
        local_input_admission_record:admission.local_admission_record,
        new_input_reads:0,new_input_parses:0,numeric_supplier_invocations:0,
        old_scope_invocations:0,reservation_commit:control.reservation_commit,
        actual_adapter_source:control.trial_adapter_source,
        actual_controller_source:control.controller_source,
        continuation_instance_closed:true,proofAcceptance:false,original196Resolved:false
      });
    }
  });
}
