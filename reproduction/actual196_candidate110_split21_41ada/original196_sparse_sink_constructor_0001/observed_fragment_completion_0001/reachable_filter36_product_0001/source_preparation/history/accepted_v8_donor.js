/*
 * SOURCE-ONLY V8 adapter for the frozen observed-fragment trial.
 * No source parse, factory, fixture, trial or emitter ran at publication.
 *
 * CALLER PRECONDITION: Root supplies the exact retained parsed objects admitted
 * from complete pinned bytes. Metadata checks below do not authenticate a
 * caller's claim or hash a parsed object. No hash shim returns declared digests.
 * Root must durably claim this attempt and arm its reviewed outer termination
 * controller before factory creation and runOnce entry.
 */
function makeOriginal196FiniteCompletionV8Trial(capabilities) {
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
  ownRecord(capabilities, ["codec", "admission", "outerControl"], "V8 capabilities");
  const codec = ownRecord(capabilities.codec,
    ["createBoundSymbol8Transport", "transport_source", "legacy_binding_source"], "codec capability");
  if (typeof codec.createBoundSymbol8Transport !== "function")
    throw new TypeError("Exact reviewed codec factory required");
  // This comparison binds declared source identities. Root independently pins
  // and loads the exact bundle; metadata cannot authenticate a function object.
  const createBoundSymbol8Transport = codec.createBoundSymbol8Transport;
  for (const pair of [
    [codec.transport_source, {bytes:4950,
      sha256:"1ee3acd7f6359715e41782f43a64804fbc6c98dfc82aad148a7a2ba177d0ed6f",
      git_blob:"b02f523694f3ac9064f3f86903dcce4b28c13489"}],
    [codec.legacy_binding_source, {bytes:2059,
      sha256:"2bce347d6ecd4d9e547daf276bcffc9b5d26311d606ce137d058c4bd718023f0",
      git_blob:"53a1d6438bf64d4e9f9172b1fd66a2bc7fc4bd80"}]
  ]) {
    sourcePin(pair[0], "codec source");
    for (const key of ["bytes","sha256","git_blob"])
      if (pair[0][key] !== pair[1][key]) throw new TypeError("Frozen codec source binding");
  }
  const a = ownRecord(capabilities.admission,
    ["schema", "kind", "root_content_admission_commit", "root_content_admission_record",
      "result_whole_custody_commit", "result_whole_custody_record", "result_identity",
      "physical_whole_custody_commit", "physical_whole_custody_record", "physical_identity",
      "canonical_result_admission_record", "original_result_parse_count",
      "physical_parse_count", "result", "physical"], "parsed-input admission");
  const ctl = ownRecord(capabilities.outerControl,
    ["schema", "status", "reservation_commit", "attempt", "controller_source",
      "trial_adapter_source", "codec_bundle_source", "absolute_deadline_epoch_ms",
      "cooperative_wall_limit_ms", "outer_termination_armed", "unknown_outcome_closes_scope",
      "automatic_retry", "claims_hosted_address_space_limit"], "outer termination control");
  if (a.schema !== "p196.original196.finite_completion.preverified_parsed_inputs.v1" ||
      a.kind !== "ROOT_OWNED_PREVERIFIED_PARSED_INPUT_CAPABILITY" ||
      a.original_result_parse_count !== 1 || a.physical_parse_count !== 1)
    throw new TypeError("Exact Root parsed-admission capability required");
  if (ctl.schema !== "p196.original196.finite_completion.V8_outer_control.v1" ||
      ctl.status !== "ROOT_RESERVED_SINGLE_V8_TRIAL_WITH_ARMED_OUTER_TERMINATION" ||
      ctl.attempt !== 1 || ctl.outer_termination_armed !== true ||
      ctl.unknown_outcome_closes_scope !== true || ctl.automatic_retry !== false ||
      ctl.claims_hosted_address_space_limit !== false)
    throw new TypeError("Distinct reviewed V8 outer controller required");
  for (const field of ["root_content_admission_commit", "root_content_admission_record",
    "result_whole_custody_commit", "result_whole_custody_record",
    "physical_whole_custody_commit", "physical_whole_custody_record",
    "canonical_result_admission_record"]) {
    if (typeof a[field] !== "string" || !/^[0-9a-f]{40}$/.test(a[field]))
      throw new TypeError("Immutable parsed-input authority " + field);
  }
  if (typeof ctl.reservation_commit !== "string" ||
      !/^[0-9a-f]{40}$/.test(ctl.reservation_commit) ||
      !Number.isSafeInteger(ctl.absolute_deadline_epoch_ms) ||
      ctl.absolute_deadline_epoch_ms <= 0 ||
      !Number.isSafeInteger(ctl.cooperative_wall_limit_ms) ||
      ctl.cooperative_wall_limit_ms < 1 || ctl.cooperative_wall_limit_ms > 600000)
    throw new TypeError("Bounded absolute deadline and cooperative interval");
  const control = Object.freeze({...ctl,
    controller_source:sourcePin(ctl.controller_source, "controller source"),
    trial_adapter_source:sourcePin(ctl.trial_adapter_source, "adapter source"),
    codec_bundle_source:sourcePin(ctl.codec_bundle_source, "codec bundle source")});
  const admission = Object.freeze({...a,
    result_identity:sourcePin(a.result_identity, "whole result identity"),
    physical_identity:sourcePin(a.physical_identity, "whole physical identity")});
  const admittedResult = admission.result, admittedPhysical = admission.physical;
  if (admittedResult === null || typeof admittedResult !== "object" ||
      admittedPhysical === null || typeof admittedPhysical !== "object" ||
      Array.isArray(admittedResult) || Array.isArray(admittedPhysical))
    throw new TypeError("Preverified parsed objects required");
  // Root owns these exact objects and must not mutate them before or during this
  // synchronous call. The adapter never mutates or exposes those input objects.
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

/*
 * SOURCE-ONLY prospective trial. No invocation or result acceptance occurred
 * when this module was published.
 *
 * A PARTIAL constructor record is a source of witnessed transition constraints,
 * never a closed R/S/Horn certificate. A separately reserved call creates a
 * different total finite DFA and rebuilds every certificate relation.
 *
 * No old constructor, numeric supplier, filesystem, network, process or Lean
 * command is called. The old CLOSED-only exporter remains unchanged.
 */

const COMPLETION_BINDINGS = Object.freeze({
  schema: "p196.original196.observed_fragment_completion.source.v1",
  constructorGit: "7a5b0c3df0df151ee72b76c703f4123462d76aef",
  supplierGit: "30aab49ee8fed8088a527e925b187b23a2e46b57",
  transportGit: "b02f523694f3ac9064f3f86903dcce4b28c13489",
  codecGit: "53a1d6438bf64d4e9f9172b1fd66a2bc7fc4bd80",
  physicalGit: "95689103424b6400e1a01219aaee900cfab26aed",
  physicalSha256: "de8865837b158a2eb06bc0c634e6a8c73c6f298460bda78f5ac2fac0889a50e0",
  physicalBytes: 93758,
  baseStateCountDecimal: "5990310891379200",
  refinedStateCountDecimal: "11980621782758400",
  slotCountDecimal: "131786839610342400",
  sinkFULL: "023186ff7743e390dc3a20433770ff30a8e489b5",
  sinkSourceGit: "5a28c86a67eb309bfe7a9c2eb135ca9df81ed964",
  oldClosedExporterGit: "77e3d65cee3bbf36df1cb6dba72e94591b42267d",
  proofAcceptance: false,
  resultStatusAtSourcePublication: "NOT_READ"
});
const INPUT_SCHEMA = "p196.symbol8.original196.sparse_sink_construction_result.v1";
const OUTPUT_SCHEMA = "p196.original196.finite_completion_trial.v1";
const PARTIAL = "PARTIAL_RESOURCE_LIMIT_UNVERIFIED";
const TRIAL_CLOSED = "FINITE_COMPLETION_CLOSED_UNVERIFIED";
const HARD = Object.freeze({
  maxResultBytes: 67108864, maxRowsPerInputSection: 1000000,
  maxSelectedRows: 200000, maxFiniteStates: 65536,
  maxActions: 20000000, maxProductRows: 2000000,
  maxSafetyRows: 196608, maxImplications: 2000000,
  maxForcedSlots: 720896, maxForbiddenSlots: 720896,
  maxWallMilliseconds: 600000, maxOutputBytes: 268435456,
  maxConflictSupportRows: 200000, maxRefinementRequests: 4096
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
function policyOf(raw) {
  const keys = [...Object.keys(HARD), "productPrefix", "safetyPrefix", "implicationPrefix"];
  record(raw, keys, "trial policy");
  const out = {};
  for (const k of Object.keys(HARD)) {
    out[k] = nat(raw[k], HARD[k], "trial policy." + k);
    need(out[k] > 0, "positive resource allowance");
  }
  for (const k of ["productPrefix", "safetyPrefix", "implicationPrefix"])
    out[k] = nat(raw[k], HARD.maxSelectedRows, "selection." + k);
  need(out.productPrefix >= 2 && out.safetyPrefix >= 1,
    "selected prefixes must contain both physical starts and safety start");
  need(out.productPrefix + out.safetyPrefix + out.implicationPrefix <= out.maxSelectedRows,
    "aggregate selected-row cap");
  need(out.maxFiniteStates >= 2 && out.maxProductRows >= 2,
    "positive ordinary coordinate plus distinct completion state");
  return Object.freeze(out);
}
function authorityOf(raw) {
  record(raw, ["schema", "status", "reservation_commit", "attempt", "input_result",
    "input_whole_custody_commit", "input_whole_custody_record", "input_candidate",
    "input_run_id", "input_job_id", "input_source_git", "physical",
    "semantic_acceptance", "automatic_refinement_queries"], "trial binding");
  need(raw.schema === "p196.original196.finite_completion_trial.binding.v1" &&
    raw.status === "ROOT_RESERVED_SINGLE_FINITE_COMPLETION_TRIAL",
    "genuine future reviewed reservation required");
  need(typeof raw.reservation_commit === "string" &&
    /^[0-9a-f]{40}$/.test(raw.reservation_commit) && raw.attempt === 1,
    "one separately reserved attempt");
  for (const k of ["input_whole_custody_commit", "input_whole_custody_record", "input_candidate"])
    need(typeof raw[k] === "string" && /^[0-9a-f]{40}$/.test(raw[k]),
      "immutable input authority " + k);
  need(raw.input_candidate === "d73c9adf90e652aef38f9a7d6d8652e1d0003af7" &&
    raw.input_run_id === "52339558976" && raw.input_job_id === "161879082584" &&
    raw.input_source_git === COMPLETION_BINDINGS.constructorGit,
    "original construction tuple and source");
  pin(raw.input_result, "externally bound whole result");
  pin(raw.physical, "externally bound physical input");
  equalPin(raw.physical, {bytes: COMPLETION_BINDINGS.physicalBytes,
    sha256: COMPLETION_BINDINGS.physicalSha256, git_blob: COMPLETION_BINDINGS.physicalGit},
    "frozen physical authority");
  need(raw.semantic_acceptance === false && raw.automatic_refinement_queries === false,
    "no proof acceptance or automatic query authority");
  return JSON.parse(JSON.stringify(raw));
}
function readInputs(resultObject, physicalObject, authority, policy) {
  need(resultObject === admittedResult && physicalObject === admittedPhysical,
    "exact captured preverified parsed objects");
  equalPin(authority.input_result, admission.result_identity,
    "adopted result whole-byte authority metadata");
  equalPin(authority.physical, admission.physical_identity,
    "adopted physical whole-byte authority metadata");
  need(authority.input_whole_custody_commit === admission.result_whole_custody_commit &&
    authority.input_whole_custody_record === admission.result_whole_custody_record,
    "exact result custody selectors");
  need(authority.input_result.bytes <= policy.maxResultBytes,
    "adopted complete result byte bound");
  // Explicit caller precondition, not an in-function hash or parse:
  // canonical_result_admission_record covers this exact retained parsed object
  // and the original JSON.stringify/no-trailing-LF guarantee.
  const result = admittedResult, physical = admittedPhysical;
  const keys = ["schema", "status", "stopReason", "contradiction", "bindings",
    "supplierBindings", "capacities", "seedSlot", "limits", "counts", "cursors",
    "physicalStates", "productRows", "safetyRows", "implications", "forcedSlots",
    "forbiddenSlots", "elapsedMilliseconds", "resourceContract", "proofAcceptance",
    "LeanCandidateCompiled", "original196Resolved", "oldFrontierRestored"];
  record(result, keys, "original result");
  need(result.schema === INPUT_SCHEMA && result.status === PARTIAL &&
    result.contradiction === null && typeof result.stopReason === "string",
    "exact PARTIAL record required; no CLOSED exporter or contradiction substitution");
  for (const k of ["proofAcceptance", "LeanCandidateCompiled", "original196Resolved",
    "oldFrontierRestored"]) need(result[k] === false, "untrusted original result." + k);
  const b = result.bindings;
  record(b, ["schema", "legacyAlgorithmReference", "transitionSupplierGit",
    "sparseConsumerFULL", "sinkSourceGit", "sinkSourceAPI", "numericalSupplierFULL",
    "sinkFULL", "initialWord", "proofStatus", "oldFrontierRestoration"], "old bindings");
  need(b.schema === "p196.symbol8.original196.sparse_sink_constructor.v1" &&
    b.legacyAlgorithmReference === "38b3ac8b54396ebd66eed80a6cc57ddf52ae8b4c" &&
    b.transitionSupplierGit === COMPLETION_BINDINGS.supplierGit &&
    b.sparseConsumerFULL === "f1a9a548cb3319e5c6a071ca57fd774472dbd3d4" &&
    b.sinkSourceGit === COMPLETION_BINDINGS.sinkSourceGit &&
    b.sinkSourceAPI === "f28cc20c631dc4b221b79bbf1a9e3ae91e1512f5" &&
    b.numericalSupplierFULL === null && b.sinkFULL === null &&
    b.proofStatus === "UNTRUSTED_CONSTRUCTION_SOURCE_ONLY" &&
    b.oldFrontierRestoration === false, "frozen historical constructor bindings");
  record(b.initialWord, ["pairs", "center"], "original seed word");
  need(JSON.stringify(b.initialWord) === '{"pairs":[7],"center":18}', "actual original196 seed");
  constants(result.capacities, {
    baseStateCountDecimal: COMPLETION_BINDINGS.baseStateCountDecimal,
    stateCountDecimal: COMPLETION_BINDINGS.refinedStateCountDecimal,
    slotCountDecimal: COMPLETION_BINDINGS.slotCountDecimal
  }, "historical exact capacities");
  constants(result.supplierBindings, {
    schema: "p196.symbol8.lengthfive_transition_supplier.v1",
    legacySourceGit: "38b3ac8b54396ebd66eed80a6cc57ddf52ae8b4c",
    legacySourceSha256: "45abed29b3c40b414e673d3e74712abc32f1ea861e1bdff214550de6ecba1624",
    inputManifestGit: "7377792510207de4a38c496a39b1e9aaaeb06a26",
    inputManifestSha256: "fa9e04445accd48bdf51d66265256b2aae7ac19ffff8b7300c061dd205710199",
    codecGit: COMPLETION_BINDINGS.codecGit,
    transportGit: COMPLETION_BINDINGS.transportGit,
    baseStateCountDecimal: COMPLETION_BINDINGS.baseStateCountDecimal,
    runtimePairAlphabet: 19, physicalStateCount: 46,
    leanDelta: "Agent104.DFASafety.NativeRefinements.Batch31SymbolEightNumericSupplier0001.delta5",
    proofStatus: "UNCOMPILED_DEPENDENCY_CLOSURE_PENDING"
  }, "historical supplier bindings");
  for (const k of ["productRows", "safetyRows", "implications", "forcedSlots", "forbiddenSlots"])
    need(Array.isArray(result[k]) && result[k].length <= policy.maxRowsPerInputSection,
      "bounded source section " + k);
  need(Array.isArray(physical.states) && physical.states.length === 46 &&
    Array.isArray(physical.edges) && physical.edges.length <= 4096 &&
    Array.isArray(physical.terminalRows) && physical.terminalRows.length <= 4096,
    "frozen physical shape");
  need(JSON.stringify(result.physicalStates) === JSON.stringify(physical.states),
    "all retained physical-state literals");
  need(JSON.stringify(physical.states.slice(0, 2)) ===
    '[{"overflow":0,"low":0,"high":0,"delay":-1,"started":false},{"overflow":1,"low":0,"high":1,"delay":1,"started":false}]',
    "both exact physical starts");
  for (const e of physical.edges) {
    nat(e.source, 45, "edge source"); nat(e.target, 45, "edge target");
    nat(e.input, 18, "edge input"); nat(e.output, 18, "edge output");
  }
  for (const t of physical.terminalRows) {
    nat(t.source, 45, "terminal source"); centered(t.center); centered(t.outputCenter);
    if (t.extra !== null) nat(t.extra, 18, "terminal extra");
  }
  return {result, physical};
}
function extractFragment(result, physical, policy, clockCheck) {
  const transport = createBoundSymbol8Transport();
  need(transport.legacyCodecBound === true, "frozen key codec");
  const states = new Map(), transitions = new Map(), witnesses = [];
  function stateFromParts(base, bit) {
    const key = transport.stateKey(base, bit), packed = transport.stateIndex(base, bit);
    if (!states.has(key)) {
      need(states.size + 2 <= policy.maxFiniteStates, "fragment state cap including fresh completion");
      states.set(key, {key, baseDecimal: String(base), bit, originalIndexDecimal: packed});
    }
    return key;
  }
  function stateKey(key) {
    const x = transport.parseStateKey(key);
    return stateFromParts(x.baseNumber, x.bit);
  }
  function product(key) {
    const x = transport.parseProductKey(key);
    const [t, a, b] = x.legacyExactProductKey.split(",").map(Number);
    return {physicalState: t, input: stateFromParts(a, x.inputBit),
      output: stateFromParts(b, x.outputBit)};
  }
  function terminal(key) {
    const x = transport.parseTerminalKey(key);
    return {state: stateFromParts(x.baseNumber, x.bit), centerSlot: x.centerSlot};
  }
  function edge(from, symbol, to, provenance) {
    nat(symbol, 18, "observed symbol");
    const a = transport.parseStateKey(from), b = transport.parseStateKey(to);
    need(b.bit === transport.advancePairBit(a.bit, symbol), "observed symbol8 parity");
    const key = from + "|" + symbol, old = transitions.get(key);
    need(old === undefined || old.to === to, "inconsistent witnessed deterministic transition");
    const witnessIndex = witnesses.length;
    witnesses.push({from, symbol, to, provenance});
    if (old === undefined)
      transitions.set(key, {from, symbol, to, firstWitness: witnessIndex, observations: 1});
    else old.observations++;
  }
  const zero = stateFromParts(0, 0);
  record(result.seedSlot, ["key", "baseState", "bit", "centerSlot", "word"], "seed slot");
  const seed = terminal(result.seedSlot.key);
  need(result.seedSlot.baseState === transport.parseStateKey(seed.state).baseNumber &&
    result.seedSlot.bit === 0 && result.seedSlot.centerSlot === 10 &&
    seed.centerSlot === 10 &&
    JSON.stringify(result.seedSlot.word) === '{"pairs":[7],"center":18}',
    "exact retained seed endpoint");
  edge(zero, 7, seed.state, {kind: "seed", pairs: [7], center: 18});
  const selected = {
    productRows: Math.min(policy.productPrefix, result.productRows.length),
    safetyRows: Math.min(policy.safetyPrefix, result.safetyRows.length),
    implications: Math.min(policy.implicationPrefix, result.implications.length)
  };
  need(selected.productRows >= 2 && selected.safetyRows >= 1, "source start rows");
  const products = [], safety = [], seenProducts = new Set(), seenSafety = new Set();
  for (let i = 0; i < selected.productRows; i++) {
    clockCheck();
    const row = record(result.productRows[i], ["key", "physicalState", "parent", "edge"],
      "selected product row");
    const p = product(row.key);
    need(row.physicalState === p.physicalState && !seenProducts.has(row.key),
      "product coordinate and unique discovery");
    seenProducts.add(row.key);
    if (i < 2) {
      need(row.parent === -1 && row.edge === -1 && p.physicalState === i &&
        p.input === zero && p.output === zero, "literal product start");
    } else {
      nat(row.parent, i - 1, "product parent"); nat(row.edge, physical.edges.length - 1, "edge index");
      const parent = products[row.parent], e = physical.edges[row.edge];
      need(e.source === parent.physicalState && e.target === p.physicalState,
        "product discovery physical edge");
      edge(parent.input, e.input, p.input, {kind: "product_input", row: i,
        parent: row.parent, edge: row.edge});
      edge(parent.output, e.output, p.output, {kind: "product_output", row: i,
        parent: row.parent, edge: row.edge});
    }
    products.push(p);
  }
  for (let i = 0; i < selected.safetyRows; i++) {
    clockCheck();
    const row = record(result.safetyRows[i], ["key", "stateKey", "monitor", "parent", "symbol"],
      "selected safety row");
    const state = stateKey(row.stateKey);
    nat(row.monitor, 2, "live safety monitor");
    need(row.key === JSON.stringify(["s8-safe-live-v1", state, row.monitor]) &&
      !seenSafety.has(row.key), "safety discovery key");
    seenSafety.add(row.key);
    if (i === 0) need(state === zero && row.monitor === 0 &&
      row.parent === -1 && row.symbol === -1, "literal safety start");
    else {
      nat(row.parent, i - 1, "safety parent"); nat(row.symbol, 18, "safety symbol");
      const parent = safety[row.parent];
      need(!(parent.monitor === 0 && row.symbol === 0) &&
        nextMonitor(parent.monitor, row.symbol) === row.monitor,
        "allowed safety discovery");
      edge(parent.state, row.symbol, state,
        {kind: "safety", row: i, parent: row.parent, symbol: row.symbol});
    }
    safety.push({state, monitor: row.monitor});
  }
  let selectedTerminalConstraints = 0, skippedTerminalRowsOutsideProductPrefix = 0;
  for (let i = 0; i < selected.implications; i++) {
    clockCheck();
    const row = record(result.implications[i],
      ["from", "to", "terminalIndex", "inputCenter", "outputCenter", "extra", "productRow"],
      "selected terminal implication");
    nat(row.productRow, result.productRows.length - 1, "terminal product reference");
    if (row.productRow >= products.length) { skippedTerminalRowsOutsideProductPrefix++; continue; }
    const p = products[row.productRow];
    nat(row.terminalIndex, physical.terminalRows.length - 1, "terminal index");
    const t = physical.terminalRows[row.terminalIndex];
    const from = terminal(row.from), to = terminal(row.to);
    need(t.source === p.physicalState && row.inputCenter === t.center &&
      row.outputCenter === t.outputCenter && row.extra === t.extra &&
      from.state === p.input && from.centerSlot === centered(t.center) &&
      to.centerSlot === centered(t.outputCenter), "terminal discovery fields");
    if (t.extra === null) need(to.state === p.output, "None consumes no output pair");
    else edge(p.output, t.extra, to.state,
      {kind: "terminal_extra", implication: i, productRow: row.productRow,
        terminalIndex: row.terminalIndex});
    selectedTerminalConstraints++;
  }
  const ordered = [...states.values()].sort((a, b) => {
    const x = BigInt(a.originalIndexDecimal), y = BigInt(b.originalIndexDecimal);
    return x < y ? -1 : x > y ? 1 : 0;
  });
  need(ordered.length > 0 && ordered[0].key === zero, "canonical finite start is zero");
  ordered.forEach((s, i) => { s.finiteState = i; });
  const indices = new Map(ordered.map(s => [s.key, s.finiteState]));
  const bottom = ordered.length, stateCount = bottom + 1;
  const table = Array(stateCount * 19).fill(bottom);
  const observedCells = Array(stateCount * 19).fill(false);
  const ledger = [...transitions.values()].map(row => ({
    ...row, fromFinite: indices.get(row.from), toFinite: indices.get(row.to)
  })).sort((a, b) => a.fromFinite - b.fromFinite || a.symbol - b.symbol);
  for (const row of ledger) {
    const i = row.fromFinite * 19 + row.symbol;
    table[i] = row.toFinite; observedCells[i] = true;
  }
  return {
    schema: "p196.original196.provenance_observed_fragment.v1",
    coverage: "SELECTED_DISCOVERY_PROVENANCE_ONLY_NOT_A_COMPLETE_QUERY_LEDGER",
    sourceSections: Object.fromEntries(["productRows", "safetyRows", "implications",
      "forcedSlots", "forbiddenSlots"].map(k => [k, result[k].length])),
    selectedPrefixes: selected, selectedTerminalConstraints,
    skippedTerminalRowsOutsideProductPrefix,
    legacyForcedAndForbiddenLabelsReused: false, oldRelationsClaimedClosed: false,
    states: ordered, witnessedTransitions: ledger, witnesses,
    stateCount, startState: 0, completionState: bottom,
    completionStateIsNewDFAState: true, completionStateIsBadMonitorM3: false,
    transitionTable: table, observedCells,
    seed: {pairs: [7], center: 18, centerSlot: 10, finiteState: indices.get(seed.state)},
    equalityWithLegacyOutsideWitnessedFragment: false
  };
}

/** One fresh finite trial. The caller must durably reserve and close its attempt
 * before entry, independently bind complete input bytes, and preserve the output
 * before any dependent action. This pure function is not that external guard.
 */
function runOriginal196FiniteCompletionTrial(resultRaw, physicalRaw, rawBinding, rawPolicy) {
  const authority = authorityOf(rawBinding), policy = policyOf(rawPolicy);
  const started = performance.now();
  function clockCheck() {
    need(performance.now() - started < policy.maxWallMilliseconds,
      "preparation wall allowance exhausted; no trial result accepted");
  }
  const {result, physical} = readInputs(resultRaw, physicalRaw, authority, policy);
  clockCheck();
  const fragment = extractFragment(result, physical, policy, clockCheck);
  return saturateFiniteCompletion(fragment, physical, authority, policy, started);
}

function saturateFiniteCompletion(fragment, physical, authority, policy, started) {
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
    oldInputStatus: PARTIAL,
    oldInputRelationsRestored: false, originalNumericSupplierInvocations: 0,
    fragment, physicalStates: physical.states,
    candidate: {stateCount: N, startState: 0, completionState: bottom,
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
    const key = from + "," + symbol;
    if (!completions.has(key)) completions.set(key,
      {fromFinite: from, symbol, toFinite: fragment.completionState, firstUse: where,
        originalStateKey: from < fragment.completionState ? fragment.states[from].key : null});
    if (from === fragment.completionState || requests.has(key)) return;
    if (requests.size >= policy.maxRefinementRequests) { requestsTruncated = true; return; }
    requests.set(key, {originalStateKey: fragment.states[from].key,
      originalIndexDecimal: fragment.states[from].originalIndexDecimal,
      finiteState: from, symbol, firstUse: where,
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
    schema: "p196.original196.finite_completion.V8_trial_adapter.v1",
    runOnce(rawBinding, rawPolicy) {
      if (entered) throw new Error("This V8 trial instance is permanently closed");
      entered = true; // Close before metadata validation or mathematical entry.
      const reservationField = rawBinding !== null && typeof rawBinding === "object" ?
        Object.getOwnPropertyDescriptor(rawBinding, "reservation_commit") : null;
      const wallField = rawPolicy !== null && typeof rawPolicy === "object" ?
        Object.getOwnPropertyDescriptor(rawPolicy, "maxWallMilliseconds") : null;
      if (!reservationField || !Object.hasOwn(reservationField, "value") ||
          reservationField.value !== control.reservation_commit)
        throw new TypeError("Exact distinct Root reservation");
      if (!wallField || !Object.hasOwn(wallField, "value") ||
          !Number.isSafeInteger(wallField.value) ||
          wallField.value > control.cooperative_wall_limit_ms)
        throw new TypeError("Policy exceeds reviewed cooperative wall interval");
      const result = runOriginal196FiniteCompletionTrial(
        admittedResult, admittedPhysical, rawBinding, rawPolicy);
      if (outputSerializationCalls !== 1 || typeof capturedRaw !== "string" ||
          !Number.isSafeInteger(capturedBytes) || capturedBytes < 0 ||
          capturedBytes > rawPolicy.maxOutputBytes)
        throw new Error("Complete canonical output custody unavailable");
      // Return the one exact serialization, not a mutable result graph.
      // No digest is invented: Root must independently hash and save this text.
      return Object.freeze({
        schema: "p196.original196.finite_completion.V8_trial_raw_output.v1",
        status: result.status,
        canonical_raw: capturedRaw,
        bytes: capturedBytes,
        output_encoding: "Exact JSON.stringify from unchanged core; no trailing LF.",
        result_identity: null,
        independent_whole_output_hash_required: true,
        immutable_output_custody_required_before_emission: true,
        input_canonical_admission: admission.canonical_result_admission_record,
        root_content_admission: admission.root_content_admission_record,
        reservation_commit: control.reservation_commit,
        actual_adapter_source: control.trial_adapter_source,
        actual_codec_bundle_source: control.codec_bundle_source,
        actual_controller_source: control.controller_source,
        trial_instance_closed: true,
        proofAcceptance: false,
        original196Resolved: false
      });
    }
  });
}
