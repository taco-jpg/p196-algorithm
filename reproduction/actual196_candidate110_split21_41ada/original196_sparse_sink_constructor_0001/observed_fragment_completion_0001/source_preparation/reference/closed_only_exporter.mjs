/* Source-only explicit finite-DFA exporter for fresh original196 results.
 * This module has NOT been invoked. Importing it does not load result/input
 * JSON, query a transition, construct a DFA table, emit Lean, or run a proof.
 * A later authorized export uses the pinned supplier only as untrusted data.
 * The emitted Lean imports the accepted generic SparseSafetySink0001 checker;
 * Numeric11 and Third are not Lean prerequisites of this distinct candidate.
 * No closed JavaScript status, table, or emitted source is proof acceptance.
 */
import { createHash } from "node:crypto";
import { createBoundSymbol8Transport } from "./symbol8_legacy_binding.mjs";
import { createLengthFiveSymbol8Supplier } from "./lengthfive_symbol8_supplier.mjs";

export const EXPORTER_BINDINGS = Object.freeze({
  schema: "p196.original196.explicit_finite_dfa_lean_exporter.v1",
  validatorDonorGit: "cb1423475a80e5106f8612ef5f378f8663b24084",
  validatorDonorSha256: "cba3e47f5a4e67860afef9ffbc113ed3664b08704ddd371d3cb7fb2005f76a40",
  constructorGit: "7a5b0c3df0df151ee72b76c703f4123462d76aef",
  constructorSha256: "b47ad7f00998a53651a9fd62581af47178b1bc29456f99f860a23011a1366f18",
  supplierGit: "30aab49ee8fed8088a527e925b187b23a2e46b57",
  supplierSha256: "004c3f46c5e9dc26030867b157d7241812586d3fa6ca417da4e9ec7009fe5712",
  transportGit: "b02f523694f3ac9064f3f86903dcce4b28c13489",
  codecGit: "53a1d6438bf64d4e9f9172b1fd66a2bc7fc4bd80",
  sinkSourceGit: "5a28c86a67eb309bfe7a9c2eb135ca9df81ed964",
  sinkSourceAPI: "f28cc20c631dc4b221b79bbf1a9e3ae91e1512f5",
  sparseConsumerFULL: "f1a9a548cb3319e5c6a071ca57fd774472dbd3d4",
  sinkFULL: "023186ff7743e390dc3a20433770ff30a8e489b5",
  baseStateCountDecimal: "5990310891379200",
  refinedStateCountDecimal: "11980621782758400",
  slotCountDecimal: "131786839610342400",
  numericPrerequisiteFULLRequired: false,
  ThirdFULLRequired: false,
  supplierRole: "UNTRUSTED_FINITE_TABLE_DATA_ONLY",
  authoringBoundary: "SOURCE_ONLY_NO_INVOCATION_AT_PUBLICATION",
  generatedCandidateCompiled: false,
  proofAcceptance: false
});

const PHYSICAL_PIN = Object.freeze({
  bytes: 93758,
  sha256: "de8865837b158a2eb06bc0c634e6a8c73c6f298460bda78f5ac2fac0889a50e0",
  git_blob: "95689103424b6400e1a01219aaee900cfab26aed"
});
const MODULE = "P196.FoldedDFAMonitor.Original196ExplicitFiniteDFACertificate0001";
const NAMESPACE = "Agent104.DFASafety.Original196ExplicitFiniteDFACertificate0001";
const FILENAME = "Original196ExplicitFiniteDFACertificate0001.lean";
const STATES = 11980621782758400n;
const SLOT_COUNT = 131786839610342400n;
const CHUNK_ENTRIES = 256;
const ENDPOINTS = Object.freeze([
  NAMESPACE + ".seed_slot_matches_original196",
  NAMESPACE + ".certificate_checked",
  NAMESPACE + ".decimal196"
]);
const MAX_RESULT_BYTES = 512 * 1024 * 1024;
const MAX_LEAN_BYTES = 512 * 1024 * 1024;
const MAX_ROWS_PER_SECTION = 1000000;
const MAX_TOTAL_ROWS = 5000000;
const MAX_FINITE_STATES = 1000000;
const MAX_UNIQUE_QUERIES = 19000000;
const MAX_QUERY_REQUESTS = 40000000;
const MAX_DENSE_CELLS = 30000000;
const MAX_OUTPUT_BYTES = 768 * 1024 * 1024;
const PAIR_ALPHABET = 19;
const CENTER_SLOTS = 11;
const FROZEN_INPUTS = Object.freeze([
  {
    "store_key": "freshseed_literal_data",
    "bytes": 93758,
    "sha256": "de8865837b158a2eb06bc0c634e6a8c73c6f298460bda78f5ac2fac0889a50e0",
    "git_blob": "95689103424b6400e1a01219aaee900cfab26aed"
  },
  {
    "store_key": "uniform_residue_parity_refinement",
    "bytes": 84810,
    "sha256": "5e161e6af9ed6fed216b67f5c5df68a620a7bb814c0faac88eef36913d76d4e4",
    "git_blob": "6c87192c68499b670a1d14a774a2c991442682fc"
  },
  {
    "store_key": "uniform_two_step_refinement_result",
    "bytes": 1544654,
    "sha256": "315f432dc22bbd5fd2e53a95b9b0a67632c397eb96d1f41ed9fbb2a9188f8a74",
    "git_blob": "083f2930b6d392cdfc0825ce146dd1cd77400516"
  },
  {
    "store_key": "third_preimage_minimization_result",
    "bytes": 467653,
    "sha256": "a69b6a3f3b6c38fec75c028e8c4434bd58ab394bb66483f62f912056083f42e6",
    "git_blob": "556f969e556aea0a4436a2dff0d6a5e191992ffa"
  },
  {
    "store_key": "uniform_bad_closure_candidate",
    "bytes": 23400,
    "sha256": "bf31cc31a0ec4990ef54e39c7df71e9d35c2e116adb706d37d96330ea25a5673",
    "git_blob": "5c96b442a8550e0f7282ad19c8074d75b3d9fa8e"
  },
  {
    "store_key": "positiveTrieConstruction",
    "bytes": 31616,
    "sha256": "2a7071a8e0ac7c8a788fea38cc028c463eed57de6e99b5650fe11f7fc0bc7e3f",
    "git_blob": "ed11f2d174dca3a6b79e5efd261400ce510d8ca7"
  },
  {
    "store_key": "lengthFiveConstruction",
    "bytes": 492804,
    "sha256": "e61b5c67a6e80a2184dbdf075ee305403cb4e96ee1f7430ff9dd0b3c696c4a04",
    "git_blob": "aed29927b1a61843e77cf690eda8fbeba1ea7aed"
  }
].map(row => Object.freeze(row)));
const SECTIONS = Object.freeze([
  "productRows", "safetyRows", "implications", "forcedSlots", "forbiddenSlots"
]);

function fail(message) { throw new TypeError(message); }
function requireTrue(condition, message) { if (!condition) fail(message); }
function exactRecord(value, fields, name) {
  requireTrue(value !== null && typeof value === "object" && !Array.isArray(value),
    name + ": object required");
  const proto = Object.getPrototypeOf(value);
  requireTrue(proto === Object.prototype || proto === null, name + ": plain record required");
  const descriptors = Object.getOwnPropertyDescriptors(value);
  const keys = Reflect.ownKeys(descriptors);
  requireTrue(keys.length === fields.length &&
    keys.every(k => typeof k === "string" && fields.includes(k)),
    name + ": exact fields required");
  for (const field of fields)
    requireTrue(Object.hasOwn(descriptors[field], "value"), name + ": data fields required");
  return value;
}
function natural(value, name, maximum = Number.MAX_SAFE_INTEGER) {
  requireTrue(typeof value === "number" && Number.isSafeInteger(value) &&
    !Object.is(value, -0) && value >= 0 && value <= maximum, name + ": natural range");
  return value;
}
function finiteNonnegative(value, name) {
  requireTrue(typeof value === "number" && Number.isFinite(value) &&
    !Object.is(value, -0) && value >= 0, name + ": finite nonnegative number");
  return value;
}
function priorIndex(value, length, name) {
  natural(value, name);
  requireTrue(value < length, name + ": preceding index required");
  return value;
}
function index(value, length, name) {
  natural(value, name);
  requireTrue(value < length, name + ": index range");
  return value;
}
function rootSentinels(a, b, name) {
  requireTrue(a === -1 && b === -1, name + ": exact -1 root sentinels required");
}
function bool(value, name) {
  requireTrue(typeof value === "boolean", name + ": Boolean required");
  return value;
}
function optionalCenter(value, name) {
  if (value === null) return null;
  natural(value, name, 18);
  requireTrue(value % 2 === 0, name + ": even center required");
  return value;
}
function optionalPair(value, name) {
  return value === null ? null : natural(value, name, 18);
}
function centerSlot(value) { return value === null ? 0 : value / 2 + 1; }
function centerOfSlot(value) { return value === 0 ? null : 2 * (value - 1); }
function leanCenter(value) { return value === null ? "none" : "(some " + value + ")"; }
function identity(text) {
  const bytes = Buffer.from(text, "utf8");
  return {
    bytes: bytes.length,
    sha256: createHash("sha256").update(bytes).digest("hex"),
    git_blob: createHash("sha1").update(Buffer.from("blob " + bytes.length + "\0", "utf8"))
      .update(bytes).digest("hex")
  };
}
function equalPin(a, b, name) {
  for (const k of ["bytes", "sha256", "git_blob"])
    requireTrue(a[k] === b[k], name + ": " + k + " mismatch");
}
function exactConstantRecord(actual, expected, name) {
  exactRecord(actual, Object.keys(expected), name);
  for (const [key, value] of Object.entries(expected))
    requireTrue(actual[key] === value, name + "." + key + ": exact binding required");
}
function boundedArray(value, maximum, name) {
  requireTrue(Array.isArray(value) && value.length <= maximum, name + ": bounded array required");
  return value;
}
function unique(set, key, name) {
  requireTrue(!set.has(key), name + ": duplicate");
  set.add(key);
}
function policyOf(raw) {
  const names = ["maxResultBytes", "maxLeanSourceBytes", "maxRowsPerSection", "maxTotalRows",
    "maxFiniteStates", "maxUniqueQueries", "maxQueryRequests", "maxDenseCells", "maxOutputBytes"];
  exactRecord(raw, names, "export policy");
  const hard = [MAX_RESULT_BYTES, MAX_LEAN_BYTES, MAX_ROWS_PER_SECTION, MAX_TOTAL_ROWS,
    MAX_FINITE_STATES, MAX_UNIQUE_QUERIES, MAX_QUERY_REQUESTS, MAX_DENSE_CELLS, MAX_OUTPUT_BYTES];
  const policy = Object.create(null);
  names.forEach((name, i) => {
    policy[name] = natural(raw[name], "export policy " + name, hard[i]);
    requireTrue(policy[name] > 0, "export policy: positive allowance required");
  });
  requireTrue(policy.maxLeanSourceBytes <= policy.maxOutputBytes,
    "Lean source limit must fit complete export output limit");
  return Object.freeze(policy);
}
function readCanonicalResult(raw, maximum) {
  requireTrue(typeof raw === "string" && Buffer.byteLength(raw, "utf8") <= maximum,
    "bounded canonical result text required");
  let result;
  try { result = JSON.parse(raw); } catch { fail("result JSON required"); }
  // This also rejects duplicate object fields, numeric -0, noncanonical numeric
  // spellings, and transport text with trailing material. The caller serializes
  // the returned constructor object with JSON.stringify once.
  requireTrue(JSON.stringify(result) === raw, "canonical JSON.stringify result required");
  return result;
}
function physicalReference(raw) {
  requireTrue(typeof raw === "string", "exact frozen physical input text required");
  requireTrue(Buffer.byteLength(raw, "utf8") === PHYSICAL_PIN.bytes,
    "physical input byte bound");
  equalPin(identity(raw), PHYSICAL_PIN, "physical input");
  let data;
  try { data = JSON.parse(raw); } catch { fail("physical input JSON required"); }
  requireTrue(Array.isArray(data.states) && data.states.length === 46 &&
    Array.isArray(data.edges) && Array.isArray(data.terminalRows), "physical input containers");
  return data;
}
function physicalRecord(value, name) {
  exactRecord(value, ["overflow", "low", "high", "delay", "started"], name);
  for (const k of ["overflow", "low", "high"]) natural(value[k], name + "." + k, 1);
  requireTrue(Number.isSafeInteger(value.delay) && !Object.is(value.delay, -0) &&
    value.delay >= -1 && value.delay <= 9, name + ".delay range");
  bool(value.started, name + ".started");
  return value;
}
function samePhysical(actual, expected, name) {
  physicalRecord(actual, name);
  physicalRecord(expected, name + " reference");
  for (const k of ["overflow", "low", "high", "delay", "started"])
    requireTrue(actual[k] === expected[k], name + ": canonical physical literal mismatch");
}
function refinedIndex(transport, base, bit) {
  const text = transport.stateIndex(base, bit);
  requireTrue(/^(0|[1-9][0-9]*)$/.test(text), "refined Nat decimal");
  const value = BigInt(text);
  requireTrue(value >= 0n && value < STATES, "refined state domain");
  return text;
}
function slot(transport, key) {
  const decoded = transport.parseTerminalKey(key);
  const state = refinedIndex(transport, decoded.baseNumber, decoded.bit);
  const packed = transport.slotIndex(decoded.baseNumber, decoded.bit, decoded.centerSlot);
  requireTrue(BigInt(packed) < SLOT_COUNT, "terminal slot domain");
  return {...decoded, state, center: centerOfSlot(decoded.centerSlot)};
}
function product(transport, key) {
  const decoded = transport.parseProductKey(key);
  // The pinned codec validates the exact three-component legacy key first.
  const values = decoded.legacyExactProductKey.split(",").map(Number);
  requireTrue(values.length === 3, "legacy product arity");
  const [physicalState, inputBase, outputBase] = values;
  natural(physicalState, "physical index", 45);
  return {
    physicalState,
    inputBase, outputBase,
    inputBit: decoded.inputBit, outputBit: decoded.outputBit,
    input: refinedIndex(transport, inputBase, decoded.inputBit),
    output: refinedIndex(transport, outputBase, decoded.outputBit)
  };
}
function state(transport, key) {
  const decoded = transport.parseStateKey(key);
  return {...decoded, index: refinedIndex(transport, decoded.baseNumber, decoded.bit)};
}
function assertBindings(result) {
  const expected = {
    schema: "p196.symbol8.original196.sparse_sink_constructor.v1",
    legacyAlgorithmReference: "38b3ac8b54396ebd66eed80a6cc57ddf52ae8b4c",
    transitionSupplierGit: EXPORTER_BINDINGS.supplierGit,
    sparseConsumerFULL: EXPORTER_BINDINGS.sparseConsumerFULL,
    sinkSourceGit: EXPORTER_BINDINGS.sinkSourceGit,
    sinkSourceAPI: EXPORTER_BINDINGS.sinkSourceAPI,
    numericalSupplierFULL: null,
    sinkFULL: null,
    proofStatus: "UNTRUSTED_CONSTRUCTION_SOURCE_ONLY",
    oldFrontierRestoration: false
  };
  exactRecord(result.bindings, [...Object.keys(expected), "initialWord"], "construction bindings");
  for (const [key, value] of Object.entries(expected))
    requireTrue(result.bindings[key] === value, "construction binding " + key);
  exactRecord(result.bindings.initialWord, ["pairs", "center"], "initial word");
  requireTrue(Array.isArray(result.bindings.initialWord.pairs) &&
    result.bindings.initialWord.pairs.length === 1 &&
    result.bindings.initialWord.pairs[0] === 7 && result.bindings.initialWord.center === 18,
    "literal original196 [7] / some 18 seed required");
  exactConstantRecord(result.supplierBindings, {
    schema: "p196.symbol8.lengthfive_transition_supplier.v1",
    legacySourceGit: "38b3ac8b54396ebd66eed80a6cc57ddf52ae8b4c",
    legacySourceSha256: "45abed29b3c40b414e673d3e74712abc32f1ea861e1bdff214550de6ecba1624",
    inputManifestGit: "7377792510207de4a38c496a39b1e9aaaeb06a26",
    inputManifestSha256: "fa9e04445accd48bdf51d66265256b2aae7ac19ffff8b7300c061dd205710199",
    codecGit: EXPORTER_BINDINGS.codecGit,
    transportGit: EXPORTER_BINDINGS.transportGit,
    baseStateCountDecimal: EXPORTER_BINDINGS.baseStateCountDecimal,
    runtimePairAlphabet: 19,
    physicalStateCount: 46,
    leanDelta: "Agent104.DFASafety.NativeRefinements.Batch31SymbolEightNumericSupplier0001.delta5",
    proofStatus: "UNCOMPILED_DEPENDENCY_CLOSURE_PENDING"
  }, "supplier bindings");
  exactConstantRecord(result.capacities, {
    baseStateCountDecimal: EXPORTER_BINDINGS.baseStateCountDecimal,
    stateCountDecimal: EXPORTER_BINDINGS.refinedStateCountDecimal,
    slotCountDecimal: EXPORTER_BINDINGS.slotCountDecimal
  }, "capacities");
}
function assertResourceRecords(result) {
  const limitNames = ["maxActions", "maxProductRows", "maxSafetyRows",
    "maxImplications", "maxForcedSlots", "maxForbiddenSlots", "maxWallMilliseconds"];
  exactRecord(result.limits, limitNames, "constructor limits");
  for (const k of limitNames) {
    natural(result.limits[k], "constructor limit " + k);
    requireTrue(result.limits[k] > 0, "positive constructor limit required");
  }
  requireTrue(result.limits.maxProductRows >= 2, "two product starts required");
  requireTrue(result.limits.maxActions <= Math.floor((Number.MAX_SAFE_INTEGER - 1) / 2),
    "constructor transition-counter exactness cap");
  const countNames = ["actions", "productEdges", "productTerminals", "safetyEdges",
    "skippedSinkEdges", "safetyTerminals", "hornPropagations", "baseTransitionCalls"];
  exactRecord(result.counts, countNames, "constructor counts");
  for (const k of countNames) natural(result.counts[k], "constructor count " + k);
  requireTrue(result.counts.actions < result.limits.maxActions, "closed action cursor exceeds allowance");
  requireTrue(result.counts.skippedSinkEdges <= result.counts.safetyEdges, "skipped safety counter");
  requireTrue(result.counts.baseTransitionCalls >= 1, "original seed transition not recorded");
  const c = result.counts;
  const atomicCount = BigInt(c.productEdges) + BigInt(c.productTerminals) +
    BigInt(c.safetyEdges) + BigInt(c.safetyTerminals) + BigInt(c.hornPropagations);
  requireTrue(atomicCount <= BigInt(c.actions), "atomic counters exceed actions");
  const mandatoryCalls = 1n + 2n * BigInt(c.productEdges) +
    BigInt(c.safetyEdges - c.skippedSinkEdges);
  requireTrue(BigInt(c.baseTransitionCalls) >= mandatoryCalls &&
    BigInt(c.baseTransitionCalls) <= mandatoryCalls + BigInt(c.productTerminals),
    "transition counter provenance bound");
  const maxima = ["maxProductRows", "maxSafetyRows", "maxImplications",
    "maxForcedSlots", "maxForbiddenSlots"];
  SECTIONS.forEach((name, i) =>
    requireTrue(result[name].length < result.limits[maxima[i]],
      "closed " + name + " reaches the constructor stop boundary"));
  finiteNonnegative(result.elapsedMilliseconds, "elapsed milliseconds");
  exactConstantRecord(result.resourceContract, {
    wallGuard: "Cooperative between atomic steps; a caller hard deadline remains required.",
    initialRowsCharged: true,
    equalityMayStopBeforeClosureRecognition: true,
    oneStepAddsAtMostOneRowToEachGrowingArray: true
  }, "constructor resource contract");
}
function assertClosedCursors(result) {
  const c = exactRecord(result.cursors, ["product", "productPhase", "productSub",
    "safety", "safetyPhase", "safetySub", "force", "forceSub", "channel"], "cursors");
  for (const k of ["product", "productSub", "safety", "safetySub", "force", "forceSub", "channel"])
    natural(c[k], "cursor " + k);
  requireTrue(c.product === result.productRows.length && c.productPhase === "terminals" &&
    c.productSub === 0, "product queue not exactly exhausted");
  requireTrue(c.safety === result.safetyRows.length && c.safetyPhase === "terminals" &&
    c.safetySub === 0, "non-sink safety queue not exactly exhausted");
  requireTrue(c.force === result.forcedSlots.length && c.forceSub === 0 && c.channel < 3,
    "forced-label queue not exactly exhausted");
}
function assertSeed(result, transport) {
  const s = exactRecord(result.seedSlot, ["key", "baseState", "bit", "centerSlot", "word"], "seed slot");
  exactRecord(s.word, ["pairs", "center"], "seed word");
  requireTrue(Array.isArray(s.word.pairs) && s.word.pairs.length === 1 &&
    s.word.pairs[0] === 7 && s.word.center === 18, "original196 seed only");
  const decoded = slot(transport, s.key);
  requireTrue(decoded.baseNumber === s.baseState && decoded.bit === s.bit &&
    decoded.centerSlot === s.centerSlot && s.bit === 0 && s.centerSlot === 10,
    "seed key / fields / center / parity mismatch");
  // The actual numeric [7] endpoint is not recomputed here. The generated
  // seed_slot_matches_original196 theorem checks it in Lean before acceptance.
  return decoded;
}

function validateResult(result, physical, transport, policy) {
  exactRecord(result, ["schema", "status", "stopReason", "contradiction", "bindings",
    "supplierBindings", "capacities", "seedSlot", "limits", "counts", "cursors",
    "physicalStates", "productRows", "safetyRows", "implications", "forcedSlots",
    "forbiddenSlots", "elapsedMilliseconds", "resourceContract", "proofAcceptance",
    "LeanCandidateCompiled", "original196Resolved", "oldFrontierRestored"], "result");
  requireTrue(result.schema === "p196.symbol8.original196.sparse_sink_construction_result.v1" &&
    result.status === "CLOSED_LABEL_MODEL_UNVERIFIED", "only closed unverified constructor result is exportable");
  requireTrue(result.stopReason ===
    "All current product, non-sink safety and Horn-label queues are exhausted." &&
    result.contradiction === null, "closed-result reason / contradiction mismatch");
  for (const k of ["proofAcceptance", "LeanCandidateCompiled", "original196Resolved", "oldFrontierRestored"])
    requireTrue(result[k] === false, "construction must not claim " + k);
  let totalRows = 0;
  for (const section of SECTIONS) {
    boundedArray(result[section], policy.maxRowsPerSection, section);
    totalRows += result[section].length;
  }
  requireTrue(totalRows <= policy.maxTotalRows, "aggregate row bound");
  requireTrue(result.productRows.length >= 2 && result.safetyRows.length >= 1 &&
    result.forcedSlots.length >= 1, "required initial supports absent");
  assertBindings(result);
  assertResourceRecords(result);
  assertClosedCursors(result);
  requireTrue(Array.isArray(result.physicalStates) && result.physicalStates.length === 46,
    "all 46 canonical physical records required");
  result.physicalStates.forEach((s, i) => samePhysical(s, physical.states[i], "physical state " + i));
  samePhysical(result.physicalStates[0],
    {overflow:0, low:0, high:0, delay:-1, started:false}, "initial physical 0");
  samePhysical(result.physicalStates[1],
    {overflow:1, low:0, high:1, delay:1, started:false}, "initial physical 1");

  const products = [], productKeys = new Set();
  result.productRows.forEach((r, i) => {
    exactRecord(r, ["key", "physicalState", "parent", "edge"], "product row");
    const p = product(transport, r.key);
    requireTrue(r.physicalState === p.physicalState, "physical state / product key mismatch");
    unique(productKeys, r.key, "product support");
    if (i < 2) {
      rootSentinels(r.parent, r.edge, "product start");
      requireTrue(r.key === transport.productKey(i + ",0,0", 0, 0), "both exact product starts required");
    } else {
      priorIndex(r.parent, i, "product parent");
      index(r.edge, physical.edges.length, "product edge");
      const e = physical.edges[r.edge];
      requireTrue(e.source === result.productRows[r.parent].physicalState &&
        e.target === r.physicalState, "product-parent physical edge mismatch");
    }
    products.push(p);
  });

  const safety = [], safetyKeys = new Set();
  result.safetyRows.forEach((r, i) => {
    exactRecord(r, ["key", "stateKey", "monitor", "parent", "symbol"], "safety row");
    const q = state(transport, r.stateKey);
    natural(r.monitor, "stored monitor", 2);
    requireTrue(r.key === JSON.stringify(["s8-safe-live-v1", r.stateKey, r.monitor]),
      "canonical non-sink safety key required");
    unique(safetyKeys, r.key, "safety support");
    if (i === 0) {
      rootSentinels(r.parent, r.symbol, "safety start");
      requireTrue(r.stateKey === transport.stateKey(0, 0) && r.monitor === 0,
        "original non-sink monitor initial row required");
    } else {
      priorIndex(r.parent, i, "safety parent");
      natural(r.symbol, "safety symbol", 18);
      requireTrue(!(result.safetyRows[r.parent].monitor === 0 && r.symbol === 0),
        "empty-prefix leading zero is not an allowed safety edge");
    }
    safety.push(q);
  });

  const seed = assertSeed(result, transport);
  const implicationKeys = new Set();
  result.implications.forEach(r => {
    exactRecord(r, ["from", "to", "terminalIndex", "inputCenter", "outputCenter", "extra", "productRow"],
      "implication");
    const a = slot(transport, r.from), b = slot(transport, r.to);
    index(r.productRow, products.length, "implication product row");
    index(r.terminalIndex, physical.terminalRows.length, "physical terminal index");
    optionalCenter(r.inputCenter, "input center");
    optionalCenter(r.outputCenter, "output center");
    optionalPair(r.extra, "output extra pair");
    const p = products[r.productRow], t = physical.terminalRows[r.terminalIndex];
    requireTrue(t.source === p.physicalState && t.center === r.inputCenter &&
      t.outputCenter === r.outputCenter && t.extra === r.extra,
      "implication / exact physical terminal mismatch");
    requireTrue(a.baseNumber === p.inputBase && a.bit === p.inputBit &&
      a.centerSlot === centerSlot(r.inputCenter) && b.centerSlot === centerSlot(r.outputCenter),
      "terminal input or center mismatch");
    requireTrue(b.bit === transport.advanceOutputExtraBit(p.outputBit, r.extra),
      "output extra-pair parity mismatch");
    if (r.extra === null)
      requireTrue(b.baseNumber === p.outputBase, "null extra must preserve output state");
    unique(implicationKeys, JSON.stringify([r.from, r.to]), "implication endpoints");
  });

  const forced = [], forcedKeys = new Set();
  result.forcedSlots.forEach((r, i) => {
    exactRecord(r, ["key", "parentForced", "implication"], "forced slot");
    const decoded = slot(transport, r.key);
    unique(forcedKeys, r.key, "forced labels");
    if (i === 0) {
      rootSentinels(r.parentForced, r.implication, "forced seed");
      requireTrue(r.key === result.seedSlot.key, "first forced label must be the original seed");
    } else {
      priorIndex(r.parentForced, i, "forced parent");
      index(r.implication, result.implications.length, "forced implication");
      const edge = result.implications[r.implication];
      requireTrue(edge.from === result.forcedSlots[r.parentForced].key && edge.to === r.key,
        "forced-slot provenance mismatch");
    }
    forced.push(decoded);
  });

  const forbiddenKeys = new Set();
  result.forbiddenSlots.forEach(r => {
    exactRecord(r, ["key", "safetyRow", "centerSlot"], "forbidden slot");
    const decoded = slot(transport, r.key);
    index(r.safetyRow, safety.length, "forbidden safety row");
    natural(r.centerSlot, "forbidden center slot", 10);
    requireTrue(decoded.centerSlot === r.centerSlot &&
      decoded.baseNumber === safety[r.safetyRow].baseNumber &&
      decoded.bit === safety[r.safetyRow].bit, "forbidden-slot provenance mismatch");
    unique(forbiddenKeys, r.key, "forbidden labels");
    requireTrue(!forcedKeys.has(r.key), "closed output has a forced / forbidden intersection");
  });
  for (const edge of result.implications)
    requireTrue(!forcedKeys.has(edge.from) || forcedKeys.has(edge.to),
      "declared forced labels are not closed under their recorded implications");
  return {products, safety, forced, seed, totalRows};
}

function leanPhysical(s) {
  return "({ overflow := " + s.overflow + ", low := " + s.low +
    ", high := " + s.high + ", delay := (" + s.delay + "), started := " +
    String(s.started) + " } : State)";
}
function leanFin(decimal) { return "(stateOfLiteral " + decimal + " (by decide))"; }
function writer(maximum) {
  const parts = [];
  let bytes = 0;
  return {
    add(text) {
      const amount = Buffer.byteLength(text, "utf8");
      requireTrue(amount <= maximum - bytes, "Lean source byte allowance exhausted");
      bytes += amount;
      parts.push(text);
    },
    finish() { return parts.join(""); },
    bytes() { return bytes; }
  };
}
function listDeclaration(out, name, type, length, at) {
  const nodes = [];
  for (let start = 0, chunk = 0; start < length; start += CHUNK_ENTRIES, chunk++) {
    const part = name + "Part" + String(chunk).padStart(6, "0");
    const end = Math.min(length, start + CHUNK_ENTRIES), entries = [];
    for (let i = start; i < end; i++) entries.push("  " + at(i));
    out.add("private def " + part + " : List (" + type + ") := [\n" +
      entries.join(",\n") + "\n]\n\n");
    nodes.push(part);
  }
  let level = nodes, generation = 0;
  while (level.length > 1) {
    const next = [];
    for (let i = 0; i < level.length; i += 2) {
      if (i + 1 === level.length) { next.push(level[i]); continue; }
      const joint = name + "Join" + String(generation).padStart(3, "0") +
        "_" + String(i / 2).padStart(6, "0");
      out.add("private def " + joint + " : List (" + type + ") := " +
        level[i] + " ++ " + level[i + 1] + "\n\n");
      next.push(joint);
    }
    generation++;
    level = next;
  }
  out.add("def " + name + " : List (" + type + ") := " +
    (level.length === 0 ? "[]" : level[0]) + "\n\n");
}

function rawInputSnapshot(rawInputs) {
  exactRecord(rawInputs, FROZEN_INPUTS.map(row => row.store_key), "seven frozen supplier raws");
  const copy = Object.create(null);
  for (const row of FROZEN_INPUTS) {
    const raw = rawInputs[row.store_key];
    requireTrue(typeof raw === "string" && Buffer.byteLength(raw, "utf8") === row.bytes,
      "frozen input text and size: " + row.store_key);
    copy[row.store_key] = raw;
  }
  // The pinned supplier checks all seven whole identities before parsing them.
  return Object.freeze(copy);
}

// Exact source copy from the accepted constructor; no invocation at import.
function nextMonitor(m, q) {
  natural(m, "monitor", 3); natural(q, "pair symbol", 18);
  if (m === 0) return q <= 9 ? 1 : q === 11 ? 2 : 3;
  if (m === 1) return q <= 9 ? 1 : 3;
  if (m === 2) return q === 0 || q === 11 ? 2 : 3;
  return 3;
}

function buildExplicitTable(result, checked, physical, supplier, transport, policy) {
  const states = new Map(), queries = new Map();
  let queryRequests = 0, uniqueQueries = 0;
  const coverage = {
    originalSeedQueries: 0, productRows: 0, productEdges: 0,
    productTerminalRows: 0, outputExtraQueries: 0,
    safetyRows: 0, allowedSafetyEdges: 0, omittedSinkEdges: 0
  };
  function addState(key) {
    const parsed = state(transport, key);
    requireTrue(key === transport.stateKey(parsed.baseNumber, parsed.bit),
      "canonical exact state key");
    if (!states.has(key)) {
      requireTrue(states.size < policy.maxFiniteStates, "finite-state allowance exhausted");
      states.set(key, {key, original: parsed.index, exact: BigInt(parsed.index)});
    }
    return key;
  }
  function query(key, symbol) {
    natural(symbol, "query pair symbol", PAIR_ALPHABET - 1);
    requireTrue(queryRequests < policy.maxQueryRequests, "query-request allowance exhausted");
    queryRequests++;
    addState(key);
    let row = queries.get(key);
    if (row && row.has(symbol)) return row.get(symbol);
    requireTrue(uniqueQueries < policy.maxUniqueQueries, "unique-query allowance exhausted");
    // This is untrusted export-time recomputation, not Lean proof acceptance.
    const target = supplier.advancePair(key, symbol);
    requireTrue(typeof target === "string", "supplier must return an exact state key");
    addState(target);
    if (!row) { row = new Map(); queries.set(key, row); }
    row.set(symbol, target);
    uniqueQueries++;
    return target;
  }
  const initial = addState(transport.stateKey(0, 0));
  for (const p of checked.products) {
    addState(transport.stateKey(p.inputBase, p.inputBit));
    addState(transport.stateKey(p.outputBase, p.outputBit));
  }
  for (const r of result.safetyRows) addState(r.stateKey);
  for (const f of checked.forced) addState(transport.stateKey(f.baseNumber, f.bit));
  for (const r of result.implications) {
    for (const key of [r.from, r.to]) {
      const s = slot(transport, key);
      addState(transport.stateKey(s.baseNumber, s.bit));
    }
  }
  for (const r of result.forbiddenSlots) {
    const s = slot(transport, r.key);
    addState(transport.stateKey(s.baseNumber, s.bit));
  }
  const seedKey = addState(transport.stateKey(checked.seed.baseNumber, checked.seed.bit));
  requireTrue(query(initial, 7) === seedKey, "recomputed literal original196 seed mismatch");
  coverage.originalSeedQueries = 1;

  const edgesBySource = Array.from({length:46}, () => []);
  const terminalsBySource = Array.from({length:46}, () => []);
  for (let i = 0; i < physical.edges.length; i++) {
    const e = physical.edges[i];
    natural(e.source, "physical edge source", 45);
    natural(e.target, "physical edge target", 45);
    natural(e.input, "physical edge input", 18);
    natural(e.output, "physical edge output", 18);
    edgesBySource[e.source].push(e);
  }
  for (let i = 0; i < physical.terminalRows.length; i++) {
    const t = physical.terminalRows[i];
    natural(t.source, "physical terminal source", 45);
    optionalCenter(t.center, "physical input center");
    optionalCenter(t.outputCenter, "physical output center");
    optionalPair(t.extra, "physical output extra");
    terminalsBySource[t.source].push(t);
  }
  // Iterate the frozen supplied supports only. Never iterate newly added states.
  for (const p of checked.products) {
    coverage.productRows++;
    const input = transport.stateKey(p.inputBase, p.inputBit);
    const output = transport.stateKey(p.outputBase, p.outputBit);
    for (const e of edgesBySource[p.physicalState]) {
      query(input, e.input);
      query(output, e.output);
      coverage.productEdges++;
    }
    for (const t of terminalsBySource[p.physicalState]) {
      coverage.productTerminalRows++;
      if (t.extra !== null) {
        query(output, t.extra);
        coverage.outputExtraQueries++;
      }
    }
  }
  for (const r of result.safetyRows) {
    coverage.safetyRows++;
    for (let symbol = 0; symbol < PAIR_ALPHABET; symbol++) {
      if (r.monitor === 0 && symbol === 0) continue;
      coverage.allowedSafetyEdges++;
      if (nextMonitor(r.monitor, symbol) === 3) {
        coverage.omittedSinkEdges++;
        continue;
      }
      query(r.stateKey, symbol);
    }
  }

  // BigInt ordering is exact across the original 11,980,621,782,758,400 states.
  // Only the newly bounded dense indices below are JavaScript Numbers.
  const ordered = Array.from(states.values()).sort((a, b) =>
    a.exact < b.exact ? -1 : a.exact > b.exact ? 1 : 0);
  requireTrue(ordered.length > 0 && ordered[0].key === initial && ordered[0].exact === 0n,
    "original zero must be finite DFA index zero");
  const indexByKey = new Map();
  for (let i = 0; i < ordered.length; i++) {
    if (i > 0) requireTrue(ordered[i - 1].exact < ordered[i].exact,
      "distinct keys must have distinct exact original indices");
    indexByKey.set(ordered[i].key, i);
  }
  function finiteIndex(key) {
    const index = indexByKey.get(key);
    requireTrue(Number.isSafeInteger(index) && index >= 0 && index < ordered.length,
      "every retained or queried state must have one finite index");
    return index;
  }
  const transitionCellsExact = BigInt(ordered.length) * BigInt(PAIR_ALPHABET);
  const labelCellsExact = BigInt(ordered.length) * BigInt(CENTER_SLOTS);
  requireTrue(transitionCellsExact + labelCellsExact <= BigInt(policy.maxDenseCells),
    "combined dense transition and label cell allowance exhausted");
  const transitionCells = Number(transitionCellsExact), labelCells = Number(labelCellsExact);
  const forcedCellSet = new Set();
  const forced = checked.forced.map(f => {
    const q = finiteIndex(transport.stateKey(f.baseNumber, f.bit));
    const cell = q * CENTER_SLOTS + f.centerSlot;
    requireTrue(Number.isSafeInteger(cell) && cell < labelCells, "exact forced label cell");
    unique(forcedCellSet, cell, "renumbered forced label");
    return {state:q, center:f.center, centerSlot:f.centerSlot};
  });
  const products = checked.products.map(p => ({
    physicalState:p.physicalState,
    input:finiteIndex(transport.stateKey(p.inputBase, p.inputBit)),
    output:finiteIndex(transport.stateKey(p.outputBase, p.outputBit))
  }));
  const safety = result.safetyRows.map(r => ({
    state:finiteIndex(r.stateKey), monitor:r.monitor
  }));
  function transitionAt(cell) {
    const q = Math.floor(cell / PAIR_ALPHABET), symbol = cell % PAIR_ALPHABET;
    const row = queries.get(ordered[q].key), target = row && row.get(symbol);
    return target === undefined ? 0 : finiteIndex(target);
  }
  const queryLedger = [];
  for (const s of ordered) {
    const row = queries.get(s.key);
    if (!row) continue;
    for (let symbol = 0; symbol < PAIR_ALPHABET; symbol++) {
      if (row.has(symbol)) queryLedger.push({
        source:finiteIndex(s.key), symbol, target:finiteIndex(row.get(symbol))
      });
    }
  }
  requireTrue(queryLedger.length === uniqueQueries, "complete unique-query ledger");
  return {
    stateCount:ordered.length, transitionCells, labelCells, transitionAt,
    labelAt:cell => forcedCellSet.has(cell),
    products, safety, forced, seedIndex:finiteIndex(seedKey),
    stateMap:ordered.map((s, finiteIndex) => ({
      finiteIndex, stateKey:s.key, originalRefinedStateDecimal:s.original
    })),
    queryLedger, queryRequests, uniqueQueries, coverage,
    initialStateKey:initial
  };
}

function arrayDeclaration(out, name, type, length, at) {
  const nodes = [];
  for (let start = 0, chunk = 0; start < length; start += CHUNK_ENTRIES, chunk++) {
    const part = name + "Part" + String(chunk).padStart(6, "0");
    const end = Math.min(length, start + CHUNK_ENTRIES), entries = [];
    for (let i = start; i < end; i++) entries.push(String(at(i)));
    out.add("private def " + part + " : Array " + type + " := #[" +
      entries.join(", ") + "]\n\n");
    nodes.push(part);
  }
  let level = nodes, generation = 0;
  while (level.length > 1) {
    const next = [];
    for (let i = 0; i < level.length; i += 2) {
      if (i + 1 === level.length) { next.push(level[i]); continue; }
      const joint = name + "Join" + String(generation).padStart(3, "0") +
        "_" + String(i / 2).padStart(6, "0");
      out.add("private def " + joint + " : Array " + type + " := " +
        level[i] + " ++ " + level[i + 1] + "\n\n");
      next.push(joint);
    }
    generation++;
    level = next;
  }
  out.add("def " + name + " : Array " + type + " := " +
    (level.length === 0 ? "#[]" : level[0]) + "\n\n");
}

/**
 * SOURCE ONLY at publication. A later separately authorized invocation accepts
 * one complete canonical CLOSED result, the exact seven raw supplier inputs,
 * and all nine explicit policy fields. It deduplicates only required queries.
 * It neither searches recursively nor compiles/proves any emitted certificate.
 * No filesystem, network, process, constructor, or Lean command is invoked.
 */
export function exportOriginal196ExplicitFiniteDFA(resultRaw, rawInputs, rawPolicy) {
  const policy = policyOf(rawPolicy);
  const result = readCanonicalResult(resultRaw, policy.maxResultBytes);
  const raws = rawInputSnapshot(rawInputs);
  const physical = physicalReference(raws.freshseed_literal_data);
  const transport = createBoundSymbol8Transport();
  requireTrue(transport.legacyCodecBound === true, "exact product codec required");
  // This entire validation function is retained byte-for-byte from exporter30627.
  const checked = validateResult(result, physical, transport, policy);
  const supplier = createLengthFiveSymbol8Supplier(raws);
  const table = buildExplicitTable(result, checked, physical, supplier, transport, policy);
  const resultPin = identity(resultRaw);
  const out = writer(policy.maxLeanSourceBytes);
  out.add("import P196.FoldedDFAMonitor.SparseSafetySink0001\n\n" +
    "/-!\nUncompiled explicit finite-DFA candidate for the literal original196 seed.\n" +
    "The numeric supplier and its exported table are untrusted data.\n" +
    "Only the unchanged complete Lean checker can validate this candidate.\n" +
    "Constructor result SHA256: " + resultPin.sha256 + "\n-/\n\n" +
    "namespace " + NAMESPACE + "\n\n" +
    "open Agent107.FoldedTransducer Agent107.FoldedDFA\n" +
    "open Agent104.DFASafety\n" +
    "open Agent104.DFASafety.SparseCertificate0001\n" +
    "open Agent104.DFASafety.SparseSafetySink0001\n\n" +
    "set_option Elab.async false\nset_option maxRecDepth 10000\n" +
    "set_option maxHeartbeats 4000000\n\n" +
    "def stateCount : Nat := " + table.stateCount + "\n\n" +
    "private def stateOfLiteral (n : Nat) (h : n < stateCount) : Fin stateCount :=\n" +
    "  ⟨n, h⟩\n\n" +
    "private def zeroState : Fin stateCount := ⟨0, by decide⟩\n\n");
  arrayDeclaration(out, "transitionTable", "Nat", table.transitionCells, table.transitionAt);
  arrayDeclaration(out, "finalBits", "Bool", table.labelCells, table.labelAt);
  out.add("/-- Total lookup: all unqueried legal cells and all other symbols go to zero. -/\n" +
    "def delta (q : Fin stateCount) (symbol : Nat) : Fin stateCount :=\n" +
    "  let target := if symbol < 19 then transitionTable.getD (q.val * 19 + symbol) 0 else 0\n" +
    "  if h : target < stateCount then ⟨target, h⟩ else zeroState\n\n" +
    "/-- Exact emitted forced-slot bits; invalid centers are false. -/\n" +
    "def labels (q : Fin stateCount) (center : Option Nat) : Bool :=\n" +
    "  match center with\n" +
    "  | none => finalBits.getD (q.val * 11) false\n" +
    "  | some c => if c < 19 ∧ c % 2 = 0 then\n" +
    "      finalBits.getD (q.val * 11 + c / 2 + 1) false\n" +
    "    else false\n\n" +
    "def M : DFA stateCount where\n" +
    "  positive := by decide\n" +
    "  step := delta\n" +
    "  final := labels\n\n");
  result.physicalStates.forEach((s, i) =>
    out.add("private def physical" + String(i).padStart(2, "0") + " : State :=\n  " +
      leanPhysical(s) + "\n\n"));
  listDeclaration(out, "forcedLabelSlots", "Nat × Option Nat", table.forced.length,
    i => "(" + table.forced[i].state + ", " + leanCenter(table.forced[i].center) + ")");
  listDeclaration(out, "R", "ProductRow stateCount", table.products.length, i => {
    const p = table.products[i];
    return "(physical" + String(p.physicalState).padStart(2, "0") + ", " +
      leanFin(p.input) + ", " + leanFin(p.output) + ")";
  });
  listDeclaration(out, "S", "SafetyRow stateCount", table.safety.length,
    i => "(" + leanFin(table.safety[i].state) + ", MonitorState.m" + table.safety[i].monitor + ")");
  out.add("/-- The finite index assigned to the recorded literal original196 seed. -/\n" +
    "theorem seed_slot_matches_original196 :\n" +
    "    (M.step M.start 7).val = " + table.seedIndex + " := by\n  decide\n\n" +
    "/-- The unchanged complete sparse/sink checker, including the original seed. -/\n" +
    "theorem certificate_checked : checkCertificate196WithSink M R S = true := by\n  decide\n\n" +
    "/-- No acceptance is claimed until this exact module passes actual Lean verification. -/\n" +
    "theorem decimal196 : Lychrel196.Decimal196Conjecture :=\n" +
    "  certificate196WithSink_sound M R S certificate_checked\n\n" +
    ENDPOINTS.map(name => "#print axioms " + name).join("\n") +
    "\n\nend " + NAMESPACE + "\n");
  const leanRaw = out.finish(), sourcePin = identity(leanRaw);
  requireTrue(sourcePin.bytes === out.bytes(), "whole source byte identity");
  const output = {
    schema:"p196.original196.explicit_finite_dfa.uncompiled_lean_export.v1",
    status:"UNCOMPILED_EXPLICIT_FINITE_DFA_CERTIFICATE_SOURCE",
    source:{filename:FILENAME, module:MODULE, namespace:NAMESPACE, raw_utf8:leanRaw, ...sourcePin},
    inputResult:resultPin,
    frozenInputs:FROZEN_INPUTS.map(row => ({...row})),
    bindings:EXPORTER_BINDINGS,
    requestedPolicy:policy,
    sourceLiteralChunkEntries:CHUNK_ENTRIES,
    orderedEndpoints:[...ENDPOINTS],
    originalSeed:{pairs:[7], center:18, originalRefinedStateDecimal:checked.seed.state,
      finiteState:table.seedIndex, centerSlot:10, bit:0},
    completeSupportCounts:{
      physicalStates:46, productRows:result.productRows.length, safetyRows:result.safetyRows.length,
      forcedSlots:result.forcedSlots.length, implications:result.implications.length,
      forbiddenSlots:result.forbiddenSlots.length
    },
    finiteTable:{
      positiveStateCount:table.stateCount, pairAlphabet:19, centerSlots:11,
      transitionCells:table.transitionCells, labelCells:table.labelCells,
      defaultTransition:0, defaultFinal:false, recursiveTargetExpansion:false,
      renumberingOrder:"Ascending exact original refined Nat index; original zero is finite zero.",
      originalZeroStateKey:table.initialStateKey, originalZeroFiniteIndex:0,
      states:table.stateMap, queriedTransitions:table.queryLedger,
      queryRequests:table.queryRequests, uniqueSupplierQueries:table.uniqueQueries,
      queryCoverage:table.coverage
    },
    validationBoundary:{
      exactClosedResultValidatorReused:true,
      canonicalLiteralsAndRecordReferencesChecked:true,
      fullRecordedSupportsPreserved:true,
      numericTransitionSupplierInvoked:true,
      numericSupplierIsUntrustedData:true,
      numericalSeedEndpointCheckedByJavaScript:true,
      seedEndpointLeanTheoremRequired:true,
      completeMathematicalCheckerReimplemented:false,
      constructorExecutionReceiptVerified:false,
      actualFULLPrerequisitesVerified:false,
      acceptedCompilerOrObjectReceipt:null
    },
    LeanPrerequisites:{
      directImports:["P196.FoldedDFAMonitor.SparseSafetySink0001"],
      acceptedSinkFULLCommit:EXPORTER_BINDINGS.sinkFULL,
      Numeric11FULLRequired:false, ThirdFULLRequired:false,
      generatedCandidateFULL:null
    },
    outputEncoding:"Canonical JSON.stringify of this complete returned object.",
    generatedSourceCompiled:false, kernelAccepted:false, freshAxiomAuditAccepted:false,
    proofAcceptance:false, original196Resolved:false
  };
  const serialized = JSON.stringify(output);
  requireTrue(Buffer.byteLength(serialized, "utf8") <= policy.maxOutputBytes,
    "complete source-plus-map export output byte allowance exhausted");
  return output;
}
