/* Source-only exact transition supplier and parity call-site adapter.
 * Importing this module does not load inputs, traverse a graph, construct a
 * candidate, run a certificate, restore a frontier, or invoke a search.
 * The three marked legacy spans below are copied byte for byte.
 */
import { createHash } from "node:crypto";
import { createBoundSymbol8Transport, LEGACY_BINDING } from "./symbol8_legacy_binding.mjs";

export const SOURCE_BINDINGS = Object.freeze({
  schema: "p196.symbol8.lengthfive_transition_supplier.v1",
  legacySourceGit: "38b3ac8b54396ebd66eed80a6cc57ddf52ae8b4c",
  legacySourceSha256: "45abed29b3c40b414e673d3e74712abc32f1ea861e1bdff214550de6ecba1624",
  inputManifestGit: "7377792510207de4a38c496a39b1e9aaaeb06a26",
  inputManifestSha256: "fa9e04445accd48bdf51d66265256b2aae7ac19ffff8b7300c061dd205710199",
  codecGit: "53a1d6438bf64d4e9f9172b1fd66a2bc7fc4bd80",
  transportGit: "b02f523694f3ac9064f3f86903dcce4b28c13489",
  baseStateCountDecimal: "5990310891379200",
  runtimePairAlphabet: 19,
  physicalStateCount: 46,
  leanDelta: "Agent104.DFASafety.NativeRefinements.Batch31SymbolEightNumericSupplier0001.delta5",
  proofStatus: "UNCOMPILED_DEPENDENCY_CLOSURE_PENDING"
});

const EXACT_INPUTS = Object.freeze([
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

function fail(message) { throw new TypeError(message); }
function deepFreeze(value) {
  if (value !== null && typeof value === "object") {
    for (const key of Object.keys(value)) deepFreeze(value[key]);
    Object.freeze(value);
  }
  return value;
}
function readExactInputs(rawInputs) {
  if (rawInputs === null || typeof rawInputs !== "object" || Array.isArray(rawInputs))
    fail("Seven named raw input bodies required");
  const descriptors = Object.getOwnPropertyDescriptors(rawInputs);
  const keys = Reflect.ownKeys(descriptors);
  if (keys.length !== EXACT_INPUTS.length ||
      keys.some(key => typeof key !== "string" ||
        !EXACT_INPUTS.some(row => row.store_key === key)))
    fail("Exact seven-input allowlist required");
  const exactInputs = Object.create(null);
  for (const expected of EXACT_INPUTS) {
    const property = descriptors[expected.store_key];
    if (!property || !Object.hasOwn(property, "value") ||
        typeof property.value !== "string")
      fail("Raw input must be an own string-valued data property");
    const body = Buffer.from(property.value, "utf8");
    const sha256 = createHash("sha256").update(body).digest("hex");
    const git = createHash("sha1")
      .update(Buffer.from("blob " + body.length + "\0", "utf8"))
      .update(body).digest("hex");
    if (body.length !== expected.bytes || sha256 !== expected.sha256 ||
        git !== expected.git_blob)
      fail("Frozen input identity mismatch: " + expected.store_key);
    exactInputs[expected.store_key] = deepFreeze(JSON.parse(property.value));
  }
  return Object.freeze(exactInputs);
}

function createLegacyTransition(data, refinement, profile, third, accepted, trie, memory) {
  // BEGIN exact legacy transition span.
  if (accepted?.schema !== "p196.retained_certificate.tuple_coordinate_analysis.v1" || trie?.schema !== "p196.certified_positive_prefix_trie.v1" || trie.trieStates !== 26 || memory?.schema !== "p196.length_five398_candidate.v1") throw Error("Exact trie, persistent register, and certificate coordinates required");
  const baseTransitions = refinement.new_partition.transitions;
  const baseCoordinates = refinement.new_partition.state_coordinates;
  const profileTransitions = profile.profile_transitions;
  const P = profile.saved_profile_states, Q = third.quotient_states;
  const T = trie.trieStates;
  const checkedState = q => {
    if (!Number.isSafeInteger(q) || q < 0 || q >= N) throw Error("Invalid exact current state");
    return q;
  };
  const inheritedState = q => Math.floor(q / 5);
  const lengthFive = q => q % 5;
  const focusedOf = q => Math.floor(inheritedState(q) / 32);
  const suffixOf = q => inheritedState(q) % 32;
  const registerOf = q => Math.floor(focusedOf(q) / 3);
  const lengthClock = q => focusedOf(q) % 3;
  const trieOf = q => Math.floor(registerOf(q) / 398);
  const prefixTag = q => registerOf(q) % 398;
  const project = q => { const t = trieOf(q); return t < T ? trie.baseRuns[t] : t - T; };
  const oldOf = q => Math.floor(project(q) / Q), thirdOf = q => project(q) % Q;
  const baseOf = q => Math.floor(oldOf(q) / (P * 11));
  const profileOf = q => Math.floor(oldOf(q) / 11) % P;
  const coords = q => baseCoordinates[baseOf(q)];
  const step = (q, symbol) => {
    checkedState(q);
    if (!Number.isInteger(symbol) || symbol < 0 || symbol >= 19) throw Error("Pair label outside exact alphabet");
    const t = trieOf(q);
    let nextTrie;
    if (t < T && trie.children[t][symbol] !== null) nextTrie = trie.children[t][symbol];
    else {
      const a = baseOf(q), g = profileOf(q), charge = oldOf(q) % 11, parity = baseCoordinates[a][2];
      const nextCharge = parity === 0 ? (charge + symbol) % 11 : (charge + 11 - symbol % 11) % 11;
      const nextOld = (baseTransitions[a][symbol] * P + profileTransitions[g][symbol]) * 11 + nextCharge;
      nextTrie = T + nextOld * Q + third.transitions[thirdOf(q)][symbol];
    }
    const tag = prefixTag(q);
    const nextTag = tag === 184 && symbol === 14 ? 386 :
      tag === 347 && symbol === 13 ? 385 :
      tag === 180 ? (symbol === 4 ? 387 : 388) :
      tag === 144 ? (symbol === 3 ? 389 : 390) :
      tag === 340 ? (symbol === 4 ? 391 : 392) :
      tag === 267 ? (symbol === 11 ? 394 : 395) :
      tag === 100 ? (symbol === 7 ? 396 : 397) :
      tag === 391 ? (symbol === 9 ? 393 : 392) :
      tag === 0 ? 1 + symbol :
      tag < 20 ? 20 + (tag - 1) * 19 + symbol :
      tag === 184 ? (symbol === 5 || symbol === 8 ? 382 : 381) :
      tag === 347 ? (symbol === 10 ? 384 : 383) : tag;
    const nextFocused = 3 * (398 * nextTrie + nextTag) + (lengthClock(q) + 1) % 3;
    if (!Number.isSafeInteger(nextFocused) || nextFocused < 0 || nextFocused >= memory.inheritedFocusedCapacity)
      throw Error("Invalid exact inherited coordinate");
    const nextOldState = 32 * nextFocused + (8 * (suffixOf(q) % 4) + symbol % 8);
    return checkedState(5 * nextOldState + (lengthFive(q) + 1) % 5);
  };
  const N = 5 * 32 * 3 * 398 * (baseTransitions.length * P * 11 * Q + T), K = 11;
  if (!Number.isSafeInteger(N) || N !== 5990310891379200) throw Error("Unsafe or unexpected current state capacity");
  // END exact legacy transition span.
  // BEGIN exact legacy structural guards.
  if (N !== memory.states || memory.inheritedStateCapacity !== 1198062178275840 || memory.extraLengthModulus !== 5 || memory.inheritedFocusedCapacity * 32 * 5 !== N || memory.inheritedRegisterCapacity !== 398 * trie.states || memory.initial !== 0) throw Error("Length-register capacity or initial-state mismatch");
  if (baseTransitions.length !== refinement.new_partition.states || baseTransitions.length !== 994 ||
      profileTransitions.length !== P || P !== 493 || Q !== 5817 ||
      third.status !== "COMPUTATIONAL_STABLE_OUTPUT_MASK_QUOTIENT" || third.initial !== 0 ||
      third.transitions.length !== Q || third.terminal_masks.length !== Q) throw Error("Exact complete depth-three refinement required");
  if (memory.encoding?.individual_slot_Number_safe !== false) throw Error("Current slots must not be packed Numbers");
  // END exact legacy structural guards.
  if (!Array.isArray(data.states) || data.states.length !== 46 ||
      !Array.isArray(data.edges) || !Array.isArray(data.terminalRows))
    fail("Pinned physical table container shape required");
  return Object.freeze({step, states: N});
}

/** Bind only exact private JSON snapshots; do not invoke this during source review. */
export function createLengthFiveSymbol8Supplier(rawInputs) {
  const exactInputs = readExactInputs(rawInputs);
  const physical = exactInputs.freshseed_literal_data;
  const memory = exactInputs.lengthFiveConstruction;
  const base = createLegacyTransition(
    physical,
    exactInputs.uniform_residue_parity_refinement,
    exactInputs.uniform_two_step_refinement_result,
    exactInputs.third_preimage_minimization_result,
    memory.accepted,
    exactInputs.positiveTrieConstruction,
    memory
  );
  const transport = createBoundSymbol8Transport();
  if (transport.legacyCodecBound !== true ||
      transport.capacities.baseStateCountDecimal !== SOURCE_BINDINGS.baseStateCountDecimal ||
      LEGACY_BINDING.legacySourceGit !== SOURCE_BINDINGS.legacySourceGit ||
      LEGACY_BINDING.physicalDataGit !== EXACT_INPUTS[0].git_blob)
    fail("Exact existing codec binding required");

  // BEGIN exact legacy optional-center slot conversion.
  const slot = c => {
    if (c === null) return 0;
    if (!Number.isInteger(c) || c < 0 || c > 18 || c % 2 !== 0) throw Error("Invalid center label");
    return c / 2 + 1;
  };
  // END exact legacy optional-center slot conversion.

  function baseDelta(q, symbol) {
    // This checks q without constructing an unsafe full packed Number.
    transport.stateKey(q, 0);
    return base.step(q, symbol);
  }
  function readProduct(key) {
    const parsed = transport.parseProductKey(key);
    // The unchanged codec has already validated this canonical three-number key.
    const [t, a, b] = parsed.legacyExactProductKey.split(",").map(Number);
    return {t, a, b, inputBit: parsed.inputBit, outputBit: parsed.outputBit};
  }
  function rowAt(rows, index, source, name) {
    if (!Number.isSafeInteger(index) || Object.is(index, -0) ||
        index < 0 || index >= rows.length)
      fail(name + " index");
    const row = rows[index];
    if (row.source !== source) fail(name + " physical source mismatch");
    return row;
  }
  function advancePair(key, symbol) {
    const state = transport.parseStateKey(key);
    return transport.stateKey(
      baseDelta(state.baseNumber, symbol),
      transport.advancePairBit(state.bit, symbol)
    );
  }
  function advanceProductEdge(key, edgeIndex) {
    const state = readProduct(key);
    const edge = rowAt(physical.edges, edgeIndex, state.t, "edge");
    const inputState = baseDelta(state.a, edge.input);
    const outputState = baseDelta(state.b, edge.output);
    return transport.productKey(
      edge.target + "," + inputState + "," + outputState,
      transport.advancePairBit(state.inputBit, edge.input),
      transport.advancePairBit(state.outputBit, edge.output)
    );
  }
  function terminalImplication(key, terminalIndex) {
    const state = readProduct(key);
    const terminal = rowAt(physical.terminalRows, terminalIndex, state.t, "terminal");
    // null consumes no pair; 0 consumes one pair labeled zero on output only.
    const outputState = terminal.extra === null ?
      state.b : baseDelta(state.b, terminal.extra);
    const outputBit = transport.advanceOutputExtraBit(state.outputBit, terminal.extra);
    return Object.freeze({
      from: transport.terminalKey(state.a, state.inputBit, slot(terminal.center)),
      to: transport.terminalKey(outputState, outputBit, slot(terminal.outputCenter)),
      terminalIndex,
      inputCenter: terminal.center,
      outputCenter: terminal.outputCenter,
      extra: terminal.extra
    });
  }
  function wordSlot(word) {
    if (word === null || typeof word !== "object" || !Array.isArray(word.pairs))
      fail("Literal word required for a refined example slot");
    const center = word.center;
    const centerSlot = slot(center);
    const pairs = Object.freeze(Array.from(word.pairs));
    let q = 0, bit = 0;
    for (const symbol of pairs) {
      q = baseDelta(q, symbol);
      bit = transport.advancePairBit(bit, symbol);
    }
    return Object.freeze({
      key: transport.terminalKey(q, bit, centerSlot),
      baseState: q,
      bit,
      centerSlot,
      word: Object.freeze({pairs, center})
    });
  }
  return Object.freeze({
    sourceBindings: SOURCE_BINDINGS,
    transport,
    baseDelta,
    advancePair,
    advanceProductEdge,
    terminalImplication,
    wordSlot
  });
}
