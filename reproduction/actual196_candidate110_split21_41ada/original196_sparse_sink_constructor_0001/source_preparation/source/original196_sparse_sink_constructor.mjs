/* Fresh, bounded construction data for the original196 certificate.
 * This module is UNEXECUTED. Its output is never proof acceptance.
 * It does not load or continue the terminally rejected legacy frontier.
 */
import { createLengthFiveSymbol8Supplier } from "./lengthfive_symbol8_supplier.mjs";

export const CONSTRUCTION_BINDINGS = Object.freeze({
  schema: "p196.symbol8.original196.sparse_sink_constructor.v1",
  legacyAlgorithmReference: "38b3ac8b54396ebd66eed80a6cc57ddf52ae8b4c",
  transitionSupplierGit: "30aab49ee8fed8088a527e925b187b23a2e46b57",
  sparseConsumerFULL: "f1a9a548cb3319e5c6a071ca57fd774472dbd3d4",
  sinkSourceGit: "5a28c86a67eb309bfe7a9c2eb135ca9df81ed964",
  sinkSourceAPI: "f28cc20c631dc4b221b79bbf1a9e3ae91e1512f5",
  numericalSupplierFULL: null,
  sinkFULL: null,
  initialWord: Object.freeze({pairs: Object.freeze([7]), center: 18}),
  proofStatus: "UNTRUSTED_CONSTRUCTION_SOURCE_ONLY",
  oldFrontierRestoration: false
});

function fail(message) { throw new TypeError(message); }
function natural(value, name, maximum = Number.MAX_SAFE_INTEGER) {
  if (!Number.isSafeInteger(value) || Object.is(value, -0) ||
      value < 0 || value > maximum) fail(name);
  return value;
}
function limitsOf(raw) {
  const names = ["maxActions", "maxProductRows", "maxSafetyRows",
    "maxImplications", "maxForcedSlots", "maxForbiddenSlots", "maxWallMilliseconds"];
  if (!raw || typeof raw !== "object" || Array.isArray(raw) ||
      Object.keys(raw).length !== names.length ||
      Object.keys(raw).some(k => !names.includes(k))) fail("Exact resource fields required");
  const out = Object.create(null);
  for (const name of names) {
    const property = Object.getOwnPropertyDescriptor(raw, name);
    if (!property || !Object.hasOwn(property, "value")) fail("Resource data property");
    const value = natural(property.value, name);
    if (value < 1) fail("Positive resource allowance required");
    out[name] = value;
  }
  if (out.maxProductRows < 2) fail("Two initial physical rows required");
  if (out.maxActions > Math.floor((Number.MAX_SAFE_INTEGER - 1) / 2))
    fail("Action allowance exceeds exact transition-counter range");
  return Object.freeze(out);
}
function nextMonitor(m, q) {
  natural(m, "monitor", 3); natural(q, "pair symbol", 18);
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
function centerOf(slot) {
  natural(slot, "center slot", 10);
  return slot === 0 ? null : 2 * (slot - 1);
}
function safetyKey(stateKey, monitor) {
  natural(monitor, "monitor", 2);
  return JSON.stringify(["s8-safe-live-v1", stateKey, monitor]);
}
function stateLiteral(s) {
  for (const k of ["overflow", "low", "high"]) natural(s[k], "physical " + k);
  if (!Number.isSafeInteger(s.delay) || Object.is(s.delay, -0) ||
      typeof s.started !== "boolean") fail("Physical state literal");
  return "({ overflow := " + s.overflow + ", low := " + s.low +
    ", high := " + s.high + ", delay := (" + s.delay + "), started := " +
    String(s.started) + " } : State)";
}

/** One fresh construction. Returned partial queues preserve exact cursors.
 * No old frontier is accepted by this entry point.
 */
export function constructFreshOriginal196(rawInputs, rawLimits) {
  const limits = limitsOf(rawLimits);
  if (!rawInputs || typeof rawInputs !== "object" || Array.isArray(rawInputs))
    fail("Raw frozen input dictionary required");
  const raw = Object.create(null);
  for (const key of Reflect.ownKeys(rawInputs)) {
    const d = Object.getOwnPropertyDescriptor(rawInputs, key);
    if (typeof key !== "string" || !d || !Object.hasOwn(d, "value") ||
        typeof d.value !== "string") fail("Own raw string input required");
    raw[key] = d.value;
  }
  Object.freeze(raw);
  const supplier = createLengthFiveSymbol8Supplier(raw);
  const transport = supplier.transport;
  const physical = JSON.parse(raw.freshseed_literal_data);
  const initialPhysical = [
    {overflow:0,low:0,high:0,delay:-1,started:false},
    {overflow:1,low:0,high:1,delay:1,started:false}
  ];
  if (JSON.stringify(physical.states.slice(0, 2)) !== JSON.stringify(initialPhysical))
    fail("Both original physical initial states must be exact");
  const bySource = Array.from({length:46}, () => []);
  const terminalsBySource = Array.from({length:46}, () => []);
  physical.edges.forEach((e, i) => bySource[natural(e.source, "edge source", 45)].push(i));
  physical.terminalRows.forEach((r, i) =>
    terminalsBySource[natural(r.source, "terminal source", 45)].push(i));
  const started = performance.now();
  const productRows = [], safetyRows = [], implications = [], forcedSlots = [], forbiddenSlots = [];
  const productIndex = new Map(), safetyIndex = new Map(), implicationIndex = new Map();
  const forcedIndex = new Map(), forbiddenIndex = new Map(), successors = new Map();
  const cursors = {product:0, productPhase:"terminals", productSub:0,
    safety:0, safetyPhase:"terminals", safetySub:0, force:0, forceSub:0, channel:0};
  const counts = {actions:0, productEdges:0, productTerminals:0, safetyEdges:0,
    skippedSinkEdges:0, safetyTerminals:0, hornPropagations:0, baseTransitionCalls:0};
  let status = "RUNNING", stopReason = null, contradiction = null;

  function productParts(key) {
    const p = transport.parseProductKey(key);
    const [physicalState, inputBase, outputBase] =
      p.legacyExactProductKey.split(",").map(Number);
    return {...p, physicalState, inputBase, outputBase};
  }
  function appendProduct(key, parent, edge) {
    if (productIndex.has(key)) return productIndex.get(key);
    const p = productParts(key), i = productRows.length;
    productIndex.set(key, i);
    productRows.push({key, physicalState:p.physicalState, parent, edge});
    return i;
  }
  function appendSafety(stateKey, monitor, parent, symbol) {
    const key = safetyKey(stateKey, monitor);
    if (safetyIndex.has(key)) return safetyIndex.get(key);
    transport.parseStateKey(stateKey);
    const i = safetyRows.length;
    safetyIndex.set(key, i);
    safetyRows.push({key, stateKey, monitor, parent, symbol});
    return i;
  }
  function reject(forced, forbidden) {
    if (contradiction !== null) return;
    status = "FINITE_CONSTRAINT_CONTRADICTION_UNVERIFIED";
    contradiction = {forcedIndex:forced, forbiddenIndex:forbidden,
      slot:forcedSlots[forced].key,
      interpretation:"Horn-label chain meeting a canonical bad-monitor word; not an integer orbit counterexample."};
  }
  function force(key, parentForced, implication) {
    const old = forcedIndex.get(key);
    if (old !== undefined) return old;
    transport.parseTerminalKey(key);
    const i = forcedSlots.length;
    forcedIndex.set(key, i);
    forcedSlots.push({key, parentForced, implication});
    const bad = forbiddenIndex.get(key);
    if (bad !== undefined) reject(i, bad);
    return i;
  }
  function forbid(key, safetyRow, centerSlot) {
    if (forbiddenIndex.has(key)) return forbiddenIndex.get(key);
    transport.parseTerminalKey(key);
    const i = forbiddenSlots.length;
    forbiddenIndex.set(key, i);
    forbiddenSlots.push({key, safetyRow, centerSlot});
    const forced = forcedIndex.get(key);
    if (forced !== undefined) reject(forced, i);
    return i;
  }
  function imply(value, productRow) {
    const key = JSON.stringify([value.from, value.to]);
    if (implicationIndex.has(key)) return implicationIndex.get(key);
    const i = implications.length;
    implicationIndex.set(key, i);
    implications.push({...value, productRow});
    if (!successors.has(value.from)) successors.set(value.from, []);
    successors.get(value.from).push(i);
    const forced = forcedIndex.get(value.from);
    if (forced !== undefined) force(value.to, forced, i);
    return i;
  }

  appendProduct(transport.productKey("0,0,0", 0, 0), -1, -1);
  appendProduct(transport.productKey("1,0,0", 0, 0), -1, -1);
  appendSafety(transport.stateKey(0, 0), 0, -1, -1);
  const seedSlot = supplier.wordSlot(CONSTRUCTION_BINDINGS.initialWord);
  counts.baseTransitionCalls++;
  force(seedSlot.key, -1, -1);

  function performProduct() {
    if (cursors.product >= productRows.length) return false;
    const rowIndex = cursors.product, row = productRows[rowIndex];
    if (cursors.productPhase === "terminals") {
      const indices = terminalsBySource[row.physicalState];
      if (cursors.productSub < indices.length) {
        const index = indices[cursors.productSub++];
        const implication = supplier.terminalImplication(row.key, index);
        counts.productTerminals++;
        if (implication.extra !== null) counts.baseTransitionCalls++;
        imply(implication, rowIndex);
      } else {
        cursors.productPhase = "edges";
        cursors.productSub = 0;
      }
      return true;
    }
    const indices = bySource[row.physicalState];
    if (cursors.productSub < indices.length) {
      const index = indices[cursors.productSub++];
      const next = supplier.advanceProductEdge(row.key, index);
      counts.productEdges++;
      counts.baseTransitionCalls += 2;
      appendProduct(next, rowIndex, index);
    } else {
      cursors.product++;
      cursors.productPhase = "terminals";
      cursors.productSub = 0;
    }
    return true;
  }

  function performSafety() {
    if (cursors.safety >= safetyRows.length) return false;
    const rowIndex = cursors.safety, row = safetyRows[rowIndex];
    if (cursors.safetyPhase === "terminals") {
      if (cursors.safetySub < 11) {
        const slot = cursors.safetySub++, center = centerOf(slot);
        counts.safetyTerminals++;
        if (badTerminal(row.monitor, center)) {
          const state = transport.parseStateKey(row.stateKey);
          forbid(transport.terminalKey(state.baseNumber, state.bit, slot), rowIndex, slot);
        }
      } else {
        cursors.safetyPhase = "edges";
        cursors.safetySub = 0;
      }
      return true;
    }
    if (cursors.safetySub < 19) {
      const symbol = cursors.safetySub++;
      if (row.monitor === 0 && symbol === 0) return true;
      const monitor = nextMonitor(row.monitor, symbol);
      counts.safetyEdges++;
      if (monitor === 3) {
        // The separate Lean sink theorem completes every m3 state symbolically.
        // No pair transition is needed for this omitted stored row.
        counts.skippedSinkEdges++;
      } else {
        const stateKey = supplier.advancePair(row.stateKey, symbol);
        counts.baseTransitionCalls++;
        appendSafety(stateKey, monitor, rowIndex, symbol);
      }
    } else {
      cursors.safety++;
      cursors.safetyPhase = "terminals";
      cursors.safetySub = 0;
    }
    return true;
  }

  function performForce() {
    if (cursors.force >= forcedSlots.length) return false;
    const rowIndex = cursors.force, row = forcedSlots[rowIndex];
    const indices = successors.get(row.key) || [];
    if (cursors.forceSub < indices.length) {
      const index = indices[cursors.forceSub++];
      counts.hornPropagations++;
      force(implications[index].to, rowIndex, index);
    } else {
      cursors.force++;
      cursors.forceSub = 0;
    }
    return true;
  }

  function exhaustedLimit() {
    const pairs = [
      ["maxActions", counts.actions],
      ["maxProductRows", productRows.length],
      ["maxSafetyRows", safetyRows.length],
      ["maxImplications", implications.length],
      ["maxForcedSlots", forcedSlots.length],
      ["maxForbiddenSlots", forbiddenSlots.length]
    ];
    for (const [name, used] of pairs) if (used >= limits[name]) return name;
    if (performance.now() - started >= limits.maxWallMilliseconds)
      return "maxWallMilliseconds";
    return null;
  }

  const channels = [performProduct, performSafety, performForce];
  while (status === "RUNNING") {
    const exhausted = exhaustedLimit();
    if (exhausted !== null) {
      status = "PARTIAL_RESOURCE_LIMIT_UNVERIFIED";
      stopReason = exhausted;
      break;
    }
    let performed = false;
    for (let offset = 0; offset < channels.length; offset++) {
      const channel = (cursors.channel + offset) % channels.length;
      if (channels[channel]()) {
        counts.actions++;
        cursors.channel = (channel + 1) % channels.length;
        performed = true;
        break;
      }
    }
    if (!performed) {
      status = "CLOSED_LABEL_MODEL_UNVERIFIED";
      stopReason = "All current product, non-sink safety and Horn-label queues are exhausted.";
    }
  }

  return {
    schema: "p196.symbol8.original196.sparse_sink_construction_result.v1",
    status, stopReason, contradiction,
    bindings: CONSTRUCTION_BINDINGS,
    supplierBindings: supplier.sourceBindings,
    capacities: transport.capacities,
    seedSlot, limits, counts, cursors,
    physicalStates: physical.states,
    productRows, safetyRows, implications, forcedSlots, forbiddenSlots,
    elapsedMilliseconds: performance.now() - started,
    resourceContract: {
      wallGuard: "Cooperative between atomic steps; a caller hard deadline remains required.",
      initialRowsCharged: true,
      equalityMayStopBeforeClosureRecognition: true,
      oneStepAddsAtMostOneRowToEachGrowingArray: true
    },
    proofAcceptance: false,
    LeanCandidateCompiled: false,
    original196Resolved: false,
    oldFrontierRestored: false
  };
}
