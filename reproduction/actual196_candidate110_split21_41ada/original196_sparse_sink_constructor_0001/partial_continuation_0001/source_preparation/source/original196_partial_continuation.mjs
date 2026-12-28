/* Exact, bounded continuation of a complete original196 PARTIAL result.
 * SOURCE ONLY / UNEXECUTED. Returned construction data is never proof acceptance.
 * No fresh initialization or terminally rejected legacy frontier is accepted.
 */
import { createHash } from "node:crypto";
import { createLengthFiveSymbol8Supplier, SOURCE_BINDINGS } from "./lengthfive_symbol8_supplier.mjs";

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

export const CONTINUATION_BINDINGS = Object.freeze({
  schema: "p196.symbol8.original196.partial_continuation.v1",
  scope: "original196-partial-continuation-0001",
  donorSourceGit: "7a5b0c3df0df151ee72b76c703f4123462d76aef",
  donorSourceSha256: "b47ad7f00998a53651a9fd62581af47178b1bc29456f99f860a23011a1366f18",
  supplierSourceGit: "30aab49ee8fed8088a527e925b187b23a2e46b57",
  priorResultMaximumBytes: 134217728,
  authorityMaximumBytes: 131072,
  acceptedPriorStatus: "PARTIAL_RESOURCE_LIMIT_UNVERIFIED",
  oldFrontierRestoration: false,
  proofAcceptance: false
});

function exactRecord(value, names, label) {
  if (value === null || typeof value !== "object" || Array.isArray(value))
    fail(label + " object");
  const keys = Reflect.ownKeys(value);
  if (keys.length !== names.length || keys.some(k => typeof k !== "string" || !names.includes(k)))
    fail(label + " exact fields");
  for (const key of keys) {
    const d = Object.getOwnPropertyDescriptor(value, key);
    if (!d || !Object.hasOwn(d, "value")) fail(label + " own data fields");
  }
  return value;
}
function sameData(a, b) {
  if (Object.is(a, b)) return true;
  if (a === null || b === null || typeof a !== typeof b || typeof a !== "object")
    return false;
  if (Array.isArray(a) !== Array.isArray(b)) return false;
  const ka = Object.keys(a).sort(), kb = Object.keys(b).sort();
  return ka.length === kb.length && ka.every((k,i) => k === kb[i] && sameData(a[k], b[k]));
}
function pinShape(value, label, maximum = CONTINUATION_BINDINGS.priorResultMaximumBytes) {
  exactRecord(value, ["bytes","sha256","git_blob"], label);
  natural(value.bytes, label + " bytes", maximum);
  if (value.bytes < 1 || typeof value.sha256 !== "string" ||
      !/^[0-9a-f]{64}$/.test(value.sha256) || typeof value.git_blob !== "string" ||
      !/^[0-9a-f]{40}$/.test(value.git_blob)) fail(label + " identity");
  return value;
}
function exactTextPin(raw, expected, maximum, label) {
  pinShape(expected, label, maximum);
  if (typeof raw !== "string" || raw.length > maximum) fail(label + " bounded full text");
  const bytes = Buffer.from(raw, "utf8");
  if (bytes.length > maximum || bytes.toString("utf8") !== raw) fail(label + " exact UTF8");
  const observed = {
    bytes: bytes.length,
    sha256: createHash("sha256").update(bytes).digest("hex"),
    git_blob: createHash("sha1").update(Buffer.from("blob " + bytes.length + "\0","utf8"))
      .update(bytes).digest("hex")
  };
  if (!sameData(observed, expected)) fail(label + " whole identity");
  return observed;
}
function commit(value, label) {
  if (typeof value !== "string" || !/^[0-9a-f]{40}$/.test(value)) fail(label);
}
function finiteElapsed(value, label) {
  if (typeof value !== "number" || !Number.isFinite(value) ||
      Object.is(value, -0) || value < 0 || value > Number.MAX_SAFE_INTEGER) fail(label);
  return value;
}
function checkedActual(value) {
  exactRecord(value, ["candidate_sha","source_parent","run_id","job_id","attempt",
    "event","branch","workflow_path","job_name"], "current actual");
  commit(value.candidate_sha, "current candidate"); commit(value.source_parent, "current parent");
  if (natural(value.run_id, "current run") < 1 || natural(value.job_id, "current job") < 1 ||
      value.attempt !== 1 || value.event !== "push") fail("Current provider tuple");
  for (const key of ["branch","workflow_path","job_name"])
    if (typeof value[key] !== "string" || value[key].length < 1) fail("Current actual " + key);
  return value;
}
function readContinuationState(priorRaw, authorityRaw, authorityPin, runtimeIdentity, limits) {
  exactTextPin(authorityRaw, authorityPin, CONTINUATION_BINDINGS.authorityMaximumBytes,
    "Root continuation binding");
  const authority = JSON.parse(authorityRaw);
  exactRecord(authority, ["schema","status","scope_id","source_only","authorized","one_shot",
    "retry_budget","Root_reservation_commit","current_source","current_source_review",
    "supplier_source","codec_source","transport_source","input_manifest_git",
    "input_manifest_sha256","prior","limits","current_actual","continuation_ordinal",
    "maxPriorResultBytes"], "Root continuation binding");
  if (authority.schema !== "p196.original196.partial_continuation.Root_binding.v1" ||
      authority.status !== "ROOT_RESERVED_SINGLE_ORIGINAL196_PARTIAL_CONTINUATION" ||
      authority.scope_id !== CONTINUATION_BINDINGS.scope ||
      authority.source_only !== false || authority.authorized !== true ||
      authority.one_shot !== true || authority.retry_budget !== 0)
    fail("Explicit inactive-to-actual Root continuation authority required");
  commit(authority.Root_reservation_commit, "Root reservation");
  commit(authority.current_source_review, "Current source review");
  pinShape(authority.current_source, "Current continuation source");
  pinShape(authority.supplier_source, "Current supplier source");
  pinShape(authority.codec_source, "Current codec source");
  pinShape(authority.transport_source, "Current transport source");
  if (authority.current_source.git_blob === CONTINUATION_BINDINGS.donorSourceGit ||
      authority.supplier_source.bytes !== 13538 ||
      authority.supplier_source.git_blob !== CONTINUATION_BINDINGS.supplierSourceGit ||
      authority.supplier_source.sha256 !== "004c3f46c5e9dc26030867b157d7241812586d3fa6ca417da4e9ec7009fe5712" ||
      authority.codec_source.git_blob !== SOURCE_BINDINGS.codecGit ||
      authority.transport_source.git_blob !== SOURCE_BINDINGS.transportGit ||
      authority.input_manifest_git !== SOURCE_BINDINGS.inputManifestGit ||
      authority.input_manifest_sha256 !== SOURCE_BINDINGS.inputManifestSha256)
    fail("Exact unchanged supplier, codec, transport and input manifest");
  checkedActual(authority.current_actual);
  exactRecord(runtimeIdentity, ["status","current_source","supplier_source","codec_source",
    "transport_source","current_source_review","actual"], "Verified runtime identity");
  for (const key of ["current_source","supplier_source","codec_source","transport_source"])
    pinShape(runtimeIdentity[key], "Verified runtime " + key);
  checkedActual(runtimeIdentity.actual);
  if (runtimeIdentity.status !== "EXACT_EXECUTED_SOURCE_SET_AND_CURRENT_ACTUAL_VERIFIED" ||
      !sameData(runtimeIdentity.actual, authority.current_actual) ||
      runtimeIdentity.current_source_review !== authority.current_source_review ||
      ["current_source","supplier_source","codec_source","transport_source"]
        .some(k => !sameData(runtimeIdentity[k], authority[k])))
    fail("Outer reviewed caller must verify the actual executed source set and provider tuple");
  if (!sameData(authority.limits, limits)) fail("Exact prospective cumulative limits");
  const cap = natural(authority.maxPriorResultBytes, "Prior full result cap",
    CONTINUATION_BINDINGS.priorResultMaximumBytes);
  if (cap < 1) fail("Positive prior-result byte cap");
  const descriptor = exactRecord(authority.prior,
    ["result","producer_source","producer_kind","producer_receipt",
     "complete_byte_custody_adoption","continuation_ordinal","limits","counts","cursors",
     "array_lengths","seedSlot","elapsedMilliseconds"], "Exact predecessor descriptor");
  pinShape(descriptor.producer_source, "Prior producer source");
  pinShape(descriptor.producer_receipt, "Prior complete producer receipt");
  commit(descriptor.complete_byte_custody_adoption, "Prior complete byte custody adoption");
  natural(descriptor.continuation_ordinal, "Prior continuation ordinal");
  natural(authority.continuation_ordinal, "Current continuation ordinal");
  if (descriptor.continuation_ordinal >= Number.MAX_SAFE_INTEGER ||
      authority.continuation_ordinal !== descriptor.continuation_ordinal + 1)
    fail("Strictly next continuation ordinal");
  if (descriptor.producer_kind === "FRESH_13560") {
    if (descriptor.continuation_ordinal !== 0 ||
        !sameData(descriptor.producer_source, {
          bytes:13560,
          sha256:CONTINUATION_BINDINGS.donorSourceSha256,
          git_blob:CONTINUATION_BINDINGS.donorSourceGit
        })) fail("Exact original fresh producer required");
  } else if (descriptor.producer_kind === "SAME_CONTINUATION_SOURCE") {
    if (descriptor.continuation_ordinal < 1 ||
        !sameData(descriptor.producer_source, authority.current_source))
      fail("Exact already-reviewed continuation producer required");
  } else fail("Unreviewed predecessor producer");
  exactTextPin(priorRaw, descriptor.result, cap, "Complete predecessor result");
  const prior = JSON.parse(priorRaw);
  exactRecord(prior, ["schema","status","stopReason","contradiction","bindings","supplierBindings",
    "capacities","seedSlot","limits","counts","cursors","physicalStates","productRows","safetyRows",
    "implications","forcedSlots","forbiddenSlots","elapsedMilliseconds","resourceContract",
    "proofAcceptance","LeanCandidateCompiled","original196Resolved","oldFrontierRestored"],
    "Complete predecessor result");
  if (prior.schema !== "p196.symbol8.original196.sparse_sink_construction_result.v1" ||
      prior.status !== CONTINUATION_BINDINGS.acceptedPriorStatus ||
      prior.contradiction !== null || prior.proofAcceptance !== false ||
      prior.LeanCandidateCompiled !== false || prior.original196Resolved !== false ||
      prior.oldFrontierRestored !== false ||
      !sameData(prior.bindings, CONSTRUCTION_BINDINGS) ||
      !sameData(prior.supplierBindings, SOURCE_BINDINGS))
    fail("Only complete original196 PARTIAL unverified work may resume");
  const oldLimits = limitsOf(prior.limits);
  const countNames = ["actions","productEdges","productTerminals","safetyEdges",
    "skippedSinkEdges","safetyTerminals","hornPropagations","baseTransitionCalls"];
  exactRecord(prior.counts, countNames, "Preserved counters");
  for (const name of countNames) natural(prior.counts[name], "Preserved " + name);
  if (prior.counts.actions > oldLimits.maxActions ||
      prior.counts.baseTransitionCalls < 1 ||
      prior.counts.baseTransitionCalls > 2 * prior.counts.actions + 1 ||
      prior.counts.skippedSinkEdges > prior.counts.safetyEdges)
    fail("Exact safe cumulative counter range");
  const performed = ["productEdges","productTerminals","safetyEdges","safetyTerminals",
    "hornPropagations"].reduce((s,k) => s + BigInt(prior.counts[k]), 0n);
  if (performed > BigInt(prior.counts.actions)) fail("Atomic action accounting");
  const arrays = ["productRows","safetyRows","implications","forcedSlots","forbiddenSlots"];
  exactRecord(descriptor.array_lengths, arrays, "Preserved array lengths");
  for (const name of arrays) {
    if (!Array.isArray(prior[name]) || descriptor.array_lengths[name] !== prior[name].length)
      fail("Complete ordered predecessor array " + name);
  }
  if (prior.productRows.length < 2 || prior.safetyRows.length < 1 || prior.forcedSlots.length < 1)
    fail("Preserved original seed and initial rows");
  const resources = [
    ["maxActions",prior.counts.actions],["maxProductRows",prior.productRows.length],
    ["maxSafetyRows",prior.safetyRows.length],["maxImplications",prior.implications.length],
    ["maxForcedSlots",prior.forcedSlots.length],["maxForbiddenSlots",prior.forbiddenSlots.length]
  ];
  for (const [name,used] of resources) {
    if (used > oldLimits[name] || limits[name] < oldLimits[name] || limits[name] <= used)
      fail("Explicit nondecreasing cumulative allowance with current headroom: " + name);
  }
  if (typeof prior.stopReason !== "string" || !Object.hasOwn(oldLimits, prior.stopReason))
    fail("Preserved resource-stop reason");
  if (prior.stopReason !== "maxWallMilliseconds" &&
      resources.find(([name]) => name === prior.stopReason)?.[1] !== oldLimits[prior.stopReason])
    fail("Preserved exact limiting counter");
  for (const name of ["limits","counts","cursors","seedSlot","elapsedMilliseconds"])
    if (!sameData(prior[name], descriptor[name])) fail("Predecessor metadata binding " + name);
  finiteElapsed(prior.elapsedMilliseconds, "Preserved elapsed time");
  if (!sameData(prior.resourceContract, {
    wallGuard:"Cooperative between atomic steps; a caller hard deadline remains required.",
    initialRowsCharged:true,
    equalityMayStopBeforeClosureRecognition:true,
    oneStepAddsAtMostOneRowToEachGrowingArray:true
  })) fail("Unchanged atomic resource contract");
  return {authority, prior, authorityPin, priorPin:descriptor.result,
    baselineCounts:{...prior.counts}, baselineCursors:{...prior.cursors},
    baselineLengths:{...descriptor.array_lengths}};
}

/** Resume only a complete byte-admitted PARTIAL result under a distinct Root binding.
 * Returns {result, continuationReceipt}; the result retains the original schema.
 * No CLOSED or CONTRADICTION predecessor is a resumable or no-op input.
 */
export function resumePartialOriginal196(rawInputs, rawLimits, priorRaw,
    authorityRaw, authorityPin, runtimeIdentity) {
  const started = performance.now();
  const limits = limitsOf(rawLimits);
  const resumed = readContinuationState(priorRaw, authorityRaw, authorityPin, runtimeIdentity, limits);
  const prior = resumed.prior;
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
  const productRows = prior.productRows, safetyRows = prior.safetyRows,
    implications = prior.implications, forcedSlots = prior.forcedSlots,
    forbiddenSlots = prior.forbiddenSlots;
  const productIndex = new Map(), safetyIndex = new Map(), implicationIndex = new Map();
  const forcedIndex = new Map(), forbiddenIndex = new Map(), successors = new Map();
  const cursors = {...prior.cursors};
  const counts = {...prior.counts};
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

  const seedSlot = prior.seedSlot;
  restoreSavedState();

  function restoreSavedState() {
    if (!sameData(prior.capacities, transport.capacities) ||
        !sameData(prior.physicalStates, physical.states)) fail("Exact preserved capacities and physical table");
    exactRecord(seedSlot, ["key","baseState","bit","centerSlot","word"], "Preserved seed slot");
    exactRecord(seedSlot.word, ["pairs","center"], "Original196 seed word");
    if (!sameData(seedSlot.word, CONSTRUCTION_BINDINGS.initialWord) ||
        seedSlot.bit !== 0 || seedSlot.centerSlot !== 10 ||
        seedSlot.key !== transport.terminalKey(seedSlot.baseState, seedSlot.bit, seedSlot.centerSlot))
      fail("Exact preserved original196 [7]/some18 seed");
    const initialProducts = [
      transport.productKey("0,0,0", 0, 0),
      transport.productKey("1,0,0", 0, 0)
    ];
    for (let i = 0; i < productRows.length; i++) {
      const row = exactRecord(productRows[i], ["key","physicalState","parent","edge"], "Product row");
      const p = productParts(row.key);
      if (row.physicalState !== p.physicalState || productIndex.has(row.key))
        fail("Unique canonical preserved product row");
      if (i < 2) {
        if (row.key !== initialProducts[i] || row.parent !== -1 || row.edge !== -1)
          fail("Exact two initial product rows");
      } else {
        natural(row.parent, "Product parent", i-1);
        natural(row.edge, "Product edge", physical.edges.length-1);
        const edge = physical.edges[row.edge];
        if (edge.source !== productRows[row.parent].physicalState ||
            edge.target !== row.physicalState) fail("Preserved product physical edge provenance");
      }
      productIndex.set(row.key, i);
    }
    for (let i = 0; i < safetyRows.length; i++) {
      const row = exactRecord(safetyRows[i], ["key","stateKey","monitor","parent","symbol"], "Live safety row");
      transport.parseStateKey(row.stateKey);
      natural(row.monitor, "Live monitor", 2);
      if (row.key !== safetyKey(row.stateKey, row.monitor) || safetyIndex.has(row.key))
        fail("Unique canonical preserved safety row");
      if (i === 0) {
        if (row.stateKey !== transport.stateKey(0,0) || row.monitor !== 0 ||
            row.parent !== -1 || row.symbol !== -1) fail("Exact initial live safety row");
      } else {
        natural(row.parent, "Safety parent", i-1);
        natural(row.symbol, "Safety parent symbol", 18);
        const parent = safetyRows[row.parent];
        if ((parent.monitor === 0 && row.symbol === 0) ||
            row.monitor !== nextMonitor(parent.monitor, row.symbol))
          fail("Preserved non-sink monitor edge provenance");
      }
      safetyIndex.set(row.key, i);
    }
    const slotOf = c => {
      if (c === null) return 0;
      natural(c, "Physical center", 18);
      if (c % 2 !== 0) fail("Even optional center");
      return c / 2 + 1;
    };
    for (let i = 0; i < implications.length; i++) {
      const row = exactRecord(implications[i],
        ["from","to","terminalIndex","inputCenter","outputCenter","extra","productRow"],
        "Preserved implication");
      natural(row.productRow, "Implication product row", productRows.length-1);
      natural(row.terminalIndex, "Implication terminal index", physical.terminalRows.length-1);
      const product = productParts(productRows[row.productRow].key);
      const terminal = physical.terminalRows[row.terminalIndex];
      const from = transport.parseTerminalKey(row.from), to = transport.parseTerminalKey(row.to);
      if (terminal.source !== product.physicalState ||
          row.inputCenter !== terminal.center || row.outputCenter !== terminal.outputCenter ||
          row.extra !== terminal.extra ||
          from.baseNumber !== product.inputBase || from.bit !== product.inputBit ||
          from.centerSlot !== slotOf(row.inputCenter) || to.centerSlot !== slotOf(row.outputCenter) ||
          to.bit !== transport.advanceOutputExtraBit(product.outputBit, row.extra) ||
          (row.extra === null && to.baseNumber !== product.outputBase))
        fail("Preserved terminal metadata and parity provenance");
      const key = JSON.stringify([row.from,row.to]);
      if (implicationIndex.has(key)) fail("Duplicate preserved implication");
      implicationIndex.set(key,i);
      if (!successors.has(row.from)) successors.set(row.from,[]);
      successors.get(row.from).push(i);
    }
    for (let i = 0; i < forcedSlots.length; i++) {
      const row = exactRecord(forcedSlots[i], ["key","parentForced","implication"], "Preserved forced slot");
      transport.parseTerminalKey(row.key);
      if (forcedIndex.has(row.key)) fail("Duplicate preserved forced slot");
      if (i === 0) {
        if (row.key !== seedSlot.key || row.parentForced !== -1 || row.implication !== -1)
          fail("Preserved initial forced seed");
      } else {
        natural(row.parentForced, "Forced parent", i-1);
        natural(row.implication, "Forced implication", implications.length-1);
        const implication = implications[row.implication];
        if (implication.from !== forcedSlots[row.parentForced].key || implication.to !== row.key)
          fail("Preserved forced-parent implication chain");
      }
      forcedIndex.set(row.key,i);
    }
    for (let i = 0; i < forbiddenSlots.length; i++) {
      const row = exactRecord(forbiddenSlots[i], ["key","safetyRow","centerSlot"], "Preserved forbidden slot");
      natural(row.safetyRow, "Forbidden safety row", safetyRows.length-1);
      natural(row.centerSlot, "Forbidden center", 10);
      const safety = safetyRows[row.safetyRow], state = transport.parseStateKey(safety.stateKey);
      if (row.key !== transport.terminalKey(state.baseNumber,state.bit,row.centerSlot) ||
          !badTerminal(safety.monitor,centerOf(row.centerSlot)) || forbiddenIndex.has(row.key))
        fail("Unique preserved forbidden witness");
      if (forcedIndex.has(row.key)) fail("PARTIAL input cannot already contain a label contradiction");
      forbiddenIndex.set(row.key,i);
    }
    exactRecord(cursors, ["product","productPhase","productSub","safety","safetyPhase",
      "safetySub","force","forceSub","channel"], "Preserved queue cursors");
    natural(cursors.product, "Product cursor", productRows.length);
    natural(cursors.safety, "Safety cursor", safetyRows.length);
    natural(cursors.force, "Forced cursor", forcedSlots.length);
    natural(cursors.channel, "Fair-channel cursor", 2);
    if (!["terminals","edges"].includes(cursors.productPhase) ||
        !["terminals","edges"].includes(cursors.safetyPhase)) fail("Preserved queue phases");
    if (cursors.product === productRows.length) {
      if (cursors.productPhase !== "terminals" || cursors.productSub !== 0)
        fail("Exhausted product cursor shape");
    } else {
      const row = productRows[cursors.product];
      const table = cursors.productPhase === "terminals" ? terminalsBySource : bySource;
      natural(cursors.productSub, "Product subcursor", table[row.physicalState].length);
    }
    if (cursors.safety === safetyRows.length) {
      if (cursors.safetyPhase !== "terminals" || cursors.safetySub !== 0)
        fail("Exhausted safety cursor shape");
    } else natural(cursors.safetySub, "Safety subcursor", cursors.safetyPhase === "terminals" ? 11 : 19);
    natural(cursors.forceSub, "Forced subcursor", cursors.force === forcedSlots.length ? 0 :
      (successors.get(forcedSlots[cursors.force].key) || []).length);
    if (BigInt(productRows.length) > 2n + BigInt(counts.productEdges) ||
        BigInt(safetyRows.length) > 1n + BigInt(counts.safetyEdges) - BigInt(counts.skippedSinkEdges) ||
        implications.length > counts.productTerminals ||
        BigInt(forcedSlots.length) > 1n + BigInt(implications.length) ||
        forbiddenSlots.length > counts.safetyTerminals)
      fail("Preserved aggregate row/counter bounds");
  }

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

  const segmentElapsedMilliseconds = finiteElapsed(performance.now() - started, "Current segment elapsed time");
  const cumulativeElapsedMilliseconds = finiteElapsed(
    prior.elapsedMilliseconds + segmentElapsedMilliseconds, "Cumulative elapsed time");
  for (const key of Object.keys(resumed.baselineCounts)) {
    natural(counts[key], "Returned cumulative " + key);
    if (counts[key] < resumed.baselineCounts[key]) fail("Cumulative counter decreased: " + key);
  }
  for (const key of ["product","safety","force"])
    if (cursors[key] < resumed.baselineCursors[key]) fail("Consumed queue work was discarded: " + key);
  const currentArrays = {productRows,safetyRows,implications,forcedSlots,forbiddenSlots};
  for (const key of Object.keys(currentArrays))
    if (currentArrays[key].length < resumed.baselineLengths[key]) fail("Preserved row prefix was discarded: " + key);
  const result = {
    schema: "p196.symbol8.original196.sparse_sink_construction_result.v1",
    status, stopReason, contradiction,
    bindings: CONSTRUCTION_BINDINGS,
    supplierBindings: supplier.sourceBindings,
    capacities: transport.capacities,
    seedSlot, limits, counts, cursors,
    physicalStates: physical.states,
    productRows, safetyRows, implications, forcedSlots, forbiddenSlots,
    elapsedMilliseconds: cumulativeElapsedMilliseconds,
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
  const continuationReceipt = {
    schema: "p196.symbol8.original196.partial_continuation.receipt.v1",
    status: "CONTINUATION_COMPLETED_UNVERIFIED",
    scope_id: CONTINUATION_BINDINGS.scope,
    continuationOrdinal: resumed.authority.continuation_ordinal,
    authority: resumed.authorityPin,
    currentActual: resumed.authority.current_actual,
    currentSource: resumed.authority.current_source,
    priorResult: resumed.priorPin,
    priorProducerSource: resumed.authority.prior.producer_source,
    priorProducerReceipt: resumed.authority.prior.producer_receipt,
    priorCompleteByteCustodyAdoption: resumed.authority.prior.complete_byte_custody_adoption,
    priorCounts: resumed.baselineCounts,
    currentCounts: {...counts},
    priorCursors: resumed.baselineCursors,
    currentCursors: {...cursors},
    priorArrayLengths: resumed.baselineLengths,
    currentArrayLengths: Object.fromEntries(Object.entries(currentArrays).map(([k,v]) => [k,v.length])),
    priorLimits: prior.limits,
    currentCumulativeLimits: limits,
    segmentWallAllowanceMilliseconds: limits.maxWallMilliseconds,
    segmentElapsedMilliseconds,
    cumulativeElapsedMilliseconds,
    newlyPerformedActions: counts.actions - resumed.baselineCounts.actions,
    newBaseTransitionCalls: counts.baseTransitionCalls - resumed.baselineCounts.baseTransitionCalls,
    returnedStatus: status,
    orderedMapsRebuiltFromSavedRows: true,
    successorOrderPreserved: true,
    initialQueueCursorsPreserved: true,
    fairSchedulerUnchanged: true,
    freshInitializationCalls: 0,
    seedTransitionQueriesDuringRestore: 0,
    previousFreshOriginal196WorkRestored: true,
    terminallyRejectedLegacyFrontierRestored: false,
    resultWholePin: null,
    resultWholePinStatus: "PENDING_OUTER_COMPLETE_SERIALIZATION_AND_BYTE_CUSTODY",
    semanticAcceptance: false,
    proofAcceptance: false,
    LeanCandidateCompiled: false,
    original196Resolved: false
  };
  return {result, continuationReceipt};
}
