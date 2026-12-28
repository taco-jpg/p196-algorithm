/*
 * SOURCE-ONLY emitter for the distinct finite completion trial schema.
 * It rejects PARTIAL and all old constructor schemas. No input was read and no
 * emitted Lean source was generated, parsed, compiled or checked at publication.
 * The complete accepted Lean checker, not JavaScript closure status, is decisive.
 */
import { createHash } from "node:crypto";
const TRIAL_SOURCE = {
  "bytes": 33885,
  "sha256": "380f6358579e4b637179cd5511fd1c913262e66afb2246861ead4418d1b68f45",
  "git_blob": "b1ca08133fac409f0e8e954a67a33b0e1f71e74f"
};
const PHYSICAL = {bytes: 93758,
  git_blob: "95689103424b6400e1a01219aaee900cfab26aed",
  sha256: "de8865837b158a2eb06bc0c634e6a8c73c6f298460bda78f5ac2fac0889a50e0"};
const SINK_FULL = "023186ff7743e390dc3a20433770ff30a8e489b5";
const MODULE = "P196.FoldedDFAMonitor.Original196ObservedCompletionCertificate0001";
const NAMESPACE = "Agent104.DFASafety.Original196ObservedCompletionCertificate0001";
const FILENAME = "Original196ObservedCompletionCertificate0001.lean";
const CHUNK_ENTRIES = 256;
const ENDPOINTS = Object.freeze([
  NAMESPACE + ".seed_slot_matches_original196",
  NAMESPACE + ".certificate_checked",
  NAMESPACE + ".decimal196"
]);
function requireTrue(x, message) { if (!x) throw new TypeError(message); }
function natural(x, maximum, name) {
  requireTrue(typeof x === "number" && Number.isSafeInteger(x) &&
    !Object.is(x, -0) && x >= 0 && x <= maximum, name + ": natural bound"); return x;
}
function record(x, keys, name) {
  requireTrue(x !== null && typeof x === "object" && !Array.isArray(x),
    name + ": object required");
  const proto = Object.getPrototypeOf(x);
  requireTrue(proto === Object.prototype || proto === null, name + ": prototype");
  const ds = Object.getOwnPropertyDescriptors(x), actual = Reflect.ownKeys(ds);
  requireTrue(actual.length === keys.length &&
    actual.every(k => typeof k === "string" && keys.includes(k)), name + ": exact keys");
  for (const k of keys) requireTrue(Object.hasOwn(ds[k], "value"), name + ": data fields");
}
function identity(raw) {
  requireTrue(typeof raw === "string", "whole text required");
  const bytes = Buffer.from(raw, "utf8");
  return {bytes: bytes.length, sha256: createHash("sha256").update(bytes).digest("hex"),
    git_blob: createHash("sha1").update("blob " + bytes.length + "\0").update(bytes).digest("hex")};
}
function equalPin(a, b, name) {
  record(b, ["bytes", "sha256", "git_blob"], name);
  natural(b.bytes, 268435456, name + ".bytes");
  requireTrue(typeof b.sha256 === "string" && /^[0-9a-f]{64}$/.test(b.sha256) &&
    typeof b.git_blob === "string" && /^[0-9a-f]{40}$/.test(b.git_blob), name + ": pin syntax");
  for (const k of ["bytes", "sha256", "git_blob"])
    requireTrue(a[k] === b[k], name + "." + k);
}
function leanCenter(c) { return c === null ? "none" : "(some " + c + ")"; }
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


/** One later separately authorized emission from a whole-byte-pinned NEW CLOSED
 * trial. This performs shape/range validation only, not another saturation or
 * numerical supplier evaluation. No compiler or theorem evaluator is invoked.
 */
export function emitOriginal196ObservedCompletionLean(trialRaw, physicalRaw, binding, policy) {
  record(binding, ["schema", "status", "reservation_commit", "attempt", "trial",
    "trial_source", "trial_whole_custody_commit", "sink_FULL_commit", "semantic_acceptance"],
    "emitter binding");
  requireTrue(binding.schema === "p196.original196.finite_completion_lean.binding.v1" &&
    binding.status === "ROOT_RESERVED_SINGLE_NEW_COMPLETION_LEAN_EMISSION" &&
    binding.attempt === 1 && binding.semantic_acceptance === false, "future emission reservation");
  for (const k of ["reservation_commit", "trial_whole_custody_commit"])
    requireTrue(typeof binding[k] === "string" && /^[0-9a-f]{40}$/.test(binding[k]),
      "immutable emitter authority " + k);
  requireTrue(binding.sink_FULL_commit === SINK_FULL, "genuine accepted Sink dependency");
  equalPin(binding.trial_source, TRIAL_SOURCE, "frozen trial source");
  record(policy, ["maxTrialBytes", "maxLeanSourceBytes", "maxOutputBytes"], "emitter limits");
  for (const k of Object.keys(policy)) {
    natural(policy[k], 268435456, "emitter limits." + k);
    requireTrue(policy[k] > 0, "positive emitter limit");
  }
  requireTrue(policy.maxLeanSourceBytes <= policy.maxOutputBytes, "source within output budget");
  requireTrue(typeof trialRaw === "string" &&
    Buffer.byteLength(trialRaw, "utf8") <= policy.maxTrialBytes, "bounded whole trial");
  equalPin(identity(trialRaw), binding.trial, "whole trial before parsing");
  equalPin(identity(physicalRaw), PHYSICAL, "physical input before parsing");
  let t, physical;
  try { t = JSON.parse(trialRaw); physical = JSON.parse(physicalRaw); }
  catch { throw new TypeError("complete JSON input required"); }
  requireTrue(JSON.stringify(t) === trialRaw, "canonical complete trial JSON");
  requireTrue(t.schema === "p196.original196.finite_completion_trial.v1" &&
    t.status === "FINITE_COMPLETION_CLOSED_UNVERIFIED" &&
    t.contradiction === null && t.conflictSupport === null &&
    t.oldInputStatus === "PARTIAL_RESOURCE_LIMIT_UNVERIFIED" &&
    t.oldInputRelationsRestored === false && t.originalNumericSupplierInvocations === 0 &&
    t.exportedCertificate === null && t.generatedLeanCompiled === false &&
    t.kernelAccepted === false && t.proofAcceptance === false &&
    t.original196Resolved === false,
    "only the new complete-but-unverified finite trial may enter");
  requireTrue(t.sourceBindings?.sinkFULL === SINK_FULL &&
    t.sourceBindings?.schema === "p196.original196.observed_fragment_completion.source.v1",
    "new source lineage");
  const c = t.candidate;
  record(c, ["stateCount", "startState", "completionState", "pairAlphabet", "centerSlots",
    "transitionTable", "finalBits"], "explicit candidate");
  const N = natural(c.stateCount, 65536, "positive state count");
  requireTrue(N >= 2 && c.startState === 0 && c.completionState === N - 1 &&
    c.pairAlphabet === 19 && c.centerSlots === 11, "finite candidate shape");
  requireTrue(Array.isArray(c.transitionTable) && c.transitionTable.length === N * 19 &&
    Array.isArray(c.finalBits) && c.finalBits.length === N * 11, "complete dense tables");
  for (const target of c.transitionTable) natural(target, N - 1, "finite transition target");
  for (const bit of c.finalBits) requireTrue(typeof bit === "boolean", "final Boolean");
  for (let symbol = 0; symbol < 19; symbol++)
    requireTrue(c.transitionTable[(N - 1) * 19 + symbol] === N - 1,
      "separate absorbing completion state");
  requireTrue(Array.isArray(physical.states) && physical.states.length === 46 &&
    JSON.stringify(t.physicalStates) === JSON.stringify(physical.states),
    "complete canonical physical-state literals");
  requireTrue(Array.isArray(t.productRows) && t.productRows.length <= 2000000 &&
    Array.isArray(t.safetyRows) && t.safetyRows.length <= 196608 &&
    t.productRows.length >= 2 && t.safetyRows.length >= 1, "bounded fresh support arrays");
  for (const p of t.productRows) {
    record(p, ["physicalState", "input", "output", "parent", "edge"], "fresh product row");
    natural(p.physicalState, 45, "physical state");
    natural(p.input, N - 1, "input finite state"); natural(p.output, N - 1, "output finite state");
  }
  for (const s of t.safetyRows) {
    record(s, ["state", "monitor", "parent", "symbol"], "fresh safety row");
    natural(s.state, N - 1, "safety finite state"); natural(s.monitor, 2, "live monitor");
  }
  record(t.seed, ["pairs", "center", "finiteState", "slot"], "fresh actual seed");
  requireTrue(JSON.stringify(t.seed.pairs) === "[7]" && t.seed.center === 18 &&
    t.seed.finiteState === c.transitionTable[7] &&
    t.seed.slot === t.seed.finiteState * 11 + 10 &&
    c.finalBits[t.seed.slot] === true, "literal seed endpoint and bit");
  requireTrue(t.cursors?.product === t.productRows.length &&
    t.cursors?.safety === t.safetyRows.length &&
    Array.isArray(t.forcedSlots) && t.cursors?.force === t.forcedSlots.length,
    "all reported fresh queues exhausted");
  const out = writer(policy.maxLeanSourceBytes);
  out.add("import P196.FoldedDFAMonitor.SparseSafetySink0001\n\n" +
    "/-!\nUncompiled finite completion certificate candidate.\n" +
    "The input PARTIAL result supplied only witnessed constraints.\n" +
    "This explicit machine and all certificate supports are new.\n" +
    "Only the complete accepted Lean checker may establish the final theorem.\n" +
    "Whole fresh trial SHA256: " + binding.trial.sha256 + "\n-/\n\n" +
    "namespace " + NAMESPACE + "\n\n" +
    "open Agent107.FoldedTransducer Agent107.FoldedDFA\n" +
    "open Agent104.DFASafety\n" +
    "open Agent104.DFASafety.SparseCertificate0001\n" +
    "open Agent104.DFASafety.SparseSafetySink0001\n\n" +
    "set_option Elab.async false\nset_option maxRecDepth 10000\n" +
    "set_option maxHeartbeats 4000000\n\n" +
    "def stateCount : Nat := " + N + "\n\n" +
    "private def stateOfLiteral (n : Nat) (h : n < stateCount) : Fin stateCount :=\n" +
    "  ⟨n, h⟩\n\n" +
    "private def completionState : Fin stateCount := ⟨" + (N - 1) + ", by decide⟩\n\n");
  arrayDeclaration(out, "transitionTable", "Nat", c.transitionTable.length, i => c.transitionTable[i]);
  arrayDeclaration(out, "finalBits", "Bool", c.finalBits.length, i => c.finalBits[i]);
  out.add("/-- Fresh DFA completion coordinate; unrelated to BadMonitor.m3. -/\n" +
    "def delta (q : Fin stateCount) (symbol : Nat) : Fin stateCount :=\n" +
    "  let target := if symbol < 19 then transitionTable.getD (q.val * 19 + symbol) " +
      (N - 1) + " else " + (N - 1) + "\n" +
    "  if h : target < stateCount then ⟨target, h⟩ else completionState\n\n" +
    "def labels (q : Fin stateCount) (center : Option Nat) : Bool :=\n" +
    "  match center with\n" +
    "  | none => finalBits.getD (q.val * 11) false\n" +
    "  | some c => if c < 19 ∧ c % 2 = 0 then\n" +
    "      finalBits.getD (q.val * 11 + c / 2 + 1) false\n" +
    "    else false\n\n" +
    "def M : DFA stateCount where\n" +
    "  positive := by decide\n  step := delta\n  final := labels\n\n");
  physical.states.forEach((s, i) => out.add(
    "private def physical" + String(i).padStart(2, "0") + " : State :=\n  " +
    leanPhysical(s) + "\n\n"));
  listDeclaration(out, "R", "ProductRow stateCount", t.productRows.length, i => {
    const p = t.productRows[i];
    return "(physical" + String(p.physicalState).padStart(2, "0") + ", " +
      leanFin(p.input) + ", " + leanFin(p.output) + ")";
  });
  listDeclaration(out, "S", "SafetyRow stateCount", t.safetyRows.length, i => {
    const s = t.safetyRows[i];
    return "(" + leanFin(s.state) + ", MonitorState.m" + s.monitor + ")";
  });
  out.add("theorem seed_slot_matches_original196 :\n" +
    "    (M.step M.start 7).val = " + t.seed.finiteState + " := by\n  decide\n\n" +
    "theorem certificate_checked : checkCertificate196WithSink M R S = true := by\n  decide\n\n" +
    "theorem decimal196 : Lychrel196.Decimal196Conjecture :=\n" +
    "  certificate196WithSink_sound M R S certificate_checked\n\n" +
    ENDPOINTS.map(name => "#print axioms " + name).join("\n") +
    "\n\nend " + NAMESPACE + "\n");
  const leanRaw = out.finish(), source = {filename: FILENAME, module: MODULE,
    namespace: NAMESPACE, raw_utf8: leanRaw, ...identity(leanRaw)};
  requireTrue(source.bytes === out.bytes(), "complete emitted source bytes");
  const output = {
    schema: "p196.original196.finite_completion_lean.uncompiled_export.v1",
    status: "UNCOMPILED_FINITE_COMPLETION_CERTIFICATE_SOURCE",
    source, inputTrial: binding.trial, trialSource: TRIAL_SOURCE,
    seed: t.seed, stateCount: N, completionState: N - 1,
    completeTableCells: c.transitionTable.length, completeFinalCells: c.finalBits.length,
    productRows: t.productRows.length, liveSafetyRows: t.safetyRows.length,
    directImports: ["P196.FoldedDFAMonitor.SparseSafetySink0001"],
    acceptedSinkFULL: SINK_FULL, acceptedImportedClosure: 24, totalTargetClosure: 25,
    orderedEndpoints: [...ENDPOINTS],
    oldClosedOnlyExporterChanged: false, oldPartialPassedToClosedOnlyExporter: false,
    additionalNumericSupplierCalls: 0, saturationReplayed: false,
    ordinaryKernelCheckerRequired: true, generatedSourceCompiled: false,
    kernelAccepted: false, proofAcceptance: false, original196Resolved: false
  };
  requireTrue(Buffer.byteLength(JSON.stringify(output), "utf8") <= policy.maxOutputBytes,
    "whole emitted source record exceeds bound");
  return output;
}
