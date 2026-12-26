"use strict";
/* Inert source-text binder. No file, network, process, compiler, parser, or proof calls. */
const TEMPLATE_PINS = {
  "run_first_compile.py": {
    "sha256": "1e2cd4252903afd900816b47cc4e3bacf8db8c4a893a6e6aaa3c6512f9ac5847",
    "bytes": 38605,
    "git_blob": "627854f3dd5b1ea7245a9fde50d95940ea145389"
  },
  "restore_inputs.py": {
    "sha256": "8133325c2f2c3ab434264fe48c362010e6951b50d27c511914f1ee272f67d334",
    "bytes": 23651,
    "git_blob": "734ad66117adb179fd0bd69571a890535e8e5c38"
  },
  "install_new_source.py": {
    "sha256": "acbf2a5fc5f7698dec297a73e2a677a8692e5b0857982c8f8159f571d8c340c6",
    "bytes": 4307,
    "git_blob": "106f0864e830f3f47b0c5a6fdf8e14e9dd5831f3"
  },
  "require_actual_dependencies.py": {
    "sha256": "0c5e3bd4ad75827858d4b04da694d7545d69ad3f95d65531ae3fd038273cfb4c",
    "bytes": 25049,
    "git_blob": "289b6e9ffa0003aa538c12b30244b2291627be54"
  },
  "compile_source/harness/compile_new_module.py": {
    "sha256": "033963c9e78bcda7805b244d144459208c701f6055f81401d2a605e4e14c1530",
    "bytes": 8479,
    "git_blob": "e93f07674fe1c04f97b9f8e9a5813e48f38bcac2"
  },
  "print_retained_diagnostics.py": {
    "sha256": "002de3b2f924f72f6554ec73e97e839b6d24cdd2b6fac3451c38d318e4d86a55",
    "bytes": 6616,
    "git_blob": "3afefd0c40f438842fb97074f2b34fb456eeb687"
  },
  "workflow.yml.draft": {
    "sha256": "24077fe10a66f8fd2d1e70f7e24e433702a90f0fe030f5d85e1c584271ac8de0",
    "bytes": 3931,
    "git_blob": "2fe4bd0f577737dd6acd1c518fde7282fc654069"
  }
};
const LOOKUP = {
  module: "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupClauseCapture",
  source_sha256: "2ac1897d7200a2a21c3df329ac954d16124247b04854e12131962beef511adfb",
  object_sha256: "f316309c4f97499b7606d43c7d1fb67abb9d3b69c49b8cb0d73ec8065c9db911",
  object_bytes: 764320,
  compile_receipt_sha256: "b57e7f6f9ebf8a9e6db08b0be0f99686579108380de3041435ee01f861ff68af",
  full_kernel_acceptance: true,
  official_replay_count: 1,
  endpoints: [
    "Agent104.DFASafety.NativeCNF.NativeLookupClauseCapture.checked_prefix_capture",
    "Agent104.DFASafety.NativeCNF.NativeLookupClauseCapture.checked_acceptance_capture",
    "Agent104.DFASafety.NativeCNF.NativeLookupClauseCapture.checked_acceptance_same_assignment"
  ]
};
function need(ok, label) { if (!ok) throw new Error(label); }
function equal(a, b, H) {
  return JSON.stringify(H.canonical(a)) === JSON.stringify(H.canonical(b));
}
function selected(value, path) {
  need(Array.isArray(path) && path.length >= 1 && path.length <= 8, "bounded actual selector");
  for (const key of path) {
    need(typeof key === "string" && key.length >= 1 && key.length <= 128 &&
      value !== null && typeof value === "object" && !Array.isArray(value) &&
      Object.prototype.hasOwnProperty.call(value, key), "actual selector exists");
    value = value[key];
  }
  return value;
}
function exactRaw(raw, pin, H, label) {
  need(typeof raw === "string" && pin !== null && typeof pin === "object", label + " raw and pin");
  const id = H.identity(raw);
  need(id.bytes === pin.bytes && id.sha256 === pin.sha256 &&
    id.git_blob === pin.git_blob, label + " exact UTF-8 identity");
  return JSON.parse(raw);
}
function requireActualFull(input, H) {
  need(input !== null && typeof input === "object", "genuine Lookup FULL is required");
  const gate = exactRaw(input.gate_raw, input.gate_pin, H, "bound Lookup gate");
  need(gate.schema === "p196-native-signed-capture-lookup-full-activation-gate-v1" &&
    gate.status === "BOUND_GENUINE_LOOKUP_FULL_ACCEPTANCE" &&
    gate.full_acceptance_pending === false, "Lookup FULL remains execution-blocking");
  const keys = ["module", "source_sha256", "object_sha256", "object_bytes", "compile_receipt_sha256"];
  for (const key of keys) need(equal(gate.known_strict[key], LOOKUP[key], H), "same original Lookup " + key);
  need(equal(gate.required_full_scope, {
    official_replay_count: 1, endpoint_count: 3, endpoints: LOOKUP.endpoints
  }, H), "same original three-endpoint FULL scope");
  const roles = ["root_full_acceptance", "primary", "official_receipt", "invocation_receipt", "official_report"];
  need(equal(Object.keys(gate.actual).sort(), roles.slice().sort(), H), "five exact actual FULL roles");
  const docs = {}, rolePins = {};
  for (const role of roles) {
    const record = input.records[role], descriptor = gate.actual[role];
    need(record !== null && typeof record === "object" &&
      descriptor.path === "reference/lookup_full/" + role + ".json" &&
      record.pin.sha256 === descriptor.sha256 && record.pin.bytes === descriptor.bytes &&
      Number.isSafeInteger(descriptor.bytes) && descriptor.bytes > 0 &&
      descriptor.bytes <= 4 * 1024 * 1024, "bound original FULL descriptor: " + role);
    const document = exactRaw(record.raw, record.pin, H, role);
    need(typeof gate.actual_schemas[role] === "string" &&
      document.schema === gate.actual_schemas[role] &&
      selected(document, gate.actual_statuses[role].selector) === gate.actual_statuses[role].value,
      "actual FULL schema and status: " + role);
    docs[role] = document; rolePins[role] = descriptor.sha256;
  }
  const expectedRoot = {
    ...LOOKUP,
    primary_sha256: rolePins.primary,
    official_receipt_sha256: rolePins.official_receipt,
    invocation_receipt_sha256: rolePins.invocation_receipt,
    official_report_sha256: rolePins.official_report
  };
  need(equal(Object.keys(gate.actual_root_fields).sort(), Object.keys(expectedRoot).sort(), H),
    "complete actual Root FULL selector map");
  for (const [key, value] of Object.entries(expectedRoot))
    need(equal(selected(docs.root_full_acceptance, gate.actual_root_fields[key]), value, H),
      "actual Root FULL field: " + key);
  const expectedPrimary = Object.fromEntries(keys.filter(key => key !== "compile_receipt_sha256")
    .map(key => [key, LOOKUP[key]]));
  expectedPrimary.checks_pass = 52;
  expectedPrimary.checks_total = 52;
  expectedPrimary.original_compile_custody_commit = "aa52b46c542bffa93d247101018f1f874792d7f1";
  need(docs.official_report.original_compile_receipt_sha256 === LOOKUP.compile_receipt_sha256,
    "actual official report retains the same strict receipt");
  need(equal(Object.keys(gate.actual_primary_fields).sort(), Object.keys(expectedPrimary).sort(), H),
    "complete actual primary selector map");
  for (const [key, value] of Object.entries(expectedPrimary))
    need(equal(selected(docs.primary, gate.actual_primary_fields[key]), value, H),
      "actual primary field: " + key);
  need(/^[0-9a-f]{40}$/.test(gate.actual_full_acceptance_commit) &&
    /^[0-9a-f]{40}$/.test(gate.actual_official_source_commit) &&
    Number.isSafeInteger(gate.actual_official_run_id) && gate.actual_official_run_id > 0 &&
    Number.isSafeInteger(gate.actual_official_job_id) && gate.actual_official_job_id > 0 &&
    gate.actual_official_run_attempt === 1, "genuine observed official provenance");
  need(input.independent_review !== null && typeof input.independent_review === "object",
    "exact independent actual FULL review must be retained");
  exactRaw(input.independent_review.raw, input.independent_review.pin, H, "independent actual FULL review");
  return gate;
}
function renderOne(name, templateRaw, slots, actualFull, H) {
  need(Object.prototype.hasOwnProperty.call(TEMPLATE_PINS, name), "one of seven reviewed templates");
  const pin = H.identity(templateRaw);
  need(equal(pin, TEMPLATE_PINS[name], H), "exact frozen template bytes");
  requireActualFull(actualFull, H);
  const required = Array.from(new Set(templateRaw.match(/__P196_[A-Z0-9_]+__/g) || [])).sort();
  need(equal(Object.keys(slots).sort(), required, H), "exact file-specific slot set");
  const decimal = new Set([
    "__P196_PROTECTED_COUNT__", "__P196_DISTINCT_PAYLOADS__", "__P196_CHECKOUT_INDEX_BYTES__",
    "__P196_CHECKOUT_COUNT__", "__P196_CHECKOUT_MAX_BYTES__", "__P196_CHECKOUT_TOTAL_BYTES__"
  ]);
  const expectedLengths = { "__P196_CHECKOUT_TREE__": 40 };
  const substitutions = [];
  let raw = templateRaw;
  for (const token of required) {
    const value = slots[token];
    if (decimal.has(token)) {
      need(Number.isSafeInteger(value) && value > 0, "positive exact integer slot: " + token);
      if (token === "__P196_PROTECTED_COUNT__") need(value === 201, "exact 201 frozen input paths");
      if (token === "__P196_CHECKOUT_MAX_BYTES__") need(value <= 4 * 1024 * 1024,
        "review any later larger checkout payload before binding");
    } else {
      need(typeof value === "string" &&
        new RegExp("^[0-9a-f]{" + (expectedLengths[token] || 64) + "}$").test(value),
        "exact immutable digest slot: " + token);
    }
    const replacement = String(value), count = raw.split(token).length - 1;
    need(count > 0, "present slot");
    raw = raw.split(token).join(replacement);
    substitutions.push({token, value, count});
  }
  need(!/__P196_[A-Z0-9_]+__/.test(raw), "no unbound source marker may survive");
  return {
    name, raw, pin: H.identity(raw), source_template: pin, substitutions,
    source_only: true, execution_authorized: false,
    python_calls: 0, lean_calls: 0, subject_calls: 0, proof_calls: 0,
    original_calls: 0, activation_calls: 0
  };
}
return { requireActualFull, renderOne, template_pins: TEMPLATE_PINS };
