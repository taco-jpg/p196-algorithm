"""INERT candidate for the original-P196 TransitionImage runtime evidence gate.

This .py.template is not installed. Actual Image object, replay, acceptance,
manifest and same-witness integration slots remain None. Import and every public
operation refuse before evidence reads while any required actual slot is absent.
The original seven guards and original numeric controls are retained byte-for-byte.
A reviewed populated source child and the existing final native operations review
remain necessary. No proof, adapter, control, network client or solver is invoked.
"""
from pathlib import Path, PurePosixPath
import hashlib, json, os, re

SCHEMA = "p196-transition-image-runtime-pin-v1"
MANIFEST_SCHEMA = "p196-transition-image-frozen-evidence-v1"
PROJECT = "ProfileTransitionImage"
ORDER = "existing-strengthened-then-image-definitions-input-output-projections"
PROOF_DIRECTORY = "dfa196_search/profile_transition_image_proof"
PIN_FILE = "profile_transition_image_gate_pin.json"
IDENTITY_FILE = "profile_transition_image_gate_identity.json"
BINDING_PATH = "dfa196_search/direct36_transition_image_binding.unbound.json"
DRIVER_PATH = "dfa196_search/run_actual196_direct36_transition_image.py"
DRIVER_COPY = PROOF_DIRECTORY + "/bound_constructor_driver.py.txt"
BINDING_COPY = PROOF_DIRECTORY + "/bound_constructor_binding.json"
ORIGINAL_UNCONDITIONAL_GUARD_SHA = "3b156f7ef44d67e0bdc97d7ea6fe9f61569fd806c026bd8f05ae8ac7cce8a692"
ORIGINAL_BINDING_RAW_SHA = "9f7dda5180f8889783c7a145a0d770fe980eeeea3834d7e360035068aaa689d6"
BINDING_REMAINDER_CANONICAL_SHA256 = "21c03624d81d36fce6598a0f6a4b878ae361af2f52ce09662c0dbcfd2897c859"
FROZEN_MANIFEST_SHA256 = "926325e7f9450a1543efcabb053c30f28e06d300f7006e2e2300bf488bb161e6"
FROZEN_MANIFEST_BYTES = 18696
ACTUAL_ACCEPTANCE_SHA256 = "5d140168598032ae791f80e3630aaf280f774e2aa62a733899a0a97f8aa8868a"
ACTUAL_ACCEPTANCE_STATUS = "PASS_PROFILE_TRANSITION_IMAGE_ORIGINAL_FULL_ACCEPTANCE"
INTEGRATION_REVIEW_SHA256 = "ac0a4e5f14f5822cca771d065c83b12b0a8f608dac52f51436c0d914db6b99ef"
EMPTY_SHA = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
COMPILER_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
HELPER_SHA = "6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c"
MEMORY_LIMIT = 8589934592
ORIGINAL_ROOT = "/workspace/scratch/41adaf5a294f"
ORIGINAL_BASE = ORIGINAL_ROOT + "/anchored_successor_normalization/native/lean"
ORIGINAL_TOOLCHAIN = ORIGINAL_ROOT + "/anchored_successor_normalization/toolchain/lean-4.19.0-linux"
ORIGINAL_CHECKER = ORIGINAL_ROOT + "/anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
OLD_GATES = json.loads(r'''[
  "incoming_profile_gate",
  "anchored_successor_gate",
  "reachable_cutoff_gate",
  "inactive_tail_gate",
  "inactive_profile_gate",
  "reverse_profile_gate",
  "profile_strengthened_gate"
]''')
INHERITED_GUARD_FILES = json.loads(r'''[
  {
    "bytes": 27350,
    "path": "dfa196_search/anchored_successor_gate.py",
    "sha256": "d8f3295e6bacdf1b98ff275ff86a82a301d0a4a00d8e23b21547327a097f8d9b"
  },
  {
    "bytes": 40521,
    "path": "dfa196_search/inactive_profile_gate.py",
    "sha256": "73c079b8d6648aa03a7a221ba8aef9beadfff3ccb9769656fdd25726245c6583"
  },
  {
    "bytes": 35778,
    "path": "dfa196_search/inactive_tail_gate.py",
    "sha256": "3694471c69bf90e8bb7c4de827379c1624566a34fdf9f84e057bb9ce139b7aa4"
  },
  {
    "bytes": 21849,
    "path": "dfa196_search/incoming_profile_gate.py",
    "sha256": "2318dc35aa75ecb6a87cf3e6b46f4483dec921d3678948dfcee924f72b1c5543"
  },
  {
    "bytes": 72069,
    "path": "dfa196_search/profile_strengthened_gate.py",
    "sha256": "2e6d6202adb0e8d3e8418d67934c2785df07de5170db812c097756f4a8af9372"
  },
  {
    "bytes": 32681,
    "path": "dfa196_search/reachable_cutoff_gate.py",
    "sha256": "dcd7e774ac14731f1b8346685cce5d78a0268959652bb89d104ff2fb82e3a325"
  },
  {
    "bytes": 44700,
    "path": "dfa196_search/reverse_profile_gate.py",
    "sha256": "1f2843876d1588723be2359e8d904b3c6d431b08d1376a64cfb4b8563612caec"
  },
  {
    "bytes": 7955,
    "path": "dfa196_search/source_union_gate.py",
    "sha256": "b47f8d2f9c165de9958e45b27947c5e4c1099198d254e5728e7c7e7577e33726"
  }
]''')
INHERITED_BINDING_SHA256 = "cf2a08644fef8fa275d2032b30cad348cb437c3458b7b3a6abf60a244d692377"
INHERITED_BINDING_BYTES = 87864
INHERITED_BINDING_PATH = "dfa196_search/direct36_strengthened_profile_binding.json"
JOINT_PRIMARY_SHA256 = "8f2a95a6104d2bed95dc2b9fb6875b61d2eb43a8eb7cf0b5659ffa65481d25d5"
JOINT_ACCEPTANCE_SHA256 = "a54264f9840c9782c7a3d26496a91979da1ae60b5645c36a92c2dd726830e69f"
JOINT_SOURCE_SHA256 = "470cfcae189c67c674eab2c7a2b1ce98e93c1d9ec64a1b96d440346f4338baca"
JOINT_OBJECT_SHA256 = "de56bd45618e070dd8b7eb8701bb2c460e870caab4b602e511eeb49f35c3a01e"
JOINT_MODULE = "P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileStrengthenedWitness"
JOINT_ENDPOINT = "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.StrengthenedWitness.concrete_strengthened_witness"
CONSTRUCTOR_FILES = json.loads(r'''[
  {
    "path": "dfa196_search/run_actual196_direct36_transition_image.py",
    "bytes": 48857,
    "sha256": "194187d1143b1986d6ae0e5cc5b0404509c8ce44948ab7cc735961f4f4efc23c"
  },
  {
    "path": "dfa196_search/direct36_transition_image_records.py",
    "bytes": 32756,
    "sha256": "0b40fc4fc063558212f44cad25486b9ed1ef4934d2b1094eff31e35fdd0d67eb"
  },
  {
    "path": "dfa196_search/profile_transition_image_adapter.py",
    "bytes": 13518,
    "sha256": "47a5e27eaa5cfcc5c8dac3ec0f7278b874741581b21de4089aebcf9f10eba060"
  }
]''')
KNOWN_EVIDENCE = json.loads(r'''{
  "controls_result": {
    "path": "dfa196_search/profile_transition_image_proof/controls/result.json",
    "bytes": 38016,
    "sha256": "841504e9fb302dd8e602bea1c026bfcadec890dc02e6a6514a5f4470fed0832b"
  },
  "controls_invocation": {
    "path": "dfa196_search/profile_transition_image_proof/controls/invocation.json",
    "bytes": 612,
    "sha256": "cc7747bbe22436e36011a73bd7bccce7811902e4345f63cbad42eee0a36a4338"
  },
  "controls_plan": {
    "path": "dfa196_search/profile_transition_image_proof/controls/plan.json",
    "bytes": 4227,
    "sha256": "75afd5fcaa22eed88c49bbfea55b87a9c12368267cdac64e9124fb39ee313750"
  },
  "controls_program": {
    "path": "dfa196_search/profile_transition_image_proof/controls/program.py.txt",
    "bytes": 24353,
    "sha256": "9dd5b2c6282ecefd9727c7be69eed285f9f569e9e0cd9fb7ad1ed9a6d03f8af9"
  },
  "controls_stdout": {
    "path": "dfa196_search/profile_transition_image_proof/controls/stdout.txt",
    "bytes": 4522,
    "sha256": "0907ccc83e0881b368f4d7852448f1ad389c17fb75e570a88d4860eae44f975a"
  },
  "controls_N36": {
    "path": "dfa196_search/profile_transition_image_proof/controls/positive_N36.json",
    "bytes": 4864,
    "sha256": "5a92e8506f7eae59ce4faf54ed7f2520cbced86a8e7f7dee7b09ecd19cb82438"
  },
  "controls_acceptance": {
    "path": "dfa196_search/profile_transition_image_proof/controls/independent_acceptance.json",
    "bytes": 2993,
    "sha256": "c5f653288a2486712707d6a667ba3dfd56e7a932b6fac3a6532e497ac10cbfbb"
  },
  "numeric_source_review": {
    "path": "dfa196_search/profile_transition_image_proof/numeric_source_review.json",
    "bytes": 4393,
    "sha256": "1ba1385b3705c55097af6cbdfbe306a018d7904e88a14b56d96cc2b0d57e5209"
  },
  "theorem_source": {
    "path": "dfa196_search/profile_transition_image_proof/ProfileTransitionImage.lean.txt",
    "bytes": 6143,
    "sha256": "8bbae83122a184bdf517f1d348f488455d47d33a292b3f838e15f4b7264a7ce5"
  },
  "source_API_review": {
    "path": "dfa196_search/profile_transition_image_proof/source_API_review.json",
    "bytes": 4167,
    "sha256": "b1e114ce061932f0d779f73418e07df22308b9f3a7c5e551689fd89c55a38d9e"
  },
  "native_source_review": {
    "path": "dfa196_search/profile_transition_image_proof/native_source_review.json",
    "bytes": 4611,
    "sha256": "7cb92c810958e402548f77c49b6d447db4caae620f2584661828e5635d781937"
  }
}''')
SPECS = json.loads(r'''[
  {
    "acceptance_state": "FULL_PASS_EXISTING_EVIDENCE",
    "closure_modules": 84,
    "compile_command": [
      "/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean",
      "-j1",
      "-s262144",
      "-DwarningAsError=true",
      "-o",
      "/tmp/p196_profile_transition_image_first_compile_staging/ProfileTransitionImage/attempt_0001/module.olean",
      "/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileTransitionImage.lean"
    ],
    "compile_harness_sha256": "0a792c48b8d2a99c5da380366b2804749d44b984ad5497544ee4ceef1a5c8614",
    "compile_protection_sha256": "df9a43e6ff5f3eaa4e6156629a50cad140658e9e0f8d1981e2c380ffbeac248e",
    "compile_receipt_sha256": "3cae9f23bfe87f57f81d6287a1959c53330a07b5683a1d6e1080381fe00542bb",
    "endpoints": [
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.StrengthenedWitness.TransitionImage.image_definition_iff",
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.StrengthenedWitness.TransitionImage.canonical_image_definitions",
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.StrengthenedWitness.TransitionImage.joint_image_projection",
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.StrengthenedWitness.TransitionImage.concrete_image_witness"
    ],
    "execution_review_sha256": "ec70f4238337c06739d276e76a35e09812637429ead812d5db7dfa1425fa5b57",
    "first_replay_field": "first_official_replay",
    "invocation_receipt_sha256": "d39492f7b12252a68d76179274112cf872c08ca47cea74f8b494e030cecd6eda",
    "invocation_schema": "p196-profile-transition-image-first-replay-invocation-v1",
    "key": "transition_image",
    "module": "P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileTransitionImage",
    "object_bytes": 114272,
    "object_sha256": "7ae5d02861d1f4a7fc502f285d9ad1cf3c573a70fdb6496bacbd8dfbd75da9f2",
    "official_receipt_sha256": "21e1e978929df91db4220c48da564ed9f633d828f4a94503c0715adc113e4ae1",
    "plan_sha256": "1e1ec41eb3ecbf987c3d8fee428c5ae3722e22a3a35dfc193776ebd1497acb27",
    "primary_schema": "p196-profile-transition-image-actual-verification-v1",
    "primary_sha256": "44b6d22c63dbdd2927a424905b259b1364d675a5591f4e0144666e9e9c3fe8fe",
    "prior_unknown_official_attempts": 0,
    "protected_map_count": 1988,
    "protected_map_sha256": "07aa2700af9a2f03aeb8254f724aa240efde7af2f2a22a184136efd3a5a579eb",
    "short": "ProfileTransitionImage",
    "source_sha256": "8bbae83122a184bdf517f1d348f488455d47d33a292b3f838e15f4b7264a7ce5",
    "wrapper_sha256": "43e912615bdcc7ff8dff180e7c4edbcfb7954dbc14051857d32c907c31b997d6"
  }
]''')
BINDING_KEYS = json.loads(r'''[
  "P196",
  "accepted_image_runtime_guard",
  "accepted_imports",
  "actual_Lean_verification",
  "actual_image_evidence",
  "actual_native_counts",
  "actual_native_query_sha256",
  "adapter_sha256",
  "endpoint_count",
  "final_native_execution_review",
  "full_numeric_CNF_equivalence_claimed",
  "known_evidence",
  "module",
  "module_count",
  "numeric_source_review",
  "observed_finite_control_delta_N36",
  "order",
  "original_new_controls",
  "parent_native_query_sha256",
  "parent_native_rerun_allowed",
  "parent_native_result",
  "parent_native_source",
  "prospective_closure",
  "qualified_endpoints",
  "retained_completed_refinements",
  "retained_prefix_exclusions",
  "schema",
  "source_API_review",
  "states",
  "status",
  "theorem_source_sha256"
]''')
MUTABLE_BINDING_FIELDS = json.loads(r'''[
  "status",
  "actual_Lean_verification",
  "actual_image_evidence",
  "accepted_image_runtime_guard",
  "final_native_execution_review"
]''')
ACTUAL_ROLE_TO_PROOF_FIELD = json.loads(r'''{
  "primary_report": "primary",
  "source_object": "object",
  "compile_receipt": "compile_receipt",
  "compile_log": "compile_log",
  "source_snapshot": "source_snapshot",
  "official_receipt": "official_receipt",
  "invocation_receipt": "invocation_receipt",
  "replay_log": "replay_log",
  "audit_source": "audit_source",
  "audit_log": "audit_log",
  "protected_snapshot": "protected_snapshot",
  "actual_plan": "plan",
  "official_wrapper": "wrapper",
  "execution_review": "execution_review"
}''')
PROOF_FIELDS = ["source", "object", "source_snapshot", "compile_receipt", "compile_log",
    "official_receipt", "replay_log", "audit_source", "audit_log", "invocation_receipt",
    "primary", "plan", "wrapper", "helper", "execution_review", "protected_snapshot"]


def need(ok, message):
    if not ok:
        raise ValueError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def _path(root, relative):
    need(isinstance(relative, str) and "\\" not in relative,
         "A literal relative proof path is required")
    p = PurePosixPath(relative)
    need(relative == p.as_posix() and not p.is_absolute() and
         p.parts and all(part not in ("", ".", "..") for part in p.parts),
         "Unsafe proof path")
    result = root.joinpath(*p.parts)
    need(result.resolve().is_relative_to(root.resolve()),
         "Proof evidence leaves its owned directory")
    return result

def _raw(root, entry, expected=None, proof=False):
    need(isinstance(entry, dict) and set(entry) == {"path", "bytes", "sha256"},
         "Exact raw-file binding is required")
    need(type(entry["bytes"]) is int and entry["bytes"] > 0 and
         isinstance(entry["sha256"], str) and
         re.fullmatch(r"[0-9a-f]{64}", entry["sha256"]) and
         entry["sha256"] != EMPTY_SHA, "Empty or malformed evidence binding")
    if proof:
        need(entry["path"].startswith(PROOF_DIRECTORY + "/"),
             "New evidence must remain in the owned proof directory")
    if expected is not None:
        need(entry["sha256"] == expected, "Reviewed evidence identity changed")
    path = _path(root, entry["path"])
    need(path.is_file() and path.stat().st_size == entry["bytes"],
         "Bound evidence is absent or has another size: " + entry["path"])
    raw = path.read_bytes()
    need(len(raw) == entry["bytes"] and digest(raw) == entry["sha256"],
         "Bound evidence bytes changed: " + entry["path"])
    return raw

def _json(root, entry, expected=None, proof=False):
    return json.loads(_raw(root, entry, expected, proof))

def _audit(raw, endpoints):
    observed = {}
    order = []
    text = raw.decode("utf-8")
    position = 0
    pattern = re.compile(
        r"\s*'([^'\r\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*")
    while position < len(text):
        match = pattern.match(text, position)
        need(match is not None, "Unexpected fresh axiom-audit output")
        name, values = match.groups()
        need(name not in observed, "Duplicate axiom-audit endpoint")
        axioms = [] if values is None else [v.strip() for v in values.split(",") if v.strip()]
        need(len(axioms) == len(set(axioms)) and set(axioms) <= ALLOWED_AXIOMS,
             "Unapproved or duplicate axiom")
        observed[name] = axioms
        order.append(name)
        position = match.end()
    need(order == endpoints, "Fresh axiom audit does not cover the exact ordered endpoints")
    return observed

def _write_new(root, relative, raw):
    target = _path(root, relative)
    target.parent.mkdir(parents=True, exist_ok=True)
    need(target.resolve().is_relative_to(root.resolve()), "Copy target leaves owned run directory")
    with target.open("xb") as handle:
        handle.write(raw)
        handle.flush()
        os.fsync(handle.fileno())


def _canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False, allow_nan=False).encode("utf-8")

def _same(left, right, message):
    need(_canonical(left) == _canonical(right), message)

def _integer(value, expected, message):
    need(type(value) is int and value == expected, message)

def _sha_value(value, message, allow_empty=False):
    need(type(value) is str and re.fullmatch(r"[0-9a-f]{64}", value) and
         (allow_empty or value != EMPTY_SHA), message)
    return value

def _map(value, message):
    need(type(value) is dict and value, message)
    for key, sha in value.items():
        need(type(key) is str and key, message)
        _sha_value(sha, message, allow_empty=True)
    return value

def _entry(root, descriptor, cache, expected=None):
    raw = _raw(root, descriptor, expected, True)
    path = descriptor["path"]
    if path in cache:
        need(cache[path] == raw, "One evidence path has conflicting bytes")
    cache[path] = raw
    return raw

def _complete():
    _sha_value(FROZEN_MANIFEST_SHA256, "UNBOUND: actual Image evidence manifest is absent")
    need(type(FROZEN_MANIFEST_BYTES) is int and 0 < FROZEN_MANIFEST_BYTES <= 16 * 1024 * 1024,
         "UNBOUND: exact Image evidence manifest size is absent")
    _sha_value(ACTUAL_ACCEPTANCE_SHA256, "UNBOUND: independent actual Image acceptance is absent")
    _sha_value(INTEGRATION_REVIEW_SHA256, "UNBOUND: actual same-Joint integration review is absent")
    need(type(ACTUAL_ACCEPTANCE_STATUS) is str and
         ACTUAL_ACCEPTANCE_STATUS.startswith("PASS_"),
         "UNBOUND: original acceptance status is absent")
    need(len(SPECS) == 1 and SPECS[0]["key"] == "transition_image" and
         SPECS[0]["module"] == "P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileTransitionImage" and
         SPECS[0]["source_sha256"] ==
         "8bbae83122a184bdf517f1d348f488455d47d33a292b3f838e15f4b7264a7ce5" and
         SPECS[0]["closure_modules"] == 84 and len(SPECS[0]["endpoints"]) == 4,
         "Exactly the reviewed Image source, four endpoints and eighty-four-module closure")
    mandatory_hashes = ("source_sha256", "object_sha256", "compile_receipt_sha256",
        "compile_harness_sha256", "compile_protection_sha256", "primary_sha256",
        "official_receipt_sha256", "invocation_receipt_sha256", "plan_sha256",
        "wrapper_sha256", "execution_review_sha256", "protected_map_sha256")
    spec = SPECS[0]
    for key in mandatory_hashes:
        _sha_value(spec[key], "UNBOUND: actual Image proof identity is absent: " + key)
    need(type(spec["object_bytes"]) is int and spec["object_bytes"] >= 64 and
         type(spec["protected_map_count"]) is int and spec["protected_map_count"] > 0 and
         type(spec["compile_command"]) is list and spec["compile_command"] and
         type(spec["primary_schema"]) is str and spec["primary_schema"] and
         type(spec["invocation_schema"]) is str and spec["invocation_schema"] and
         type(spec["prior_unknown_official_attempts"]) is int and
         spec["prior_unknown_official_attempts"] >= 0 and
         spec["first_replay_field"] in ("first_official_replay", "first_successful_official_replay") and
         spec["acceptance_state"] == "FULL_PASS_EXISTING_EVIDENCE",
         "UNBOUND: genuine Image source/object/compile/replay provenance is incomplete")


def _closure(value, spec):
    need(type(value) is dict and len(value) == spec["closure_modules"] and
         spec["module"] in value, "Exact complete original transitive closure")
    for module, pair in value.items():
        need(type(module) is str and re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z_0-9]*)+", module) and
             type(pair) is dict and set(pair) == {"source", "object"},
             "Malformed module or incomplete source/object pair")
        _sha_value(pair["source"], "Missing closure source identity")
        _sha_value(pair["object"], "Missing closure object identity")
    _same(value[spec["module"]],
          {"source":spec["source_sha256"], "object":spec["object_sha256"]},
          "The new target has another source or object")
    return value

def _module(root, spec, files, cache):
    need(type(files) is dict and set(files) == set(PROOF_FIELDS),
         "Every original proof-evidence role is required")
    raw = {role:_entry(root, files[role], cache) for role in PROOF_FIELDS}
    expected = {"source":spec["source_sha256"], "object":spec["object_sha256"],
        "source_snapshot":spec["source_sha256"],
        "compile_receipt":spec["compile_receipt_sha256"],
        "primary":spec["primary_sha256"], "plan":spec["plan_sha256"],
        "wrapper":spec["wrapper_sha256"], "helper":HELPER_SHA,
        "execution_review":spec["execution_review_sha256"],
        "official_receipt":spec["official_receipt_sha256"],
        "invocation_receipt":spec["invocation_receipt_sha256"]}
    for role, sha in expected.items():
        need(digest(raw[role]) == sha, "Source-bound original proof identity differs: " + role)
    need(raw["source"] == raw["source_snapshot"] and
         len(raw["object"]) == spec["object_bytes"] >= 64 and
         raw["object"].startswith(b"olean"),
         "A genuine compiled object and its exact source snapshot are required")
    cr = json.loads(raw["compile_receipt"])
    official = json.loads(raw["official_receipt"])
    inv = json.loads(raw["invocation_receipt"])
    primary = json.loads(raw["primary"])
    plan = json.loads(raw["plan"])
    review = json.loads(raw["execution_review"])
    snapshot = _map(json.loads(raw["protected_snapshot"]), "Exact original protected map required")
    need(digest(_canonical(snapshot)) == spec["protected_map_sha256"] and
         len(snapshot) == spec["protected_map_count"],
         "Original absolute and relative protected keys must remain separate")
    closure = _closure(inv["expected_closure"], spec)
    source_imports = []
    for line in raw["source"].decode("utf-8").splitlines():
        if line.startswith("import "):
            source_imports.extend(x for x in line[7:].split() if x.startswith("P196."))
    need(source_imports and len(source_imports) == len(set(source_imports)) and
         all(module in closure and module != spec["module"] for module in source_imports),
         "Every direct P196 import must occur in the accepted original closure")

    need(cr["schema"] == "p196-owned-new-module-local-compile-v2" and
         cr["status"] == "COMPILER_SUCCESS" and cr["module"] == spec["module"] and
         cr["source_sha256"] == spec["source_sha256"] and
         cr["object_sha256"] == spec["object_sha256"] and
         cr["compiler_sha256"] == COMPILER_SHA and
         cr["harness_sha256"] == spec["compile_harness_sha256"] and
         cr["compiler_log_sha256"] == digest(raw["compile_log"]) and
         cr["official_replay"] is False and cr["old_import_build"] is False and
         cr["protected_inputs_unchanged"] is True,
         "The actual strict successful compile must be retained")
    _integer(cr["returncode"], 0, "Compile did not succeed")
    _integer(cr["object_bytes"], spec["object_bytes"], "Compiled object size differs")
    _integer(cr["virtual_memory_limit_bytes"], MEMORY_LIMIT, "Compile memory bound differs")
    need(type(cr["timeout_seconds"]) is int and 0 < cr["timeout_seconds"] <= 1200,
         "Original compile timeout exceeds the accepted bound")
    _same(cr["command"], spec["compile_command"], "Original successful compile command changed")
    need(len(cr["command"]) == 7 and cr["command"][:5] ==
         [ORIGINAL_TOOLCHAIN + "/bin/lean", "-j1", "-s262144", "-DwarningAsError=true", "-o"] and
         cr["command"][-1] == ORIGINAL_BASE + "/" + spec["module"].replace(".", "/") + ".lean" and
         cr["LEAN_SYSROOT"] == ORIGINAL_TOOLCHAIN and cr["LEAN_PATH"] == ORIGINAL_BASE,
         "Original strict compile flags and runtime paths differ")
    before = _map(cr["protected_inputs_before"], "Original compile protections are absent")
    _same(before, cr["protected_inputs_after"], "Compile changed an original protected input")
    need(digest(_canonical(before)) == spec["compile_protection_sha256"],
         "Complete compile-time protection map changed")
    for module, pair in closure.items():
        stem = ORIGINAL_BASE + "/" + module.replace(".", "/")
        need(before.get(stem + ".lean") == pair["source"],
             "A source in the compile-time closure differs")
        if module != spec["module"]:
            need(before.get(stem + ".olean") == pair["object"],
                 "An imported compile-time object differs")

    need(official["schema"] == "p196-new-transport-first-official-replay-v1" and
         official["status"] == "PASS" and official["module"] == spec["module"] and
         official["source_recompile"] is False and
         official["compiler_sha256"] == COMPILER_SHA and official["checker_sha256"] == CHECKER_SHA,
         "Actual same-object official acceptance required")
    _same(official["endpoints"], spec["endpoints"], "Official endpoint order differs")
    _same(official["before"], closure, "Official source/object closure differs before replay")
    _same(official["after"], closure, "Official source/object closure differs after replay")
    _integer(official["address_space_limit_bytes"], MEMORY_LIMIT, "Official memory limit differs")
    _integer(official["timeout_per_step"], 1200, "Official step timeout differs")
    need(official["environment"]["LEAN_NUM_THREADS"] == "1" and
         official["environment"]["LEAN_PATH"] == ORIGINAL_BASE,
         "Original official environment differs")
    steps = official["steps"]
    need(type(steps) is list and len(steps) == 2 and
         [s["stage"] for s in steps] == ["official_kernel_replay", "imported_axiom_audit"],
         "Exactly the two completed original official stages are required")
    for step in steps:
        _integer(step["returncode"], 0, "An official stage is incomplete")
    replay, audit = steps
    _same(replay["command"], [ORIGINAL_CHECKER, "--verbose", spec["module"]],
          "Official replay target or checker differs")
    need(replay["log_sha256"] == digest(raw["replay_log"]) and
         raw["replay_log"].decode("utf-8").strip() == "replaying " + spec["module"],
         "Actual official replay log differs")
    need(len(audit["command"]) == 5 and audit["command"][:4] ==
         [ORIGINAL_TOOLCHAIN + "/bin/lean", "-j1", "-s65536", "-DwarningAsError=true"] and
         Path(audit["command"][4]).name == "AxiomAudit.lean" and
         audit["log_sha256"] == digest(raw["audit_log"]),
         "Original fresh imported audit command or log differs")
    expected_audit = "import " + spec["module"] + "\n" + "".join(
        "#print axioms " + endpoint + "\n" for endpoint in spec["endpoints"])
    need(raw["audit_source"] == expected_audit.encode("utf-8"),
         "The audit must name exactly the ordered exported endpoints")
    axioms = _audit(raw["audit_log"], spec["endpoints"])

    need(inv["schema"] == spec["invocation_schema"] and inv["status"] == "PASS" and
         inv["module"] == spec["module"] and inv["plan_sha256"] == spec["plan_sha256"] and
         inv["wrapper_sha256"] == spec["wrapper_sha256"] and inv["helper_sha256"] == HELPER_SHA and
         inv["LEAN_SYSROOT"] == ORIGINAL_TOOLCHAIN and inv["source_recompile"] is False and
         inv["official_receipt_sha256"] == spec["official_receipt_sha256"],
         "Actual reviewed same-object invocation differs")
    _same(inv["protected_before"], snapshot, "Full original invocation protection map differs")
    _same(inv["protected_after"], snapshot, "Invocation changed a protected input")
    _same(inv["ordered_axiom_audit"], axioms, "Invocation does not bind the actual ordered audit")
    _integer(inv["accepted_import_replays"], 0, "Accepted imports were replayed")
    _integer(inv["official_replays"], 1, "Actual successful target replay count differs")
    _integer(inv["fresh_endpoint_audits"], len(spec["endpoints"]), "Actual fresh audit count differs")
    if spec["key"] == "cutoff21":
        need(inv["original_attempt_classification"] == "UNKNOWN_NO_TERMINAL_RECEIPT_OBSERVED",
             "The interrupted original Cutoff attempt must remain UNKNOWN")
        _same(inv["original_evidence_before"], inv["original_evidence_after"],
              "Original interrupted Cutoff evidence changed")
        need(len(inv["original_evidence_before"]) == 16,
             "All sixteen original interrupted evidence bindings are required")

    need(primary["schema"] == spec["primary_schema"] and primary["status"] == "PASS" and
         primary["compiler_sha256"] == COMPILER_SHA and primary["checker_sha256"] == CHECKER_SHA and
         primary["helper_sha256"] == HELPER_SHA and primary["plan_sha256"] == spec["plan_sha256"] and
         primary["wrapper_sha256"] == spec["wrapper_sha256"] and
         primary["independent_execution_review_sha256"] == spec["execution_review_sha256"] and
         primary["invariant_existence_asserted"] is False and
         primary["all_time_196_claim"] is False and
         primary["full_native_cnf_equivalence_claimed"] is False,
         "Primary acceptance or its limited original-P196 scope differs")
    counts = {"module_count":1, "fresh_kernel_replays":1,
        "fresh_endpoint_audits":len(spec["endpoints"]), "incomplete_modules":0,
        "accepted_dependency_modules":len(closure)-1, "logical_module_count":len(closure),
        "accepted_dependency_compiles":0, "accepted_dependency_replays":0,
        "source_recompiles_during_official_gate":0, "native_queries":0,
        "protected_file_count":len(snapshot)}
    for key, value in counts.items():
        _integer(primary[key], value, "Primary acceptance count differs: " + key)
    _same(primary["protected_inputs"], snapshot, "Primary report omits original protected keys")
    need(type(primary["modules"]) is list and len(primary["modules"]) == 1,
         "Exactly one original module in each primary report")
    row = primary["modules"][0]
    need(row["name"] == spec["short"] and row["module"] == spec["module"] and
         row["source_sha256"] == spec["source_sha256"] and
         row["object_sha256"] == spec["object_sha256"] and
         row["compile_receipt_sha256"] == spec["compile_receipt_sha256"] and
         row["official_receipt_sha256"] == spec["official_receipt_sha256"] and
         row["invocation_receipt_sha256"] == spec["invocation_receipt_sha256"] and
         row[spec["first_replay_field"]] is True,
         "Primary module does not bind the original source/object/receipts")
    _integer(row["object_bytes"], spec["object_bytes"], "Primary object size differs")
    _integer(row["closure_modules"], len(closure), "Primary closure count differs")
    _integer(row["source_recompiles_during_official_gate"], 0, "Primary records a source recompile")
    _integer(row["old_import_replays"], 0, "Primary records an old import replay")
    _same(row["endpoints"], spec["endpoints"], "Primary ordered endpoints differ")
    _same(row["ordered_axiom_audit"], axioms, "Primary axioms differ from the original fresh log")
    if spec["prior_unknown_official_attempts"]:
        _integer(row["prior_interrupted_official_attempts"], spec["prior_unknown_official_attempts"],
                 "Original interrupted official attempts were lost")
    imported = {module:pair for module,pair in closure.items() if module != spec["module"]}
    _same(primary["accepted_module_pins"], imported, "Primary accepted import map differs")
    _same(plan["accepted_module_pins"], imported, "Original plan accepted import map differs")
    _same(plan["closures"][spec["short"]], closure, "Original frozen plan closure differs")
    for key, value in {"module_count":1, "endpoint_count":len(spec["endpoints"]),
                       "accepted_import_module_count":len(imported),
                       "accepted_imports_compiled":0, "accepted_imports_replayed":0}.items():
        _integer(plan[key], value, "Original plan count differs: " + key)
    need(plan["source_recompile"] is False and plan["compiler_sha256"] == COMPILER_SHA and
         plan["checker_sha256"] == CHECKER_SHA and len(plan["modules"]) == 1,
         "Original plan changed the accepted runtime or target scope")
    planned = plan["modules"][0]
    planned_endpoints = [e if e.startswith("Agent104.") else planned["namespace"] + "." + e
                         for e in planned["endpoints"]]
    _same(planned_endpoints, spec["endpoints"], "Original plan endpoint order differs")
    need(planned["module"] == spec["module"] and planned["source_sha256"] == spec["source_sha256"] and
         planned["object_sha256"] == spec["object_sha256"] and
         planned["compile_receipt_sha256"] == spec["compile_receipt_sha256"],
         "Original plan compile/source/object binding differs")
    for path, descriptor in plan["files"].items():
        need(type(path) is str and type(descriptor) is dict and
             snapshot.get(path) == descriptor["sha256"],
             "An original plan file is absent from the full protected snapshot")
    need(type(review["status"]) is str and review["status"].startswith("PASS_") and
         review["plan_sha256"] == spec["plan_sha256"] and
         review["wrapper_sha256"] == spec["wrapper_sha256"] and review["helper_sha256"] == HELPER_SHA,
         "Original independent execution review does not bind this invocation")
    return {"key":spec["key"], "module":spec["module"], "source_sha256":spec["source_sha256"],
        "object_sha256":spec["object_sha256"], "primary_sha256":spec["primary_sha256"],
        "official_receipt_sha256":spec["official_receipt_sha256"],
        "compile_receipt_sha256":spec["compile_receipt_sha256"],
        "invocation_receipt_sha256":spec["invocation_receipt_sha256"],
        "endpoints":spec["endpoints"], "ordered_axiom_audit":axioms,
        "closure":closure, "protected_file_count":len(snapshot)}


def _zero_fields(value, names, message):
    for name in names:
        _integer(value[name], 0, message + ": " + name)

def _selected(value, selector):
    need(type(selector) is list and selector and
         all(type(key) is str and key for key in selector),
         "An explicit original JSON field path is required")
    for key in selector:
        need(type(value) is dict and key in value, "Original receipt field is absent")
        value = value[key]
    return value

def _controls(root, entries, proofs, cache):
    need(type(entries) is dict and set(entries) == set(KNOWN_EVIDENCE),
         "All exact original Image source and numeric-control evidence is required")
    raw = {}
    for role, expected in KNOWN_EVIDENCE.items():
        _same(entries[role], expected, "A retained source/control descriptor changed")
        raw[role] = _entry(root, entries[role], cache, expected["sha256"])
    need(raw["theorem_source"].decode("utf-8").splitlines()[0] ==
         "import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileStrengthenedWitness",
         "The Image source must import the same accepted Joint witness")
    nr = json.loads(raw["numeric_source_review"])
    sr = json.loads(raw["source_API_review"])
    ns = json.loads(raw["native_source_review"])
    adapter_sha = next(r["sha256"] for r in CONSTRUCTOR_FILES
                       if r["path"] == "dfa196_search/profile_transition_image_adapter.py")
    need(nr["status"] == "PASS_PROFILE_TRANSITION_IMAGE_NUMERIC_SOURCE" and
         nr["adapter_sha256"] == adapter_sha and
         nr["theorem_source_sha256"] == SPECS[0]["source_sha256"] and
         nr["theorem_source_API_review_sha256"] == digest(raw["source_API_review"]) and
         nr["actual_Lean_verification"] is None,
         "The original numeric source review remains source-only code evidence")
    need(sr["status"] == "PASS_PROFILE_TRANSITION_IMAGE_SOURCE_API" and
         sr["source_sha256"] == SPECS[0]["source_sha256"] and
         sr["new_source_compiled"] is False,
         "The exact original theorem source/API review is required")
    _same(sr["qualified_endpoints"], SPECS[0]["endpoints"], "Original source endpoint order changed")
    need(ns["status"] == "PASS_DIRECT36_TRANSITION_IMAGE_INERT_SOURCE_DELTA" and
         ns["driver_sha256"] == CONSTRUCTOR_FILES[0]["sha256"] and
         ns["records_sha256"] == CONSTRUCTOR_FILES[1]["sha256"] and
         ns["adapter_sha256"] == adapter_sha and
         ns["gate_sha256"] == ORIGINAL_UNCONDITIONAL_GUARD_SHA and
         ns["binding_sha256"] == ORIGINAL_BINDING_RAW_SHA and
         ns["execution_authorized"] is False,
         "The original accepted inert constructor must remain the inverse baseline")

    result = json.loads(raw["controls_result"])
    invocation = json.loads(raw["controls_invocation"])
    plan = json.loads(raw["controls_plan"])
    accepted = json.loads(raw["controls_acceptance"])
    positive = json.loads(raw["controls_N36"])
    need(result["schema"] == "p196-transition-image-original-new-family-controls-v1" and
         result["status"] == "PASS" and result["adapter_sha256"] == adapter_sha and
         result["program_sha256"] == digest(raw["controls_program"]) and
         result["plan_sha256"] == digest(raw["controls_plan"]) and
         result["source_review_sha256"] == digest(raw["numeric_source_review"]) and
         result["code_evidence_only"] is True and result["actual_Lean_verification"] is None and
         result["full_numeric_CNF_equivalence"] is False and result["P196"] == "UNRESOLVED",
         "The genuine original Image-only numeric controls must be reused without promotion")
    _integer(result["completed_cases"], 49, "Original forty-nine control cases")
    _integer(result["adapter_calls"], 59, "Original fifty-nine adapter attempts")
    _integer(result["checks"], 3761561, "Original finite-check receipt differs")
    _zero_fields(result, ("old_control_replays", "old_emitter_calls", "old_positive_repeats",
        "native_census_calls", "old_CNF_rescans", "network_calls", "Lean_calls",
        "proof_calls", "solver_calls", "native_queries"), "Original new-only control scope differs")
    _same(result["forbidden_calls"], [], "Original control scope violation")
    _same(result["inputs_before"], result["inputs_after"], "Original control inputs changed")
    _same([row["case"] for row in result["cases"]], plan["ordered_cases"],
          "All ordered original control cases must be retained")
    need(len(result["cases"]) == 49 and
         len([r for r in result["cases"] if r["status"] == "PASS_REFUSED_BEFORE_MUTATION"]) == 37 and
         len([r for r in result["cases"] if r["status"] == "PASS_FAILURE_AND_REPEAT_REFUSAL"]) == 9,
         "Original malformed-input and interrupted-mutation refusals differ")
    for row in result["cases"]:
        if row["status"] == "PASS_REFUSED_BEFORE_MUTATION":
            _zero_fields(row, ("allocation_requests", "clause_append_attempts"),
                         "Original preflight mutated the fixture")
            need(row["old_IDs_unchanged"] is True, "An original-ID refusal changed IDs")
        if row["status"] == "PASS_FAILURE_AND_REPEAT_REFUSAL":
            need(row["started"] is True and row["applied"] is False,
                 "Interrupted allocation/emission must remain poisoned")
            _zero_fields(row["repeat"], ("additional_allocations", "additional_clauses"),
                         "An interrupted adapter was retried")
    positives = {r["states"]:r for r in result["cases"] if r["case"] in ("positive_N20", "positive_N36")}
    need(set(positives) == {20, 36}, "Only the two original fresh-family positives")
    _same(positives[36], positive, "The separately retained N36 original record differs")
    for n, clauses, literals, variables in ((20,117580,256780,380), (36,380412,831420,684)):
        row = positives[n]
        need(row["status"] == "PASS_COMPLETE_NEW_FAMILY_STREAM" and
             row["original_IDs_unchanged"] is True, "Original new-family stream is incomplete")
        _integer(row["fresh_variables"], variables, "Original allocated image domain differs")
        _integer(row["new_clause_stream"]["clauses"], clauses, "Original observed clause count differs")
        _integer(row["new_clause_stream"]["literal_occurrences"], literals, "Original observed literals differ")
        _integer(row["new_clause_stream"]["maximum_clause_length"], n + 1, "Original maximum clause differs")
        _zero_fields(row["repeat"], ("additional_allocations", "additional_clauses"),
                     "Successful original controls were repeated")
    _same(positive["new_clause_stream"]["families"],
          {"definition_forward":24624, "definition_reverse":684,
           "input_image_projection":33696, "output_image_projection":321408},
          "Observed N36 definition/projection families differ")
    need(positive["new_clause_stream"]["new_clause_stream_sha256"] ==
         "5c9e046847c34522165ac4b51c001d03a5c7399d3b3b40b66b1ba3493151b43a",
         "Original finite-fixture clause stream differs")
    need(invocation["status"] == "COMPLETED" and invocation["timed_out"] is False and
         invocation["stdout_sha256"] == digest(raw["controls_stdout"]) and
         invocation["stderr_sha256"] == EMPTY_SHA,
         "Original successful control process evidence differs")
    _zero_fields(invocation, ("returncode", "automatic_retries", "stderr_bytes"),
                 "Original control invocation was incomplete or repeated")
    _integer(invocation["process_launches"], 1, "Exactly one original control program invocation")
    _integer(invocation["stdout_bytes"], len(raw["controls_stdout"]), "Original stdout size differs")
    need(accepted["status"] == "PASS_NEW_IMAGE_NUMERIC_CONTROLS_ONLY" and
         accepted["result_sha256"] == digest(raw["controls_result"]) and
         accepted["invocation_sha256"] == digest(raw["controls_invocation"]) and
         accepted["program_sha256"] == digest(raw["controls_program"]) and
         accepted["plan_sha256"] == digest(raw["controls_plan"]) and
         accepted["adapter_sha256"] == adapter_sha and
         accepted["numeric_source_review_sha256"] == digest(raw["numeric_source_review"]) and
         accepted["actual_Lean_verification"] is None and accepted["full_numeric_CNF_equivalence"] is False,
         "The exact independent original code-evidence acceptance is required")
    return {"result_sha256":digest(raw["controls_result"]),
        "invocation_sha256":digest(raw["controls_invocation"]),
        "acceptance_sha256":digest(raw["controls_acceptance"]),
        "numeric_source_review_sha256":digest(raw["numeric_source_review"]),
        "source_API_review_sha256":digest(raw["source_API_review"]),
        "native_source_review_sha256":digest(raw["native_source_review"]),
        "observed_fixture_N36":{"clauses":380412, "literal_occurrences":831420,
                                "new_variables":684, "maximum_clause_length":37},
        "original_controls_reused_without_repetition":True,
        "control_programs_invoked_here":0, "actual_native_emission_asserted":False}


def _runtime_pin(pin):
    need(type(pin) is dict and set(pin) == set(BINDING_KEYS),
         "The entire original Image constructor binding is required")
    remainder = dict(pin)
    for key in MUTABLE_BINDING_FIELDS:
        del remainder[key]
    need(digest(_canonical(remainder)) == BINDING_REMAINDER_CANONICAL_SHA256,
         "A known source, old query, original numeric receipt or scope field changed")
    need(pin["status"] == "BOUND_ACTUAL_IMAGE_ONE_MODULE_FOUR_ENDPOINTS" and
         pin["actual_native_counts"] is None and pin["actual_native_query_sha256"] is None and
         pin["final_native_execution_review"] is None,
         "This evidence gate does not assert a future native result or replace its external execution review")
    actual = pin["actual_image_evidence"]
    need(type(actual) is dict and set(actual) ==
         {*ACTUAL_ROLE_TO_PROOF_FIELD, "independent_acceptance", "same_witness_integration_review"},
         "All sixteen original actual Image evidence roles must be bound")
    for entry in actual.values():
        need(type(entry) is dict and set(entry) == {"path", "bytes", "sha256"} and
             type(entry["bytes"]) is int and entry["bytes"] > 0,
             "UNBOUND: an original Image evidence descriptor is absent")
        _sha_value(entry["sha256"], "UNBOUND: an original Image evidence identity is absent")
    _same(pin["actual_Lean_verification"], actual["primary_report"],
          "Only the genuine primary report may populate the actual Lean slot")
    runtime = pin["accepted_image_runtime_guard"]
    need(type(runtime) is dict and set(runtime) == {"schema", "status", "project", "module_count",
         "endpoint_count", "states", "order", "runtime_accepted", "guard", "evidence_manifest"} and
         runtime["schema"] == SCHEMA and runtime["status"] == "FULL_KERNEL_PASS" and
         runtime["project"] == PROJECT and runtime["order"] == ORDER and
         runtime["runtime_accepted"] is True,
         "An unbound source candidate cannot enable the runtime evidence gate")
    _integer(runtime["module_count"], 1, "Exactly one original Image module")
    _integer(runtime["endpoint_count"], 4, "Exactly four fresh ordered Image audits")
    _integer(runtime["states"], 36, "Only the original36 construction is in this binding")
    return runtime


def _bound_constructor(root, pin, guard_sha, *, run, outer):
    """Invert only the two reviewed Image hash literals; retain the complete native tail."""
    driver_entry = next(row for row in CONSTRUCTOR_FILES if row["path"] == DRIVER_PATH)
    driver_path = DRIVER_COPY if run else DRIVER_PATH
    binding_path = BINDING_COPY if run else BINDING_PATH
    driver_file, binding_file = _path(root, driver_path), _path(root, binding_path)
    need(driver_file.is_file() and binding_file.is_file() and
         driver_file.stat().st_size == driver_entry["bytes"] and
         binding_file.stat().st_size <= 4 * 1024 * 1024,
         "The exact Image driver and bounded original constructor binding are required")
    driver_raw, binding_raw = driver_file.read_bytes(), binding_file.read_bytes()
    binding = json.loads(binding_raw)
    _same(binding, pin, "The complete caller binding differs from the retained Image source binding")
    _runtime_pin(binding)
    guard_before = "    'transition_image_gate_guard': ('dfa196_search/profile_transition_image_gate.py', '" + ORIGINAL_UNCONDITIONAL_GUARD_SHA + "'),\n"
    guard_after = "    'transition_image_gate_guard': ('dfa196_search/profile_transition_image_gate.py', '" + guard_sha + "'),\n"
    binding_before = "    'transition_image_binding': ('dfa196_search/direct36_transition_image_binding.unbound.json', '" + ORIGINAL_BINDING_RAW_SHA + "'),\n"
    binding_after = "    'transition_image_binding': ('dfa196_search/direct36_transition_image_binding.unbound.json', '" + digest(binding_raw) + "'),\n"
    need(guard_sha != ORIGINAL_UNCONDITIONAL_GUARD_SHA and digest(binding_raw) != ORIGINAL_BINDING_RAW_SHA,
         "The original unbound guard and binding cannot be activated")
    recovered = driver_raw
    for before, after in ((guard_before, guard_after), (binding_before, binding_after)):
        old, new = before.encode("utf-8"), after.encode("utf-8")
        need(recovered.count(new) == 1 and recovered.count(old) == 0,
             "Only the exact two reviewed Image hash substitutions are allowed")
        recovered = recovered.replace(new, old, 1)
    need(len(recovered) == driver_entry["bytes"] and digest(recovered) == driver_entry["sha256"],
         "The bound driver does not recover the accepted Image source and unchanged native tail")
    if run:
        _same(outer["transition_image_gate"], binding, "Run context changed the full Image binding")
    return driver_raw, binding_raw


def _context(root, pin, inherited, *, run):
    _runtime_pin(pin)
    _integer(inherited["states"], 36, "Original inherited N36 context differs")
    _integer(inherited["completed_refinements"], 6805, "Original completed refinements differ")
    if run:
        outer = json.loads(_path(root, "config.json").read_bytes())
        _same(outer["transition_image_gate"], pin, "Run context changed the Image evidence binding")
        for key in OLD_GATES:
            _same(outer[key], inherited[key], "An original accepted gate was replaced: " + key)
        _same(outer["incoming_profile_gate"]["source_union_gate"], inherited["source_union_gate"],
              "Original nested source-union gate changed")
        need(outer["direct_closure_binding_sha256"] == INHERITED_BINDING_SHA256 and
             outer["full_original_closure"] is True and outer["four_case_constraints"] is False and
             outer["native_proof_logging"] is True and
             outer["prefix_exclusions"] == "explicit_new_common_suffix_213" and
             outer["transition_image_order"] == ORDER and
             outer["profile_strengthened_order"] ==
             "cutoff21-then-init-only-then-z-group-projection-then-rc-route-projection" and
             outer["native_search_state_reused"] is False and
             outer["native_learned_clauses_restored"] is False,
             "Original closure, prefix, proof capture, order or no-resume requirements changed")
        _integer(outer["states"], 36, "Original36 run context differs")
        _integer(outer["retained_completed_refinements"], 6805, "Original refinement count differs")
    else:
        original_raw = _raw(root, {"path":INHERITED_BINDING_PATH, "bytes":INHERITED_BINDING_BYTES,
                                  "sha256":INHERITED_BINDING_SHA256}, INHERITED_BINDING_SHA256)
        outer = json.loads(original_raw)
        _same(outer, inherited, "Every original sample/cache/gate/history field must stay exact")
        for entry in INHERITED_GUARD_FILES:
            _raw(root, entry, entry["sha256"])
        for entry in CONSTRUCTOR_FILES:
            if entry["path"] != DRIVER_PATH:
                _raw(root, entry, entry["sha256"])
    return outer


def _joint(root, primary_entry, acceptance_entry, proof, cache):
    raw = _entry(root, primary_entry, cache, JOINT_PRIMARY_SHA256)
    accepted_raw = _entry(root, acceptance_entry, cache, JOINT_ACCEPTANCE_SHA256)
    joint, accepted = json.loads(raw), json.loads(accepted_raw)
    need(joint["status"] == "PASS" and joint["schema"] ==
         "p196-profile-strengthened-witness-full-verification-v1" and
         accepted["status"] == "PASS_PROFILE_STRENGTHENED_WITNESS_ORIGINAL_VERIFICATION_ACCEPTANCE" and
         accepted["primary_sha256"] == JOINT_PRIMARY_SHA256 and
         accepted["source_sha256"] == JOINT_SOURCE_SHA256 and
         accepted["object_sha256"] == JOINT_OBJECT_SHA256,
         "Only the genuine accepted simultaneous Joint witness may underlie Image")
    _integer(joint["module_count"], 1, "Exactly one original Joint module")
    _integer(joint["fresh_endpoint_audits"], 1, "Exactly one original Joint audit")
    _integer(joint["logical_module_count"], 83, "Original Joint closure has eighty-three modules")
    need(type(joint["modules"]) is list and len(joint["modules"]) == 1,
         "Exact original Joint primary module")
    row = joint["modules"][0]
    need(row["module"] == JOINT_MODULE and row["source_sha256"] == JOINT_SOURCE_SHA256 and
         row["object_sha256"] == JOINT_OBJECT_SHA256 and row["endpoints"] == [JOINT_ENDPOINT],
         "Original Joint source/object/endpoint changed")
    imported = dict(joint["accepted_module_pins"])
    need(len(imported) == 82 and JOINT_MODULE not in imported,
         "Original Joint accepted dependency inventory differs")
    imported[JOINT_MODULE] = {"source":JOINT_SOURCE_SHA256, "object":JOINT_OBJECT_SHA256}
    actual = {name:pair for name,pair in proof["closure"].items() if name != proof["module"]}
    _same(actual, imported, "All eighty-three Image imports must equal the entire accepted Joint closure")
    for key in ("all_four_native_families_share_one_chosen_witness",
                "same_reset_DFA_across_all_fields", "same_K_across_all_fields",
                "same_least_Rc_relation_preserved", "same_selected_Z_last_raw_preserved",
                "Y_is_routesFromZ_of_that_same_Z", "full_predecessor_facts_preserved",
                "all_45_original_finish_sources_preserved"):
        need(joint[key] is True, "Original same-DFA/collector/finish witness fact was lost: " + key)
    return {"primary_sha256":JOINT_PRIMARY_SHA256, "acceptance_sha256":JOINT_ACCEPTANCE_SHA256,
            "source_sha256":JOINT_SOURCE_SHA256, "object_sha256":JOINT_OBJECT_SHA256,
            "module":JOINT_MODULE, "endpoint":JOINT_ENDPOINT, "imported_modules":83}


def _actual_acceptance(root, entry, proof, cache):
    data = json.loads(_entry(root, entry, cache, ACTUAL_ACCEPTANCE_SHA256))
    need(data["status"] == ACTUAL_ACCEPTANCE_STATUS,
         "Only the independently accepted original Image result may populate this gate")
    for key in ("primary_sha256", "source_sha256", "object_sha256",
                "official_receipt_sha256", "invocation_receipt_sha256"):
        need(data[key] == proof[key], "Independent actual Image acceptance differs: " + key)
    return {"sha256":ACTUAL_ACCEPTANCE_SHA256, "status":data["status"]}


def _integration(root, entry, proof, controls, joint, cache):
    data = json.loads(_entry(root, entry, cache, INTEGRATION_REVIEW_SHA256))
    required = {
        "schema":"p196-transition-image-native-integration-review-v1",
        "status":"PASS_PROFILE_TRANSITION_IMAGE_NATIVE_INTEGRATION_REVIEW",
        "image_module":SPECS[0]["module"],
        "image_source_sha256":SPECS[0]["source_sha256"],
        "image_primary_sha256":proof["primary_sha256"],
        "image_object_sha256":proof["object_sha256"],
        "image_actual_acceptance_sha256":ACTUAL_ACCEPTANCE_SHA256,
        "image_qualified_endpoints":SPECS[0]["endpoints"],
        "accepted_imports":83, "closure_modules":84, "modules":1, "endpoints":4,
        "empty_axiom_lists_allowed":True,
        "joint_primary_sha256":JOINT_PRIMARY_SHA256,
        "joint_acceptance_sha256":JOINT_ACCEPTANCE_SHA256,
        "joint_source_sha256":JOINT_SOURCE_SHA256,
        "joint_object_sha256":JOINT_OBJECT_SHA256,
        "same_JointRows_witness":True, "same_reset_DFA":True,
        "same_Rc_G_Z_Y_last_raw_and_K":True,
        "canonical_imageOfDFA_of_that_same_reset_DFA":True,
        "both_image_definition_directions":True,
        "input_projection_uses_first_DFA_coordinate":True,
        "output_projection_uses_second_DFA_coordinate":True,
        "input_rows_exclude_INIT":True, "output_rows_use_exact_Table_applications":True,
        "all_full_predecessor_conjunctions_retained":True,
        "all_45_finish_sources_retained":True,
        "all_6805_refinements_retained":True, "all_213_prefix_exclusions_retained":True,
        "inherited_seven_gates_and_source_union_unchanged":True,
        "candidate_and_native_proof_checks_unchanged":True,
        "existing_IDs_and_aliases_unchanged":True,
        "source_native_driver_sha256":CONSTRUCTOR_FILES[0]["sha256"],
        "source_native_records_sha256":CONSTRUCTOR_FILES[1]["sha256"],
        "numeric_adapter_sha256":CONSTRUCTOR_FILES[2]["sha256"],
        "numeric_source_review_sha256":controls["numeric_source_review_sha256"],
        "original_controls_sha256":controls["result_sha256"],
        "original_controls_acceptance_sha256":controls["acceptance_sha256"],
        "original_controls_are_code_evidence_only":True,
        "original_controls_repeated":False,
        "closure_record_handoff":{"keyword":"closure_record", "value":"closure_extension"},
        "inherited_binding_sha256":INHERITED_BINDING_SHA256,
        "image_binding_remainder_canonical_sha256":BINDING_REMAINDER_CANONICAL_SHA256,
        "constructor_enablement_policy":"EXACT_IMAGE_GUARD_AND_BINDING_HASH_INVERSE",
        "actual_guard_and_driver_hashes_bound_externally":True,
        "observed_fixture_N36":{"clauses":380412, "literal_occurrences":831420,
                                "new_variables":684, "maximum_clause_length":37},
        "full_native_counts_and_hash_must_be_measured_once":True,
        "full_predecessor_conjunction_encoded":False,
        "projection_converse_claimed":False, "cycle_elimination_claimed":False,
        "full_numeric_CNF_equivalence_claimed":False,
        "actual_native_emission_asserted":False, "P196":"UNRESOLVED",
        "Lean_calls":0, "checker_calls":0, "adapter_calls":0,
        "control_calls":0, "solver_calls":0, "native_queries":0}
    need(type(data) is dict and set(required) <= set(data),
         "A complete original same-witness integration review is required")
    for key, value in required.items():
        _same(data[key], value, "Actual Image integration field differs: " + key)
    return {"sha256":INTEGRATION_REVIEW_SHA256, "status":data["status"]}


def _check(root, pin, *, run):
    # All source-level actual pins and every actual proof slot must exist first.
    _complete()
    root = Path(root).resolve()
    runtime = _runtime_pin(pin)
    need(runtime["guard"]["path"] == "dfa196_search/profile_transition_image_gate.py",
         "Only the reviewed Image guard path is accepted")
    guard_raw = _raw(root, runtime["guard"], digest(Path(__file__).read_bytes()))
    entry = runtime["evidence_manifest"]
    need(entry["path"] == PROOF_DIRECTORY + "/frozen_evidence_manifest.json" and
         type(entry["bytes"]) is int and entry["bytes"] == FROZEN_MANIFEST_BYTES,
         "Exact complete Image evidence manifest path and size")
    manifest_raw = _raw(root, entry, FROZEN_MANIFEST_SHA256, True)
    manifest = json.loads(manifest_raw)
    need(type(manifest) is dict and set(manifest) == {
        "schema", "status", "specs", "proofs", "inherited_binding", "joint_primary",
        "joint_acceptance", "known_evidence", "constructor_snapshots",
        "actual_acceptance", "integration_review", "payloads", "execution_policy"} and
        manifest["schema"] == MANIFEST_SCHEMA and manifest["status"] == "BOUND_ACTUAL_FULL_EVIDENCE",
        "Only the final independently bound complete Image manifest is permitted")
    _same(manifest["specs"], SPECS, "Actual Image proof identities differ from the source pin")
    _same(manifest["execution_policy"], {
        "metadata_only":True, "accepted_proof_replays":0, "old_controls_repeated":0,
        "adapter_calls":0, "solver_calls":0, "native_queries":0},
        "Proofs, controls, adapters and native queries are outside this evidence gate")
    cache = {}
    inherited_raw = _entry(root, manifest["inherited_binding"], cache, INHERITED_BINDING_SHA256)
    need(len(inherited_raw) == INHERITED_BINDING_BYTES, "Original complete binding size changed")
    inherited = json.loads(inherited_raw)
    outer = _context(root, pin, inherited, run=run)
    driver_raw, binding_raw = _bound_constructor(root, pin, digest(guard_raw), run=run, outer=outer)
    constructors = manifest["constructor_snapshots"]
    need(type(constructors) is dict and set(constructors) == {r["path"] for r in CONSTRUCTOR_FILES},
         "The accepted Image driver, records and numeric adapter snapshots must all be retained")
    for original in CONSTRUCTOR_FILES:
        raw = _entry(root, constructors[original["path"]], cache, original["sha256"])
        need(len(raw) == original["bytes"], "Reviewed Image constructor snapshot size differs")
    need(type(manifest["proofs"]) is dict and set(manifest["proofs"]) == {"transition_image"},
         "Only the one genuinely new Image proof group belongs in this added gate")
    proof_files = manifest["proofs"]["transition_image"]
    _same(proof_files["source"], KNOWN_EVIDENCE["theorem_source"],
          "The genuine proof source must equal the retained original Image source")
    for actual_role, proof_role in ACTUAL_ROLE_TO_PROOF_FIELD.items():
        _same(pin["actual_image_evidence"][actual_role], proof_files[proof_role],
              "The complete source binding changed an actual Image role")
    _same(pin["actual_image_evidence"]["independent_acceptance"], manifest["actual_acceptance"],
          "Actual Image acceptance role differs")
    _same(pin["actual_image_evidence"]["same_witness_integration_review"], manifest["integration_review"],
          "Actual same-Joint integration role differs")
    proof = _module(root, SPECS[0], proof_files, cache)
    joint = _joint(root, manifest["joint_primary"], manifest["joint_acceptance"], proof, cache)
    controls = _controls(root, manifest["known_evidence"], {"transition_image":proof}, cache)
    accepted = _actual_acceptance(root, manifest["actual_acceptance"], proof, cache)
    integration = _integration(root, manifest["integration_review"], proof, controls, joint, cache)
    payloads = [{"path":path, "bytes":len(raw), "sha256":digest(raw)}
                for path, raw in sorted(cache.items())]
    _same(manifest["payloads"], payloads, "Exact complete Image evidence-copy inventory differs")
    identity = {
        "status":"PASS_BOUND_PROFILE_TRANSITION_IMAGE", "project":PROJECT,
        "modules":1, "endpoints":4, "states":36, "order":ORDER,
        "accepted_import_modules":83, "logical_module_union":84,
        "source_sha256":proof["source_sha256"], "object_sha256":proof["object_sha256"],
        "primary_sha256":proof["primary_sha256"],
        "official_receipt_sha256":proof["official_receipt_sha256"],
        "invocation_receipt_sha256":proof["invocation_receipt_sha256"],
        "ordered_axiom_audit":proof["ordered_axiom_audit"], "empty_axiom_lists_allowed":True,
        "full_protection_count":proof["protected_file_count"],
        "same_Joint_witness":joint, "independent_actual_acceptance":accepted,
        "inherited_binding_sha256":INHERITED_BINDING_SHA256,
        "inherited_separate_proof_groups":list(OLD_GATES),
        "controls":controls, "integration_review":integration,
        "manifest_sha256":FROZEN_MANIFEST_SHA256, "guard_sha256":digest(guard_raw),
        "source_payload_count":len(payloads), "copied_file_count":len(payloads) + 6,
        "bound_constructor_driver_sha256":digest(driver_raw),
        "bound_constructor_binding_sha256":digest(binding_raw),
        "image_binding_remainder_canonical_sha256":BINDING_REMAINDER_CANONICAL_SHA256,
        "constructor_enablement_policy":"EXACT_IMAGE_GUARD_AND_BINDING_HASH_INVERSE",
        "same_original_DFA_Rc_G_Z_Y_last_raw_and_cutoff":True,
        "shared_image_is_canonical_for_the_same_reset_DFA":True,
        "both_image_definition_directions":True, "necessary_projections_only":True,
        "all_full_predecessor_theorems_retained":True, "all_original_finish_rows_retained":True,
        "full_predecessor_conjunction_encoded":False, "projection_converse_claimed":False,
        "cycle_elimination_claimed":False, "full_numeric_CNF_equivalence_claimed":False,
        "observed_fixture_delta_N36":controls["observed_fixture_N36"],
        "actual_native_counts":None, "actual_native_query_sha256":None,
        "actual_native_emission_asserted":False, "P196":"UNRESOLVED",
        "proof_calls_here":0, "control_calls_here":0, "adapter_calls_here":0,
        "solver_calls_here":0, "native_queries_here":0}
    # These self-dependent files stay outside the source-bound manifest. Their
    # original inverse and actual bytes are checked here; existing final native
    # operations bind their concrete hashes and its execution review externally.
    cache[DRIVER_COPY] = driver_raw
    cache[BINDING_COPY] = binding_raw
    cache[runtime["guard"]["path"]] = guard_raw
    cache[entry["path"]] = manifest_raw
    return identity, cache, inherited

def check_gate(root, pin):
    """Read and validate original evidence only, after all actual bindings are frozen."""
    identity, cache, inherited = _check(root, pin, run=False)
    return identity

def copy_gate_receipts(root, run_dir, pin):
    """Copy exact already verified evidence; preserve partial output on a write failure."""
    _complete()
    root, run_dir = Path(root).resolve(), Path(run_dir).resolve()
    identity, cache, inherited = _check(root, pin, run=False)
    need(root != run_dir, "The run copy must be separate from the immutable source root")
    _context(run_dir, pin, inherited, run=True)
    outputs = dict(cache)
    outputs[PIN_FILE] = (json.dumps(pin, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()
    outputs[IDENTITY_FILE] = (json.dumps(identity, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()
    for path in outputs:
        target = _path(run_dir, path)
        need(not target.exists() and not target.is_symlink(),
             "Refuse to overwrite any prior gate copy or partial attempt")
    for path, raw in sorted(outputs.items()):
        _write_new(run_dir, path, raw)
    for path, raw in outputs.items():
        target = _path(run_dir, path)
        need(target.is_file() and target.stat().st_size == len(raw) and
             digest(target.read_bytes()) == digest(raw), "Exact copied evidence readback failed")
    checked, _, _ = _check(run_dir, pin, run=True)
    _same(checked, identity, "Source and run-copy gate identities differ")
    return identity

def check_run_gate(run_dir, pin):
    """Validate the original copied evidence and exact run context without replay."""
    _complete()
    run_dir = Path(run_dir).resolve()
    _same(json.loads(_path(run_dir, PIN_FILE).read_bytes()), pin, "Copied final proof pin differs")
    identity, cache, inherited = _check(run_dir, pin, run=True)
    _same(json.loads(_path(run_dir, IDENTITY_FILE).read_bytes()), identity,
          "Copied complete gate identity differs")
    return identity


def _source_binding():
    # Import also refuses before any filesystem read in this inert source candidate.
    _complete()
    root = Path(__file__).resolve().parent.parent
    path = _path(root, BINDING_PATH)
    need(path.is_file() and 0 < path.stat().st_size <= 4 * 1024 * 1024,
         "The bounded full actual Image source binding is absent")
    value = json.loads(path.read_bytes())
    _runtime_pin(value)
    return value


BINDING = _source_binding()
