"""Exact metadata boundary for the new transition-image original36 constructor.
The seven accepted predecessor gates and original source bytes remain separate.
This module checks metadata only; it never emits clauses or invokes a proof.
"""
import ast
import hashlib
import importlib.util
import json
from pathlib import Path
import stat

CONTEXT_SHA256 = "fa6c7334c25aa0f63a88f9a565d2210efe75edf4f89b0cf5398eb0850baa53c3"
CONTEXT_REVIEW_SHA256 = "056a8f8639d0f781de38060fa30ed14f96463120b0f544670181b2e17389abce"
PARENT_NAME = "actual196_direct36_strengthened_profile_41ada"
OLD_GATES = ("incoming_profile_gate", "anchored_successor_gate", "reachable_cutoff_gate",
             "inactive_tail_gate", "inactive_profile_gate", "reverse_profile_gate",
             "profile_strengthened_gate")
ORDER = "cutoff21-then-init-only-then-z-group-projection-then-rc-route-projection"
IMAGE_ORDER = "existing-strengthened-then-image-definitions-input-output-projections"
DRIVER = "dfa196_search/run_actual196_direct36_transition_image.py"
BINDING = "dfa196_search/direct36_transition_image_binding.unbound.json"
GUARD = "dfa196_search/profile_transition_image_gate.py"
IMAGE_PRIMARY = "44b6d22c63dbdd2927a424905b259b1364d675a5591f4e0144666e9e9c3fe8fe"
IMAGE_ACCEPTANCE = "5d140168598032ae791f80e3630aaf280f774e2aa62a733899a0a97f8aa8868a"
IMAGE_INTEGRATION = "ac0a4e5f14f5822cca771d065c83b12b0a8f608dac52f51436c0d914db6b99ef"
PINS = json.loads(r'''{
  "parent_manifest_sha256": "c201fd3de357eb70cc1ce1fd69bf346a40bcbf0008f92a92ce0205c0f7fcac44",
  "parent_prepare_sha256": "0859bd95cb2d80af266781b6ca992aad24f6dbdd070a79be4d84d26e68aef3f2",
  "parent_preparation_sha256": "91ae4f15791457b67568bb03db9d6d2810991adfe68d4796dcbef384b873a19b",
  "parent_source_review_sha256": "137d6416575c9f17963809b7cffb73cd0efcbbb82e53e975b244994e011bac01",
  "parent_support_sha256": "4f1652c97f39585d19c76eb18d39f9f14142ec820b38e08990a3bbb6b3190236",
  "parent_context_sha256": "1e25cad12e01964d508f978bf7e99212e86c80645ab45161f87a7e33c57d4103",
  "parent_terminal_sha256": "73b4b2d3394dc35c12d3cc95f821881a3178622016c1fb31cb94c009583145ce",
  "parent_terminal_review_sha256": "9a32b0ac09aec8a11c671b70d690a8480e8a978bf74938cc44145843bc468454",
  "core_manifest_sha256": "f7626dcd0d1ff515962463b9875bea7df5a62c46a158c53fbe1450347c4aadaa",
  "core_driver_sha256": "194187d1143b1986d6ae0e5cc5b0404509c8ce44948ab7cc735961f4f4efc23c",
  "core_binding_sha256": "9f7dda5180f8889783c7a145a0d770fe980eeeea3834d7e360035068aaa689d6",
  "core_enablement_sha256": "c9f40d47dba5c313f3a79913b38c1ac8bcedb3c4d118a76060d01a7faf123c47",
  "canonical_derivation_sha256": "ad347bb986ffc5bc397070ef8fbb632b63ea3d0eec4a6c79dbe44bee81b3eddb",
  "binding_remainder_sha256": "21c03624d81d36fce6598a0f6a4b878ae361af2f52ce09662c0dbcfd2897c859"
}''')
IMAGE_CONTROLS = json.loads(r'''{
  "actual_review_sha256": "c5f653288a2486712707d6a667ba3dfd56e7a932b6fac3a6532e497ac10cbfbb",
  "invocation_sha256": "cc7747bbe22436e36011a73bd7bccce7811902e4345f63cbad42eee0a36a4338",
  "plan_sha256": "75afd5fcaa22eed88c49bbfea55b87a9c12368267cdac64e9124fb39ee313750",
  "program_sha256": "9dd5b2c6282ecefd9727c7be69eed285f9f569e9e0cd9fb7ad1ed9a6d03f8af9",
  "receipt_sha256": "841504e9fb302dd8e602bea1c026bfcadec890dc02e6a6514a5f4470fed0832b"
}''')

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()

def equal(a, b, message):
    need(canonical(a) == canonical(b), message)

def digest_value(value):
    return type(value) is str and len(value) == 64 and all(c in "0123456789abcdef" for c in value)

def strict_json(raw):
    def pairs(rows):
        result = {}
        for key, value in rows:
            need(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    def constant(value):
        raise ValueError("Nonfinite JSON value: " + value)
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=constant)

def path(root, name):
    need(type(name) is str and name and "\\" not in name and "\x00" not in name, "Nonliteral path")
    relative = Path(name)
    need(not relative.is_absolute() and relative.as_posix() == name and
         all(part not in ("", ".", "..") for part in relative.parts), "Unsafe relative path")
    root = Path(root).resolve()
    target = root / relative
    for candidate in [target, *target.parents]:
        if candidate == root:
            break
        need(not candidate.is_symlink(), "Symlink in frozen input path")
    need(target.resolve().is_relative_to(root), "Input path leaves frozen root")
    return target

def raw(root, entry):
    need(type(entry) is dict and set(entry) == {"path", "bytes", "sha256"}, "Exact raw binding required")
    need(type(entry["bytes"]) is int and entry["bytes"] >= 0 and digest_value(entry["sha256"]),
         "Invalid raw byte/hash pin")
    target = path(root, entry["path"])
    need(target.is_file() and stat.S_ISREG(target.stat().st_mode) and
         target.stat().st_size == entry["bytes"], "Missing or different regular input")
    data = target.read_bytes()
    need(len(data) == entry["bytes"] and sha(data) == entry["sha256"], "Frozen input bytes differ")
    return data

def by_hash(root, name, expected):
    need(digest_value(expected), "Missing actual SHA-256")
    target = path(root, name)
    need(target.is_file() and target.stat().st_size <= 64 * 1024 * 1024, "Missing or oversized metadata")
    data = target.read_bytes()
    need(sha(data) == expected, "Exact metadata hash differs: " + name)
    return data


def parent_package(package):
    return Path(package).resolve().parent / PARENT_NAME

def parent_metadata(package):
    root = parent_package(package)
    body = by_hash(root, "operations_support.py", PINS["parent_support_sha256"])
    spec = importlib.util.spec_from_file_location("image_parent_operations_metadata", root / "operations_support.py")
    need(spec is not None and spec.loader is not None and body,
         "Exact accepted parent metadata module is required")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def parent_context(package):
    root = parent_package(package)
    return strict_json(by_hash(root, "operations_context.json", PINS["parent_context_sha256"]))

def context(package):
    need(digest_value(CONTEXT_SHA256) and digest_value(CONTEXT_REVIEW_SHA256),
         "Actual Image context and its independent review are required")
    data = strict_json(by_hash(package, "operations_context.json", CONTEXT_SHA256))
    need(data.get("schema") == "p196-transition-image-native-operations-context-v1" and
         data.get("status") == "BOUND_ACTUAL_IMAGE_PROOF_ORIGINAL_CONTROLS_AND_COPY" and
         data.get("native_dispatch_requires_original_preparation") is True and
         type(data.get("source_files")) is int and data["source_files"] == 414 and
         type(data.get("source_groups")) is int and data["source_groups"] == 55,
         "Actual Image source and separate proof scope must be frozen")
    equal(data.get("primary_sha256"), {"transition_image": IMAGE_PRIMARY},
          "Exact original Image primary is required")
    equal(data.get("image_controls"), IMAGE_CONTROLS, "Original Image controls changed")
    equal(data.get("inherited_separate_gate_names"), list(OLD_GATES), "Seven inherited gates changed")
    need(data.get("inherited_proofs_and_controls_unchanged") is True and
         data.get("inherited_binding_sha256") == "cf2a08644fef8fa275d2032b30cad348cb437c3458b7b3a6abf60a244d692377" and
         data.get("same_Joint_primary_sha256") == "8f2a95a6104d2bed95dc2b9fb6875b61d2eb43a8eb7cf0b5659ffa65481d25d5" and
         data.get("actual_native_counts") is None and data.get("actual_native_query_sha256") is None,
         "Original witness and unexecuted new native scope differ")
    need(type(data.get("enabled_sources")) is dict and
         set(data["enabled_sources"]) == {DRIVER, BINDING, GUARD}, "Exactly three enabled source roles")
    for name, entry in data["enabled_sources"].items():
        need(type(entry) is dict and set(entry) == {"path", "bytes", "sha256"} and
             entry["path"] == name and type(entry["bytes"]) is int and entry["bytes"] > 0 and
             digest_value(entry["sha256"]), "Incomplete enabled source identity")
    for key in ("gate_identity", "copy_readback", "integration_review", "runtime_manifest"):
        entry = data.get(key)
        need(type(entry) is dict and set(entry) == {"path", "bytes", "sha256"} and
             type(entry["bytes"]) is int and entry["bytes"] > 0 and digest_value(entry["sha256"]),
             "Missing genuine metadata identity: " + key)
    need(type(data.get("evidence_files")) is list and len(data["evidence_files"]) == 35,
         "All 34 payloads and the new evidence manifest are required")
    review = strict_json(by_hash(package, "operations_context_review.json", CONTEXT_REVIEW_SHA256))
    need(review.get("schema") == "p196-transition-image-native-operations-context-review-v1" and
         review.get("status") == "PASS_ACTUAL_TRANSITION_IMAGE_NATIVE_OPERATIONS_CONTEXT" and
         review.get("context_sha256") == CONTEXT_SHA256 and
         review.get("copy_readback_sha256") == data["copy_readback"]["sha256"] and
         review.get("gate_identity_sha256") == data["gate_identity"]["sha256"] and
         review.get("all_actual_Image_proofs_accepted") is True and
         review.get("original_controls_reused_without_repetition") is True and
         review.get("metadata_copy_readback_accepted") is True and
         review.get("source_only_review") is True,
         "Original actual-copy context requires independent acceptance")
    equal(review.get("primary_sha256"), data["primary_sha256"], "Independent primary map differs")
    for key in ("Lean_calls", "checker_calls", "control_calls", "solver_calls", "native_queries"):
        need(type(review.get(key)) is int and review[key] == 0, "Context review performed target work")
    return data

def check_identity(package, identity):
    # Retain the complete accepted strengthened metadata predicate unchanged.
    return parent_metadata(package).check_identity(parent_package(package), identity)

def check_image_identity(package, identity):
    ctx = context(package)
    original = strict_json(raw(package, ctx["gate_identity"]))
    equal(identity, original, "Image identity differs from the sole original metadata copy")
    need(identity.get("status") == "PASS_BOUND_PROFILE_TRANSITION_IMAGE" and
         type(identity.get("modules")) is int and identity["modules"] == 1 and
         type(identity.get("endpoints")) is int and identity["endpoints"] == 4 and
         identity.get("states") == 36 and identity.get("order") == IMAGE_ORDER and
         identity.get("accepted_import_modules") == 83 and identity.get("logical_module_union") == 84 and
         identity.get("primary_sha256") == IMAGE_PRIMARY and
         identity.get("full_protection_count") == 1988 and
         identity.get("source_payload_count") == 34 and identity.get("copied_file_count") == 40,
         "Incomplete separate actual Image 1/4 metadata identity")
    need(identity.get("same_original_DFA_Rc_G_Z_Y_last_raw_and_cutoff") is True and
         identity.get("shared_image_is_canonical_for_the_same_reset_DFA") is True and
         identity.get("both_image_definition_directions") is True and
         identity.get("necessary_projections_only") is True and
         identity.get("all_full_predecessor_theorems_retained") is True and
         identity.get("all_original_finish_rows_retained") is True and
         identity.get("empty_axiom_lists_allowed") is True, "Same-witness scope changed")
    for key in ("proof_calls_here", "control_calls_here", "adapter_calls_here",
                "solver_calls_here", "native_queries_here"):
        need(type(identity.get(key)) is int and identity[key] == 0, "Metadata identity performed target work")
    for key in ("full_predecessor_conjunction_encoded", "projection_converse_claimed",
                "cycle_elimination_claimed", "full_numeric_CNF_equivalence_claimed",
                "actual_native_emission_asserted"):
        need(identity.get(key) is False, "Unproved native semantic assertion")
    need(identity.get("actual_native_counts") is None and identity.get("actual_native_query_sha256") is None and
         identity.get("P196") == "UNRESOLVED", "A metadata copy cannot resolve the native query")
    equal(identity.get("observed_fixture_delta_N36"), {"clauses": 380412,
          "literal_occurrences": 831420, "new_variables": 684, "maximum_clause_length": 37},
          "Retained finite control delta differs")
    return identity

def verify_packet(package, prepare_path=None, *, parse_sources=True, verify_parent_program=True):
    ctx = context(package)
    package = Path(package).resolve()
    parent = parent_package(package)
    old_ops = parent_metadata(package)
    # Only the accepted metadata verifier is used. No parent materialize/main or guard is called.
    parent_manifest, parent_manifest_raw, _, parent_source = old_ops.verify_packet(
        parent, parse_sources=parse_sources, verify_parent_program=False)
    need(sha(parent_manifest_raw) == PINS["parent_manifest_sha256"], "Accepted parent manifest changed")
    prior_prepare = strict_json(by_hash(parent, "preparation_pass.json", PINS["parent_preparation_sha256"]))
    prior_review = strict_json(by_hash(parent, "source_review.json", PINS["parent_source_review_sha256"]))
    by_hash(parent, "prepare.py", PINS["parent_prepare_sha256"])
    need(prior_prepare.get("status") == "PASS_DIRECT36_STRENGTHENED_PROFILE_RUNTIME_PREPARATION" and
         prior_prepare.get("source_commit") == "718ed02aabae3ba28efc19759a00406b4e80089e" and
         prior_prepare.get("manifest_sha256") == PINS["parent_manifest_sha256"] and
         prior_review.get("status") == "PASS_DIRECT36_STRENGTHENED_PROFILE_CONSTRUCTION_SOURCE_REVIEW",
         "Exact completed strengthened preparation and source review are required")
    equal(prior_prepare["source_sha256"], parent_manifest["files"], "Original preparation inventory changed")
    manifest_raw = path(package, "manifest.json").read_bytes()
    manifest = strict_json(manifest_raw)
    need(manifest.get("schema") == "p196-transition-image-direct36-v1" and
         manifest.get("status") == "SOURCE_READY_FOR_RUNTIME_PREPARATION" and
         manifest.get("parent_source_commit") == "0db06babace4d47bbd9e9d738deb4b1d14d9879e",
         "Wrong new Image constructor lineage")
    metadata_fields = {"schema", "files", "source_groups", "operations_context_sha256",
        "prepare_source_sha256", "parent_source_commit", "source_derivation_sha256",
        "predecessor_readback_sha256", "structural_predecessor_readback_git_blob"}
    for key, expected in parent_manifest.items():
        if key not in metadata_fields:
            equal(manifest.get(key), expected, "Inherited original constraint/proof metadata changed: " + key)
    need(manifest.get("transition_image_copy_readback_sha256") == ctx["copy_readback"]["sha256"] and
         manifest.get("operations_context_sha256") == CONTEXT_SHA256 and
         manifest.get("operations_context_review_sha256") == CONTEXT_REVIEW_SHA256 and
         manifest.get("transition_image_lean_status") == "FULL_PASS_1_SOURCE_4_ENDPOINTS" and
         manifest.get("transition_image_order") == IMAGE_ORDER and
         manifest.get("source_groups") == 55,
         "Image metadata context is incomplete")
    if prepare_path is not None:
        need(manifest.get("prepare_source_sha256") == sha(Path(prepare_path).read_bytes()), "Preparation source differs")
    core = strict_json(by_hash(package, "operations_references/core_source_manifest.json", PINS["core_manifest_sha256"]))
    core_binding_raw = by_hash(package, "operations_references/core_binding.json", PINS["core_binding_sha256"])
    core_driver = by_hash(package, "operations_references/core_driver.py.txt", PINS["core_driver_sha256"])
    enablement = strict_json(by_hash(package, "operations_references/constructor_enablement.json", PINS["core_enablement_sha256"]))
    by_hash(package, "source_derivation.json", PINS["canonical_derivation_sha256"])
    need(manifest.get("source_derivation_sha256") == PINS["canonical_derivation_sha256"],
         "Original actual metadata binding derivation changed")
    predecessor = strict_json(by_hash(package, "predecessor_readback.json", PINS["parent_terminal_sha256"]))
    predecessor_review = strict_json(by_hash(package, "predecessor_actual_review.json", PINS["parent_terminal_review_sha256"]))
    need(manifest.get("predecessor_readback_sha256") == PINS["parent_terminal_sha256"] and
         predecessor.get("status") == "PASS_ORIGINAL_ARTIFACT_AND_COMPLETE_QUERY_RECORDS" and
         predecessor.get("run_id") == 51803257892 and predecessor.get("run_attempt") == 1 and
         predecessor.get("source_commit") == "0db06babace4d47bbd9e9d738deb4b1d14d9879e" and
         predecessor.get("outcome") == "UNKNOWN" and
         predecessor.get("candidate_ready_for_existing_intake") is False and
         predecessor.get("duplicate_native_query_forbidden") is True and
         predecessor["query"]["query_sha256"] == "4fc8a20cfb16b3a7b3fc5d170b68ee5288c2ae4403d64d10841369fbc0aaf379" and
         predecessor_review.get("status") == "PASS_ORIGINAL_COMPLETE_QUERY_INTAKE_UNKNOWN_NO_VALIDATED_CANDIDATE" and
         predecessor_review.get("actual_terminal_readback_sha256") == PINS["parent_terminal_sha256"],
         "The completed original query is historical and must never be repeated")
    expected = {r["path"]: {k:r[k] for k in ("path", "bytes", "sha256")} for r in core["files"]}
    need(len(expected) == len(core["files"]) == 388 and core.get("source_groups") == 55 and
         core.get("inherited_sources_unchanged") == 374, "Canonical Image source set differs")
    expected.update(ctx["enabled_sources"])
    for entry in ctx["evidence_files"]:
        need(type(entry) is dict and set(entry) == {"path", "bytes", "sha256"} and
             entry["path"].startswith("dfa196_search/profile_transition_image_proof/"),
             "Out-of-scope Image evidence path")
        if entry["path"] in expected:
            equal(expected[entry["path"]], entry, "Overlapping original evidence changed")
        expected[entry["path"]] = entry
    rows = manifest.get("files")
    need(type(rows) is list and len(rows) == len(expected) == ctx["source_files"] == 414 and
         len({r["path"] for r in rows}) == len(rows), "Exact complete source/evidence inventory required")
    equal({r["path"]:r for r in rows}, expected, "Undeclared source or evidence change")
    actual = {r["path"]:raw(package / "source", r) for r in rows}
    if parse_sources:
        for name, data in actual.items():
            if name.endswith(".py"):
                ast.parse(data, filename=name)
    need(len(parent_source) == 374, "Complete strengthened predecessor source scope required")
    for name, data in parent_source.items():
        need(actual.get(name) == data, "Inherited exact bytes changed: " + name)
    binding = strict_json(actual[BINDING])
    old_binding = strict_json(core_binding_raw)
    fields = enablement["future_binding_allowed_fields"]
    need(fields == ["status", "actual_Lean_verification", "actual_image_evidence",
                    "accepted_image_runtime_guard", "final_native_execution_review"], "Binding field scope changed")
    without = {k:v for k,v in binding.items() if k not in fields}
    old_without = {k:v for k,v in old_binding.items() if k not in fields}
    equal(without, old_without, "Only the five reviewed Image binding fields may change")
    need(sha(canonical(without)) == PINS["binding_remainder_sha256"] and
         binding.get("status") == "BOUND_ACTUAL_IMAGE_ONE_MODULE_FOUR_ENDPOINTS" and
         binding.get("final_native_execution_review") is None,
         "Actual Image binding or independent outer execution boundary differs")
    pin = binding["accepted_image_runtime_guard"]
    need(pin.get("status") == "FULL_KERNEL_PASS" and pin.get("runtime_accepted") is True and
         type(pin.get("module_count")) is int and pin["module_count"] == 1 and
         type(pin.get("endpoint_count")) is int and pin["endpoint_count"] == 4, "Only actual Image1/4 enables preparation")
    equal(pin.get("guard"), ctx["enabled_sources"][GUARD], "Guard pin differs")
    equal(pin.get("evidence_manifest"), ctx["runtime_manifest"], "Complete Image runtime manifest differs")
    recovered = actual[DRIVER]
    edits = enablement["future_driver_edits"]
    need(len(edits) == 2, "Exactly two original driver digest bindings are allowed")
    for delta in reversed(edits):
        before = delta["old_sha256"].encode()
        after = ctx["enabled_sources"][delta["path"]]["sha256"].encode()
        need(recovered.count(after) == 1 and recovered.count(before) == 0,
             "Ambiguous enabled-driver digest binding")
        recovered = recovered.replace(after, before, 1)
    need(recovered == core_driver, "Enabled driver does not invert to the exact reviewed original")
    identity = strict_json(raw(package, ctx["gate_identity"]))
    check_image_identity(package, identity)
    need(identity["bound_constructor_driver_sha256"] == sha(actual[DRIVER]) and
         identity["bound_constructor_binding_sha256"] == sha(actual[BINDING]) and
         identity["guard_sha256"] == sha(actual[GUARD]) and
         identity["manifest_sha256"] == ctx["runtime_manifest"]["sha256"],
         "Original Image copy identity differs from enabled source bytes")
    readback = strict_json(raw(package, ctx["copy_readback"]))
    need(readback.get("schema") == "p196-transition-image-actual-copy-readback-v1" and
         readback.get("status") == "PASS_ACTUAL_PROFILE_TRANSITION_IMAGE_COPY_READBACK" and
         readback.get("all_bound_bytes_equal") is True and
         type(readback.get("metadata_guard_copy_invocations")) is int and
         readback["metadata_guard_copy_invocations"] == 1 and
         readback.get("original_seven_gates_and_source_union_unchanged") is True and
         len(readback.get("copied_files", [])) == 40, "The sole original metadata copy/readback is required")
    equal(readback.get("identity"), identity, "Original metadata copy identity differs")
    equal(readback.get("source_files"), rows, "Original metadata copy source inventory differs")
    for key in ("compile_calls", "checker_calls", "proof_replays", "control_calls",
                "adapter_calls", "solver_calls", "native_queries"):
        need(type(readback.get(key)) is int and readback[key] == 0, "Copy gate performed target work")
    integration_raw = raw(package, ctx["integration_review"])
    need(sha(integration_raw) == IMAGE_INTEGRATION, "Exact independent same-Joint integration differs")
    integration = strict_json(integration_raw)
    need(integration.get("status") == "PASS_PROFILE_TRANSITION_IMAGE_NATIVE_INTEGRATION_REVIEW" and
         integration.get("image_primary_sha256") == IMAGE_PRIMARY and
         integration.get("image_actual_acceptance_sha256") == IMAGE_ACCEPTANCE and
         integration.get("same_JointRows_witness") is True and
         integration.get("inherited_seven_gates_and_source_union_unchanged") is True,
         "Actual independent same-witness integration review is required")
    equal(manifest.get("transition_image_gate_identity"), identity, "Manifest Image identity differs")
    return manifest, manifest_raw, parent_source, actual

def check_preparation_identity(package, receipt):
    ctx = context(package)
    prior = parent_context(package)
    check_identity(package, receipt["profile_strengthened_gate"])
    check_image_identity(package, receipt["transition_image_gate"])
    need(receipt.get("operations_context_sha256") == CONTEXT_SHA256 and
         receipt.get("source_groups") == 55 and
         receipt.get("profile_strengthened_order") == ORDER and
         receipt.get("profile_strengthened_lean_status") == "FULL_PASS_5_SOURCE_29_ENDPOINTS" and
         receipt.get("profile_strengthened_copy_readback_sha256") == prior["copy_readback"]["sha256"] and
         receipt.get("transition_image_order") == IMAGE_ORDER and
         receipt.get("transition_image_lean_status") == "FULL_PASS_1_SOURCE_4_ENDPOINTS" and
         receipt.get("transition_image_copy_readback_sha256") == ctx["copy_readback"]["sha256"],
         "Preparation did not check both exact independent runtime boundaries")
    return ctx
