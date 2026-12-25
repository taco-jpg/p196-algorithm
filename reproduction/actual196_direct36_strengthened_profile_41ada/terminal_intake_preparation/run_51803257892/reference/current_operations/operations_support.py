"""Exact metadata boundary for one future strengthened original36 constructor.
This template refuses until its context is replaced by separately reviewed actual
proof/control/copy evidence. It never emits clauses or invokes a proof or solver.
"""
import ast
import hashlib
import importlib.util
import json
from pathlib import Path
import stat

CONTEXT_SHA256 = "1e25cad12e01964d508f978bf7e99212e86c80645ab45161f87a7e33c57d4103"
PARENT_NAME = "actual196_direct36_reverse_profile_41ada"
OLD_GATES = ("incoming_profile_gate", "anchored_successor_gate", "reachable_cutoff_gate",
             "inactive_tail_gate", "inactive_profile_gate", "reverse_profile_gate")
ORDER = "cutoff21-then-init-only-then-z-group-projection-then-rc-route-projection"
DRIVER = "dfa196_search/run_actual196_direct36_strengthened_profile.py"
BINDING = "dfa196_search/direct36_strengthened_profile_binding.json"
GUARD = "dfa196_search/profile_strengthened_gate.py"
PINS = json.loads(r'''{
  "parent_manifest_sha256": "738859fa3e5fe4e9c15b77d6d3ab8f5f7bda97c56ede829b83d29a6cbc507241",
  "parent_prepare_sha256": "4b159565cc6b53cc7430d8efa97a648fb42ca4e0cc9c2ff59bc5449ea2a26808",
  "parent_preparation_sha256": "7e5960f7a5ca5ff977ad2bb1cc4f375ed529912f4a3b4503703c1e2f6a0f14ed",
  "parent_source_review_sha256": "97a633a21de0c97e12f10c959a1791387959433b1542dcab7aa5e2f1c523f4ca",
  "parent_terminal_sha256": "be92c3f1bac8df9e69d912e3c0a0b241425bb113826aa961c30058da998a45e1",
  "core_manifest_sha256": "d0bf33c11b33642a9bfab877e27bad775e29c832be00e1a55c35878771bfe460",
  "core_driver_sha256": "efe85480705c831eccf8c546c74fd8da58dcb97d09c85ff1d29df86a8fa5b992",
  "core_binding_sha256": "7b0722f03eb47895cd8aea0bcf82a5bb8a4658a8795fac25414669e4840fb3a9",
  "core_enablement_sha256": "1a2bb97df8c188ff96e44256a94322c7ed5782745f16305a5b54d4b7c22ad7a9",
  "binding_remainder_sha256": "1834fd90fa4d391bd9ba3a83db6a3734dff305bf8ddaac991d1d6671e04f3d44",
  "canonical_derivation_sha256": "3918fe3df0159f9001ee696dd5c907e988ec9830e1d1a2800c8e701cd78d89b3"
}''')
INHERITED_MANIFEST = json.loads(r'''{
  "status": "SOURCE_READY_FOR_RUNTIME_PREPARATION",
  "states": 36,
  "parent_states": 36,
  "required_workspace_root": "/workspace/scratch/41adaf5a294f",
  "retained_completed_refinements": 6805,
  "full_original_closure_condition": true,
  "closure_representation": "shared-native-incoming-profile-source-sets-before-output",
  "closure_clauses": 15247441,
  "global_safety_clauses": 97633,
  "four_case_constraints": false,
  "native_proof_capture_changed": false,
  "lean_equivalence_status": "CANONICAL_PASS_9_SOURCE_62_ENDPOINTS",
  "inherited_semantic_audit": {
    "run_id": 51621386073,
    "job_id": 159557820350,
    "comparisons": 596,
    "positive": 34,
    "negative": 562,
    "constructor_queries": 0
  },
  "constructor_queries": 0,
  "controls_repeated": false,
  "resources_proposed": {
    "memory_mib": 6144,
    "total_seconds": 1800,
    "solve_seconds": 1500,
    "storage_reserve_mib": 512
  },
  "proof_pin_sha256": "2d29824216af8a8b13b9bee7176493d33464cc6fea4a21478ca913f66d513c78",
  "anchored_successor_order": true,
  "anchored_order_lean_status": "FULL_PASS_4_SOURCE_16_ENDPOINTS",
  "anchored_clauses": 23956,
  "anchored_new_variables": 6096,
  "anchored_proof_pin_sha256": "94c17cfbf2d6599fa8f23de37ef869e2ab46f721cdab18bc72f387e81eafec16",
  "reachable_cutoff_order": true,
  "reachable_cutoff_lean_status": "FULL_PASS_4_SOURCE_10_ENDPOINTS",
  "reachable_clauses": 12951,
  "reachable_new_variables": 16,
  "reachable_literals": 2460166,
  "reachable_maximum_clause_length": 685,
  "reachable_proof_pin_sha256": "d6af506471cc7aade13e7329c38b4c88cf4b5111b55df6fa4f5f22aaa9455319",
  "reachable_proof_readback_sha256": "979f52035272c34d4d5df83f1c1e6a80a7387132b30040f5ad3c632c00e7de1d",
  "new_adapter_controls": {
    "path": "new_adapter_controls/result.json",
    "sha256": "3070ba821e8ebe86724d3ac2ee9748eb40e4ec6a44be5f4bb41109059e5890d9",
    "source_review_path": "new_adapter_controls/independent_controls_review.json",
    "source_review_sha256": "a5803fb05cf1c4371c35e601654e8d1d1729ecac9e919a9880a3049d6a508719",
    "program_sha256": "6c70c59ea33223307ad511390622a5a3ac1827d33f0b69dbb4e93897081bd10d",
    "executed_once_by_root": true,
    "repeated_here": false
  },
  "structural_predecessor_is_not_sample_probe_lineage": true,
  "inactive_tail_order": true,
  "inactive_tail_lean_status": "FULL_PASS_2_SOURCE_19_ENDPOINTS",
  "inactive_tail_clauses": 480,
  "inactive_tail_new_variables": 0,
  "inactive_tail_literals": 960,
  "inactive_tail_maximum_clause_length": 2,
  "cutoff_interval": [
    20,
    36
  ],
  "cutoff_fixed_in_advance": false,
  "inactive_tail_proof_pin_sha256": "e8b92694b74b3c6c19f2305ae8288c6b2461ea77437a357703d4f2f5a0776ac9",
  "inactive_tail_proof_readback_sha256": "bbbb60662a669161e786c53026a8520612f584ff670d714b8d235be6881ef6d7",
  "inactive_tail_adapter_controls": {
    "path": "inactive_tail_controls/result.json",
    "sha256": "ca5738384612861ff0c0068ff9a28c3597adaa8513c4aa1717d764629f150739",
    "program_path": "inactive_tail_controls/check_new_adapter.py",
    "program_sha256": "59221fc57ca1ec7e3ee1dfe6e77d79fbe5f08ed72fc7208f2ec35c7547d94860",
    "source_review_path": "reviews/inactive_tail_adapter.json",
    "source_review_sha256": "dfd0f4b03beabe1114b60302ffb5e380a15e1ab79f62bbab019883941afa331e",
    "executed_once_by_root": true,
    "repeated_here": false
  },
  "inactive_profile_order": true,
  "inactive_collector_order": true,
  "inactive_profile_lean_status": "FULL_PASS_1_SOURCE_9_ENDPOINTS",
  "inactive_profile_clauses": 30736,
  "inactive_profile_new_variables": 0,
  "inactive_profile_literals": 61472,
  "inactive_profile_maximum_clause_length": 2,
  "inactive_collector_clauses": 361552,
  "inactive_collector_new_variables": 0,
  "inactive_collector_literals": 723104,
  "inactive_collector_maximum_clause_length": 2,
  "profile_support_added_clauses": 392288,
  "profile_support_added_variables": 0,
  "inactive_profile_proof_pin_sha256": "63245a3e353e15f3d577d5f31e0f7326ff1c5ee85df45f90ede9104b144491ee",
  "inactive_profile_proof_readback_sha256": "7179d9bd8abea5549a389a1ebc59aa288182cbc7234a4f91c1da6b79318d85b1",
  "inactive_profile_controls_sha256": "756d1424cd702907c983ec66b670498c33d006efeab2cef6f08ae0b046dd29bd",
  "inactive_profile_adapter_controls": {
    "path": "inactive_profile_controls/result.json",
    "sha256": "756d1424cd702907c983ec66b670498c33d006efeab2cef6f08ae0b046dd29bd",
    "program_path": "inactive_profile_controls/run_new_guard_controls.py",
    "program_sha256": "4381fb66541ff8ef0dbc083c811195b29855e521395461edef1f51b7da7f87a6",
    "source_review_path": "reviews/inactive_profile_controls.json",
    "source_review_sha256": "2cb6ab6034d718fa987ad050d5e50f3cd769966f5f8c9383bad319a6d97b14d8",
    "completed_once_before_packet": true,
    "repeated_here": false
  },
  "reverse_profile_order": true,
  "reverse_profile_lean_status": "FULL_PASS_1_SOURCE_4_ENDPOINTS",
  "reverse_profile_clauses": 90720,
  "reverse_profile_new_variables": 0,
  "reverse_profile_literals": 524880,
  "reverse_profile_maximum_clause_length": 12,
  "reverse_profile_proof_pin_sha256": "0b235c24b63305b138fd30fc170aadbb025ed15833de75e8ac4ce278dbec44b6",
  "reverse_profile_proof_readback_sha256": "06fbd36f55f782a12dd93ec26da2ea8229d899c6acaf61909874e313a48a5e71",
  "reverse_profile_controls_sha256": "3e813281a9c4641bf0259577ade01d0debba7324a797fc79a043437ba8399cd4",
  "reverse_profile_adapter_controls": {
    "path": "reverse_profile_controls/result.json",
    "sha256": "3e813281a9c4641bf0259577ade01d0debba7324a797fc79a043437ba8399cd4",
    "program_path": "reverse_profile_controls/run_reverse_collector_controls.py",
    "program_sha256": "112094a30b3c927d9788d920ed8fa997af68dd174b09734a6563b7d5a20e7c40",
    "source_review_path": "reviews/reverse_profile_controls.json",
    "source_review_sha256": "6da8cc4ea0252121c49f3f7c80000ef679f34d552bdb161c5d636d4c5a973ee2",
    "completed_once_before_packet": true,
    "repeated_here": false
  }
}''')
KNOWN_PRIMARIES = {
    "cutoff21": "e83d49aa4d81b2098158679ea6f1fccd9c2f45935f285f3f0be546a409dadb55",
    "rc_least_witness": "916736737e1093a83f87ee42dbfc087edd94b6ebfad7f8a9cb4d7c642a802b1e",
    "output_support": "c5185247d4db3ba334813e467a10947579a0f808df497db7124ac64b87f17bd9",
    "rc_route_projection": "d191955b87078de8d2d337fb11535477dad7863a43e329ed26dfd5f6aaee61ba",
}
UNIT_RECEIPT_SHA = "354d6be23fa7caf57339520e5176b98ae5686cb91de73668ac315d356c82f434"
SHARED_RECEIPT_SHA = "717147606bd1518a596159458fdcd1c8e7d48f15ddb48ff3f7633f61fb885ea4"
SHARED_REPORT_SHA = "936b8101655f2a82542ac3250623ec46a661a058ecf41f9c41bfe83ae2a3b9f8"
SHARED_REVIEW_SHA = "5d6dce81a31f3b17e6aa41af329d811d7b838c82e0b773032341a87ef5e18260"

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

def context(package):
    # No context read, payload import or write is permitted by this inert template.
    need(digest_value(CONTEXT_SHA256), "UNBOUND: actual strengthened operations context is absent")
    data = strict_json(by_hash(package, "operations_context.json", CONTEXT_SHA256))
    need(type(data) is dict and data.get("schema") == "p196-strengthened-native-operations-context-v1" and
         data.get("status") == "BOUND_ACTUAL_FIVE_PROOFS_CONTROLS_AND_COPY" and
         data.get("native_dispatch_requires_original_preparation") is True,
         "Only the independently populated actual context is allowed")
    need(type(data.get("source_files")) is int and data["source_files"] >= 268 and
         type(data.get("source_groups")) is int and data["source_groups"] == 50,
         "Actual source inventory/count must be frozen")
    primaries = data.get("primary_sha256")
    need(type(primaries) is dict and set(primaries) == {*KNOWN_PRIMARIES, "joint_witness"},
         "Exactly five actual proof groups required")
    for key, expected in KNOWN_PRIMARIES.items():
        need(primaries[key] == expected, "Accepted proof changed: " + key)
    need(digest_value(primaries["joint_witness"]), "UNBOUND: genuine Joint1/1 acceptance is absent")
    equal(data.get("controls"), {"unit_receipt_sha256": UNIT_RECEIPT_SHA,
          "shared_receipt_sha256": SHARED_RECEIPT_SHA, "shared_invocation_sha256": SHARED_REPORT_SHA,
          "shared_actual_review_sha256": SHARED_REVIEW_SHA}, "Original controls cannot be repeated or substituted")
    need(type(data.get("evidence_files")) is list and data["evidence_files"], "Complete actual evidence inventory required")
    need(type(data.get("enabled_sources")) is dict and set(data["enabled_sources"]) == {DRIVER, BINDING, GUARD},
         "Only the exact three enabled source identities are supplied externally")
    for name, entry in data["enabled_sources"].items():
        need(type(entry) is dict and entry.get("path") == name and
             type(entry.get("bytes")) is int and entry["bytes"] > 0 and
             digest_value(entry.get("sha256")), "UNBOUND enabled source")
    for key in ("gate_identity", "copy_readback", "integration_review", "runtime_manifest"):
        entry = data.get(key)
        need(type(entry) is dict and type(entry.get("bytes")) is int and entry["bytes"] > 0 and
             digest_value(entry.get("sha256")), "UNBOUND genuine metadata: " + key)
    return data

def check_identity(package, identity):
    ctx = context(package)
    original = strict_json(raw(package, ctx["gate_identity"]))
    equal(identity, original, "Actual metadata identity differs from independently copied gate")
    need(identity.get("status") == "PASS_BOUND_PROFILE_STRENGTHENED_FOUR_FAMILIES" and
         type(identity.get("modules")) is int and identity["modules"] == 5 and
         type(identity.get("endpoints")) is int and identity["endpoints"] == 29 and
         type(identity.get("logical_module_union")) is int and identity["logical_module_union"] == 83 and
         identity.get("order") == ORDER and identity.get("same_original_DFA_Rc_Z_Y_raw_and_cutoff") is True,
         "Incomplete same-witness five-proof metadata gate")
    equal(identity.get("primary_sha256"), ctx["primary_sha256"], "The five original primary identities differ")
    need(identity.get("controls", {}).get("unit_receipt_sha256") == UNIT_RECEIPT_SHA and
         identity["controls"].get("shared_receipt_sha256") == SHARED_RECEIPT_SHA and
         identity["controls"].get("shared_invocation_sha256") == SHARED_REPORT_SHA and
         identity["controls"].get("shared_actual_review_sha256") == SHARED_REVIEW_SHA,
         "Actual original control identities differ")
    for key in ("proof_calls_here", "control_calls_here", "solver_calls_here", "native_queries_here"):
        need(type(identity.get(key)) is int and identity[key] == 0, "Metadata gate performed target work")
    for key in ("transition_conjunct_encoded", "projection_converse_claimed", "cycle_elimination_claimed",
                "full_numeric_CNF_equivalence_claimed", "actual_native_emission_asserted"):
        need(identity.get(key) is False, "Unproved semantic assertion")
    need(identity.get("P196") == "UNRESOLVED", "A metadata gate cannot resolve P196")
    equal(identity.get("predicted_accounting"), {
        "status": "PREDICTED_UNTIL_ORIGINAL_NATIVE_EMISSION", "states": 36,
        "added_clauses": 356400, "added_variables": 0, "added_literal_occurrences": 14819760,
        "maximum_added_clause_length": 361, "parent_clauses": 25080963, "parent_variables": 638502,
        "predicted_total_clauses": 25437363, "predicted_total_variables": 638502},
        "Predicted counts or their un-emitted status changed")
    return identity

def verify_packet(package, prepare_path=None, *, parse_sources=True, verify_parent_program=True):
    ctx = context(package)
    package = Path(package).resolve()
    parent = package.parent / PARENT_NAME
    parent_manifest_raw = by_hash(parent, "manifest.json", PINS["parent_manifest_sha256"])
    parent_manifest = strict_json(parent_manifest_raw)
    prior_prepare = strict_json(by_hash(parent, "preparation_pass.json", PINS["parent_preparation_sha256"]))
    prior_review = strict_json(by_hash(parent, "source_review.json", PINS["parent_source_review_sha256"]))
    need(prior_prepare["status"] == "PASS_DIRECT36_REVERSE_PROFILE_RUNTIME_PREPARATION" and
         prior_prepare["manifest_sha256"] == PINS["parent_manifest_sha256"] and
         prior_review["status"] == "PASS_DIRECT36_REVERSE_PROFILE_CONSTRUCTION_SOURCE_REVIEW",
         "Accepted repaired predecessor metadata changed")
    equal(prior_prepare["source_sha256"], parent_manifest["files"], "Original preparation inventory changed")
    by_hash(parent, "prepare.py", PINS["parent_prepare_sha256"])
    # Reuse the old verifier only for immutable metadata; its materialize/main are not called.
    if verify_parent_program:
        spec = importlib.util.spec_from_file_location("strengthened_parent_metadata_verifier", parent / "prepare.py")
        previous = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(previous)
        _, _, _, parent_source = previous.verify_packet(parent)
    else:
        # The original-artifact reader executes no package verifier or imported encoder.
        parent_source = {row["path"]:raw(parent / "source", row) for row in parent_manifest["files"]}
    manifest_raw = path(package, "manifest.json").read_bytes()
    manifest = strict_json(manifest_raw)
    need(manifest.get("schema") == "p196-strengthened-profile-direct36-v1" and
         manifest.get("status") == "SOURCE_READY_FOR_RUNTIME_PREPARATION" and
         manifest.get("parent_source_commit") == "a08225c244dd9fc49b659279eb3f92873193b9e8",
         "Wrong distinct strengthened constructor")
    for key, expected in INHERITED_MANIFEST.items():
        equal(manifest.get(key), expected, "Inherited original constraint/proof metadata changed: " + key)
    need(manifest.get("profile_strengthened_copy_readback_sha256") == ctx["copy_readback"]["sha256"],
         "Manifest must bind the actual unchanged metadata-copy readback")
    need(manifest.get("operations_context_sha256") == CONTEXT_SHA256 and
         manifest.get("profile_strengthened_lean_status") == "FULL_PASS_5_SOURCE_29_ENDPOINTS" and
         manifest.get("source_groups") == 50, "Unbound or incomplete strengthened scope")
    if prepare_path is not None:
        need(manifest.get("prepare_source_sha256") == sha(Path(prepare_path).read_bytes()), "Preparation source differs")
    core = strict_json(by_hash(package, "operations_references/core_source_manifest.json", PINS["core_manifest_sha256"]))
    core_binding_raw = by_hash(package, "operations_references/core_binding.json", PINS["core_binding_sha256"])
    core_driver = by_hash(package, "operations_references/core_driver.py.txt", PINS["core_driver_sha256"])
    enablement = strict_json(by_hash(package, "operations_references/constructor_enablement.json", PINS["core_enablement_sha256"]))
    by_hash(package, "source_derivation.json", PINS["canonical_derivation_sha256"])
    need(manifest.get("source_derivation_sha256") == PINS["canonical_derivation_sha256"],
         "Canonical 13/4/1 derivation must be preserved unchanged")
    predecessor = strict_json(by_hash(package, "predecessor_readback.json", PINS["parent_terminal_sha256"]))
    need(manifest.get("predecessor_readback_sha256") == PINS["parent_terminal_sha256"] and
         predecessor.get("status") == "PASS_ORIGINAL_ARTIFACT_AND_COMPLETE_QUERY_RECORDS" and
         predecessor.get("run_id") == 51732831376 and predecessor.get("run_attempt") == 1 and
         predecessor.get("source_commit") == "a08225c244dd9fc49b659279eb3f92873193b9e8" and
         predecessor.get("outcome") == "UNKNOWN" and predecessor.get("candidate_ready_for_existing_intake") is False and
         predecessor.get("duplicate_native_query_forbidden") is True and
         predecessor["query"]["query_sha256"] == "3bd531ec38cc7579ecff186399ff1edb65d8f19d6110b44e09b7a31ebfc2aeee",
         "Preserve the completed original query without resume or repetition")
    expected = {r["path"]: {k:r[k] for k in ("path", "bytes", "sha256")} for r in core["files"]}
    need(len(expected) == 268 and len(core["files"]) == 268, "Canonical source set differs")
    expected.update(ctx["enabled_sources"])
    for entry in ctx["evidence_files"]:
        need(type(entry) is dict and set(entry) == {"path", "bytes", "sha256"} and
             entry["path"].startswith("dfa196_search/profile_strengthened_proof/") and
             entry["path"] not in expected, "Conflicting or out-of-scope new evidence path")
        expected[entry["path"]] = entry
    rows = manifest.get("files")
    need(type(rows) is list and len(rows) == len(expected) == ctx["source_files"] and
         len({r["path"] for r in rows}) == len(rows), "Exact complete source/evidence inventory required")
    equal({r["path"]:r for r in rows}, expected, "Undeclared source or evidence change")
    actual = {r["path"]:raw(package / "source", r) for r in rows}
    if parse_sources:
        for name, data in actual.items():
            if name.endswith(".py"):
                ast.parse(data, filename=name)
    replaced = {"dfa196_search/" + name for name in
                ("run_actual196_direct36_reverse_profile.py", "direct36_reverse_profile_binding.json",
                 "prefix_exclusion_direct36_reverse_profile.py", "direct36_reverse_profile_records.py")}
    for name, data in parent_source.items():
        if name not in replaced:
            need(actual.get(name) == data, "Inherited exact bytes changed: " + name)
    binding = strict_json(actual[BINDING])
    old_binding = strict_json(core_binding_raw)
    without = dict(binding); without.pop("profile_strengthened_gate")
    old_without = dict(old_binding); old_without.pop("profile_strengthened_gate")
    equal(without, old_without, "Only the new proof pin may change in the original binding")
    need(sha(canonical(without)) == PINS["binding_remainder_sha256"], "Canonical binding remainder differs")
    pin = binding["profile_strengthened_gate"]
    need(pin.get("status") == "FULL_KERNEL_PASS" and pin.get("runtime_accepted") is True and
         type(pin.get("module_count")) is int and pin["module_count"] == 5 and
         type(pin.get("endpoint_count")) is int and pin["endpoint_count"] == 29,
         "Only the actual five-module pin enables preparation")
    equal(pin.get("guard"), ctx["enabled_sources"][GUARD], "Guard pin differs")
    equal(pin.get("evidence_manifest"), ctx["runtime_manifest"], "Complete runtime evidence manifest differs")
    need(actual[GUARD] and sha(actual[GUARD]) != "b2574665749b31ec02996c939cf4f27957a778f359d28385f42d403b16b9dff6",
         "Unconditional placeholder guard is still installed")
    recovered = actual[DRIVER]
    replacements = {"__BOUND_GUARD_SHA256__":sha(actual[GUARD]), "__BOUND_BINDING_SHA256__":sha(actual[BINDING])}
    need(len(enablement["allowed_driver_edits"]) == 3, "Exactly three reviewed enablement substitutions")
    for delta in reversed(enablement["allowed_driver_edits"]):
        after = delta.get("after", delta.get("after_template"))
        for old, new in replacements.items():
            after = after.replace(old, new)
        before = delta["before"].encode(); after = after.encode()
        need(delta["occurrences"] == 1 and recovered.count(after) == 1 and recovered.count(before) == 0,
             "Ambiguous or extra enabled-driver edit")
        recovered = recovered.replace(after, before, 1)
    need(recovered == core_driver, "Bound driver does not invert to the reviewed exact canonical body")
    identity = strict_json(raw(package, ctx["gate_identity"]))
    check_identity(package, identity)
    need(identity["bound_constructor_driver_sha256"] == sha(actual[DRIVER]) and
         identity["bound_constructor_binding_sha256"] == sha(actual[BINDING]) and
         identity["guard_sha256"] == sha(actual[GUARD]) and
         identity["manifest_sha256"] == ctx["runtime_manifest"]["sha256"],
         "Actual copy identity is not bound to enabled source bytes")
    readback = strict_json(raw(package, ctx["copy_readback"]))
    need(readback.get("schema") == "p196-strengthened-actual-copy-readback-v1" and
         readback.get("status") == "PASS_ACTUAL_PROFILE_STRENGTHENED_COPY_READBACK" and
         readback.get("all_bound_bytes_equal") is True, "Genuine metadata-only copy/readback is required")
    equal(readback.get("identity"), identity, "Original metadata copy identity differs")
    for key in ("compile_calls", "checker_calls", "proof_replays", "control_calls", "adapter_calls",
                "solver_calls", "native_queries"):
        need(type(readback.get(key)) is int and readback[key] == 0, "Copy gate performed target work")
    integration = strict_json(raw(package, ctx["integration_review"]))
    need(integration.get("status") == "PASS_PROFILE_STRENGTHENED_CONSTRUCTOR_INTEGRATION_REVIEW" and
         integration.get("same_joint_witness_required") is True and
         integration.get("inherited_six_gates_unchanged") is True,
         "Actual independent same-witness integration review is required")
    equal(integration.get("primary_sha256"), ctx["primary_sha256"], "Integration review primaries differ")
    equal(manifest.get("strengthened_gate_identity"), identity, "Manifest gate identity differs")
    return manifest, manifest_raw, parent_source, actual

def check_preparation_identity(package, receipt):
    ctx = context(package)
    check_identity(package, receipt["profile_strengthened_gate"])
    need(receipt.get("operations_context_sha256") == CONTEXT_SHA256 and
         receipt.get("source_groups") == 50 and receipt.get("profile_strengthened_order") == ORDER and
         receipt.get("profile_strengthened_lean_status") == "FULL_PASS_5_SOURCE_29_ENDPOINTS" and
         receipt.get("profile_strengthened_copy_readback_sha256") == ctx["copy_readback"]["sha256"],
         "Preparation did not check the exact strengthened runtime boundary")
    return ctx
