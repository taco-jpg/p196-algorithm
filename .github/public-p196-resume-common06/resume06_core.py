#!/usr/bin/env python3
"""Revalidate the complete closed1307 prefix before current compilation or replay."""
from pathlib import Path
import copy
import hashlib
import importlib.util
import json
import os
import re
import shutil

PACKAGE = Path(__file__).resolve().parent
BOOTSTRAP_PIN = {'bytes': 2337, 'sha256': '86bb5a0e8e5cb112e68ffcbff6711975b444097e411b449a19ba893becff9e91', 'git_blob': '5118665314bed07464103e1103c5a34a0ea2d4ac'}
TRANSPORT_PIN = {'bytes': 19617, 'sha256': '69d853bd21a1c53b0432f7ee7b0c2c04bacd15a6d577f58e66ca671faa61a7e3', 'git_blob': '730582923e2b70034faa25b56d7c96faed651e45'}
CURRENT_SOURCE = {'P196_tree': 'b2b9b42cf5d468ddc5c1187ce6c92a825f2f6708', 'commit': 'c590eceef73e45c1d9cade0d4d3c5c90bc6d8be8', 'files': 146904, 'lean_tree': 'c6aa0fec6c5bc437aa76f302579e957ebdd8d9d4', 'tree': '2b3d7036efe7b75baa1a516a36b41882a4623c2b'}

def bootstrap():
    path = PACKAGE / "resume06_bootstrap.py"
    raw = path.read_bytes()
    actual = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
              "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}
    if path.is_symlink() or actual != BOOTSTRAP_PIN:
        raise ValueError("Whole explicit continuation bootstrap")
    spec = importlib.util.spec_from_file_location("resume06_core_bootstrap", path)
    value = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(value)
    return value

B = bootstrap()
C, P, S, K, R = B.C, B.P, B.S, B.K, B.R
T = B.local_module("resume06_transport.py", TRANSPORT_PIN)
same = R.same
SOURCE_MODE = "REVALIDATE_CLOSED1307_COMPILE6461_REPLAY7768"
WORKFLOW = "Continue repaired common06 through full 7768 verification"
WORKFLOW_PATH = ".github/workflows/p196-resume-common06-7768.yml"
COUNTS, RESOURCE = K.COUNTS, K.RESOURCE
bounded_json = R.bounded_json
ordinary_census = R.ordinary_census
payload_objects = R.payload_objects
complete_native_calls = R.complete_native_calls
validate_queries = R.validate_queries
query_rows = R.query_rows
type_audit = R.type_audit
safe_relative = R.safe_relative
PROVIDER_KEYS = R.PROVIDER_KEYS
validate_complete_phases = R.validate_complete_phases
bridge_census = R.bridge_census
install_payloads = R.install_payloads



"""Source and Root validation fragments for the explicit common06 continuation."""


def source_selection(config, files, selection, oldconfig, oldfiles, queries, original104files, original104config, original104Root, original_selection, original):
    C.need(config["schema"] == "p196.resume06.configuration.v1" and config["mode"] == SOURCE_MODE,
           "Explicit common06 continuation source")
    same(C.pin(C.encoded(selection)), config["prefix_selection"], "Whole completed-prefix selection")
    same(C.pin(C.encoded(oldconfig)), selection["old_configuration"], "Literal previous continuation configuration")
    same(C.pin(C.encoded(oldfiles)), selection["old_inventory"], "Literal previous8477 input inventory")
    R.source_selection(oldconfig, oldfiles, queries, original104config, original104files, original104Root, original_selection, original)
    for key in ("repository", "branch", "counts", "resource_policy", "object_bounds", "current_runtime", "queries"):
        same(config[key], oldconfig[key], "Unchanged complete domain or resource " + key)
    same(config["source"], CURRENT_SOURCE, "Exact actually installed isolated two-proof source")
    same(config["sole_source_parent"], oldconfig["source"]["commit"], "Sole previous source parent")
    same(selection["old_source"], oldconfig["source"], "Original source never relabeled")
    same(config["old_resume_configuration"], selection["old_configuration"], "Original configuration pin")
    same(config["planning_weights_inventory"], selection["old_inventory"], "Explicit frozen planning weights")
    same(config["planning_schedule"], oldconfig["original_schedule"], "Complete36 original schedule")
    same(C.pin(C.encoded(files)), config["current_inventory"], "Whole current8477 input selection")
    C.need(len(files) == len(oldfiles) == 8477 and set(files) == set(oldfiles), "No input expansion, deletion or alias")
    changes = config["source_changes"]
    C.need(type(changes) is list and len(changes) == 2, "Exactly two proof-local source changes")
    names = [r["path"] for r in changes]
    same(names, ["lean/P196/DigitCarry/Flux/CentreBoundaryFlux/Physical.lean",
                 "lean/P196/DigitCarry/RunDynamics/BandBudgets/EvenBase.lean"], "Exact two repaired sources")
    for index, change in enumerate(changes):
        C.need(change["module"] == change["path"][5:-5].replace("/", ".")
               and change["operation"] == "M" and type(change["owning_partition"]) is int and change["owning_partition"] == 6
               and change["headers_imports_options_queries_literal"] is True, "Bounded repair descriptor")
        same(oldfiles[change["path"]], {"mode": "100644", "identity": change["before"]}, "Complete original proof body")
        same(files[change["path"]], {"mode": "100644", "identity": change["after"]}, "Complete adopted proof body")
        same(change["before_file"], "source-pairs/" + str(index) + "-before.lean", "Complete before-body path")
        same(change["after_file"], "source-pairs/" + str(index) + "-after.lean", "Complete after-body path")
        before = (PACKAGE / change["before_file"]).read_bytes()
        after = (PACKAGE / change["after_file"]).read_bytes()
        same(C.pin(before), change["before"], "Measured whole before body")
        same(C.pin(after), change["after"], "Measured whole after body")
        insertion = ("  have _ := " + ("hh" if index == 0 else "hb") + "\n").encode()
        C.need(change["added_statement"].encode() == insertion, "Selected local hypothesis reference")
        C.need(after.count(insertion) == 1 and after.replace(insertion, b"", 1) == before
               and len(after) == len(before) + 15, "Complete original-byte inverse of one15-byte insertion")
    for path in files:
        if path not in names:
            same(files[path], oldfiles[path], "Every other current input remains byte-literal")
    modules = S.module_pins(files)
    C.need(len(modules) == 7768, "Unchanged native module universe")
    for row in queries:
        same(row["source"], modules[row["module"]], "Every unchanged public-query source")
    C.need(not ({c["module"] for c in changes} & {r["module"] for r in queries}), "Repairs outside fixed1031 added queries")
    for key, wanted in (("retained_compilations", 1307), ("fresh_compilations", 6461), ("fresh_replays", 7768),
                        ("fresh_public_queries", 1031), ("retained_prefix_fresh_queries", 13),
                        ("remaining_compilation_batches", 30), ("inherited_replay_credit", 0)):
        same(config[key], wanted, "Continuation scope " + key)
    for key, wanted in (("prior_connector_requests", 1), ("prior_connector_bytes", 0),
                        ("maximum_new_Actions_archive_requests", 1), ("maximum_new_signed_requests", 1),
                        ("new_original_four_requests", 0), ("new_common04_common05_requests", 0), ("original_LOG_requests", 0),
                        ("old_original_compilations", 871), ("old_current_compilations", 436),
                        ("retained_query_modules", 5), ("retained_prefix_fresh_queries", 13), ("inherited_replay_credit", 0)):
        same(selection[key], wanted, "Disclosed prefix scope " + key)
    same(selection["prior_connector_request_state"], "REQUESTED_ONCE_FAILED_NO_BYTES", "Earlier transport failure remains explicit")
    C.need(config["Root_grant"] is None and selection["Root_archive_grant"] is None
           and config["native_acceptance"] is False and selection["native_acceptance"] is False,
           "Source grants no acquisition, restoration or native acceptance")
    T.failure_record(PACKAGE / "previous-connector-failure.json", selection)
    return {"modules": modules, "changed_paths": names, "retained_compilations": 1307,
            "fresh_compilations": 6461, "inherited_replay_credit": 0}


def source_bridge(state, config, selection, oldconfig, oldfiles, original104files, original_selection):
    oldmodules = S.module_pins(oldfiles)
    weights = {m: p["bytes"] for m, p in oldmodules.items()}
    schedule = S.plan(set(state["modules_sha256"]), state["graph"], weights)
    same(C.pin(C.encoded(schedule)), selection["old_schedule"], "Literal planner and actual graph reproduce frozen complete36 schedule")
    current_files = S.module_pins(state["files"])
    same(state["weights"], {m: p["bytes"] for m, p in current_files.items()}, "Actual source lengths independently measured")
    prefix = set().union(*(set(S.part(schedule, i)["targets"]) for i in range(6)))
    C.need(len(prefix) == 1307 and all(set(state["graph"][m]) <= prefix for m in prefix), "Complete1307 retained dependency closure")
    for change in config["source_changes"]:
        C.need(schedule["module_owners"][change["module"]] == 6 and change["module"] not in prefix,
               "Both changed modules only in unretained common06")
    for module in prefix:
        same(current_files[module], oldmodules[module], "Every retained source remains exact")
    oldstate = copy.deepcopy(state)
    oldstate["files"] = oldfiles
    oldstate["modules_sha256"] = {m: p["sha256"] for m, p in oldmodules.items()}
    oldstate["weights"] = weights
    oldstate["source_tree_sha256"] = hashlib.sha256(json.dumps({"modules": dict(sorted(oldstate["modules_sha256"].items())),
        "registry": state["registry_sha256"], "toolchain": selection["runtime_key"]["toolchain"]}, sort_keys=True).encode()).hexdigest()
    oldkey = {"snapshot": {k: oldconfig["source"][k] for k in ("commit", "tree", "lean_tree")},
              "input_inventory": C.pin(C.encoded(oldfiles)), "source_tree_sha256": oldstate["source_tree_sha256"], "module_count": 7768}
    same(oldkey, selection["old_source_key"], "Exact inverse of two source hashes and registry/toolchain key")
    old_correspondence = R.source_bridge(oldstate, schedule, oldconfig, original_selection, original104files)
    same(C.pin(C.encoded(old_correspondence)), selection["old_source_correspondence"], "Original104-to7b50 source proof byte-literal")
    current = {"snapshot": {k: config["source"][k] for k in ("commit", "tree", "lean_tree")},
               "input_inventory": config["current_inventory"], "source_tree_sha256": state["source_tree_sha256"], "module_count": 7768}
    value = {"schema": "p196.resume06.source-correspondence.v1", "old_source": oldkey, "current_source": current,
        "old_source_correspondence": selection["old_source_correspondence"], "changes": config["source_changes"],
        "schedule": selection["old_schedule"], "planning_weights_inventory": selection["old_inventory"],
        "planning_weights_are_current_lengths": False, "actual_current_lengths": C.pin(C.encoded(state["weights"])),
        "actual_current_graph": hashlib.sha256(C.encoded(state["graph"])).hexdigest(),
        "retained_modules": sorted(prefix), "retained_compilations": 1307, "fresh_compilations_required": 6461,
        "fresh_replays_required": 7768, "fresh_public_queries_required": 1031, "retained_prefix_fresh_queries": 13,
        "inherited_replay_credit": 0}
    return schedule, value


def root_authority(root, config, controls_pin, configuration_pin, provider, selection):
    fields = {"schema", "mode", "repository", "branch", "workflow", "workflow_path", "run_number", "attempt",
        "ci_parent", "ci_tree", "ci_files", "source", "configuration", "controls", "prefix_selection",
        "retained_compilations", "fresh_compilations", "fresh_replays", "fresh_public_queries", "literal_audits",
        "retained_carrier_grant", "closed_products_requests", "old_original_four_requests", "inherited_replay_credit",
        "final_repository_acceptance"}
    C.need(type(root) is dict and set(root) == fields and root["schema"] == "p196.resume06.Root-input.v1"
           and root["mode"] == SOURCE_MODE, "Genuine externally pinned continuation Root")
    for key in ("ci_parent", "ci_tree"):
        C.need(isinstance(root[key], str) and re.fullmatch(r"[0-9a-f]{40}", root[key]), "Actual CI identity " + key)
    C.need(type(root["ci_files"]) is int and root["ci_files"] > 0, "Complete selected CI count")
    for key, expected in (("source", config["source"]), ("configuration", configuration_pin),
                          ("controls", controls_pin), ("prefix_selection", config["prefix_selection"])):
        same(root[key], expected, "Root selected " + key)
    C.need(root["repository"] == config["repository"] == provider["GITHUB_REPOSITORY"]
           and root["branch"] == config["branch"] and provider["GITHUB_REF"] == "refs/heads/" + root["branch"]
           and root["workflow"] == WORKFLOW == provider["GITHUB_WORKFLOW"] and root["workflow_path"] == WORKFLOW_PATH
           and provider["GITHUB_EVENT_NAME"] == "push", "Exact current provider/workflow")
    for key, env in (("run_number", "GITHUB_RUN_NUMBER"), ("attempt", "GITHUB_RUN_ATTEMPT")):
        C.need(type(root[key]) is int and root[key] > 0 and str(root[key]) == os.environ.get(env), "Actual selected run counter")
    for key, expected in (("retained_compilations", 1307), ("fresh_compilations", 6461), ("fresh_replays", 7768),
                          ("fresh_public_queries", 1031), ("literal_audits", 5), ("closed_products_requests", 0),
                          ("old_original_four_requests", 0), ("inherited_replay_credit", 0)):
        same(root[key], expected, "Exact native scope " + key)
    C.need(root["final_repository_acceptance"] is False, "No final repository grant from selection")
    T.archive_grant(root, selection)
    return root


def original_prefix(products, schedule, runtime_key, caps, selection, oldfiles, original104files, queries, toolchain):
    # The unchanged complete predecessor validator performs no object mutation.
    oldroot = C.strict((B.ANTECEDENT / "Root-INPUT.json").read_bytes())
    C.match(B.ANTECEDENT / "Root-INPUT.json", selection["old_Root"], 1048576)
    oldcorrespondence = C.strict((PACKAGE / "old-source-correspondence.json").read_bytes())
    C.match(PACKAGE / "old-source-correspondence.json", selection["old_source_correspondence"], 16777216)
    oldselection = C.strict((B.ANTECEDENT / "retained-selection.json").read_bytes())
    prefix, barrier, directories = R.validate_prefix(products, schedule, 6,
        selection["old_source_key"], oldcorrespondence, runtime_key, selection["old_provider"], caps,
        selection["old_delivery"], oldroot, selection["old_Root"], selection["old_controls"],
        selection["old_configuration"], oldfiles, original104files, queries, toolchain, oldselection)
    C.need(len(prefix["modules"]) == len(barrier["objects"]) == 1307 and set(directories) == set(range(6)),
           "All six original proofs and1307 exact objects")
    same(C.pin(C.encoded(barrier)), selection["old_through05_barrier"], "Whole actual through05 barrier reconstructed unchanged")
    C.need(barrier["retained_compilations"] == 871 and barrier["fresh_compilations"] == 436
           and barrier["fresh_public_queries"] == 13 and barrier["fresh_query_modules"] == 5,
           "Prior execution counts retain original meanings")
    return prefix, barrier, directories


"""Additional complete-custody checks for the explicit common06 continuation."""


def validate_fixture_reports(evidence):
    evidence = Path(evidence)
    R.validate_fixture_reports(evidence)
    _, row = bounded_json(evidence / "resume06-owned-cases.json", 16777216)
    C.need(row["schema"] == "p196.resume06.owned-cases.v1" and row["status"] == "PASSED"
           and type(row["ran"]) is int and row["ran"] == row["expected"] == 40
           and len(set(row["methods"])) == 40 and not row["errors"] and not row["failures"] and not row["skipped"],
           "All40 separately selected continuation cases complete")
    _, old = bounded_json(evidence / "carrier-original28-cases.json", 16777216)
    C.need(old["schema"] == "p196.tail624.offline-recovery-refusal-cases.v1" and old["status"] == "PASS"
           and type(old["cases"]) is int and old["cases"] == old["executed"] == 28
           and old["failures"] == old["errors"] == old["skipped"] == 0 and len(set(old["methods"])) == 28
           and old["original_endpoint_requests"] == 0 and old["archive_extraction"] is False,
           "All28 literal carrier-reader cases complete without acquisition")
    _, new = bounded_json(evidence / "carrier-current16-cases.json", 16777216)
    C.need(new["schema"] == "p196.common06.closed-prefix-reader-cases.v1" and new["status"] == "PASS"
           and type(new["executed"]) is int and new["executed"] == new["expected"] == 16
           and new["failures"] == new["errors"] == new["skipped"] == 0 and len(set(new["methods"])) == 16,
           "All16 closed-product cases complete")
    same(old["reader"], C.file_pin(PACKAGE / "closed-products/antecedent-tests/recover_archive.py", 1048576),
         "Original28 report binds literal reader")
    same(old["tests"], C.file_pin(PACKAGE / "closed-products/antecedent-tests/test_recovery.py", 1048576),
         "Original28 report binds literal cases")
    same(old["manifest"], C.file_pin(PACKAGE / "closed-products/antecedent-tests/MANIFEST.json", 1048576),
         "Original28 report binds original synthetic manifest")
    same(new["reader"], C.file_pin(PACKAGE / "closed-products/restore_products.py", 1048576), "Current16 report binds reader")
    same(new["literal_reader"], C.file_pin(PACKAGE / "closed-products/literal_recovery.py", 1048576), "Current16 literal reader")
    same(new["manifest"], C.file_pin(PACKAGE / "closed-products/MANIFEST.json", 1048576), "Current16 selected manifest")


def validate_closed_products(directory, products, selection):
    directory, products = Path(directory), Path(products)
    C.need(directory.is_dir() and not directory.is_symlink()
           and {p.name for p in directory.iterdir()} == {"RESTORATION.json", "common04", "common05"},
           "Complete two-product byte restoration and no extra member")
    manifest_path = PACKAGE / "closed-products/MANIFEST.json"
    C.match(manifest_path, selection["closed_products_manifest"], 1048576)
    _, manifest = bounded_json(manifest_path, 1048576)
    _, restoration = bounded_json(directory / "RESTORATION.json", 1048576)
    C.need(restoration["schema"] == "p196.common06.closed-prefix-restoration.v1"
           and restoration["status"] == "PASS_TWO_COMPLETE_ORIGINAL_ZIPS"
           and restoration["native_acceptance"] is False and restoration["object_restoration"] is False
           and restoration["original_endpoint_requests"] == restoration["ref_writes"] == 0,
           "Exact byte restoration grants no native acceptance or request")
    same(restoration["manifest"], selection["closed_products_manifest"], "Whole immutable carrier recipe")
    same(restoration["source"], C.file_pin(PACKAGE / "closed-products/restore_products.py", 1048576), "Exact adopted restoration adapter")
    same(restoration["literal_reader"], manifest["literal_reader"], "Literal bounded carrier codec")
    C.need(type(restoration["products"]) is dict and set(restoration["products"]) == {"common04", "common05"},
           "Both complete closed products")
    observed = {}
    for index in (4, 5):
        role = "common%02d" % index
        selected = manifest["roles"][role]
        local = directory / role
        C.need(local.is_dir() and not local.is_symlink()
               and {p.name for p in local.iterdir()} == {"product.zip", "product.zip.gz", "MEMBERS.json"},
               "Exactly raw ZIP, compressed bytes and complete extraction census")
        row = restoration["products"][role]
        same(row, {"artifact_id": selected["artifact_id"], "original_zip": selected["original_zip"],
                   "compressed": selected["compressed"], "parts": len(selected["parts"]),
                   "all_part_bytes_rechecked_before_decode": True, "zip_extraction": False,
                   "original_endpoint_requests": 0}, "Complete exact closed byte-restoration record")
        C.match(local / "product.zip.gz", selected["compressed"], selected["compressed"]["bytes"])
        product = selection["old_delivery"]["parts"][index - 4]
        C.need(product["partition"] == index and product["artifact_id"] == str(selected["artifact_id"])
               and product["artifact_digest"] == selected["original_zip"]["sha256"], "Original archive and unchanged artifact selector")
        census = T.validate_census(local / "product.zip", products / product["artifact_name"], local / "MEMBERS.json",
            selected["original_zip"], selection["closed_product_manifests"][str(index)], "product", selection["bounds"])
        observed[role] = {"archive": selected["original_zip"], "compressed": selected["compressed"],
                          "members": census, "new_original_requests": 0}
    return {"schema": "p196.resume06.closed-two-products.v1", "manifest": selection["closed_products_manifest"],
            "restoration": C.file_pin(directory / "RESTORATION.json", 1048576), "products": observed,
            "original_endpoint_requests": 0, "native_acceptance": False}


def complete_custody(directory, schedule, runtime_key, caps, selection, root, oldfiles, original104files, queries, toolchain):
    directory = Path(directory)
    carrier = T.validate_closed(directory / "acquisition", directory / "products", selection, root)
    closed = validate_closed_products(directory / "closed-products", directory / "products", selection)
    prefix, old, directories = original_prefix(directory / "products", schedule, runtime_key, caps,
        selection, oldfiles, original104files, queries, toolchain)
    custody = {"schema": "p196.resume06.closed-prefix-custody.v1",
        "prior_connector_failure": selection["previous_connector_failure"],
        "original_four_acquisitions": old["closed_original_acquisitions"],
        "old_through05_barrier": selection["old_through05_barrier"], "current_carrier": carrier, "closed_products": closed,
        "new_original_four_requests": 0, "new_common04_common05_requests": 0,
        "new_Actions_archive_requests": 1, "known_retained_carrier_attempts": 2, "inherited_replay_credit": 0}
    return prefix, old, directories, custody


def validate_bridge(directory, selection, root, source_correspondence, schedule, runtime_key, provider, caps,
                    root_pin, controls_pin, configuration_pin, files, oldfiles, original104files, queries, toolchain):
    directory = Path(directory)
    C.need(directory.is_dir() and not directory.is_symlink()
           and {p.name for p in directory.iterdir()} == {"manifest.json", "products", "acquisition", "evidence",
               "closed-products", "source-bridge.json", "old-prefix.json", "old-prefix-barrier.json"},
           "Complete current continuation bridge layout")
    raw, manifest = bounded_json(directory / "manifest.json", S.MANIFEST_CAP)
    fields = {"schema", "status", "provider", "source", "source_correspondence", "retained_selection", "Root_input",
        "controls", "configuration", "original_barrier", "closed_acquisitions", "fresh_prefix_queries", "objects", "files",
        "retained_compilations", "fresh_compilations", "fresh_public_queries", "inherited_replay_credit", "Root_acceptance"}
    C.need(set(manifest) == fields and manifest["schema"] == "p196.resume06.same-run-retained-bridge.v1"
           and manifest["status"] == "VALIDATED_ORIGINAL_PREFIX_AND_FRESH_CURRENT_QUERIES", "Explicit continuation bridge")
    for key in PROVIDER_KEYS:
        same(manifest["provider"][key], provider[key], "Same current bridge provider " + key)
    C.need(manifest["provider"]["GITHUB_JOB"] == "retained", "Only the selected current quarantine producer")
    for key, wanted in (("source", source_correspondence["current_source"]),
        ("source_correspondence", C.pin(C.encoded(source_correspondence))), ("retained_selection", C.pin(C.encoded(selection))),
        ("Root_input", root_pin), ("controls", controls_pin), ("configuration", configuration_pin)):
        same(manifest[key], wanted, "Exact current bridge authority " + key)
    for key, wanted in (("retained_compilations", 1307), ("fresh_compilations", 0), ("fresh_public_queries", 13),
                        ("inherited_replay_credit", 0), ("Root_acceptance", None)):
        same(manifest[key], wanted, "Truthful current bridge scope " + key)
    # Full current census, prior journal and unchanged predecessor validation all
    # precede creation of the current build destination.
    same(bridge_census(directory), manifest["files"], "Every raw archive, source proof, stream and object remains exact")
    same(bounded_json(directory / "source-bridge.json")[1], source_correspondence, "Complete two-source inverse")
    prefix, old, directories, custody = complete_custody(directory, schedule, runtime_key, caps, selection, root,
        oldfiles, original104files, queries, toolchain)
    C.match(directory / "old-prefix-barrier.json", manifest["original_barrier"], 16777216)
    same(bounded_json(directory / "old-prefix-barrier.json")[1], old, "Literal whole prior prefix proof")
    same(bounded_json(directory / "old-prefix.json")[1], prefix, "Every original retained manifest and payload row")
    evidence = directory / "evidence"
    own_census = ordinary_census(evidence)
    C.match(evidence / "closed-prefix-custody.json", manifest["closed_acquisitions"], 16777216)
    same(bounded_json(evidence / "closed-prefix-custody.json")[1], custody, "Complete separate current and historical request accounting")
    _, execution = bounded_json(evidence / "execution.json")
    C.need(execution["schema"] == "p196.resume06.execution.v1" and execution["status"] == "PASSED_REVALIDATED_PREFIX_ONLY"
           and execution["mode"] == "retained" and execution["partition"] is None
           and execution["final_cleanup"] == {"killed": [], "remaining": {}}
           and isinstance(execution["elapsed_seconds"], (int, float)) and 0 <= execution["elapsed_seconds"] <= 20880,
           "Successful complete bounded current prefix job")
    for key in PROVIDER_KEYS:
        same(execution["provider"][key], provider[key], "Same actual current prefix provider " + key)
    C.need(execution["provider"]["GITHUB_JOB"] == "retained", "Exact current prefix runtime job")
    for key, wanted in (("source", source_correspondence["current_source"]), ("Root_input", root_pin),
        ("resume_controls", controls_pin), ("historical_endpoint_requests", 1), ("historical_object_reuse", 1307),
        ("inherited_replay_credit", 0), ("fresh_compiled_modules", 0), ("fresh_public_queries", 13),
        ("closed_original_custody", manifest["closed_acquisitions"]), ("prior_connector_requests", 1),
        ("prior_connector_bytes", 0), ("new_original_four_requests", 0), ("new_common04_common05_requests", 0)):
        same(execution[key], wanted, "Exact current prefix runtime " + key)
    validate_complete_phases(evidence, execution)
    validate_fixture_reports(evidence)
    for name in ("inputs-before.json", "inputs-after.json"):
        _, row = bounded_json(evidence / name)
        same(row["source"], source_correspondence["current_source"], "Actual current source observation")
        same(row["files"], files, "Every current native input")
    C.need(bounded_json(evidence / "inputs-after.json")[1]["unchanged"] is True, "Actual after-input observation")
    for name in ("resume-controls-before.json", "resume-controls-after.json"):
        _, row = bounded_json(evidence / name)
        same(row["controls"], controls_pin, "Whole current controls")
        same(row["Root_input"], root_pin, "Genuine Root observation")
        same(C.pin(C.encoded({"schema": "p196.resume06.control-files.v1", "files": row["files"]})), controls_pin,
             "Every measured control reconstructs the selected complete manifest")
    C.match(evidence / "source-rules.json", execution["source_rules"], 16777216)
    _, rules = bounded_json(evidence / "source-rules.json")
    C.need(rules["status"] == "passed" and rules["mode"] == "rules-only" and rules["errors"] == []
           and rules["source_tree_sha256"] == source_correspondence["current_source"]["source_tree_sha256"]
           and rules["source_modules_sha256"] == {m: p["sha256"] for m, p in S.module_pins(files).items()}
           and all(rules["phases"][k]["status"] == "not-run" for k in ("build", "kernel_replay", "axioms")),
           "Literal complete current source preflight")
    _, runtime = bounded_json(evidence / "runtime-preparation.json")
    same(runtime["runtime_key"], runtime_key, "Same official current runtime")
    same(C.pin(C.encoded(runtime["context_body"])), runtime["context"], "Whole current native context")
    same(runtime["context_body"]["compilation_domain"], S.domain(schedule, S.BATCHES, source_correspondence["current_source"]),
         "Current prefix job permits no P196 compilation")
    compiled, all_calls = complete_native_calls(evidence, runtime)
    C.need(compiled == [], "No undocumented current prefix compilation")
    fresh = validate_retained_queries(evidence, queries, schedule, execution, runtime, all_calls)
    same(fresh["report"], manifest["fresh_prefix_queries"], "All13 complete fresh prefix queries")
    same(manifest["objects"], old["objects"], "No old object, trace or replay-key relabeling")
    same(bounded_json(evidence / "current-owned-objects.json")[1], old["objects"], "Current prefix query object equality")
    return {"manifest": C.pin(raw), "original_barrier": manifest["original_barrier"],
        "custody": manifest["closed_acquisitions"], "fresh_queries": fresh, "objects": old["objects"],
        "old_barrier": old, "old_prefix": prefix, "directories": directories, "evidence": C.pin(C.encoded(own_census))}


def validate_current_evidence(directory,manifest,queries,schedule,index,source,runtime_key,provider,
                      root_pin,controls_pin,configuration_pin,files,toolchain,bridge_pin):
    clean=manifest.get("resume_proof")
    fields={"schema","configuration","controls","Root_input","evidence","objects",
            "original_endpoint_requests","historical_object_reuse","inherited_replay_credit","retained_bridge"}
    C.need(isinstance(clean,dict) and set(clean)==fields
           and clean["schema"]=="p196.resume06.same-run-compile-proof.v1","Explicit clean product proof")
    for name,pin in (("configuration",configuration_pin),("controls",controls_pin),("Root_input",root_pin),("retained_bridge",bridge_pin)):
        same(clean[name],pin,"Current clean product "+name)
    C.need(all(type(clean[k]) is int and clean[k]==0 for k in ("original_endpoint_requests","inherited_replay_credit"))
           and type(clean["historical_object_reuse"]) is int and clean["historical_object_reuse"]==1307,
           "Only explicitly revalidated1307 imports; no worker requests or inherited replay credit")
    evidence=Path(directory)/"evidence";census=ordinary_census(evidence)
    same(census,clean["evidence"],"Every complete original current producer evidence body")
    _,execution=bounded_json(evidence/"execution.json")
    C.need(execution["schema"]=="p196.resume06.execution.v1" and execution["status"]=="PASSED_CURRENT_SUFFIX_BATCH_ONLY"
           and execution["mode"]=="compile" and type(execution["partition"]) is int and execution["partition"]==index
           and execution["final_cleanup"]=={"killed":[],"remaining":{}}
           and isinstance(execution["elapsed_seconds"],(int,float)) and 0<=execution["elapsed_seconds"]<=20880,
           "Successful complete bounded fresh producer")
    for key in PROVIDER_KEYS:C.need(execution["provider"][key]==provider[key],"Same clean producer provider "+key)
    C.need(execution["provider"]["GITHUB_JOB"]==S.job(index),"Actual exact clean producer job")
    for key,want in (("source",source),("Root_input",root_pin),("resume_controls",controls_pin),("retained_bridge",bridge_pin),
                     ("historical_endpoint_requests",0),("historical_object_reuse",1307),("inherited_replay_credit",0),
                     ("fresh_compiled_modules",len(S.part(schedule,index)["targets"]))):
        same(execution[key],want,"Complete clean producer execution "+key)
    seen_phases=set()
    for phase in execution["phases"]:
        C.need(phase["receipt"] not in seen_phases and phase["status"]=="PASSED","All producer phases passed exactly once")
        seen_phases.add(phase["receipt"]);safe_relative(phase["receipt"])
        C.need(re.fullmatch(r"phases/[0-9]{3}-[a-z0-9-]+/receipt\.json",phase["receipt"]),"Exact phase receipt path")
        receipt=evidence/phase["receipt"];C.match(receipt,phase["identity"],1048576)
        _,row=bounded_json(receipt,1048576);C.successful(row)
        for stream in ("stdout","stderr"):
            C.match(receipt.parent/(stream+".log"),{k:row["streams"][stream][k] for k in ("bytes","sha256","git_blob")},67108864)
    build=[p for p in execution["phases"] if p["name"]=="public-shared-compile"]
    C.need(len(build)==1,"One actual fresh scheduled build phase")
    same(bounded_json(evidence/build[0]["receipt"],1048576)[1],manifest["compile_command"],
         "Whole original compiler phase equals the product manifest")
    C.match(evidence/"source-rules.json",execution["source_rules"],16777216)
    _,rules=bounded_json(evidence/"source-rules.json")
    C.need(rules["status"]=="passed" and rules["mode"]=="rules-only" and rules["errors"]==[]
           and rules["source_tree_sha256"]==source["source_tree_sha256"]
           and rules["source_modules_sha256"]=={m:p["sha256"] for m,p in S.module_pins(files).items()}
           and all(rules["phases"][k]["status"]=="not-run" for k in ("build","kernel_replay","axioms")),
           "Complete literal producer source preflight grants no native acceptance")
    for name in ("inputs-before.json","inputs-after.json"):
        _,row=bounded_json(evidence/name)
        same(row["source"],source,"Producer exact source before and after")
        same(row["files"],files,"Every selected native input unchanged")
    C.need(bounded_json(evidence/"inputs-after.json")[1]["unchanged"] is True,"Actual after-input observation")
    for name in ("resume-controls-before.json","resume-controls-after.json"):
        _,row=bounded_json(evidence/name)
        same(row["controls"],controls_pin,"Complete current control check")
        same(row["Root_input"],root_pin,"Complete genuine source selection check")
        same(C.pin(C.encoded({"schema":"p196.resume06.control-files.v1","files":row["files"]})),controls_pin,
             "All measured control bodies reconstruct the exact selected manifest")
    _,runtime=bounded_json(evidence/"runtime-preparation.json")
    same(runtime["runtime_key"],runtime_key,"Same current official runtime family")
    same(C.pin(C.encoded(runtime["context_body"])),runtime["context"],"Whole native context")
    same(runtime["context_body"],manifest["native_context"],"Whole producer compilation context")
    calls,all_calls=complete_native_calls(evidence,runtime)
    same(calls,manifest["compiled_calls"],"All original compilation calls, no abbreviated manifest projection")
    S.validate_calls(calls,runtime["context_body"],schedule,index,source,runtime_key,S.module_pins(files))
    types=validate_queries(evidence,queries,schedule,index,execution,runtime,all_calls)
    objects=payload_objects(Path(directory)/"payload",S.part(schedule,index)["targets"],toolchain)
    same(objects,clean["objects"],"Every delivered object, trace and replay key")
    _,recorded=bounded_json(evidence/"current-owned-objects.json")
    same(recorded,objects,"Producer before-query and after-query object family")
    return {"execution":C.file_pin(evidence/"execution.json"),"evidence":C.pin(C.encoded(census)),
            "queries":types,"objects":objects,"original_endpoint_requests":0,"inherited_replay_credit":0}


def validate_retained_queries(evidence,queries,schedule,execution,runtime,all_calls):
    evidence=Path(evidence);raw,body=bounded_json(evidence/"public-types-and-axioms.json")
    same(C.pin(raw),execution["public_type_and_axiom_queries"],"Whole current-batch public query proof")
    expected=[(i,row) for i,row in enumerate(queries) if schedule["module_owners"][row["module"]]<6];records=body["records"]
    C.need(body["schema"]=="p196.resume06.retained-public-queries.v1" and body["partitions"]==[0,1,2,3,4,5]
           and isinstance(records,list) and len(records)==len(expected),"Exact current-batch query domain")
    total=0
    for record,(ordinal,row) in zip(records,expected):
        for key,want in (("index",ordinal),("module",row["module"]),("source",row["source"]),
                         ("query",C.pin(type_audit(row))),("public_names",row["public_declarations"])):
            same(record[key],want,"Whole current public query "+key)
        querypath=evidence/"query-sources"/("Types%03d.lean"%ordinal)
        C.need(querypath.read_bytes()==type_audit(row),"Literal whole #check and #print axioms source")
        matches=[p for p in execution["phases"] if p["name"]=="public-types-%03d"%ordinal]
        C.need(len(matches)==1,"One actual complete query phase")
        phase=matches[0];safe_relative(phase["receipt"]);receipt=evidence/phase["receipt"]
        C.match(receipt,phase["identity"],1048576);_,observed=bounded_json(receipt,1048576)
        same(observed,record["phase"],"Whole query phase receipt");C.successful(observed)
        C.need(len(observed["argv"])==4 and observed["argv"][:3]==["lake","env","lean"]
               and Path(observed["argv"][3]).name=="Types%03d.lean"%ordinal,"Literal strict query invocation")
        streams=[]
        for stream in ("stdout","stderr"):
            identity={k:observed["streams"][stream][k] for k in ("bytes","sha256","git_blob")}
            path=receipt.parent/(stream+".log");C.match(path,identity,67108864);streams.append(path.read_bytes())
        same(C.observe_axioms(b"".join(streams),row["public_declarations"]),record["observed_axioms"],
             "Every complete current query output and permitted axiom")
        matching=[c for c in all_calls if c["metadata"]["original_arguments"]==[observed["argv"][3]]]
        C.need(len(matching)==1 and matching[0]["metadata"]["compilation_module"] is None,
               "One bounded native query call without P196 recompilation")
        C.successful(matching[0]);same(matching[0]["metadata"]["context"],runtime["context"],"Current native query context")
        total+=len(record["public_names"])
    C.need(type(body["modules"]) is int and body["modules"]==len(expected)
           and type(body["public_queries"]) is int and body["public_queries"]==total,"Exact current query accounting")
    C.need(len(expected)==5 and total==13,"All retained-source queries rerun freshly in this workflow")
    return {"modules":len(expected),"public_queries":total,"report":C.pin(raw),"inherited_query_credit":0}


def seal_bridge(directory,evidence,selection,source_correspondence,provider,root_pin,controls_pin,configuration_pin,oldbarrier,custody):
    directory=Path(directory);evidence=Path(evidence)
    C.need(not (directory/"manifest.json").exists() and not (directory/"evidence").exists(),"One first complete retained bridge seal")
    _,execution=bounded_json(evidence/"execution.json")
    C.need(execution["status"]=="PASSED_REVALIDATED_PREFIX_ONLY" and execution["final_cleanup"]=={"killed":[],"remaining":{}},
           "Only a fully finished prefix job produces reusable provenance")
    census=ordinary_census(evidence);(directory/"evidence").mkdir(mode=0o700)
    for name,pin in census.items():
        target=directory/"evidence"/name;target.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(evidence/name,target);C.match(target,pin,1073741824)
    same(ordinary_census(directory/"evidence"),census,"All current prefix evidence copied completely")
    value={"schema":"p196.resume06.same-run-retained-bridge.v1","status":"VALIDATED_ORIGINAL_PREFIX_AND_FRESH_CURRENT_QUERIES",
      "provider":provider,"source":source_correspondence["current_source"],"source_correspondence":C.pin(C.encoded(source_correspondence)),
      "retained_selection":C.pin(C.encoded(selection)),"Root_input":root_pin,"controls":controls_pin,"configuration":configuration_pin,
      "original_barrier":C.file_pin(directory/"old-prefix-barrier.json",16777216),
      "closed_acquisitions":C.file_pin(evidence/"closed-prefix-custody.json",16777216),
      "fresh_prefix_queries":C.file_pin(evidence/"public-types-and-axioms.json",16777216),
      "objects":oldbarrier["objects"],"files":bridge_census(directory),"retained_compilations":1307,"fresh_compilations":0,
      "fresh_public_queries":13,"inherited_replay_credit":0,"Root_acceptance":None}
    C.need(len(C.encoded(value))<=S.MANIFEST_CAP,"Complete retained bridge manifest bound")
    return C.atomic(directory/"manifest.json",value,initial=True)


def bridge_name(provider):
    return "p196-common06-prefix-"+provider["GITHUB_RUN_ID"]+"-"+provider["GITHUB_RUN_ATTEMPT"]


def current_delivery(raw,schedule,index,provider):
    C.need(type(raw) is bytes and len(raw)<=65536,"Finite exact resumed artifact delivery")
    value=C.strict(raw);required=[i for i in S.predecessors(index) if i>=6]
    C.need(set(value)=={"schema","repository","head","run_id","attempt","bridge","parts"}
       and value["schema"]=="p196.resume06.same-run-artifact-delivery.v1","Explicit resumed artifact domain")
    for key,env in (("repository","GITHUB_REPOSITORY"),("head","GITHUB_SHA"),("run_id","GITHUB_RUN_ID"),("attempt","GITHUB_RUN_ATTEMPT")):
        C.need(type(value[key]) is str and value[key]==provider[env],"Exact current artifact provider "+key)
    rows=[value["bridge"],*value["parts"]]
    C.need(type(value["parts"]) is list and len(value["parts"])==len(required),"Every exact remaining predecessor artifact")
    ids=set()
    for ordinal,row in enumerate(rows):
        isbridge=ordinal==0;want=None if isbridge else required[ordinal-1]
        C.need(type(row) is dict and set(row)=={"partition","producer_job","artifact_id","artifact_digest","artifact_name"},"Exact resumed artifact record")
        same(row["partition"],want,"Separate prefix bridge and current partition")
        C.need(row["producer_job"]==("retained" if isbridge else S.job(want))
           and row["artifact_name"]==(bridge_name(provider) if isbridge else S.artifact_name(provider,want))
           and type(row["artifact_id"]) is str and re.fullmatch(r"[1-9][0-9]*",row["artifact_id"])
           and type(row["artifact_digest"]) is str and re.fullmatch(r"[0-9a-f]{64}",row["artifact_digest"])
           and row["artifact_id"] not in ids,"Unique successful exact current artifact")
        ids.add(row["artifact_id"])
    return value


def prerequisite_barrier(index,source,source_correspondence,schedule,root_pin,controls_pin,retained,records,objects_by_part):
    required=S.predecessors(index);objects={}
    for n in required:
        C.need(n in objects_by_part and not (set(objects)&set(objects_by_part[n])),"One exact object owner per required partition")
        objects.update(objects_by_part[n])
    expected=set().union(*(set(S.part(schedule,i)["targets"]) for i in required))
    same(set_to_list(objects),sorted(expected),"Complete required object domain")
    fresh_records=[records[n] for n in required if n>=6]
    fresh_queries=retained["fresh_queries"]["public_queries"]+sum(r["queries"]["public_queries"] for r in fresh_records)
    fresh_query_modules=retained["fresh_queries"]["modules"]+sum(r["queries"]["modules"] for r in fresh_records)
    return {"schema":"p196.resume06.prerequisite-barrier.v1","status":"ALL_PROOFS_COMPLETE_BEFORE_RESTORE",
      "source":source,"source_correspondence":C.pin(C.encoded(source_correspondence)),"schedule":C.pin(C.encoded(schedule)),
      "Root_input":root_pin,"controls":controls_pin,"retained_bridge":retained["manifest"],
      "original_barrier":retained["original_barrier"],"closed_original_acquisitions":retained["custody"],
      "fresh_prefix_queries":retained["fresh_queries"],"current_providers":fresh_records,
      "objects":objects,"modules":sorted(objects),"retained_compilations":1307,
      "fresh_compilations":len(objects)-1307,"fresh_public_queries":fresh_queries,"fresh_query_modules":fresh_query_modules,
      "inherited_replay_credit":0}


def set_to_list(value):
    return sorted(value)


def validate_prefix(products,schedule,index,source,source_correspondence,runtime_key,provider,caps,delivered,
                    root,root_pin,controls_pin,configuration_pin,files,oldfiles,original104files,queries,toolchain,selection):
    C.need(type(index) is int and 6<=index<=S.BATCHES,"Only30 remaining compilation jobs or final verifier")
    products=Path(products);delivered=current_delivery(C.encoded(delivered),schedule,index,provider)
    C.need(products.is_dir() and not products.is_symlink()
       and set(p.name for p in products.iterdir())=={r["artifact_name"] for r in [delivered["bridge"],*delivered["parts"]]},
       "Complete exact current product/bridge directories")
    bridge=products/delivered["bridge"]["artifact_name"]
    retained=validate_bridge(bridge,selection,root,source_correspondence,schedule,runtime_key,provider,caps,
                            root_pin,controls_pin,configuration_pin,files,oldfiles,original104files,queries,toolchain)
    manifests={};rows_by_part={};directories={};objects_by_part={};records={}
    for n in range(6):
        directory=retained["directories"][n]
        raw,value=bounded_json(directory/"manifest.json",S.MANIFEST_CAP)
        manifests[n]=C.pin(raw);rows_by_part[n]=value["files"];directories[n]=directory
        objects_by_part[n]={m:retained["objects"][m] for m in S.part(schedule,n)["targets"]}
    for artifact in delivered["parts"]:
        number=artifact["partition"];part=S.part(schedule,number);directory=products/artifact["artifact_name"]
        C.need(directory.is_dir() and not directory.is_symlink()
               and set(p.name for p in directory.iterdir())=={"manifest.json","payload","evidence"},"Exact complete current suffix product")
        raw,value=bounded_json(directory/"manifest.json",S.MANIFEST_CAP)
        C.need(value.get("schema")=="p196.public-full.same-run-shared-products.v1"
           and value.get("status")=="COMPLETE_CURRENT_SHARED_COMPILATION_BATCH"
           and type(value.get("partition")) is int and value["partition"]==number,"Successful exact current suffix partition")
        for key,want in (("selection",C.pin(C.encoded(schedule))),("source",source),("runtime_key",runtime_key),("targets",part["targets"])):
            same(value.get(key),want,"Exact current suffix "+key)
        for key in PROVIDER_KEYS:same(value["provider"][key],provider[key],"Same current suffix provider "+key)
        C.need(value["provider"]["GITHUB_JOB"]==S.job(number),"Exact suffix producer job")
        C.need(value["kernel_replay_acceptance"] is False and value["private_cache"] is False
           and type(value["inherited_replay_keys"]) is int and value["inherited_replay_keys"]==0,"No inherited or producer replay credit")
        same(value["predecessor_manifests"],{str(n):manifests[n] for n in part["predecessors"]},"Original identities and current predecessor manifests stay explicit")
        prior=S.prefix_rows(rows_by_part,part["predecessors"])
        same(value["prerequisite_inventory"],C.pin(C.encoded(prior)),"Whole original/current prerequisite bytes")
        C.successful(value["compile_command"]);same(value["compile_command"]["argv"],S.command(schedule,number),"Literal scheduled native command")
        S.validate_calls(value["compiled_calls"],value["native_context"],schedule,number,source,runtime_key,S.module_pins(files))
        observed=P.census(directory/"payload",set(part["targets"]),caps);same(observed,value["files"],"Every current output byte")
        C.need(type(value["file_count"]) is int and value["file_count"]==len(observed)
           and type(value["total_bytes"]) is int and value["total_bytes"]==sum(r["identity"]["bytes"] for r in observed.values()),"Complete current output counts")
        proof=validate_current_evidence(directory,value,queries,schedule,number,source,runtime_key,provider,
              root_pin,controls_pin,configuration_pin,files,toolchain,retained["manifest"])
        validate_fixture_reports(directory/"evidence")
        expected=prerequisite_barrier(number,source,source_correspondence,schedule,root_pin,controls_pin,retained,records,objects_by_part)
        _,execution=bounded_json(directory/"evidence/execution.json")
        C.match(directory/"evidence/resume-prerequisite-barrier.json",execution["prerequisite_barrier"],16777216)
        same(bounded_json(directory/"evidence/resume-prerequisite-barrier.json")[1],expected,"Whole earlier barrier independently reconstructed")
        manifests[number]=C.pin(raw);rows_by_part[number]=observed;objects_by_part[number]=proof["objects"];directories[number]=directory
        records[number]={"partition":number,"artifact":artifact,"manifest":C.pin(raw),"evidence":proof["evidence"],
                         "execution":proof["execution"],"queries":proof["queries"]}
    barrier=prerequisite_barrier(index,source,source_correspondence,schedule,root_pin,controls_pin,retained,records,objects_by_part)
    if index==S.BATCHES:
        C.need(len(barrier["objects"])==7768 and barrier["retained_compilations"]==1307 and barrier["fresh_compilations"]==6461
           and barrier["fresh_public_queries"]==1031 and barrier["fresh_query_modules"]==242,
           "Complete current7768 cover and all1031 fresh queries before final restoration")
    required=S.predecessors(index);combined=S.prefix_rows(rows_by_part,required)
    prefix={"schema":"p196.public-full.complete-shared-prefix.v1",
      "received":[{"partition":n,"manifest":manifests[n],"scope":"ORIGINAL_VALIDATED_COMPILATION" if n<6 else "CURRENT_FRESH_COMPILATION"} for n in required],
      "manifests":{str(n):manifests[n] for n in required},"files":combined,"modules":barrier["modules"],
      "compilation_owners":{m:schedule["module_owners"][m] for m in barrier["modules"]},
      "inverse":"All six retained partition manifests and the original bridge stay original; disjoint current manifests retain their actual current source and provider.",
      "kernel_replay_acceptance":False,"inherited_replay_keys":0,"Root_acceptance":None}
    return prefix,barrier,{n:directories[n] for n in required}


def restore(products,destination,schedule,index,source,source_correspondence,runtime_key,provider,caps,evidence,delivered,
            root,root_pin,controls_pin,configuration_pin,files,oldfiles,original104files,queries,toolchain,selection):
    destination=Path(destination);C.need(not destination.exists() and not destination.is_symlink(),"Absent build before complete provenance")
    prefix,barrier,directories=validate_prefix(products,schedule,index,source,source_correspondence,runtime_key,provider,caps,delivered,
       root,root_pin,controls_pin,configuration_pin,files,oldfiles,original104files,queries,toolchain,selection)
    C.atomic(Path(evidence)/"resume-prerequisite-barrier.json",barrier,initial=True)
    install_payloads(destination,directories,prefix["files"],prefix["modules"],barrier["objects"],caps,toolchain)
    return prefix,barrier


def seal_product(product,evidence,root_pin,controls_pin,configuration_pin,objects,bridge_pin):
    product=Path(product);evidence=Path(evidence);_,value=bounded_json(product/"manifest.json",S.MANIFEST_CAP)
    C.need("resume_proof" not in value and "clean_proof" not in value and not (product/"evidence").exists(),"One first current suffix proof seal")
    _,execution=bounded_json(evidence/"execution.json")
    C.need(execution["status"]=="PASSED_CURRENT_SUFFIX_BATCH_ONLY" and execution["final_cleanup"]=={"killed":[],"remaining":{}},
           "Only a fully finished current suffix produces compilation evidence")
    census=ordinary_census(evidence);(product/"evidence").mkdir(mode=0o700)
    for name,pin in census.items():
        target=product/"evidence"/name;target.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(evidence/name,target);C.match(target,pin,1073741824)
    same(ordinary_census(product/"evidence"),census,"Whole suffix evidence copied and rehashed")
    value["resume_proof"]={"schema":"p196.resume06.same-run-compile-proof.v1","configuration":configuration_pin,
      "controls":controls_pin,"Root_input":root_pin,"evidence":census,"objects":objects,"retained_bridge":bridge_pin,
      "original_endpoint_requests":0,"historical_object_reuse":1307,"inherited_replay_credit":0}
    C.need(len(C.encoded(value))<=S.MANIFEST_CAP,"Whole current suffix manifest bound")
    return C.atomic(product/"manifest.json",value)
