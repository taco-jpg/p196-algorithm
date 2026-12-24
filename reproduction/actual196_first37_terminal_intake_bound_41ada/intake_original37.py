"""Intake the original First37 artifact without a solver or proof execution.

Binding to the actual original First37 run is required before this source can execute.
The complete saved query is read once by the unchanged bounded reader. Completed
terminals use direct37_records.checked_terminal unchanged. UNKNOWN uses the
separately documented query-only derivative, never a fabricated native verdict.
No candidate export, mathematical proof, or solver state is produced here.
"""
import argparse
import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import resource
import shutil
import stat
import sys
import time
import zipfile

HERE = Path(__file__).resolve().parent
READERS = HERE / "reader_sources"
REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "research/41ada-actual196-direct37"
WORKFLOW = ".github/workflows/research-41ada-direct37-construct.yml"
SOURCE_COMMIT = "8d91d3b8cb0c5ff5a715035e8bdcfba575d3b26a"
ORIGINAL_RUN = 51686311290
MANIFEST_SHA = "f8b73d9b75894de5412b802593e8aa1ba4acf67d09c51ebd880f2f4bd3ff554b"
DISPATCH_SHA = "e21381fc938709d303e30502af685fe36345b9a5137872b486848b83b71356c4"
PREPARATION_SOURCE_COMMIT = "38bad4607aced8766ba66691a128bdd0311f8a04"
if ORIGINAL_RUN is None:
    raise RuntimeError("UNBOUND_SOURCE_ONLY_FIRST37_TEMPLATE_NO_INTAKE")
DRIVER_SHA = "1e2083cc46390d01dde6e0b18f37b2b6c6ac893b259e4551a4de29aef679c2c8"
BINDING_SHA = "e4cdd1252d79957da80c3df2c1ae56191c3f61a50d8ca20d50ce6c7404ccb09e"
PROOF_READBACK_SHA = "1600e8152cbfd501d371eabc0214f4486049ecaaa1b20c2d3206a32f2f4d336a"
OLD_QUERY_SHA = "1fbce1790d8c04b22d91a29ae0fad9c28f061b9f6dc9713f47bb5a0e9b32ed39"
ANCHOR_READBACK_SHA = "b4d026894137d12f043fe739f7e2b0e9d02e6fb8ccde3a8ac49ad56091d3c1cc"
ORDER = "anchor20-symbol19-source-major-first-occurrence"
CANDIDATE_ADAPTER = {
    "status": "PENDING_DISTINCT37_CANDIDATE_CONSUMER",
    "consumer": None, "reuses_first38_candidate_adapter": False,
    "candidate_export_performed": False, "formal_certificate_available": False,
}
READER_SHA = {
    "intake_preparation": "5d700cb1fe7d930d968374ed37a9aa93e75d66cefeafb6903cea8b98a9055b82",
    "resume_protocol": "f72945e8cd298b0e383ac71e4f06df1b42f09ea0c167e39d4db1c503f368baa6",
    "sparse_dataset_journal": "85e86327148f71b1e45721b4bdad244d9d2573bfe48360fab677d7ddeb53fe2c",
    "warm_ice_records_sparse": "96dc25f9077d97a2a92e77316a1652d51ae4101996e6f04c587533cb74957396",
    "direct_query_stream": "cd8705043569d198609f58cae9ca162191fb44b502f200a9da300ab1b1989df5",
    "source_union_gate": "b47f8d2f9c165de9958e45b27947c5e4c1099198d254e5728e7c7e7577e33726",
    "incoming_profile_gate": "2318dc35aa75ecb6a87cf3e6b46f4483dec921d3678948dfcee924f72b1c5543",
    "native_proof_capture": "a04de27d55cb72e1c87575107af25051fa6db24074f6aa12a382bb384005f3ea",
    "anchored_successor_gate": "d8f3295e6bacdf1b98ff275ff86a82a301d0a4a00d8e23b21547327a097f8d9b",
    "direct37_records": "c85ff5b79aa418f9e2b441bcfab38de2f743d6a2b541492fad97bf835b257dcb",
    "unknown_query37": "dad133d93f53b837913df1a4541a80a17a4fb71617d45cbba85b997e86733393",
}
INDEPENDENT_MANIFEST_SHA = "7e2d3ca78e82c26fddae6a23748453bca47364fcbafa8856aa1add3fc0bcb307"
MAX_ARCHIVE = 4 * 1024**3
MAX_EXPANDED = 8 * 1024**3
MAX_MEMBERS = 4096
MAX_SMALL = 16 * 1024**2
CHUNK = 1024**2
RUN_PREFIX = "workspace/scratch/41adaf5a294f/dfa196_search/runs/direct37_actions_%d_1/" % ORIGINAL_RUN
WORKSPACE_PREFIX = "workspace/scratch/41adaf5a294f/"
PACKAGE_SUFFIX = "reproduction/actual196_direct37_41ada/"
RESOURCES = {"memory_mib": 6144, "total_seconds": 1800, "solve_seconds": 1500, "storage_reserve_mib": 512}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def exact(left, right):
    return json.dumps(left, sort_keys=True, separators=(",", ":"), allow_nan=False) == json.dumps(
        right, sort_keys=True, separators=(",", ":"), allow_nan=False)


def strict_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, "Duplicate JSON key: " + key)
            result[key] = value
        return result
    def bad_constant(value):
        raise ValueError("Nonfinite JSON value: " + value)
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=bad_constant)


def small(path):
    path = Path(path)
    need(path.is_file() and not path.is_symlink(), "Missing regular small file: " + str(path))
    need(path.stat().st_size <= MAX_SMALL, "Small file is too large: " + str(path))
    return path.read_bytes()


def json_file(path):
    return strict_json(small(path))


def sha_file(path):
    value, count = hashlib.sha256(), 0
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(CHUNK), b""):
            value.update(block)
            count += len(block)
    return {"bytes": count, "sha256": value.hexdigest()}


def immutable(path, raw):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as handle:
        handle.write(raw)
        handle.flush()
        os.fsync(handle.fileno())


def dump(path, value):
    raw = (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()
    immutable(path, raw)
    return digest(raw)


def fields(actual, expected, label):
    need(isinstance(actual, dict), label + " is not an object")
    for key, value in expected.items():
        need(key in actual and exact(actual[key], value), label + " differs: " + key)


def pinned_readers():
    sys.dont_write_bytecode = True
    for name, expected in READER_SHA.items():
        need(digest(small(READERS / (name + ".py"))) == expected, "Reader source differs: " + name)
    need(digest(small(READERS / "source_manifest.json")) == INDEPENDENT_MANIFEST_SHA,
         "Original independent-checker source manifest differs")
    modules = {}
    for name in READER_SHA:
        path = READERS / (name + ".py")
        if name in sys.modules:
            existing = sys.modules[name]
            need(Path(getattr(existing, "__file__", "")).resolve() == path.resolve(),
                 "Unexpected preloaded reader module: " + name)
        else:
            spec = importlib.util.spec_from_file_location(name, path)
            module = importlib.util.module_from_spec(spec)
            sys.modules[name] = module
            spec.loader.exec_module(module)
        modules[name] = sys.modules[name]
    return modules


def original_metadata(metadata, source, artifact_id, artifact_sha):
    need(set(metadata) == {"run", "artifact"}, "Supply the two original GitHub metadata objects")
    run, artifact = metadata["run"], metadata["artifact"]
    need(source == SOURCE_COMMIT, "This helper is bound to the original First37 source")
    fields(run, {"id": ORIGINAL_RUN, "run_attempt": 1, "event": "push",
                 "status": "completed", "head_branch": BRANCH, "head_sha": source,
                 "path": WORKFLOW}, "Original First37 run")
    need(run.get("conclusion") in ("success", "failure", "timed_out", "cancelled"),
         "Original run is not terminal")
    need(isinstance(run.get("repository"), dict) and
         run["repository"].get("full_name") == REPOSITORY, "Original repository differs")
    fields(artifact, {"id": artifact_id, "expired": False,
                      "name": "p196-direct37-construction-%d-1" % ORIGINAL_RUN,
                      "digest": "sha256:" + artifact_sha}, "Original First37 artifact")
    size = artifact.get("size_in_bytes")
    need(type(size) is int and 0 < size <= MAX_ARCHIVE, "Original artifact exceeds size bound")
    origin = artifact.get("workflow_run")
    fields(origin, {"id": ORIGINAL_RUN, "head_sha": source, "head_branch": BRANCH},
           "Artifact/run linkage")
    if "repository_id" in origin:
        need(type(origin["repository_id"]) is int and origin["repository_id"] == run["repository"].get("id"),
             "Artifact repository ID differs")
    return run, artifact


def checked_packet(package, proof_raw, anchored_raw, modules):
    prep = modules["intake_preparation"]
    values = prep.check_packet(package, proof_raw, anchored_raw)
    manifest_raw, manifest, prepare_sha, proof, anchored, binding = values
    need(digest(manifest_raw) == MANIFEST_SHA, "Exact frozen First37 manifest differs")
    need(digest(proof_raw) == PROOF_READBACK_SHA, "Actual complete proof readback differs")
    need(digest(anchored_raw) == ANCHOR_READBACK_SHA, "Actual anchored4/16 readback differs")
    dispatch_raw = prep.package_file(package, "dispatch.json")
    need(digest(dispatch_raw) == DISPATCH_SHA, "Exact original constructor dispatch differs")
    dispatch = strict_json(dispatch_raw)
    fields(dispatch, {"schema": "p196-reviewed-anchored-successor-direct37-dispatch-v1",
                      "status": "READY_AFTER_ACCEPTED_LEAN_AND_RUNTIME_PREPARATION",
                      "dispatch_number": 1, "states": 37, "native_query_repeated": False,
                      "expected_parent_commit": PREPARATION_SOURCE_COMMIT,
                      "preparation_source_commit": PREPARATION_SOURCE_COMMIT,
                      "manifest_sha256": MANIFEST_SHA, "resources": RESOURCES,
                      "controls_repeated": False, "previous_completed_queries_repeated": False,
                      "p196_status": "UNRESOLVED"}, "Frozen constructor dispatch")
    raw_files = {}
    for name, key in [("preparation_pass.json", "preparation_receipt_sha256"),
                      ("source_review.json", "source_review_sha256"),
                      ("launch.py", "launch_source_sha256")]:
        raw = prep.package_file(package, name)
        need(digest(raw) == dispatch.get(key), "Frozen dispatch file differs: " + name)
        raw_files[name] = raw
    workflow = prep.package_file(package, "workflow_drafts/research-41ada-direct37-construct.yml")
    need(digest(workflow) == dispatch.get("workflow_source_sha256"), "Construction workflow differs")
    preparation = strict_json(raw_files["preparation_pass.json"])
    fields(preparation, {"status": "PASS_DIRECT37_ANCHORED_SUCCESSOR_RUNTIME_PREPARATION",
                         "source_commit": dispatch["preparation_source_commit"],
                         "manifest_sha256": MANIFEST_SHA, "source_sha256": manifest["files"],
                         "states": 37, "parent_states": 38, "source_groups": 30,
                         "closure_clauses": 16530676, "global_safety_clauses": 103120,
                         "anchored_clauses": 25477, "anchored_new_variables": 6477,
                         "anchored_successor_order": ORDER,
                         "anchored_order_lean_status": "FULL_PASS_4_SOURCE_16_ENDPOINTS",
                         "anchored_successor_gate": anchored["identity"],
                         "p196_native_queries": 0, "solver_calls": 0, "lean_started": False,
                         "controls_repeated": False, "incoming_profile_gate": proof["identity"]},
           "Original successful preparation receipt")
    review = strict_json(raw_files["source_review.json"])
    fields(review, {"status": "PASS_DIRECT37_CONSTRUCTION_SOURCE_REVIEW",
                    "source_sha256": {row["path"]: row["sha256"] for row in manifest["files"]},
                    "manifest_sha256": MANIFEST_SHA, "prepare_source_sha256": prepare_sha,
                    "launch_source_sha256": dispatch["launch_source_sha256"],
                    "workflow_source_sha256": dispatch["workflow_source_sha256"]},
           "Reviewed original constructor sources")
    driver_raw = prep.package_file(package, "source/dfa196_search/run_actual196_direct37.py")
    need(digest(driver_raw) == DRIVER_SHA, "Original constructor driver differs")
    tree = ast.parse(driver_raw)
    source_nodes = [node for node in tree.body if isinstance(node, ast.Assign)
                    and any(isinstance(t, ast.Name) and t.id == "SOURCES" for t in node.targets)]
    need(len(source_nodes) == 1, "Original driver source bindings are ambiguous")
    sources = ast.literal_eval(source_nodes[0].value)
    expected_sources = {name: {"path": value[0], "sha256": value[1]}
                        for name, value in sources.items()}
    expected_sources["independent_checker"] = json_file(READERS / "source_manifest.json")
    expected_sources["incoming_profile_lean_gate"] = proof["identity"]
    expected_sources["anchored_successor_lean_gate"] = anchored["identity"]
    return dict(manifest=manifest, manifest_raw=manifest_raw, prepare_sha=prepare_sha,
                proof=proof, anchored=anchored, binding=binding, dispatch=dispatch, dispatch_raw=dispatch_raw,
                files=raw_files, expected_sources=expected_sources)


def zip_inventory(archive):
    rows, seen, total = [], set(), 0
    with zipfile.ZipFile(archive) as source:
        infos = source.infolist()
        need(0 < len(infos) <= MAX_MEMBERS, "Archive member count is outside its bound")
        for item in infos:
            name = item.filename
            need(isinstance(name, str) and 0 < len(name) <= 1024 and
                 "\\" not in name and "\0" not in name and not name.startswith("/"),
                 "Unsafe archive name")
            stripped = name[:-1] if item.is_dir() else name
            parts = PurePosixPath(stripped).parts
            need(parts and all(x not in ("", ".", "..") for x in stripped.split("/")) and
                 str(PurePosixPath(stripped)) == stripped, "Noncanonical archive path")
            need(name not in seen, "Duplicate archive member")
            seen.add(name)
            mode = stat.S_IFMT(item.external_attr >> 16)
            need(mode in ((0, stat.S_IFDIR) if item.is_dir() else (0, stat.S_IFREG)),
                 "Symlink or special archive member")
            need(not item.flag_bits & 1 and item.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                 "Encrypted or unsupported archive member")
            need(0 <= item.file_size <= MAX_ARCHIVE and 0 <= item.compress_size <= MAX_ARCHIVE,
                 "Archive member exceeds bound")
            total += item.file_size
            need(total <= MAX_EXPANDED, "Expanded archive exceeds bound")
            rows.append({"path": name, "directory": item.is_dir(), "bytes": item.file_size,
                         "compressed_bytes": item.compress_size, "crc32": "%08x" % item.CRC})
    files = {row["path"] for row in rows if not row["directory"]}
    need(RUN_PREFIX + "run.json" in files and RUN_PREFIX + "config.json" in files,
         "Archive has no original First37 run/config")
    need(all(name.startswith(RUN_PREFIX) for name in files
             if "/dfa196_search/runs/" in name), "Archive contains another native attempt")
    return rows, total


def copy_original(source, target, expected):
    value, count = hashlib.sha256(), 0
    with Path(source).open("rb") as src, Path(target).open("xb") as dst:
        for block in iter(lambda: src.read(CHUNK), b""):
            dst.write(block)
            value.update(block)
            count += len(block)
        dst.flush()
        os.fsync(dst.fileno())
    need({"bytes": count, "sha256": value.hexdigest()} == expected, "Preserved original ZIP differs")


def extract_original(archive, target, rows):
    by_name = {row["path"]: row for row in rows}
    with zipfile.ZipFile(archive) as source:
        for item in source.infolist():
            path = target / item.filename
            if item.is_dir():
                path.mkdir(parents=True, exist_ok=True)
                continue
            path.parent.mkdir(parents=True, exist_ok=True)
            value, count = hashlib.sha256(), 0
            with source.open(item) as src, path.open("xb") as dst:
                for block in iter(lambda: src.read(CHUNK), b""):
                    count += len(block)
                    need(count <= item.file_size, "Archive member exceeded declared size")
                    value.update(block)
                    dst.write(block)
                dst.flush()
                os.fsync(dst.fileno())
            need(count == item.file_size, "Original member size differs")
            by_name[item.filename]["sha256"] = value.hexdigest()
    return rows


def find_member(rows, suffix):
    matches = [row["path"] for row in rows if not row["directory"] and
               (row["path"] == suffix or row["path"].endswith("/" + suffix))]
    need(len(matches) == 1, "Missing or ambiguous original member: " + suffix)
    return matches[0]


def check_outer_members(members, rows, packet):
    raw_files = dict(packet["files"], **{"manifest.json": packet["manifest_raw"],
                                       "dispatch.json": packet["dispatch_raw"]})
    for name in ("manifest.json", "dispatch.json", "preparation_pass.json", "source_review.json"):
        member = find_member(rows, PACKAGE_SUFFIX + name)
        need(small(members / member) == raw_files[name], "Original packaged metadata differs: " + name)
    preparation_zip = members / (WORKSPACE_PREFIX + "direct37_preparation_original.zip")
    preparation_pin = packet["dispatch"]["preparation_artifact"]
    need(sha_file(preparation_zip) == {"bytes": preparation_pin["bytes"], "sha256": preparation_pin["sha256"]},
         "Retained original preparation archive differs")
    prep = sys.modules["intake_preparation"]
    payloads = {"manifest.json": ("manifest.json", packet["manifest_raw"]),
                "direct37_preparation_receipt.json": (
                    "direct37_preparation_receipt.json", packet["files"]["preparation_pass.json"])}
    for name in ("actions_preflight.json", "direct_actions_preflight.json",
                 "materialization_receipt.json", "direct_overlay_receipt.json"):
        payloads[name] = (WORKSPACE_PREFIX + name, small(members / (WORKSPACE_PREFIX + name)))
    prep.check_receipts(payloads, packet["manifest_raw"], packet["manifest"], packet["prepare_sha"],
                        packet["proof"], packet["anchored"], packet["binding"], packet["dispatch"]["preparation_source_commit"])
    receipt_raw = small(members / (WORKSPACE_PREFIX + "direct37_dispatch_receipt.json"))
    receipt = strict_json(receipt_raw)
    dispatch = packet["dispatch"]
    fields(receipt, {"status": "LAUNCHING_ONE_REVIEWED37_ANCHORED_SUCCESSOR_QUERY",
                     "run_id": str(ORIGINAL_RUN), "run_attempt": "1", "source_commit": SOURCE_COMMIT,
                     "manifest_sha256": MANIFEST_SHA,
                     "preparation_receipt_sha256": dispatch["preparation_receipt_sha256"],
                     "source_review_sha256": dispatch["source_review_sha256"],
                     "dispatch_sha256": digest(packet["dispatch_raw"]), "resources": RESOURCES,
                     "incoming_profile_gate": packet["proof"]["identity"],
                     "anchored_successor_gate": packet["anchored"]["identity"],
                     "anchored_successor_order": ORDER,
                     "native_state_reused": False, "previous_queries_repeated": False,
                     "controls_repeated": False, "p196_status": "UNRESOLVED"}, "Original launch receipt")
    fields(receipt["original_preparation_readback"],
           {"artifact_id": preparation_pin["id"], "artifact_bytes": preparation_pin["bytes"],
            "artifact_sha256": preparation_pin["sha256"],
            "receipt_sha256": dispatch["preparation_receipt_sha256"],
            "original_receipt_bytes_equal": True, "control_replay": False},
           "Original preparation-byte comparison")
    command = receipt.get("command")
    need(isinstance(command, list) and command and isinstance(command[0], str) and command[0].startswith("/"),
         "Original launch interpreter is absent")
    binding = packet["binding"]
    expected_command = [
        "/workspace/scratch/41adaf5a294f/dfa196_search/run_actual196_direct37.py",
        "--run-dir", "/workspace/scratch/41adaf5a294f/dfa196_search/runs/direct37_actions_%d_1" % ORIGINAL_RUN,
        "--states", "37", "--memory-mib", "6144", "--total-seconds", "1800",
        "--solve-seconds", "1500", "--storage-reserve-mib", "512",
        "--samples", "/workspace/scratch/41adaf5a294f/" + binding["samples"]["path"],
        "--samples-sha256", binding["samples"]["sha256"],
        "--probe-cache", "/workspace/scratch/41adaf5a294f/" + binding["cache"]["path"],
        "--probe-cache-sha256", binding["cache"]["sha256"],
    ]
    need(command[1:] == expected_command, "Original launch command differs")
    return receipt


def check_run_records(rd, packet, modules):
    cfg, run = json_file(rd / "config.json"), json_file(rd / "run.json")
    protocol = modules["resume_protocol"]
    config_sha = protocol.sha(protocol.enc(cfg))
    binding = packet["binding"]
    fields(cfg, {"base": 10, "seed": 196, "states": 37, "states_include_all_pair_reading_states": True,
                 "required_sink": False, "solver": "cadical195", "python_sat": "1.8.dev24",
                 "sources": packet["expected_sources"], "dataset_sha256": binding["samples"]["sha256"],
                 "probe_cache_sha256": binding["cache"]["sha256"],
                 "direct_closure_binding_sha256": BINDING_SHA,
                 "retained_completed_refinements": 6805, "full_original_closure": True,
                 "global_safety_monitor": True, "four_case_constraints": False, "native_proof_logging": True,
                 "compressed_datasets": True, "compact_clause_storage": True,
                 "dataset_storage_scheme": "p196-sparse-dataset-journal-v1", "dataset_checkpoint_interval": 128,
                 "memoized_negative_probes": True, "prefix_exclusions": "explicit_new_common_suffix_213",
                 "closure_representation": "shared-native-incoming-profile-source-sets-before-output",
                 "incoming_profile_gate": binding["incoming_profile_gate"],
                 "anchored_successor_gate": binding["anchored_successor_gate"],
                 "anchored_successor_order": ORDER,
                 "native_search_state_reused": False, "native_learned_clauses_restored": False,
                 "recovery_mode": "new_process_from_saved_constraints_with_full_original_closure",
                 "parent_logical_query_sha256": binding["final_logical_query_sha256"]},
           "Original configuration")
    fields(run, {"config_sha256": config_sha, "driver_sha256": DRIVER_SHA,
                 "owner_guard_sha256": READER_SHA["resume_protocol"],
                 "records_checker_sha256": READER_SHA["direct37_records"],
                 "memory_mib": 6144, "total_seconds": 1800.0, "single_solve_seconds": 1500.0,
                 "storage_reserve_bytes": 512 * 1024**2,
                 "retained_completed_refinements": 6805, "lean_theorem": False,
                 "mathematical_status": "UNRESOLVED", "exact_native_resume_available": False,
                 "native_search_state_reused": False, "native_learned_clauses_restored": False,
                 "native_restart": False, "phase": "FINISHED",
                 "parent_logical_query_sha256": binding["final_logical_query_sha256"],
                 "recovery_mode": "new_process_from_saved_constraints_with_full_original_closure"},
           "Original terminal run record")
    need(run.get("outcome") in ("UNKNOWN", "UNSAT_COMPUTED_UNFORMALIZED", "CANDIDATE_EXACT_CHECK_PASSED"),
         "Unrecognized original native outcome")
    for name, key in [
        ("samples.json", "dataset_sha256"), ("initial_probe_cache.json", "probe_cache_sha256"),
        ("prefix_certificate.json", "prefix_certificate_sha256"),
        ("prefix_exclusion_report.json", "prefix_exclusion_report_sha256"),
        ("prefix_exclusion_core_receipt.json", "prefix_exclusion_core_receipt_sha256"),
    ]:
        need(sha_file(rd / name)["sha256"] == cfg.get(key), "Original input/record differs: " + name)
    need(cfg["prefix_certificate_sha256"] == "50ca9bb6c4347103e1f828e462e317ffe68f5ee31b364abcd72f6d407a2ac4fb",
         "Original twenty-anchor certificate differs")
    need(cfg["prefix_exclusion_report_sha256"] == packet["expected_sources"]["prefix_exclusion_report"]["sha256"]
         and cfg["prefix_exclusion_core_receipt_sha256"] == packet["expected_sources"]["prefix_lemma_receipt"]["sha256"],
         "Original prefix evidence source bindings differ")
    modules["warm_ice_records_sparse"].validate_config(cfg, json_file(rd / "prefix_certificate.json")["prefixes"])
    need(exact(cfg.get("sample_provenance"), json_file(rd / "samples.json").get("continuation_provenance")),
         "Recovered sample provenance differs")
    need(sha_file(rd / "worker.log")["sha256"] == run.get("worker_log_sha256"), "Original worker log differs")
    created = []
    for name in ("queries", "query_commits", "datasets", "candidates", "refinements",
                 "validation", "discovered_evidence"):
        path = rd / name
        if not path.exists():
            path.mkdir()
            created.append(name)
    return cfg, run, created


def inspect_outcome(rd, cfg, run, github_run, modules):
    outcome = run["outcome"]
    if outcome == "UNKNOWN":
        history = modules["unknown_query37"].audit_unknown_history(rd, cfg)
        candidates = sorted((rd / "candidates").glob("*.json"))
        need([p.name for p in candidates] in ([], ["000000.json"]), "Unknown run has extra candidate records")
        classification = "UNKNOWN_NO_VALIDATED_CANDIDATE"
        if candidates:
            classification = "UNKNOWN_WITH_UNVALIDATED_SAVED_CANDIDATE"
        terminal = json_file(rd / "terminal.json") if (rd / "terminal.json").is_file() else None
        native_proof_checked = False
        candidate_ready = False
    else:
        fields(github_run, {"conclusion": "success"}, "Completed native verdict workflow")
        fields(run, {"exit_code": 0, "stop_reason": None}, "Completed native verdict process")
        terminal = modules["direct37_records"].checked_terminal(rd, cfg)
        need(terminal["outcome"] == outcome, "Run and checked terminal verdict differ")
        history = {k: terminal[k] for k in ("iteration", "query_sha256", "total_clauses",
                                          "total_variables", "config_sha256", "native_proof_sha256")}
        native_proof_checked = True
        candidate_ready = False
        classification = ("SAVED_EXACT_CANDIDATE_PENDING_DISTINCT37_INTAKE"
                          if outcome == "CANDIDATE_EXACT_CHECK_PASSED" else
                          "COMPUTATIONAL_UNSAT_WITH_UNCHECKED_NATIVE_REFUTATION")
    need(history["query_sha256"] != OLD_QUERY_SHA and history["iteration"] == 0,
         "Original37 cannot reuse the completed38 query")
    need(type(history["total_clauses"]) is int and history["total_clauses"] >= 16530676 + 103120 + 25477
         and type(history["total_variables"]) is int and history["total_variables"] > 0,
         "Saved full query has invalid counts")
    return {"outcome": outcome, "classification": classification, "query": history,
            "terminal": terminal, "native_proof_byte_integrity_checked": native_proof_checked,
            "native_refutation_proof_checked": False,
            "candidate_ready_for_existing_intake": candidate_ready,
            "saved_candidate_has_three_completed_original_checks": outcome == "CANDIDATE_EXACT_CHECK_PASSED",
            "candidate_exact_checks_repeated_here": False, "candidate_exported": False,
            "p196_status": "UNRESOLVED", "lean_theorem": False}


def main():
    need(__debug__ and sys.flags.optimize == 0, "Existing reader assertions must stay enabled")
    resource.setrlimit(resource.RLIMIT_AS, (1024**3,) * 2)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", type=Path, required=True)
    parser.add_argument("--artifact-id", type=int, required=True)
    parser.add_argument("--artifact-sha256", required=True)
    parser.add_argument("--run-metadata", type=Path, required=True)
    parser.add_argument("--source-commit", required=True)
    parser.add_argument("--package", type=Path, required=True)
    parser.add_argument("--proof-readback", type=Path, required=True)
    parser.add_argument("--anchored-proof-readback", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    need(len(args.artifact_sha256) == 64 and all(c in "0123456789abcdef" for c in args.artifact_sha256)
         and args.artifact_id > 0, "Invalid original artifact identity")
    need(not args.output.exists() and not args.output.resolve().is_relative_to(args.package.resolve()),
         "Use a fresh output directory outside the frozen package; never repeat a completed intake")
    metadata_raw, proof_raw = small(args.run_metadata), small(args.proof_readback)
    anchored_raw = small(args.anchored_proof_readback)
    github_run, artifact = original_metadata(strict_json(metadata_raw), args.source_commit,
                                             args.artifact_id, args.artifact_sha256)
    need(args.artifact.is_file() and args.artifact.stat().st_size == artifact["size_in_bytes"],
         "Original archive file size differs from metadata")
    actual_archive = sha_file(args.artifact)
    need(actual_archive == {"bytes": artifact["size_in_bytes"], "sha256": args.artifact_sha256},
         "Exact original ZIP bytes differ")
    modules = pinned_readers()
    packet = checked_packet(args.package, proof_raw, anchored_raw, modules)
    rows, expanded = zip_inventory(args.artifact)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    need(shutil.disk_usage(args.output.parent).free >= expanded + artifact["size_in_bytes"] + 64 * 1024**2,
         "Insufficient space for exact original archive and evidence preservation")
    args.output.mkdir()
    started = time.monotonic()
    copied_archive = args.output / "original_artifact.zip"
    copy_original(args.artifact, copied_archive, actual_archive)
    immutable(args.output / "original_run_metadata.json", metadata_raw)
    immutable(args.output / "accepted_proof_readback.json", proof_raw)
    immutable(args.output / "accepted_anchored_proof_readback.json", anchored_raw)
    immutable(args.output / "frozen_manifest.json", packet["manifest_raw"])
    immutable(args.output / "frozen_dispatch.json", packet["dispatch_raw"])
    try:
        members = args.output / "members"
        members.mkdir()
        rows = extract_original(copied_archive, members, rows)
        dump(args.output / "original_member_inventory.json",
             {"archive": actual_archive, "expanded_bytes": expanded, "members": rows,
              "crc_checked_by_streaming_every_member": True})
        launch = check_outer_members(members, rows, packet)
        rd = members / RUN_PREFIX
        cfg, run, created_dirs = check_run_records(rd, packet, modules)
        result = inspect_outcome(rd, cfg, run, github_run, modules)
        # Existing readers already checked the separate copied 9/62 and 4/16 evidence.
        need(exact(cfg["sources"]["incoming_profile_lean_gate"], packet["proof"]["identity"]),
             "Actual copied proof identity differs from the accepted readback")
        need(exact(cfg["sources"]["anchored_successor_lean_gate"], packet["anchored"]["identity"]),
             "Actual copied4/16 identity differs from the accepted readback")
        result.update({
            "schema": "p196-original-first37-artifact-and-terminal-intake-v1",
            "status": "PASS_ORIGINAL_ARTIFACT_AND_COMPLETE_QUERY_RECORDS",
            "source_commit": SOURCE_COMMIT, "run_id": ORIGINAL_RUN, "run_attempt": 1,
            "artifact_id": args.artifact_id, "artifact_bytes": artifact["size_in_bytes"],
            "artifact_sha256": args.artifact_sha256, "github_conclusion": github_run["conclusion"],
            "manifest_sha256": MANIFEST_SHA, "dispatch_sha256": digest(packet["dispatch_raw"]),
            "proof_readback_sha256": PROOF_READBACK_SHA,
            "anchored_proof_readback_sha256": ANCHOR_READBACK_SHA,
            "anchored_successor_gate": packet["anchored"]["identity"],
            "anchored_successor_order": ORDER,
            "incoming_profile_gate": packet["proof"]["identity"],
            "run": run, "dispatch_receipt": launch,
            "query_compressed": sha_file(rd / "queries/000000.json.gz"),
            "dataset_storage": json_file(rd / "dataset_storage/000000.json"),
            "original_member_count": len(rows), "empty_reader_directories_created": created_dirs,
            "reader_source_sha256": READER_SHA, "intake_source_sha256": digest(Path(__file__).read_bytes()),
            "original_first35_auditor_sha256": "588ac385c57ce12246b5afc84e2e78147ad992bb9f52aae3203e734312984438",
            "candidate_intake_route": CANDIDATE_ADAPTER,
            "execution": {"native_queries": 0, "solver_calls": 0, "Lean_calls": 0,
                          "proof_replays": 0, "semantic_control_replays": 0,
                          "candidate_exports": 0, "query_emissions": 0,
                          "original_query_scans": 1},
            "duplicate_native_query_forbidden": True, "elapsed_seconds": time.monotonic() - started,
        })
        for name, row in READER_SHA.items():
            need(digest(small(READERS / (name + ".py"))) == row, "Reader changed during intake")
        result_sha = dump(args.output / "original_terminal_readback.json", result)
    except Exception as exc:
        dump(args.output / "intake_incomplete.json",
             {"status": "INCOMPLETE_NO_TERMINAL_ACCEPTANCE", "error_type": type(exc).__name__,
              "error": str(exc), "source_commit": SOURCE_COMMIT, "run_id": ORIGINAL_RUN,
              "artifact": actual_archive, "solver_calls": 0, "Lean_calls": 0,
              "native_queries": 0, "candidate_exported": False, "p196_status": "UNRESOLVED"})
        raise
    print(json.dumps({"status": result["status"], "outcome": result["outcome"],
                      "classification": result["classification"],
                      "readback": str(args.output / "original_terminal_readback.json"),
                      "sha256": result_sha, "p196_status": "UNRESOLVED"}, sort_keys=True))


if __name__ == "__main__":
    main()

