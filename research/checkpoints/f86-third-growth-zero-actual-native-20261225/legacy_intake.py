"""Read-only identity bridge for 51 accepted inputs and one retained finite object.
No process launch, ledger update, provider download, or proof evaluation occurs here.
"""
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import stat
import sys

FINITE = "ThirdGrowthZeroSupport"
BRIDGE = "P196.Actual196NongrowthAdjacency.OuterElevenTenNinthZeroThirdGrowth"
OLD_ROOTS = ["P196.Actual196NongrowthAdjacency.OuterElevenActual196Residual",
             "P196.Direct196Nongrowth.FocusedTenIncomingDeepCases"]
LEGACY_COMMIT = "d337a52613b1529189da095104c3d49ad02a49f3"
LEGACY_ROOT = "reports/research/Serotine91DirectClockActualTenNineEighth/51732879304_1/"
INTAKE_MANIFEST_SHA = "d3fcc3802819016ba069125673c73e99aab2169112a2c67d641fc0da5f80106d"
INTAKE_INPUT_SHA = "bf2c3ef361b366db6655c8a44ba06d08946959a1f8aed3da57de9eea325fdd59"
RUNTIME_SHA = "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
FINITE_SOURCE_SHA = "18523e78391614c14f894c30d460f19f8d9c0c093ee58de399e3f9180e811eb0"
FINITE_OBJECT_SHA = "fe473d51b08633e10b20a03384be6219179e3fc11be0d29cca6ca890e76e0c4a"
FINITE_OBJECT_GIT = "844ff723f225c73ed61cb00841713a8467f2aeab"
FINITE_OBJECT_BYTES = 230248
TOOLCHAIN = b"leanprover/lean4:v4.19.0"

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def git_blob(path):
    path = Path(path)
    h = hashlib.sha1(("blob " + str(path.stat().st_size) + "\0").encode())
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1048576), b""):
            h.update(chunk)
    return h.hexdigest()

def regular(path):
    return path.is_file() and not path.is_symlink() and path.resolve(strict=True) == path

def relative(name):
    need(isinstance(name, str) and name and "\\" not in name and "\0" not in name,
         "Invalid relative evidence path")
    p = Path(name)
    need(not p.is_absolute() and ".." not in p.parts and p.as_posix() == name,
         "Unsafe or noncanonical evidence path")
    return p

def unique_object(pairs):
    out = {}
    for key, value in pairs:
        need(key not in out, "Duplicate JSON field: " + key)
        out[key] = value
    return out

def read_json(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique_object)

def load_baseline(path):
    spec = importlib.util.spec_from_file_location("third_growth_original41_authority", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module

def check_file(path, spec):
    need(regular(path) and path.stat().st_size == spec["bytes"]
         and digest(path) == spec["sha256"], "Exact byte identity differs: " + str(path))
    blob = spec.get("git_blob", spec.get("git_blob_sha1"))
    if blob is not None:
        need(git_blob(path) == blob, "Exact Git identity differs: " + str(path))

def legacy_path(intake, spec):
    need(spec["kind"] == "repository_file" and spec["repository"] == "taco-jpg/p196-algorithm"
         and spec["commit"] == LEGACY_COMMIT and spec["path"].startswith(LEGACY_ROOT),
         "Legacy provider is not the authenticated original publication")
    return intake / "original/legacy" / relative(spec["path"][len(LEGACY_ROOT):])

def original_key(obj, trace):
    h = hashlib.sha256(TOOLCHAIN)
    for path in (obj, trace):
        with path.open("rb") as stream:
            for chunk in iter(lambda: stream.read(1048576), b""):
                h.update(chunk)
    return h.hexdigest()

def validate_finite_runtime(packet, pins):
    intake = packet / "intake"
    receipt = read_json(intake / "original/finite/LOCAL_DIAGNOSTIC_RECEIPT.json")
    result = read_json(intake / "original/finite/STANDALONE_RESULT.json")
    before = read_json(intake / "original/finite/LOCAL_RUNTIME_BEFORE.json")
    runtime = read_json(packet / "runtime_manifest.json")
    need(digest(packet / "runtime_manifest.json") == RUNTIME_SHA
         and result["receipt"] == receipt
         and result["status"] == receipt["status"] == "PASS_STANDALONE_FINITE_LEMMA_COMPILE_ONLY"
         and result["source_commit"] == "65a115ad2c98bd6daa4977e443af59da71b8582b"
         and result["precompile_commit"] == "38898cfe99cdad33d400916ea1dc4a1cfc8d88d0"
         and result["axioms"] == ["propext"]
         and receipt["returncode"] == 0 and receipt["timeout"] is False
         and 0 < receipt["seconds"] < pins["limits"]["wall_seconds"]
         and receipt["limits"] == pins["limits"]
         and receipt["lean_processes_started"] == 1
         and receipt["checker_processes"] == receipt["official_replays"] ==
             receipt["project_imports"] == receipt["accepted_project_objects"] ==
             receipt["canonical_key_updates"] == 0
         and receipt["full_actual196_module_compiled"] is False
         and receipt["inherited_runtime_admission"] is False,
         "Original finite compile status/scope was changed")
    need(receipt["source"] == {"kind": "file", "bytes": 4944, "mode": 0o444,
                              "sha256": FINITE_SOURCE_SHA}
         and receipt["object"] == {"kind": "file", "bytes": FINITE_OBJECT_BYTES,
                                   "mode": 0o644, "sha256": FINITE_OBJECT_SHA}
         and receipt["source_records_unchanged"] is True
         and receipt["runtime_records_unchanged"] is True
         and all(receipt[k] == [] for k in
                 ("runtime_changed", "runtime_added", "runtime_removed", "source_changed"))
         and receipt["runtime_before_file"]["sha256"] ==
             digest(intake / "original/finite/LOCAL_RUNTIME_BEFORE.json"),
         "Original finite source/object/runtime observation differs")
    need(Path(receipt["command"][-1]).name == FINITE + ".lean"
         and Path(receipt["command"][-2]).name == FINITE + ".olean"
         and Path(receipt["command"][-1]).parent.as_posix() == receipt["cwd"]
         and Path(receipt["command"][-2]).parent.as_posix() == receipt["cwd"]
         and receipt["command"][1:7] ==
             ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true",
              "-DautoImplicit=false", "-o"],
         "Original root-relative finite module identity differs")
    check_file(intake / "original/finite/ThirdGrowthZeroSupport.olean",
               {"bytes": FINITE_OBJECT_BYTES, "sha256": FINITE_OBJECT_SHA,
                "git_blob": FINITE_OBJECT_GIT})
    check_file(intake / "original/finite/ThirdGrowthZeroSupport.lean", receipt["source"])
    check_file(intake / "original/finite/ThirdGrowthZeroSupport.compile.log", receipt["log"])
    indexed = {r["path"]: r for r in runtime["files"]}
    need(len(indexed) == len(runtime["files"]) == 5145
         and len(before["records"]) == 1503 and before["inherited_runtime_admission"] is False,
         "Original finite toolchain inventory count differs")
    seen, files, unknown_modes = set(), 0, []
    for old in before["records"]:
        name = "runtime/toolchain/" + relative(old["path"]).as_posix()
        need(name not in seen and name in indexed, "Missing/duplicate original runtime item")
        seen.add(name)
        wanted = indexed[name]
        need(old["kind"] == wanted["type"], "Original runtime kind differs: " + name)
        if old["kind"] == "file":
            need(all(old[k] == wanted[k] for k in ("bytes", "mode", "sha256")),
                 "Original finite runtime bytes/mode differ: " + name)
            files += 1
        elif old["kind"] == "symlink":
            need(old["target"] == wanted["target"] and "mode" not in wanted,
                 "Original runtime symlink target/unknown mode differs: " + name)
            unknown_modes.append(name)
        else:
            raise RuntimeError("Unexpected original finite inventory kind")
    need(files == 1491 and len(unknown_modes) == 12,
         "Finite runtime subset must preserve exactly twelve unknown historical modes")
    return {"status": "passed_recorded_subset_only", "original_records": 1503,
            "file_matches": files, "symlink_target_matches": len(unknown_modes),
            "unknown_historical_symlink_modes": sorted(unknown_modes),
            "fresh_full_runtime_admission": False,
            "original_source_sha256": FINITE_SOURCE_SHA, "original_object_sha256": FINITE_OBJECT_SHA}

def validate_legacy(intake, modules, contracts, restore):
    legacy_root = intake / "original/legacy"
    a6 = read_json(legacy_root / "import-provenance/a6-selected/selected-reuse.json")
    ledger = read_json(legacy_root / "import-provenance/a6-selected/archive/kernel-replay-ok.json")
    a6_rows = {r["module"]: r for r in a6["selected_modules"]}
    need(a6["status"] == "EXACT_ORIGINAL_ACCEPTED_A6_IMPORTS_COPIED"
         and len(a6_rows) == a6["selected_module_count"] == 3
         and a6["dependency_compilations"] == a6["dependency_replays"] == 0,
         "Original A6 ledger-reuse authority differs")
    added, native_count, key_count, context_count = [], 0, 0, 0
    for name, row in modules.items():
        auth = row["original_acceptance"]
        if not auth.get("cohort", "").startswith("LEGACY_D337_"):
            continue
        added.append(name)
        con = contracts[name]
        need(row["imports"] == con["imports"]
             and row["source"] == con["source"] and row["object"] == con["object"]
             and auth["original_record"] == con["original_dependency_record"]
             and auth["original_record_field_presence"] == con["original_record_field_presence"]
             and auth["new_ledger_membership"] is False
             and auth["original_modes_recorded"] is False
             and auth["canonical_acceptance_key"] is None,
             "Legacy record or unknown fields were altered")
        for role in ("source", "object"):
            spec = row[role]
            need(spec["original_mode"] is None
                 and spec["original_mode_status"] == "NOT_RECORDED_IN_PUBLISHED_ORIGINAL_RECEIPTS"
                 and spec["git_mode"] == "100644" and spec["installed_mode"] == "0444",
                 "Unknown legacy mode was promoted to a historical fact")
            check_file(legacy_path(intake, spec), spec)
        need(restore.lean_imports(legacy_path(intake, row["source"]).read_bytes()) == row["imports"],
             "Legacy actual source imports differ")
        prior = auth["original_record"]
        if auth["cohort"] == "LEGACY_D337_A6_ORIGINAL_LEDGER_REUSE":
            ar = a6_rows[name]
            trace = auth["trace_provider"]
            need(trace == con["trace"] and trace is not None
                 and auth["original_provider_replay_key"] == prior["accepted_key"] ==
                     ar["accepted_key"] == ledger[name]
                 and auth["original_record_field_presence"] ==
                     {"trace_sha256": True, "accepted_key": True}
                 and auth["original_authority"]["later_A6_report_selected"] is False
                 and auth["original_authority"]["later_A6_report_current_gate_kernel_acceptance"] is False
                 and auth["original_authority"]["later_A6_report_status"] == "present_unselected_cache_object",
                 "A6 key identity or later-unselected qualification differs")
            check_file(legacy_path(intake, trace), trace)
            need(original_key(legacy_path(intake, row["object"]), legacy_path(intake, trace)) ==
                 prior["accepted_key"], "Original object/trace key no longer matches")
            need(all(ar[k] == prior[k] for k in
                 ("source_sha256", "object_sha256", "trace_sha256", "accepted_key")),
                 "Original A6 selected row differs")
            key_count += 1
        else:
            need(auth["cohort"] == "LEGACY_D337_GENUINE_NATIVE_RECEIPT"
                 and auth["trace_provider"] is None and auth["original_provider_replay_key"] is None
                 and auth["original_record_field_presence"] ==
                     {"trace_sha256": False, "accepted_key": False},
                 "Unrecorded legacy trace/key fields were fabricated")
            loc = auth["original_authority"]
            rp = legacy_root / relative(loc["result_path"])
            pp = legacy_root / relative(loc["publication_path"])
            rt = legacy_root / relative(loc["runtime_receipt_path"])
            need(digest(rp) == loc["result_sha256"] == prior["acceptance_result_sha256"]
                 and digest(pp) == loc["publication_sha256"] == prior["acceptance_publication_sha256"]
                 and digest(rt) == loc["runtime_receipt_sha256"],
                 "Genuine original legacy result/publication/runtime differs")
            result, runtime = read_json(rp), read_json(rt)
            need(result["module"] == name
                 and result["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
                 and result["source_sha256"] == row["source"]["sha256"] == prior["source_sha256"]
                 and result["object_sha256"] == row["object"]["sha256"] == prior["object_sha256"]
                 and result["object_bytes"] == row["object"]["bytes"]
                 and result["source_commit"] == prior["acceptance_source_commit"]
                 and str(result["workflow_run"]) == str(prior["acceptance_workflow_run"])
                 and result["audit_sha256"] == prior["acceptance_audit_sha256"]
                 and result["native_processes"] == 3
                 and result["dependency_compilations"] == result["dependency_replays"] == 0
                 and len(result["records"]) == 3
                 and [s["stage"] for s in result["records"]] == ["compile", "replay", "audit"],
                 "Original legacy successful stages differ")
            dep_path = rp.parent / "evidence/dependency-reuse.json"
            dep = read_json(dep_path)
            need(dep["dependency_compilations"] == dep["dependency_replays"] == 0
                 and dep["accepted_prior_targets"] == [],
                 "Original legacy dependency reuse included execution")
            for dep_name, old in dep["original_dependencies"].items():
                need(dep_name in modules
                     and old["source_sha256"] == modules[dep_name]["source"]["sha256"]
                     and old["object_sha256"] == modules[dep_name]["object"]["sha256"],
                     "Original source/object dependency context differs: " + dep_name)
                dep_authority = modules[dep_name]["original_acceptance"]
                if "trace_sha256" in old:
                    provider = dep_authority.get("trace_provider")
                    need(provider is not None and old["trace_sha256"] == provider["sha256"],
                         "Original dependency trace identity differs: " + dep_name)
                if "accepted_key" in old:
                    need(old["accepted_key"] == dep_authority.get("original_provider_replay_key"),
                         "Original dependency ledger key differs: " + dep_name)
                context_count += 1
            for stage in result["records"]:
                need(stage["exit_code"] == 0 and stage["status"] == "PASS"
                     and stage["object_sha256"] == row["object"]["sha256"]
                     and stage["object_bytes"] == row["object"]["bytes"]
                     and stage["source_sha256"] == row["source"]["sha256"]
                     and stage["dependency_reuse_sha256"] == digest(dep_path),
                     "Original exact same-object stage binding differs")
            need(set(result["axioms"]) == set(result["endpoints"])
                 and len(result["explicit_type_examples"]) == result["full_type_examples"] ==
                     len(result["endpoints"])
                 and all(set(v) <= {"propext", "Classical.choice", "Quot.sound"}
                         for v in result["axioms"].values())
                 and runtime["status"] == "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"
                 and runtime["manifest_sha256"] == RUNTIME_SHA
                 and runtime["export_receipt_sha256"] ==
                     "76a4a340850940a6bd4ef6577dbeb1638fa9bcdf0a860d86e433cdbd905fb0be"
                 and runtime["native_processes_launched"] == runtime["runtime_builds"] == 0,
                 "Legacy literal audit or exact runtime authority differs")
            native_count += 1
    need(len(added) == 14 and native_count == 11 and key_count == 3 and context_count == 131,
         "Exact fourteen legacy additions or original-context bindings differ")
    return {"modules": sorted(added), "original_native_receipts": native_count,
            "original_keys_recomputed": key_count, "original_dependency_identities": context_count,
            "historical_filesystem_modes": "UNKNOWN_NOT_FILLED"}

def validate(packet, pins, helper, restore):
    intake = packet / "intake"
    need(digest(intake / "SOURCE_MANIFEST.json") == INTAKE_MANIFEST_SHA
         and digest(intake / "accepted_inputs51.json") == INTAKE_INPUT_SHA,
         "Frozen original intake contract differs")
    im = read_json(intake / "SOURCE_MANIFEST.json")
    for row in im["files"]:
        check_file(intake / relative(row["path"]), row)
    need(len(im["files"]) == 128, "Incomplete original intake payload")
    baseline_root = packet / "authority/current41"
    baseline_pins = read_json(baseline_root / "gate_pins.json")
    baseline_review = read_json(packet / "authority/current41_control_review/INDEPENDENT_CONTROL_REVIEW.json")
    need(digest(baseline_root / "run_gate.py") ==
             "ec2a4edd68db75e4713dc85461205584e2d96b35dd4c5ffd954d64247a9cc2bb"
         and digest(packet / "authority/current41_control_review/INDEPENDENT_CONTROL_REVIEW.json") ==
             "35da1cc66920e23df685870d7d00be08914602fc5c97eb1e808b8ec7b7e0f07b"
         and baseline_review["status"] == "PASS_TEN_EIGHT_SCALAR41_SOURCE_CONTROL_REVIEW_INACTIVE"
         and baseline_review["approved_immutable_input_sha256"] ==
             {k: v for k, v in baseline_pins["files"].items() if k != "INDEPENDENT_CONTROL_REVIEW.json"}
         and baseline_pins["runtime"] == pins["runtime"],
         "Previously independently reviewed metadata-only authority validator differs")
    original = load_baseline(baseline_root / "run_gate.py")
    old_handoff, old_manifest, old_modules, _ = original.validate_original_authority(
        baseline_root, baseline_pins, helper, restore)
    need(len(old_modules) == 41
         and (baseline_root / "accepted_imports.json").read_bytes() ==
             (intake / "reference/CurrentAccepted41Reference.json").read_bytes(),
         "Unchanged current41 reference differs")
    loaded_packet, loaded_pins, _, manifest = restore.load_packet(
        packet, "accepted_imports.json", True)
    need(loaded_packet == packet and loaded_pins == pins,
         "Restorer global entry packet/pins differ")
    original_manifest = read_json(intake / "accepted_inputs51.json")
    need(original_manifest["schema"] == 1 and original_manifest["enabled"] is False
         and restore.GLOBAL_SCHEMA == "p196-r71-global-accepted-provider-manifest-v1"
         and manifest == {**original_manifest, "schema": restore.GLOBAL_SCHEMA, "enabled": True},
         "Only exact global-restoration schema and enable fields may differ")
    need(manifest["accepted_roots"] == OLD_ROOTS
         and manifest["pending_roots"] == manifest["pending_producers"] == manifest["context_conflicts"] == []
         and manifest["canonical_key_updates"] == manifest["old_source_compilations"] ==
             manifest["old_replays"] == 0, "Exact old-input scope differs")
    modules = restore.validate_graph(manifest)
    contracts = {r["module"]: r for r in read_json(intake / "LEGACY25_INPUT_CONTRACTS.json")["rows"]}
    need(len(modules) == 51 and len(contracts) == 25, "Exact minimal union counts differ")
    current_names = set(modules) & set(old_modules)
    need(len(current_names) == 37 and len(set(contracts) & set(old_modules)) == 11
         and all(modules[n] == old_modules[n] for n in current_names)
         and set(modules) == current_names | set(contracts), "Original rows or identity union differ")
    for name, row in contracts.items():
        need(name in modules and row["imports"] == modules[name]["imports"]
             and row["source"]["sha256"] == modules[name]["source"]["sha256"]
             and row["object"]["sha256"] == modules[name]["object"]["sha256"],
             "Legacy/current overlap object/source/import collision")
        check_file(legacy_path(intake, row["source"]), row["source"])
        need(restore.lean_imports(legacy_path(intake, row["source"]).read_bytes()) == row["imports"],
             "Exact original legacy source header differs")
    legacy = validate_legacy(intake, modules, contracts, restore)
    finite = validate_finite_runtime(packet, pins)
    graph = {n: r["imports"] for n, r in modules.items()}
    target_graph = {t["module"]: t["source_imports"] for t in pins["targets"]}
    full = {**graph, **target_graph}
    closure = read_json(packet / "EXACT_SOURCE_CLOSURE.json")
    need(closure == read_json(intake / "EXACT_SOURCE_CLOSURE.json")
         and len(full) == 53 and closure["imports"] == full
         and closure["accepted_input_count"] == 51
         and closure["selected_modules"] == [FINITE, BRIDGE]
         and len(closure["project_edges"]) == 93 and len(closure["standard_edges"]) == 8,
         "Complete53-node source closure differs")
    reached, active = set(), set()
    def visit(name):
        if name == "Std":
            return
        need(name in full and name not in active, "Missing or cyclic exact import")
        if name in reached:
            return
        active.add(name)
        for child in full[name]:
            visit(child)
        active.remove(name)
        reached.add(name)
    visit(BRIDGE)
    need(reached == set(full), "Extra or unreachable old input selected")
    return {"original35": old_handoff["original35"], "legacy": legacy,
            "finite_runtime": finite, "target_graph": target_graph}, manifest, modules, graph

def preseed_legacy(packet, cache_root, modules, restore):
    """Copy already-authenticated Git payload bytes into the existing resolver cache."""
    root = restore.mkdir(cache_root / "payloads")
    rows = []
    for name, row in modules.items():
        if not row["original_acceptance"].get("cohort", "").startswith("LEGACY_D337_"):
            continue
        specs = [row["source"], row["object"]]
        trace = row["original_acceptance"]["trace_provider"]
        if trace is not None:
            specs.append(trace)
        for spec in specs:
            source = legacy_path(packet / "intake", spec)
            check_file(source, spec)
            destination = root / spec["sha256"]
            restore.copy_exact(source, destination, spec["sha256"], spec["bytes"])
            check_file(destination, spec)
            rows.append({"module": name, "payload": spec["sha256"],
                         "bytes": spec["bytes"], "source": str(source),
                         "destination": str(destination), "installed_mode": 0o444,
                         "original_mode": spec["original_mode"], "new_provider_transfer": False})
    need(len(rows) == 31, "Expected fourteen source/object pairs plus three original traces")
    return rows

def bind_legacy_traces(packet, evidence_root, import_root, modules, helper, frozen):
    rows = []
    for name, row in modules.items():
        auth = row["original_acceptance"]
        if auth.get("cohort") != "LEGACY_D337_A6_ORIGINAL_LEDGER_REUSE":
            continue
        trace = evidence_root / "original-receipts" / (auth["trace_provider"]["sha256"] + ".bin")
        obj = import_root / helper.module_path(name, ".olean")
        check_file(trace, auth["trace_provider"])
        need(stat.S_IMODE(trace.stat().st_mode) == 0o444
             and original_key(obj, trace) == auth["original_provider_replay_key"],
             "Restored legacy exact trace/object key differs")
        frozen[str(trace)] = digest(trace)
        rows.append({"module": name, "trace_path": str(trace),
                     "original_key_recomputed": auth["original_provider_replay_key"],
                     "new_key": None, "ledger_written": False})
    need(len(rows) == 3, "Missing original legacy trace identities")
    return rows

def observe_runtime_symlinks(runtime_root, names):
    """Observe current modes separately; never supply missing historical mode fields."""
    observations = []
    for name in names:
        parts = relative(name).parts
        need(parts[0] == "runtime", "Runtime observation outside the pinned root")
        path = runtime_root.joinpath(*parts[1:])
        info = path.lstat()
        need(stat.S_ISLNK(info.st_mode), "Expected current runtime symlink: " + name)
        observations.append({"path": name, "current_mode": stat.S_IMODE(info.st_mode),
                             "target": path.readlink().as_posix(),
                             "historical_pinned_mode": None,
                             "historical_mode_status": "ABSENT_NOT_FILLED"})
    need(len(observations) == 12, "Current symlink observation scope differs")
    return observations
