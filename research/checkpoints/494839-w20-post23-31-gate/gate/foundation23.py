"""Authenticate successful accepted23 and its genuine complete110 outputs.
The full-closure artifact retains its original partial label. This helper never
invokes Lean or invents replay keys. Confined archive functions below are copied
unchanged from reviewed foundation50 blob 4a8b0d035615a464c355a71745fab087eacfc4da.
"""
from __future__ import annotations
import hashlib, io, json, os, re, runpy, stat, subprocess, sys, tarfile, zipfile
from pathlib import Path, PurePosixPath

ORIGINAL_SOURCE = "b1388a5bee75b4e02b317659ccc5754b7f4ddf69"
ORIGINAL_RECEIPT = "f4455a6d86c3fb610e9efd76525e7955265b03eb"
ORIGINAL_RUN = 51667614269
ORIGINAL_JOB = 159711819874
ORIGINAL_BRANCH = "ci/494839-w22-post50-23-retry-51652801283"
ORIGINAL_WORKFLOW = ".github/workflows/ci-w20-post50-23.yml"
HELPER_SHA256 = "840188684ba4a4e33ae578d870c52581dbe820a63885f40369f6fc235f783752"
IO_SHA256 = "ebfcb5f3f18c8fed97df9d2f6e8477b74796115b6f4aecfb3c5faf5e2729420e"
LABEL = "UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS"
LEDGER = ".lake/kernel-replay-ok.json"
EXPECTED_STEPS = {
    17: "Run unchanged canonical changed-only verification under per-file resource supervision",
    18: "Preserve actual complete import closure immediately after canonical verification",
    19: "Upload immutable partial-label output and actual-ledger evidence",
    21: "Require23 first official replays,70 audits and unchanged foundation objects",
    22: "Package accepted new objects and the actual current saved ledger",
    23: "Upload immutable accepted23 current build artifact",
    24: "Record the actual accepted artifact identity",
    25: "Regenerate current catalogs and audit exact retained evidence",
    26: "Publish scoped successful evidence with the exact source lease",
    27: "Preserve complete gate evidence on every outcome",
}

def need(condition, message):
    if not condition:
        raise AssertionError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def retained_bytes(commit, root, pin, safe):
    reader = safe["GitReader"](Path.cwd())
    need(re.fullmatch(r"[0-9a-f]{40}", commit) is not None, "Invalid immutable retention commit")
    safe["checked_parts"](root)
    if "parts" in pin:
        need(isinstance(pin["parts"], list) and pin["parts"], "Empty immutable part list")
        chunks, paths = [], set()
        for part in pin["parts"]:
            relative = part["path"]
            safe["checked_parts"](relative)
            need(relative not in paths, "Duplicate retained part")
            paths.add(relative)
            raw = reader.read(commit, str(PurePosixPath(root) / relative))
            safe["check_pin"](raw, part, relative)
            chunks.append(raw)
        raw = b"".join(chunks)
    else:
        relative = pin["path"]
        safe["checked_parts"](relative)
        raw = reader.read(commit, str(PurePosixPath(root) / relative))
    need(len(raw) <= 128 * 1024 * 1024, "Retained input exceeds reviewed size limit")
    safe["check_pin"](raw, pin, "retained input")
    return raw


def store_exact(root, relative, raw, safe):
    safe["checked_parts"](relative)
    old = safe["read_regular"](root, relative, missing=True)
    need(old is None or old == raw, "Existing retained input differs: " + relative)
    if old is None:
        safe["atomic_write"](root, relative, raw, old)


def zip_members(raw, pin, safe):
    safe["check_pin"](raw, pin, "original Actions ZIP")
    result = {}
    with zipfile.ZipFile(io.BytesIO(raw)) as packed:
        entries = packed.infolist()
        need(len(entries) == pin["zip_members"]
             and len({e.filename.casefold() for e in entries}) == len(entries),
             "Original ZIP membership/count differs")
        need(sum(e.file_size for e in entries) <= 128 * 1024 * 1024,
             "ZIP expansion exceeds the reviewed bound")
        for entry in entries:
            safe["checked_parts"](entry.filename)
            kind = (entry.external_attr >> 16) & 0o170000
            need(not entry.is_dir() and kind in (0, stat.S_IFREG)
                 and 0 <= entry.file_size <= 64 * 1024 * 1024,
                 "Nonregular or oversized ZIP member")
            data = packed.read(entry)
            need(len(data) == entry.file_size, "ZIP member length differs")
            result[entry.filename] = data
    return result


def scan_archive(path, manifest, safe):
    need(isinstance(manifest["files"], dict) and manifest["files"], "Empty archive file map")
    need(sum(p["bytes"] for p in manifest["files"].values()) <= 128 * 1024 * 1024,
         "Archive expansion exceeds reviewed bound")
    expected = set(manifest["files"])
    need(len({x.casefold() for x in expected}) == len(expected), "Case-conflicting archive paths")
    result = {}
    process = subprocess.Popen(["zstd", "-q", "-d", "-c", str(path)], stdout=subprocess.PIPE)
    try:
        with tarfile.open(fileobj=process.stdout, mode="r|") as packed:
            for item in packed:
                safe["checked_parts"](item.name)
                need(item.isfile() and item.name in expected and item.name not in result,
                     "Unexpected, nonregular or duplicate archive member")
                pin = manifest["files"][item.name]
                need(pin["archive_type"] == "regular" and type(pin["bytes"]) is int
                     and 0 <= pin["bytes"] <= 64 * 1024 * 1024 and item.size == pin["bytes"],
                     "Archive member size/type differs")
                stream = packed.extractfile(item)
                need(stream is not None, "Unreadable archive member")
                with stream:
                    raw = stream.read()
                safe["check_pin"](raw, pin, item.name)
                result[item.name] = raw
        need(not process.stdout.read().strip(b"\0"), "Unexpected trailing archive data")
        need(process.wait() == 0 and set(result) == expected, "Incomplete archive/decompression")
    except BaseException:
        process.kill()
        process.wait()
        raise
    finally:
        process.stdout.close()
    return result



def runtime():
    root = Path(os.environ["GATE_ROOT"])
    gate = runpy.run_path(str(root / "gate/gate.py"))
    cfg, root = gate["settings"]()
    need(gate["sha"](root / "gate/accepted50_cache.py") == HELPER_SHA256
         and gate["sha"](root / "gate/generic_cache.py") == IO_SHA256,
         "Reviewed API/object-key or confined I/O helper changed")
    helper = runpy.run_path(str(root / "gate/accepted50_cache.py"))
    safe = runpy.run_path(str(root / "gate/generic_cache.py"))
    temp = Path(os.environ["RUNNER_TEMP"])
    need(temp.is_absolute() and not temp.is_symlink() and temp.resolve() == temp
         and not temp.is_relative_to(Path.cwd().resolve()), "Unsafe runner temporary directory")
    a = cfg["accepted23"]
    need((a["source_commit"], a["receipt_commit"], a["run_id"], a["job_id"], a["run_attempt"],
          a["branch"], a["workflow"]) == (ORIGINAL_SOURCE, ORIGINAL_RECEIPT, ORIGINAL_RUN,
          ORIGINAL_JOB, 1, ORIGINAL_BRANCH, ORIGINAL_WORKFLOW)
         and a["whole_workflow_conclusion"] == "success" and a["canonical_status"] == "passed",
         "Actual accepted23 identity differs")
    return cfg, root, gate, helper, safe, temp

def materialize():
    cfg, root, gate, helper, safe, temp = runtime()
    retained = cfg["accepted23_retained"]
    gate["fetch_commit"](retained["commit"])
    directories = {name: temp / ("w20-foundation23-" + name) for name in ("compact", "closure")}
    for directory in directories.values():
        need(not directory.is_symlink(), "Foundation directory redirects")
        directory.mkdir(exist_ok=True)
        need(directory.resolve() == directory, "Foundation directory is not canonical")
    packed = {}
    for name, short in (("accepted", "compact"), ("closure", "closure")):
        pin = retained["archives"][name]
        raw = retained_bytes(retained["commit"], retained["root"], pin, safe)
        packed[short] = zip_members(raw, pin, safe)
        store_exact(temp, "w20-foundation23-" + name + ".zip", raw, safe)
    compact = packed["compact"]
    need(set(compact) == {"artifact-source.json", "cache-files.json", "cache-binding.json",
          "cohorts.json", "lake.tar.zst", "resource-monitor.json", "source_manifest.json",
          "verification.json"}, "Accepted23 ZIP inventory differs")
    for name, pin in cfg["accepted23"]["files"].items():
        raw = retained_bytes(retained["commit"], retained["root"], retained["receipts"][name], safe)
        safe["check_pin"](raw, pin, "Original accepted23 " + name)
        if name in compact:
            need(compact[name] == raw, "Original ZIP and published receipt differ")
        store_exact(directories["compact"], name, raw, safe)
        if name in ("verification.json", "resource-monitor.json", "cache-binding.json"):
            target = {"verification.json": "verification", "resource-monitor.json": "resource",
                      "cache-binding.json": "binding"}[name]
            store_exact(temp, "w20-foundation23-prior-" + target + ".json", raw, safe)
    store_exact(directories["compact"], "lake.tar.zst", compact["lake.tar.zst"], safe)
    actual_ledger = retained_bytes(retained["commit"], retained["root"], retained["ledger"], safe)
    store_exact(directories["compact"], "kernel-replay-ledger.json", actual_ledger, safe)
    closure = packed["closure"]
    source = safe["json_data"](closure["artifact-source.json"])
    need(set(closure) == set(source["preserved_files"]) | {"artifact-source.json", "lake.tar.zst"},
         "Full110 ZIP exact inventory differs")
    for name, pin in source["preserved_files"].items():
        safe["check_pin"](closure[name], pin, "Full110 preserved evidence")
    for name in ("artifact-source.json", "cache-files.json", "lake.tar.zst"):
        store_exact(directories["closure"], name, closure[name], safe)
    for name, inside in (("verification.json", "evidence/w20-downstream-verification.json"),
                         ("resource-monitor.json", "evidence/w20-resource-monitor.json")):
        need(closure[inside] == compact[name], "Same-run canonical/resource evidence differs")
    return directories, packed

def manifest(data, modules, count, full, safe):
    need(data["schema"] == 1 and data["ledger"] == LEDGER
         and set(data["modules"]) == set(modules), "Archive module/ledger scope differs")
    if full:
        need(data["status"] == LABEL
             and data["archive_kind"] == "partial-import-closure-builds-and-actual-ledger",
             "Original full110 label changed")
    else:
        need(data["archive_kind"] == "owned-module-builds-and-actual-ledger",
             "Original compact archive kind changed")
    expected = {LEDGER}
    for module, paths in data["modules"].items():
        stem = module.replace(".", "/")
        outputs = {".lake/build/lib/lean/" + stem + ext for ext in
                   (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace")} | {
                   ".lake/build/ir/" + stem + ext for ext in (".c", ".c.hash")}
        need(paths == sorted(outputs) and not expected.intersection(outputs),
             "Module outputs differ from the seven authenticated files")
        expected.update(outputs)
    need(set(data["files"]) == expected and len(expected) == count, "Archive file union differs")
    for name in expected:
        safe["checked_parts"](name)
    return data


def canonical_evidence(cfg, raw, safe, gate):
    receipt, binding, source, src_manifest, resource = [
        safe["json_data"](raw[name]) for name in
        ("verification.json", "cache-binding.json", "artifact-source.json",
         "source_manifest.json", "resource-monitor.json")]
    modules = {gate["module_name"](p) for p in cfg["expected_existing23_source_files"]}
    projects = cfg["expected_existing23_projects"]
    need(len(modules) == 23 and len(projects) == 13
         and receipt["source_commit"] == ORIGINAL_SOURCE and receipt["status"] == "passed"
         and receipt["errors"] == [] and set(receipt["requested_build_modules"]) == modules
         and set(receipt["requested_audit_projects"]) == set(projects),
         "Original canonical23 scope/status differs")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        need(receipt["phases"][phase]["status"] == "passed"
             and not receipt["phases"][phase].get("errors", []), "Original phase did not pass")
    allowed = {"Classical.choice", "Quot.sound", "propext"}
    need(set(receipt["allowed_axioms"]) == set(cfg["allowed_axioms"]) == allowed,
         "Original axiom policy differs")
    requested = []
    for name, project in projects.items():
        audit = receipt["endpoint_audits"][name]
        need(set(audit["requested"]) == set(audit["observed_axioms"]) == set(project["endpoints"])
             and all(set(values) <= allowed for values in audit["observed_axioms"].values()),
             "Original endpoint/axiom identity differs")
        requested.extend(audit["requested"])
    need(len(requested) == len(set(requested)) == 70, "Original70 endpoint union differs")
    replay = receipt["phases"]["kernel_replay"]
    need(replay["module_count"] == replay["requested_replay_count"] == 23
         and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
         and replay["errors"] == [] and set(replay["accepted_module_keys"]) == modules,
         "Original23 official replay provenance differs")
    need(receipt["toolchain"] == Path("lean/lean-toolchain").read_text().strip()
         and receipt["verification_script_sha256"] == gate["sha"]("tools/verify.py")
         and receipt["verification_support_sha256"]["lean_source.py"] == gate["sha"]("tools/lean_source.py"),
         "Original toolchain/verifier/parser differs")
    need(source["source_commit"] == ORIGINAL_SOURCE and source["run_id"] == ORIGINAL_RUN
         and source["run_attempt"] == 1 and source["branch"] == ORIGINAL_BRANCH
         and source["status"] == "accepted-canonical-build-artifact"
         and set(source["objects"]) == modules, "Accepted compact provenance differs")
    need(src_manifest["source_commit"] == ORIGINAL_SOURCE
         and binding["source_commit"] == ORIGINAL_SOURCE
         and binding["current_import_closure_sha256"] == cfg["expected_existing110_sha256"],
         "Original source binding differs")
    need(binding["projects"] == projects
         and binding["all50_prior_selected_keys_preserved"] is True
         and binding["all87_foundation_objects_preserved"] is True
         and binding["no_ledger_keys_synthesized"] is True,
         "Original acceptance/foundation continuity differs")
    for path, pin in cfg["expected_existing23_source_files"].items():
        gate["check_file"](path, pin)
        need(src_manifest["source_files"][path]["sha256"] == pin["sha256"],
             "Original23 source manifest differs")
    for name, project in projects.items():
        need(gate["read_json"]("lean/registry.d/" + name + ".json") == {name: project},
             "Original23 registration changed")
    for module, fingerprint in cfg["expected_existing110_sha256"].items():
        path = gate["module_path"](module)
        current = Path(path).read_bytes()
        need(digest(current) == fingerprint and gate["git_file"](ORIGINAL_SOURCE, path) == current
             and receipt["source_modules_sha256"][module] == fingerprint,
             "Actual110 source/import bytes changed")
    need(resource["source_commit"] == ORIGINAL_SOURCE and resource["status"] == "passed"
         and resource["canonical_returncode"] == 0 and resource["violations"] == []
         and resource["memory_limit_bytes"] == 6442450944
         and resource["invocation_limit_seconds"] == resource["module_limit_seconds"] == 1200
         and resource["monitor_sha256"] == cfg["support_files"]["gate/resource_monitor.py"]["sha256"],
         "Original resource receipt differs")
    need(binding["resource_receipt_sha256"] == digest(raw["resource-monitor.json"]),
         "Original resource binding differs")
    return receipt, binding, source, resource

def actual_workflow(cfg, helper, gate):
    a = cfg["accepted23"]
    run = helper["api"]("/repos/" + cfg["repository"] + "/actions/runs/" + str(ORIGINAL_RUN))
    need((run["head_sha"], run["head_branch"], run["status"], run["conclusion"],
          run["run_attempt"], run["event"], run["path"].split("@", 1)[0])
         == (ORIGINAL_SOURCE, ORIGINAL_BRANCH, "completed", "success", 1, "push", ORIGINAL_WORKFLOW),
         "Actual original23 whole workflow did not succeed")
    jobs = helper["api"]("/repos/" + cfg["repository"] + "/actions/runs/" + str(ORIGINAL_RUN)
                         + "/jobs?per_page=100")["jobs"]
    matching = [j for j in jobs if j["id"] == ORIGINAL_JOB]
    need(len(matching) == 1 and matching[0]["status"] == "completed"
         and matching[0]["conclusion"] == "success", "Original23 job did not succeed")
    steps = {s["number"]: s for s in matching[0]["steps"]}
    for n, name in EXPECTED_STEPS.items():
        need(steps[n]["name"] == name and steps[n]["status"] == "completed"
             and steps[n]["conclusion"] == "success", "Original successful stage differs")
    published = helper["api"]("/repos/" + cfg["repository"] + "/git/commits/" + ORIGINAL_RECEIPT)
    need([p["sha"] for p in published["parents"]] == [ORIGINAL_SOURCE]
         and published["tree"]["sha"] == a["receipt_tree"]
         and published["author"]["name"] == "github-actions[bot]",
         "Actual publication is not the direct source-bound bot receipt")
    gate["fetch_commit"](ORIGINAL_RECEIPT)
    for name, pin in a["files"].items():
        raw = gate["git_file"](ORIGINAL_RECEIPT, a["report"] + "/" + name)
        need(raw is not None and len(raw) == pin["bytes"] and digest(raw) == pin["sha256"],
             "Published raw receipt differs")
    return {"source_commit": ORIGINAL_SOURCE, "receipt_commit": ORIGINAL_RECEIPT,
            "run_id": ORIGINAL_RUN, "job_id": ORIGINAL_JOB, "run_attempt": 1,
            "whole_workflow_conclusion": "success", "mathematical_stages": "passed",
            "publication_is_direct_child": True}


def peer_acceptance(cfg, safe, objects, ledger, gate):
    result, allowed = {}, set(cfg["allowed_axioms"])
    for pin in cfg["unselected_peer_receipts"]:
        raw = gate["git_file"](ORIGINAL_SOURCE, pin["path"])
        need(raw is not None, "Original peer receipt missing")
        safe["check_pin"](raw, pin, "peer canonical receipt")
        receipt = safe["json_data"](raw)
        need(receipt["status"] == "passed" and receipt["errors"] == []
             and receipt["source_commit"] == pin["source_commit"]
             and receipt["toolchain"] == Path("lean/lean-toolchain").read_text().strip()
             and receipt["verification_script_sha256"] == gate["sha"]("tools/verify.py")
             and receipt["verification_support_sha256"]["lean_source.py"] == gate["sha"]("tools/lean_source.py")
             and set(receipt["requested_build_modules"]) == set(pin["modules"])
             and set(receipt["allowed_axioms"]) == allowed, "Peer canonical identity differs")
        for phase in ("rules", "build", "kernel_replay", "axioms"):
            need(receipt["phases"][phase]["status"] == "passed"
                 and not receipt["phases"][phase].get("errors", []), "Peer phase did not pass")
        audit = receipt["endpoint_audits"][pin["project"]]
        need(set(audit["requested"]) == set(audit["observed_axioms"]) == set(pin["endpoints"])
             and all(set(xs) <= allowed for xs in audit["observed_axioms"].values()),
             "Peer endpoint/axiom identity differs")
        for module in pin["modules"]:
            need(module in objects and module not in result, "Peer scope overlap or missing object")
            key = receipt["phases"]["kernel_replay"]["accepted_module_keys"][module]
            need(key == objects[module]["actual_object_key"] and ledger.get(module) is None
                 and receipt["source_modules_sha256"][module] == gate["sha"](gate["module_path"](module)),
                 "Actual peer object/source or documented ledger absence differs")
            result[module] = {"accepted_key": key, "receipt": pin,
                "provenance_kind": "receipt-authenticated-existing-object",
                "archived_ledger_entry_available": False, "ledger_entry_inserted": False}
    need(set(result) == set(cfg["accepted23_retained"]["unselected_without_ledger"]),
         "Seven documented peer absences differ")
    return result

def prior_costs(cfg, binding, objects, resource, gate):
    selected = binding["current_object_resource_costs"]
    deps = binding["unchanged_foundation_object_resources"]
    need(set(selected) == {gate["module_name"](p) for p in cfg["expected_existing23_source_files"]}
         and set(selected).isdisjoint(deps) and set(selected) | set(deps) == set(objects),
         "Actual110 object-bound resource coverage differs")
    result = {}
    for module, obj in objects.items():
        row = (selected if module in selected else deps)[module]
        total = row["known_same_object_compile_replay_seconds"]
        need(row["actual_object_key"] == obj["actual_object_key"] and gate["numeric_cost"](total),
             "Original resource/object key or bound differs")
        if module in selected:
            need(row["actual_accepted_key"] == obj["actual_object_key"]
                 and abs(row["recognized_prior_compile_seconds"]
                         + row["recognized_current_compile_replay_seconds"] - total) <= 1e-9
                 and row["recognized_current_compile_replay_seconds"]
                         == resource["module_totals_seconds"].get(module, 0),
                 "Selected23 original cumulative cost differs")
        else:
            need(row["recognized_current_compile_replay_seconds"] == 0
                 and resource["module_totals_seconds"].get(module, 0) == 0
                 and row["olean_sha256"] == obj["olean_sha256"]
                 and row["trace_sha256"] == obj["trace_sha256"],
                 "Existing87 resource/object continuity differs")
        result[module] = {**obj, "known_same_object_compile_replay_seconds": total,
            "earlier_historical_cost_unknown": bool(row["earlier_historical_cost_unknown"]),
            "original_cost_record": row, "zero_lifetime_cost_inferred": False,
            "source_commit": ORIGINAL_SOURCE, "run_id": ORIGINAL_RUN,
            "resource_policy": "No new invocation of this unchanged foundation object in the fixed31 gate."}
    return result

def authenticate():
    cfg, root, gate, helper, safe, temp = runtime()
    directories, packed = materialize()
    raw = {name: safe["read_regular"](directories["compact"], name)
           for name in cfg["accepted23"]["files"]}
    receipt, binding, source, resource = canonical_evidence(cfg, raw, safe, gate)
    run = actual_workflow(cfg, helper, gate)
    selected = set(source["objects"])
    compact_map = manifest(safe["json_data"](packed["compact"]["cache-files.json"]), selected, 162, False, safe)
    full_map = manifest(safe["json_data"](packed["closure"]["cache-files.json"]),
                        cfg["expected_existing110_sha256"], 771, True, safe)
    source_full = safe["json_data"](packed["closure"]["artifact-source.json"])
    need(source_full["source_commit"] == ORIGINAL_SOURCE and source_full["status"] == LABEL
         and source_full["acceptance_inferred"] is False and source_full["ledger_modified"] is False
         and source_full["ledger_present"] is True
         and source_full["current_import_closure_sha256"] == cfg["expected_existing110_sha256"],
         "Original full110 source/provenance differs")
    env = source_full["environment"]
    need((env["GITHUB_SHA"], env["GITHUB_RUN_ID"], env["GITHUB_RUN_ATTEMPT"],
          env["GITHUB_REPOSITORY"], env["GITHUB_REF_NAME"])
         == (ORIGINAL_SOURCE, str(ORIGINAL_RUN), "1", cfg["repository"], ORIGINAL_BRANCH)
         and env["CANONICAL_OUTCOME"] == env["CANONICAL_CONCLUSION"] == "success",
         "Full110 bytes are not from the same passed canonical stage")
    for short, record in (("compact", source), ("closure", source_full)):
        data = packed[short]["lake.tar.zst"]
        need(len(data) == record["archive_bytes"] and digest(data) == record["archive_sha256"],
             "Actual archive digest differs")
    compact = scan_archive(directories["compact"] / "lake.tar.zst", compact_map, safe)
    full = scan_archive(directories["closure"] / "lake.tar.zst", full_map, safe)
    ledger_raw = safe["read_regular"](directories["compact"], "kernel-replay-ledger.json")
    safe["check_pin"](ledger_raw, cfg["accepted23"]["actual_ledger"], "Actual6558-entry saved ledger")
    need(full[LEDGER] == compact[LEDGER] == ledger_raw
         and all(full.get(name) == value for name, value in compact.items()),
         "Accepted compact and full110 objects/actual ledger differ")
    ledger = safe["ledger_data"](ledger_raw)
    need(len(ledger) == 6558, "Actual saved ledger count differs")
    keys = receipt["phases"]["kernel_replay"]["accepted_module_keys"]
    objects = {}
    for module, fingerprint in cfg["expected_existing110_sha256"].items():
        info = safe["object_info"](full, module, receipt["toolchain"])
        obj = {"actual_object_key": info["computed_key"], "olean_sha256": info[".olean"]["sha256"],
               "trace_sha256": info[".trace"]["sha256"], "source_sha256": fingerprint}
        objects[module] = obj
        if module in selected:
            expected = source["objects"][module]
            need(obj["actual_object_key"] == expected["accepted_key"] == keys[module] == ledger.get(module)
                 and obj["olean_sha256"] == expected["olean_sha256"]
                 and obj["trace_sha256"] == expected["trace_sha256"],
                 "Actual selected23 object/trace/official-key/saved-ledger mismatch")
    peers = peer_acceptance(cfg, safe, objects, ledger, gate)
    need({m for m,o in objects.items() if ledger.get(m) != o["actual_object_key"]} == set(peers),
         "Unexpected foundation object/ledger discrepancy")
    need(peers == binding["receipt_authenticated_unselected_keys"], "Original seven-peer provenance differs")
    old_keys = binding["accepted50_module_keys"]
    need(len(old_keys) == 50 and all(ledger.get(m) == k == objects[m]["actual_object_key"]
                                   for m,k in old_keys.items()), "Prior50 actual keys changed")
    costs = prior_costs(cfg, binding, objects, resource, gate)
    result = {"schema": 1, "status": "accepted23-and-authenticated-full110-authenticated",
        "source_commit": os.environ["GITHUB_SHA"], "inputs_sha256": os.environ["INPUTS_SHA256"],
        "helper_sha256": gate["sha"](root / "gate/foundation23.py"),
        "accepted23": cfg["accepted23"], "actual_successful_workflow": run,
        "accepted_module_keys": keys, "accepted50_module_keys": old_keys, "objects": objects,
        "ledger_entries_for_closure": {m: ledger.get(m) for m in objects},
        "receipt_authenticated_unselected_keys": peers, "prior_object_resources": costs,
        "raw_receipts": cfg["accepted23"]["files"], "original_actual_ledger_sha256": digest(ledger_raw),
        "original_actual_ledger_entries": len(ledger), "full_closure_original_status": LABEL,
        "full_closure_acceptance_inferred": False, "full_closure_file_count": len(full),
        "full_closure_source_count": len(objects), "old_archive_files": full_map["files"],
        "no_ledger_keys_synthesized": True, "compiler_or_checker_executed": False}
    return result, full, safe, temp


def plan():
    cfg, root, gate, helper, safe, temp = runtime()
    result, _, _, _ = authenticate()
    gate["write_json"](temp / "w20-foundation23-provenance.json", result)
    print("Actual accepted23 mathematics, successful publication, and all110 original objects authenticated.")

def install():
    cfg, root, gate, helper, safe, temp = runtime()
    result, full, _, _ = authenticate()
    need(gate["read_json"](temp / "w20-foundation23-provenance.json") == result,
         "Source-bound accepted23 plan changed")
    repo = Path.cwd() / "lean"
    need((repo / ".lake").is_dir() and not (repo / ".lake").is_symlink(),
         "Dependency cache missing or redirected")
    before = safe["read_regular"](repo, LEDGER)
    safe["ledger_data"](before)
    for name, raw in full.items():
        if name != LEDGER:
            old = safe["read_regular"](repo, name, missing=True)
            if old != raw:
                safe["atomic_write"](repo, name, raw, old)
    need(safe["read_regular"](repo, LEDGER) == before,
         "Output installation changed ledger prematurely")
    for name, raw in full.items():
        if name != LEDGER:
            need(safe["read_regular"](repo, name) == raw, "Installed foundation output differs")
    # Write the exact authenticated original serialized ledger, not keys derived
    # from a receipt. Fourth2 subsequently merges only two genuine archived entries.
    safe["atomic_write"](repo, LEDGER, full[LEDGER], before)
    after = safe["read_regular"](repo, LEDGER)
    need(after == full[LEDGER], "Actual accepted23 serialized ledger differs after installation")
    result.update(status="accepted23-and-authenticated-full110-restored",
        ledger_before_closure_sha256=digest(before), ledger_after_closure_sha256=digest(after),
        full_closure_ledger_written=True, ledger_written_from_exact_authenticated_archive=True,
        installed_output_count=len(full)-1, ledger_entries_synthesized=False,
        prior_cache_ledger_retained_as_evidence=True)
    store_exact(temp, "w20-foundation23-preinstall-ledger.json", before, safe)
    gate["write_json"](temp / "w20-foundation23-intake.json", result)
    print("All110 genuine foundation objects and exact original saved ledger restored; no proof invoked.")

if __name__ == "__main__":
    if sys.argv[1:] == ["materialize"]:
        materialize()
    elif sys.argv[1:] == ["plan"]:
        plan()
    elif sys.argv[1:] == ["install"]:
        install()
    else:
        raise SystemExit("usage: foundation23.py materialize | plan | install")
