"""Authenticate accepted50 mathematics, its separate publication, and full87 outputs.

The whole original run remains failed after mathematical acceptance. Only its
real passed canonical receipt supplies selected50 acceptance. The full-closure
archive keeps its original UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS label.
"""
from __future__ import annotations
import hashlib, io, json, os, re, runpy, stat, subprocess, sys, tarfile, zipfile
from pathlib import Path, PurePosixPath

ORIGINAL_SOURCE = "a7842ebfc74bd383b390c66d07fd2092c1526cfc"
ORIGINAL_RUN = 51635424665
ORIGINAL_JOB = 159604799375
ORIGINAL_BRANCH = "ci/494839-w20-predecessor-retry-51629277338"
ORIGINAL_WORKFLOW = ".github/workflows/research-w20-predecessor.yml"
HELPER_SHA256 = "840188684ba4a4e33ae578d870c52581dbe820a63885f40369f6fc235f783752"
IO_SHA256 = "ebfcb5f3f18c8fed97df9d2f6e8477b74796115b6f4aecfb3c5faf5e2729420e"
EXPECTED_STEPS = {
    19: ("Run unchanged canonical selection under per-file resource supervision", "success"),
    20: ("Preserve actual partial canonical outputs before mutable cache save", "success"),
    21: ("Upload immutable unaccepted partial canonical artifact", "success"),
    24: ("Require exact selected coverage and per-file resource acceptance", "success"),
    25: ("Package accepted owned outputs and the actual saved ledger", "success"),
    26: ("Upload immutable compact accepted current build artifact", "success"),
    27: ("Record immutable accepted current artifact identity", "success"),
    28: ("Regenerate canonical catalog and verify complete retained evidence", "failure"),
    29: ("Preserve successful evidence on the owned research branch", "skipped"),
    30: ("Preserve complete gate evidence even after failure", "success"),
}
LABEL = "UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS"

def need(condition, message):
    if not condition:
        raise AssertionError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def runtime():
    root = Path(os.environ["GATE_ROOT"])
    gate = runpy.run_path(str(root / "gate/gate.py"))
    cfg, root = gate["settings"]()
    need(gate["sha"](root / "gate/accepted50_cache.py") == HELPER_SHA256,
         "Reviewed strict helper changed")
    need(gate["sha"](root / "gate/generic_cache.py") == IO_SHA256, "Reviewed safe I/O changed")
    helper = runpy.run_path(str(root / "gate/accepted50_cache.py"))
    safe = runpy.run_path(str(root / "gate/generic_cache.py"))
    temp = Path(os.environ["RUNNER_TEMP"])
    need(temp.is_absolute() and not temp.is_symlink() and temp.resolve() == temp,
         "RUNNER_TEMP must be a real absolute directory")
    need(not temp.is_relative_to(Path.cwd().resolve()), "Temporary intake must be outside the checkout")
    accepted = cfg["accepted50"]
    need((accepted["source_commit"], accepted["run_id"], accepted["run_attempt"], accepted["job_id"],
          accepted["branch"], accepted["workflow"]) ==
         (ORIGINAL_SOURCE, ORIGINAL_RUN, 1, ORIGINAL_JOB, ORIGINAL_BRANCH, ORIGINAL_WORKFLOW),
         "Original accepted50 identity differs")
    need(accepted["whole_workflow_conclusion"] == "failure",
         "Do not relabel the original whole-run failure")
    return cfg, root, gate, helper, safe, temp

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

def materialize():
    cfg, root, gate, helper, safe, temp = runtime()
    paired, full = cfg["accepted50_publication"], cfg["accepted50_full_closure"]
    for ref in (paired["retained_commit"], full["retention_commit"]):
        gate["fetch_commit"](ref)
    compact_dir = temp / "w20-foundation50-compact"
    closure_dir = temp / "w20-foundation50-closure"
    for directory in (compact_dir, closure_dir):
        need(not directory.is_symlink(), "Intake directory redirects")
        directory.mkdir(exist_ok=True)
        need(directory.resolve() == directory, "Intake directory is not canonical")
    compact_raw = retained_bytes(paired["retained_commit"], paired["retained_root"], paired["zip"], safe)
    store_exact(temp, "w20-foundation50-accepted.zip", compact_raw, safe)
    compact_zip = zip_members(compact_raw, paired["zip"], safe)
    need(set(compact_zip) == {"artifact-source.json", "cache-files.json", "cache-binding.json",
          "cohorts.json", "lake.tar.zst", "resource-monitor.json", "source_manifest.json", "verification.json"},
         "Compact ZIP exact inventory differs")
    report = Path(cfg["accepted50"]["report"])
    need(not report.is_absolute() and ".." not in report.parts, "Unsafe foundation report")
    for name, pin in cfg["accepted50"]["files"].items():
        raw = retained_bytes(paired["retained_commit"], paired["retained_root"],
                             paired["files"][name], safe)
        safe["check_pin"](raw, pin, "raw canonical " + name)
        if name in compact_zip:
            need(compact_zip[name] == raw, "Retained raw receipt differs from original ZIP")
        store_exact(Path.cwd(), str(report / name), raw, safe)
        store_exact(compact_dir, name, raw, safe)
        prior_names = {"verification.json": "w20-foundation50-prior-verification.json",
                       "resource-monitor.json": "w20-foundation50-prior-resource.json",
                       "cache-binding.json": "w20-foundation50-prior-binding.json"}
        if name in prior_names:
            store_exact(temp, prior_names[name], raw, safe)
    safe["check_pin"](compact_zip["lake.tar.zst"], paired["archive"], "actual compact archive")
    store_exact(compact_dir, "lake.tar.zst", compact_zip["lake.tar.zst"], safe)
    store_exact(compact_dir, "kernel-replay-ledger.json",
                retained_bytes(paired["retained_commit"], paired["retained_root"], paired["ledger"], safe), safe)
    complete_raw = retained_bytes(full["retention_commit"], full["retention_root"], full["zip"], safe)
    store_exact(temp, "w20-foundation50-closure.zip", complete_raw, safe)
    complete_zip = zip_members(complete_raw, full["zip"], safe)
    original = safe["json_data"](complete_zip["artifact-source.json"])
    need(set(complete_zip) == set(original["preserved_files"]) | {"artifact-source.json", "lake.tar.zst"},
         "Full87 ZIP exact inventory differs")
    for name, pin in original["preserved_files"].items():
        safe["check_pin"](complete_zip[name], pin, "preserved full87 evidence")
    for name, pin in full["files"].items():
        member = pin["zip_member"]
        need(member in complete_zip, "Required full87 evidence missing")
        raw = complete_zip[member]
        safe["check_pin"](raw, pin, member)
        store_exact(closure_dir, name, raw, safe)
    return compact_dir, closure_dir

def current_sources(cfg, receipt, manifest, binding, gate):
    need(Path("lean/lean-toolchain").read_text().strip() == receipt["toolchain"],
         "Foundation toolchain differs")
    need(gate["sha"]("tools/verify.py") == receipt["verification_script_sha256"]
         and gate["sha"]("tools/lean_source.py") == receipt["verification_support_sha256"]["lean_source.py"],
         "Canonical verifier/parser changed")
    need(binding["current_import_closure_sha256"] == cfg["expected_existing87_sha256"],
         "Original87 import graph differs")
    need(set(binding["projects"]) == set(cfg["expected_existing50_projects"]),
         "Original50 project set differs")
    for path, pin in manifest["source_files"].items():
        gate["check_file"](path, pin)
        need(gate["git_file"](ORIGINAL_SOURCE, path) == Path(path).read_bytes(),
             "Original selected source differs from current bytes")
    for name, entry in binding["projects"].items():
        need(entry == cfg["expected_existing50_projects"][name]
             and gate["read_json"]("lean/registry.d/" + name + ".json") == {name: entry},
             "Original selected registration differs")
    for module, fingerprint in binding["current_import_closure_sha256"].items():
        path = gate["module_path"](module)
        need(gate["sha"](path) == fingerprint and gate["git_file"](ORIGINAL_SOURCE, path) == Path(path).read_bytes(),
             "Foundation imported source changed")

def original_run(helper):
    repo = os.environ["GITHUB_REPOSITORY"]
    run = helper["api"]("/repos/" + repo + "/actions/runs/" + str(ORIGINAL_RUN))
    need(run["status"] == "completed" and run["conclusion"] == "failure"
         and run["head_sha"] == ORIGINAL_SOURCE and run["head_branch"] == ORIGINAL_BRANCH
         and run["run_attempt"] == 1 and run["event"] == "push"
         and run["path"].split("@", 1)[0] == ORIGINAL_WORKFLOW,
         "Original50 workflow identity or explicit failure differs")
    jobs = helper["api"]("/repos/" + repo + "/actions/runs/" + str(ORIGINAL_RUN) + "/jobs?per_page=100")["jobs"]
    matches = [j for j in jobs if j["id"] == ORIGINAL_JOB]
    need(len(matches) == 1, "Original job missing or duplicated")
    job = matches[0]
    need(job["status"] == "completed" and job["conclusion"] == "failure", "Original job differs")
    steps = {s["number"]: s for s in job["steps"]}
    need(sorted(n for n,s in steps.items() if s["conclusion"] == "failure") == [28],
         "Original failure was not confined to maintenance")
    for n, (name, conclusion) in EXPECTED_STEPS.items():
        need(steps[n]["name"] == name and steps[n]["status"] == "completed"
             and steps[n]["conclusion"] == conclusion, "Original accepted-stage evidence differs")
    return {"source_commit": ORIGINAL_SOURCE, "run_id": ORIGINAL_RUN, "job_id": ORIGINAL_JOB,
            "run_attempt": 1, "conclusion": "failure", "mathematical_stages": "success",
            "failure_stage": "post-acceptance repository maintenance",
            "steps": [steps[n] for n in sorted(EXPECTED_STEPS)]}

def recovery(cfg, gate, helper, keys):
    paired = cfg["accepted50_publication"]
    recovered = paired["recovery"]
    need(recovered["ready"] is True, "Publication-only recovery has not been bound")
    gate["fetch_commit"](recovered["receipt_commit"])
    raw = gate["git_file"](recovered["receipt_commit"], recovered["receipt_path"])
    need(raw is not None, "Recovery receipt missing")
    pin = recovered["receipt"]
    need(len(raw) == pin["bytes"] and digest(raw) == pin["sha256"], "Recovery receipt bytes differ")
    record = json.loads(raw)
    need(record["schema"] == "w20-original-math-publication-recovery-v1"
         and record["status"] == "maintenance-passed-original-math-preserved",
         "Recovery status/schema differs")
    need(record["source_commit"] == recovered["source_commit"]
         and record["run_id"] == recovered["run_id"] and record["run_attempt"] == recovered["run_attempt"],
         "Recovery identity differs")
    old = record["original_run"]
    need(old["source_commit"] == ORIGINAL_SOURCE and old["run_id"] == ORIGINAL_RUN
         and old["conclusion"] == "failure" and old["mathematical_stages"] == "success",
         "Original failure was relabelled")
    need(record["raw_receipts"] == cfg["accepted50"]["files"]
         and record["accepted_module_keys"] == keys
         and record["source_registry_unchanged"] is True
         and record["new_lean_invocations"] == []
         and record["maintenance_commands"] == paired["maintenance_commands"],
         "Publication recovery altered or omitted mathematical evidence")
    need(record["workflow"] == recovered["workflow"], "Recovery workflow differs")
    run = helper["api"]("/repos/" + cfg["repository"] + "/actions/runs/" + str(recovered["run_id"]))
    need(run["status"] == "completed" and run["conclusion"] == "success"
         and run["head_sha"] == recovered["source_commit"] and run["head_branch"] == recovered["branch"]
         and run["run_attempt"] == recovered["run_attempt"] and run["event"] == "push"
         and run["path"].split("@", 1)[0] == recovered["workflow"], "Separate recovery did not succeed")
    workflow = gate["git_file"](recovered["source_commit"], recovered["workflow"])
    need(workflow is not None and digest(workflow) == recovered["workflow_sha256"],
         "Publication workflow bytes differ")
    parents = gate["git"]("rev-list", "--parents", "-n", "1", recovered["receipt_commit"]).stdout.decode().split()
    need(parents == [recovered["receipt_commit"], recovered["source_commit"]],
         "Publication receipt commit is not its direct evidence child")
    return record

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

def closure_manifest(data, modules, safe):
    need(data["schema"] == 1 and data["status"] == LABEL
         and data["archive_kind"] == "partial-import-closure-builds-and-actual-ledger",
         "Original closure label or schema changed")
    need(data["ledger"] == ".lake/kernel-replay-ok.json" and set(data["modules"]) == set(modules),
         "Closure module set differs")
    used = {data["ledger"]}
    for module, paths in data["modules"].items():
        stems = [prefix + module.replace(".", "/") for prefix in
                 (".lake/build/lib/lean/", ".lake/build/ir/")]
        need(paths == sorted(set(paths)), "Duplicate or unsorted module outputs")
        need(all(stems[0] + suffix in paths for suffix in (".olean", ".ilean", ".trace")),
             "Missing actual core outputs")
        for path in paths:
            safe["checked_parts"](path)
            need(any(path.startswith(stem + ".") for stem in stems) and path not in used,
                 "Output not bound to its exact module stem")
            used.add(path)
    need(set(data["files"]) == used and len(used) == 610 and len(data["modules"]) == 87,
         "Actual successful50 full-closure inventory differs")
    return data

def peer_acceptance(cfg, safe, objects, ledger, gate):
    result = {}
    allowed = set(cfg["allowed_axioms"])
    for pin in cfg["unselected_peer_receipts"]:
        raw = gate["git_file"](cfg["accepted50"]["source_commit"], pin["path"])
        need(raw is not None, "Original peer receipt missing from accepted50 source")
        safe["check_pin"](raw, pin, "peer canonical receipt")
        receipt = safe["json_data"](raw)
        need(receipt["status"] == "passed" and not receipt["errors"]
             and receipt["source_commit"] == pin["source_commit"]
             and receipt["toolchain"] == Path("lean/lean-toolchain").read_text().strip()
             and receipt["verification_script_sha256"] == gate["sha"]("tools/verify.py")
             and receipt["verification_support_sha256"]["lean_source.py"] == gate["sha"]("tools/lean_source.py"),
             "Peer acceptance/toolchain/tool identity differs")
        need(set(receipt["requested_build_modules"]) == set(pin["modules"]), "Peer source scope differs")
        for phase in ("rules", "build", "kernel_replay", "axioms"):
            need(receipt["phases"][phase]["status"] == "passed"
                 and not receipt["phases"][phase].get("errors", []), "Peer phase did not pass")
        need(set(receipt["allowed_axioms"]) == allowed, "Peer axiom policy differs")
        audit = receipt["endpoint_audits"][pin["project"]]
        need(set(audit["requested"]) == set(audit["observed_axioms"]) == set(pin["endpoints"])
             and all(set(xs) <= allowed for xs in audit["observed_axioms"].values()),
             "Peer endpoint/axiom correspondence differs")
        for module in pin["modules"]:
            need(module in objects and module not in result, "Peer module overlap/missing")
            key = receipt["phases"]["kernel_replay"]["accepted_module_keys"][module]
            need(key == objects[module]["actual_object_key"]
                 and receipt["source_modules_sha256"][module] == gate["sha"](gate["module_path"](module)),
                 "Peer accepted object/source does not match the restored dependency")
            need(ledger.get(module) is None, "Expected actual peer ledger absence differs")
            result[module] = {"accepted_key": key, "receipt": pin,
                              "provenance_kind": "receipt-authenticated-existing-object",
                              "archived_ledger_entry_available": False,
                              "ledger_entry_inserted": False}
    need(set(result) == set(cfg["accepted50_full_closure"]["unselected_without_ledger"]),
         "Missing-ledger peer coverage differs")
    return result

def prior_costs(cfg, binding, objects, gate):
    selected = binding["current_object_resource_costs"]
    dependencies = binding["unchanged_partial_dependency_resource_costs"]
    need(set(selected) == set(cfg["accepted50"]["modules"])
         and set(selected).isdisjoint(dependencies)
         and set(selected) | set(dependencies) == set(objects), "Original resource coverage differs")
    result = {}
    for module, obj in objects.items():
        row = (selected if module in selected else dependencies)[module]
        need(row["actual_object_key"] == obj["actual_object_key"], "Original resource/object key differs")
        total = row["known_same_object_compile_replay_seconds"]
        need(gate["numeric_cost"](total), "Known original resource cost exceeds the limit")
        components = [row["authenticated_prior_compile_replay_seconds"],
                      row["authenticated_failed_attempt_same_object_seconds"],
                      row["recognized_current_compile_replay_seconds"]]
        need(all(gate["numeric_cost"](x) for x in components) and abs(sum(components) - total) <= 1e-9,
             "Original cumulative resource accounting differs")
        if module in selected:
            need(row["actual_accepted_key"] == obj["actual_object_key"], "Selected resource acceptance differs")
        result[module] = {
            "actual_object_key": obj["actual_object_key"], "olean_sha256": obj["olean_sha256"],
            "trace_sha256": obj["trace_sha256"], "known_same_object_compile_replay_seconds": total,
            "earlier_historical_cost_unknown": bool(row.get("earlier_historical_cost_unknown")) or module in dependencies,
            "original_cost_record": row, "zero_lifetime_cost_inferred": False,
            "source_commit": ORIGINAL_SOURCE, "run_id": ORIGINAL_RUN,
            "resource_policy": "No new invocation of any unchanged foundation object in the next23 gate.",
        }
    return result

def authenticate():
    cfg, root, gate, helper, safe, temp = runtime()
    compact_dir, closure_dir = materialize()
    receipt, manifest, binding, record, source = helper["evidence"]()
    current_sources(cfg, receipt, manifest, binding, gate)
    old_run = original_run(helper)
    replay = receipt["phases"]["kernel_replay"]
    need(replay["accepted_unchanged_count"] == 40 and replay["requested_replay_count"] == 10,
         "Original50 replay provenance differs")
    published = recovery(cfg, gate, helper, replay["accepted_module_keys"])
    compact_manifest = helper["compact_manifest"](source)
    compact_path = compact_dir / "lake.tar.zst"
    need(compact_path.stat().st_size == source["archive_bytes"]
         and gate["sha"](compact_path) == source["archive_sha256"], "Compact archive differs")
    compact = scan_archive(compact_path, compact_manifest, safe)
    actual_ledger_raw = safe["read_regular"](compact_dir, "kernel-replay-ledger.json")
    need(compact[compact_manifest["ledger"]] == actual_ledger_raw, "Compact actual ledger differs")
    actual_ledger = safe["ledger_data"](actual_ledger_raw)
    full = cfg["accepted50_full_closure"]
    source_full = safe["json_data"](safe["read_regular"](closure_dir, "artifact-source.json"))
    manifest_full = closure_manifest(safe["json_data"](safe["read_regular"](closure_dir, "cache-files.json")),
                                     cfg["expected_existing87_sha256"], safe)
    need(source_full["status"] == LABEL and source_full["acceptance_inferred"] is False
         and source_full["source_commit"] == ORIGINAL_SOURCE
         and source_full["current_import_closure_sha256"] == cfg["expected_existing87_sha256"]
         and source_full["ledger_modified"] is False and source_full["ledger_present"] is True,
         "Full87 source/provenance differs")
    env = source_full["environment"]
    need(env["GITHUB_SHA"] == ORIGINAL_SOURCE and env["GITHUB_RUN_ID"] == str(ORIGINAL_RUN)
         and env["GITHUB_RUN_ATTEMPT"] == "1" and env["GITHUB_REPOSITORY"] == cfg["repository"]
         and env["GITHUB_REF_NAME"] == ORIGINAL_BRANCH
         and env["CANONICAL_OUTCOME"] == env["CANONICAL_CONCLUSION"] == "success",
         "Full87 archive was not captured from the same passed canonical stage")
    need(source_full["archive"] == "lake.tar.zst" and source_full["cache_files_manifest"] == "cache-files.json",
         "Unexpected full87 archive names")
    full_path = closure_dir / "lake.tar.zst"
    need(full_path.stat().st_size == source_full["archive_bytes"]
         and gate["sha"](full_path) == source_full["archive_sha256"], "Full87 archive bytes differ")
    need(source_full["preserved_files"]["cache-files.json"]["sha256"]
         == gate["sha"](closure_dir / "cache-files.json"), "Full87 file map binding differs")
    for compact_name, closure_name in (("verification.json", "evidence/w20-downstream-verification.json"),
                                       ("resource-monitor.json", "evidence/w20-resource-monitor.json")):
        raw = safe["read_regular"](closure_dir, compact_name)
        need(raw == safe["read_regular"](compact_dir, compact_name), "Same-run raw evidence differs")
        safe["check_pin"](raw, source_full["preserved_files"][closure_name], closure_name)
    complete = scan_archive(full_path, manifest_full, safe)
    need(complete[manifest_full["ledger"]] == actual_ledger_raw,
         "Full87 and compact actual serialized ledgers differ")
    need(set(compact) <= set(complete), "Compact objects missing from full87")
    for name, raw in compact.items():
        need(complete[name] == raw, "Compact and full87 byte disagreement: " + name)
    objects = {}
    for module in cfg["expected_existing87_sha256"]:
        info = safe["object_info"](complete, module, receipt["toolchain"])
        obj = {"actual_object_key": info["computed_key"], "olean_sha256": info[".olean"]["sha256"],
               "trace_sha256": info[".trace"]["sha256"]}
        objects[module] = obj
        if module in source["objects"]:
            expected = source["objects"][module]
            need(obj["actual_object_key"] == expected["accepted_key"] == actual_ledger.get(module)
                 and obj["olean_sha256"] == expected["olean_sha256"]
                 and obj["trace_sha256"] == expected["trace_sha256"], "Accepted50 object/trace/ledger mismatch")
    peers = peer_acceptance(cfg, safe, objects, actual_ledger, gate)
    need({m for m,o in objects.items() if actual_ledger.get(m) != o["actual_object_key"]} == set(peers),
         "Unexpected existing ledger/object discrepancy")
    costs = prior_costs(cfg, binding, objects, gate)
    need(published["current_object_resource_costs"] == binding["current_object_resource_costs"],
         "Publication recovery did not retain exact selected resource history")
    return {
        "schema": 1, "status": "paired50-mathematics-publication-and-full87-authenticated",
        "source_commit": os.environ["GITHUB_SHA"], "original_source_commit": ORIGINAL_SOURCE,
        "inputs_sha256": os.environ["INPUTS_SHA256"], "helper_sha256": gate["sha"](root / "gate/foundation50.py"),
        "original_run": old_run, "publication_recovery": cfg["accepted50_publication"]["recovery"],
        "accepted_module_keys": replay["accepted_module_keys"], "objects": objects,
        "ledger_entries_for_closure": {m: actual_ledger.get(m) for m in objects},
        "receipt_authenticated_unselected_keys": peers, "prior_object_resources": costs,
        "original_actual_ledger_sha256": digest(actual_ledger_raw),
        "raw_receipts": cfg["accepted50"]["files"],
        "full_closure_original_status": LABEL, "full_closure_acceptance_inferred": False,
        "full_closure_file_count": len(complete), "full_closure_source_count": len(objects),
        "old_archive_files": manifest_full["files"],
        "selected50_acceptance_source": "actual passed canonical receipt plus actual object/trace/serialized-ledger identity",
        "no_ledger_keys_synthesized": True,
    }, compact_dir, complete

def plan():
    cfg, root, gate, helper, safe, temp = runtime()
    result, compact_dir, _ = authenticate()
    gate["write_json"](temp / "w20-foundation50-provenance.json", result)
    helper["output"](required="true", directory=str(compact_dir))
    print("Original50 mathematics, explicit later failure, separate publication and full87 bytes are authenticated.")

def install():
    cfg, root, gate, helper, safe, temp = runtime()
    result, compact_dir, complete = authenticate()
    plan_path = temp / "w20-foundation50-provenance.json"
    need(gate["read_json"](plan_path) == result, "Source-bound foundation plan changed")
    helper["install"](str(compact_dir))
    lake = Path.cwd() / "lean/.lake"
    need(lake.is_dir() and not lake.is_symlink() and lake.resolve() == lake, "Current cache redirects")
    ledger_relative = ".lake/kernel-replay-ok.json"
    before = safe["read_regular"](Path.cwd() / "lean", ledger_relative)
    ledger = safe["ledger_data"](before)
    for module, key in result["accepted_module_keys"].items():
        need(ledger.get(module) == key, "Strict compact intake did not preserve accepted50")
    # Full closure restores only authentic outputs. Its ledger is evidence, not
    # a second ledger overlay. The strict helper merged actual saved ledgers.
    observed = {}
    for name, raw in complete.items():
        if name == ledger_relative:
            continue
        observed[name] = safe["read_regular"](Path.cwd() / "lean", name, missing=True)
    for name, old in observed.items():
        raw = complete[name]
        if old != raw:
            safe["atomic_write"](Path.cwd() / "lean", name, raw, old)
    for name, raw in complete.items():
        if name != ledger_relative:
            need(safe["read_regular"](Path.cwd() / "lean", name) == raw, "Installed full87 output differs")
    after = safe["read_regular"](Path.cwd() / "lean", ledger_relative)
    need(after == before, "Full87 output restoration changed the actual saved ledger")
    for module, obj in result["objects"].items():
        need(helper["object_key"](module, Path("lean/lean-toolchain").read_text().strip()) == obj["actual_object_key"],
             "Actual restored object key differs")
        need(ledger.get(module) == result["ledger_entries_for_closure"][module],
             "Merged actual ledger altered a retained foundation entry")
    result.update(status="accepted50-and-authenticated-full87-restored",
                  ledger_before_closure_sha256=digest(before),
                  ledger_after_closure_sha256=digest(after),
                  full_closure_ledger_written=False,
                  installed_output_count=len(observed),
                  exact_actual_saved_ledgers_only=True,
                  actual_compact_intake=gate["read_json"](temp / "w20-accepted50-cache-intake.json"))
    gate["write_json"](temp / "w20-foundation50-intake.json", result)
    print("Accepted50 compact objects and all87 actual dependency outputs restored; no replay key was manufactured.")

if __name__ == "__main__":
    if sys.argv[1:] == ["materialize"]:
        materialize()
    elif sys.argv[1:] == ["plan"]:
        plan()
    elif sys.argv[1:] == ["install"]:
        install()
    else:
        raise SystemExit("usage: foundation50.py materialize | plan | install")
