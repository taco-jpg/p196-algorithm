#!/usr/bin/env python3
"""Selective reuse of two Ports objects accepted by the original canonical gate.

The retained Ports archive has no serialized replay ledger. Two exact accepted
pairs are restored from the authenticated canonical receipt, never described as
archived ledger entries. The original later-maintenance failure stays explicit.
No compiler/checker, source mutation, or unrelated ledger replacement occurs.
"""
from datetime import datetime
import hashlib
import io
import json
import os
from pathlib import Path
import re
import runpy
import sys
import tarfile
import urllib.request

PINS = json.loads(r'''{
  "schema": "p196-receipt-authenticated-ports-v1",
  "repository": "taco-jpg/p196-algorithm",
  "source_commit": "099380380100fb3d8b279f6f66fbf19eaef8a5be",
  "receipt_commit": "3942050c3b0b72efa78a8a9223b3295b51be48cf",
  "run_id": 51612533937,
  "run_attempt": 1,
  "job_id": 159528101356,
  "original_run_conclusion": "failure",
  "original_mathematical_steps": {
    "8": "Run unchanged source verification with a 1200-second total bound",
    "9": "Bind first acceptance and capture all three sources and nine objects",
    "10": "Publish original acceptance permanently before maintenance"
  },
  "original_failed_maintenance_step": {
    "number": 11,
    "name": "Regenerate all canonical catalogs and check repository obligations"
  },
  "report_root": "reports/research/W20ScalarT240Outer53Consequences",
  "original_project": "W20ScalarT240Outer53Consequences",
  "final_project": "W20ScalarT240OuterThird53Ports",
  "modules": [
    "P196.W20ScalarT240.OuterThird53PortsFinite",
    "P196.W20ScalarT240.OuterThird53Ports"
  ],
  "accepted_module_keys": {
    "P196.W20ScalarT240.OuterThird53PortsFinite": "62e89117118113e23f260b169f8f55c4c47988aaf9947f0faa9d4d356099ef45",
    "P196.W20ScalarT240.OuterThird53Ports": "7bbd3fc487d8d9131c1d39189d779e54483bc7a18a9d29ac7b849ede4a1bb6b1"
  },
  "original_module_keys": {
    "P196.W20ScalarT240.OuterJoint53Bits": "99a9278f91a884829ebb6a509987bd5a5bfcf4710f63bf4deff85abf3b2a5a1a",
    "P196.W20ScalarT240.OuterThird53Ports": "7bbd3fc487d8d9131c1d39189d779e54483bc7a18a9d29ac7b849ede4a1bb6b1",
    "P196.W20ScalarT240.OuterThird53PortsFinite": "62e89117118113e23f260b169f8f55c4c47988aaf9947f0faa9d4d356099ef45"
  },
  "original_source_sha256": {
    "P196.W20ScalarT240.OuterJoint53Bits": "936d1c0e587e542a0248446c8c1990dadbefd75b6a618ef4229708002345aa60",
    "P196.W20ScalarT240.OuterThird53Ports": "a06ba011a4ad95012b0e3cf271a2aad3c99cc69abe8235c8b5767493a7d27fab",
    "P196.W20ScalarT240.OuterThird53PortsFinite": "1c06a5ad88019492cf253c0ed09be4af2ce9918831d99671d04a8440007b7db9"
  },
  "final_endpoints": [
    "W20ScalarT240.OuterThird53Ports.history_of_check",
    "W20ScalarT240.OuterThird53Ports.history_of_four_edges",
    "W20ScalarT240.OuterThird53Ports.caps_high_port_history",
    "W20ScalarT240.OuterThird53Ports.caps_fourth_obstructions"
  ],
  "original_endpoints": [
    "W20ScalarT240.OuterThird53Ports.history_of_check",
    "W20ScalarT240.OuterThird53Ports.history_of_four_edges",
    "W20ScalarT240.OuterThird53Ports.caps_high_port_history",
    "W20ScalarT240.OuterThird53Ports.caps_fourth_obstructions",
    "W20ScalarT240.OuterJoint53Bits.joint_pair_bit_predicate",
    "W20ScalarT240.OuterJoint53Bits.caps_bit_predicate"
  ],
  "toolchain": "leanprover/lean4:v4.19.0",
  "policy": {
    "tools/verify.py": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "tools/lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
    "lean/lean-toolchain": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea"
  },
  "receipt": {
    "git_blob": "a62e234a5288867bd12522b05d07d4d0b3fce188",
    "sha256": "2e334fb5d19a6c5b7f80ddf6841fce3e2bcc92a52c22b9bb8f71130030c1c0c0",
    "bytes": 791710
  },
  "archive": {
    "git_blob": "129af69ce6b57e1e4b942015e6d62a878977b15f",
    "sha256": "efe114b8a6caca4eb20ee92ac70b34cd2ea764f40ff083dd2f07e064973fc10b",
    "bytes": 409560
  },
  "hashes": {
    "git_blob": "91ad8c1ff1708743a80ef7fe83bb9727ccef8e9b",
    "sha256": "1f9db6f5f723bb4e7034d0b83a971f5f15bffbc31519734fa8d40037e66ada57",
    "bytes": 1279
  },
  "acceptance": {
    "path": "research/checkpoints/4363-outer53-consequences/acceptance.json",
    "git_blob": "2542a62480fbd20dcaec12a971fa36027be65f01",
    "sha256": "d897c904694e82d1bc4c02f7d22f9cbdb13c87c46a6fed3fe0e071c3f3da7d66",
    "bytes": 1658
  },
  "job_log": {
    "path": "ports-evidence/original-job.log",
    "git_blob": "d3e9745dd9d6394bc4776db436367adcee1cd5ca",
    "sha256": "d347b21958f8313e811bdd1cf3a8b594d220b6eeeb7a2d612669884de9ed1509",
    "bytes": 155210
  },
  "original_workflow": {
    "path": ".github/workflows/research-4363-outer53-consequences.yml",
    "git_blob": "d989bb847a18b24e1787725d4d0e02df0c5c0a32",
    "sha256": "4647b736ea1de3a723165303d1738cf10b476e5aabc501abae7e893174c8e4f1",
    "bytes": 7251
  },
  "original_support": {
    "path": "research/checkpoints/4363-outer53-consequences/gate-support.py",
    "git_blob": "32dfaca3c1b40969e45bd13264eac186194d76a0",
    "sha256": "e78a3349704ef9580a34bbe9d06c4b41f4a4df3f457f629ba37b369a73842071",
    "bytes": 15290
  },
  "generic_utilities_sha256": "ebfcb5f3f18c8fed97df9d2f6e8477b74796115b6f4aecfb3c5faf5e2729420e",
  "resource": {
    "build_elapsed_reported": [
      16.91,
      1.74,
      0.34
    ],
    "build_peak_rss_kib": [
      638704,
      466340,
      441792
    ],
    "canonical_window_upper_seconds": 15,
    "compile_replay_upper_seconds": {
      "P196.W20ScalarT240.OuterThird53PortsFinite": 32,
      "P196.W20ScalarT240.OuterThird53Ports": 17
    },
    "original_virtual_memory_limit_bytes": 8589934592,
    "per_module_replay_seconds": null,
    "per_module_replay_peak_rss_bytes": null
  },
  "archived_ledger_available": false,
  "reuse_mode": "RECEIPT_AUTHENTICATED_REUSE",
  "policy_basis": "The unchanged canonical verifier emits accepted_module_keys only for actual ledger entries equal to its toolchain/olean/trace key. This intake copies those exact previously accepted pairs after authenticating all original bytes; it does not claim that a serialized original ledger was archived."
}''')

GENERIC_PATH = Path(__file__).with_name("generic_cache.py")
if hashlib.sha256(GENERIC_PATH.read_bytes()).hexdigest() != PINS["generic_utilities_sha256"]:
    raise SystemExit("Reviewed shared intake utilities differ")
U = runpy.run_path(str(GENERIC_PATH))
require, digest, json_data, json_bytes = (U[x] for x in
    ("require", "digest", "json_data", "json_bytes"))
read_regular, atomic_write, check_pin = (U[x] for x in
    ("read_regular", "atomic_write", "check_pin"))
LEDGER = "lean/.lake/kernel-replay-ok.json"
REPORT = "w20-ports-cache-intake.json"
SUFFIXES = (".olean", ".ilean", ".trace")


def source_path(module):
    return "lean/" + module.replace(".", "/") + ".lean"


def object_stem(module):
    return "lean/.lake/build/lib/lean/" + module.replace(".", "/")


def api(path):
    token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
    require(bool(token), "Read-only Actions token is required for original run provenance")
    request = urllib.request.Request(
        "https://api.github.com/repos/" + PINS["repository"] + path,
        headers={"Authorization": "Bearer " + token,
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28"})
    with urllib.request.urlopen(request, timeout=30) as response:
        raw = response.read(4 * 1024 * 1024 + 1)
    require(len(raw) <= 4 * 1024 * 1024, "Unexpected Actions response size")
    return json_data(raw)


def original_run():
    run = api("/actions/runs/" + str(PINS["run_id"]) + "/attempts/1")
    job = api("/actions/jobs/" + str(PINS["job_id"]))
    require(run["id"] == PINS["run_id"] and run["run_attempt"] == 1
            and run["head_sha"] == PINS["source_commit"]
            and run["status"] == "completed" and run["conclusion"] == "failure",
            "Original run identity or recorded failure differs")
    require(job["id"] == PINS["job_id"] and job["run_id"] == PINS["run_id"]
            and job["run_attempt"] == 1 and job["head_sha"] == PINS["source_commit"]
            and job["status"] == "completed" and job["conclusion"] == "failure",
            "Original job identity or recorded failure differs")
    steps = {str(step["number"]): step for step in job["steps"]}
    for number, name in PINS["original_mathematical_steps"].items():
        require(steps[number]["name"] == name
                and steps[number]["status"] == "completed"
                and steps[number]["conclusion"] == "success",
                "Original mathematical/publication stage did not pass: " + number)
    failed = PINS["original_failed_maintenance_step"]
    step = steps[str(failed["number"])]
    require(step["name"] == failed["name"] and step["conclusion"] == "failure",
            "Original later-maintenance failure differs")
    return {"run_id": run["id"], "run_attempt": 1, "job_id": job["id"],
            "source_commit": run["head_sha"], "conclusion": "failure",
            "mathematical_stages": "success", "later_maintenance": "failure"}


def read_archive(raw):
    data_paths = {source_path(m) for m in PINS["original_module_keys"]}
    data_paths |= {object_stem(m) + s for m in PINS["original_module_keys"]
                   for s in SUFFIXES}
    expected = data_paths | {"manifest.json"}
    result = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as archive:
        entries = archive.getmembers()
        require(len(entries) == 13 and {e.name for e in entries} == expected
                and len({e.name.casefold() for e in entries}) == 13,
                "Ports archive membership differs")
        require(sum(e.size for e in entries) <= 64 * 1024 * 1024,
                "Unexpected expanded Ports archive size")
        for entry in entries:
            require(entry.isfile() and not entry.issym() and not entry.islnk()
                    and 0 <= entry.size <= 16 * 1024 * 1024,
                    "Ports archive must contain bounded regular files only")
            U["checked_parts"](entry.name)
            data = archive.extractfile(entry).read()
            require(len(data) == entry.size, "Ports archive member size differs")
            result[entry.name] = data
    # The original writer counted twelve data files separately from this
    # thirteenth metadata member. Keep the original archive bytes unchanged.
    manifest = json_data(result.pop("manifest.json"))
    require(isinstance(manifest, dict)
            and set(manifest) == {"source_commit", "files"}
            and manifest["source_commit"] == PINS["source_commit"]
            and isinstance(manifest["files"], list) and len(manifest["files"]) == 12,
            "Original Ports archive manifest scope differs")
    declared = {}
    for item in manifest["files"]:
        require(isinstance(item, dict) and set(item) == {"path", "bytes", "sha256"},
                "Original Ports manifest entry schema differs")
        path = item["path"]
        require(isinstance(path, str) and path in data_paths and path not in declared,
                "Original Ports manifest path inventory differs")
        require(type(item["bytes"]) is int and item["bytes"] == len(result[path])
                and isinstance(item["sha256"], str)
                and item["sha256"] == digest(result[path]),
                "Original Ports manifest member bytes differ: " + path)
        declared[path] = item
    require(set(declared) == data_paths, "Original Ports manifest is incomplete")
    return result

def authenticate(reader, repo):
    root, commit = PINS["report_root"], PINS["receipt_commit"]
    raw = reader.read(commit, root + "/verification.json")
    check_pin(raw, PINS["receipt"], "original Ports canonical receipt")
    receipt = json_data(raw)
    require(receipt["schema"] == 1 and receipt["status"] == "passed"
            and receipt["errors"] == [] and receipt["source_commit"] == PINS["source_commit"]
            and receipt["toolchain"] == PINS["toolchain"], "Original receipt identity differs")
    require(set(receipt["requested_build_modules"]) == set(PINS["original_module_keys"])
            and receipt["requested_audit_projects"] == [PINS["original_project"]],
            "Original three-module scope differs")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        require(receipt["phases"][phase]["status"] == "passed"
                and not receipt["phases"][phase].get("errors", []),
                "Original canonical phase did not pass: " + phase)
    replay = receipt["phases"]["kernel_replay"]
    require(receipt["phases"]["build"]["selected_module_count"] == 3
            and receipt["phases"]["build"]["returncode"] == 0
            and replay["module_count"] == replay["requested_replay_count"] == 3
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == PINS["original_module_keys"],
            "Original complete fresh-replay coverage differs")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    audit = receipt["endpoint_audits"][PINS["original_project"]]
    require(receipt["phases"]["axioms"]["endpoint_entries_checked"] == 6
            and set(receipt["allowed_axioms"]) == allowed
            and set(audit["requested"]) == set(PINS["original_endpoints"])
            and set(audit["observed_axioms"]) == set(PINS["original_endpoints"])
            and all(set(a) <= allowed for a in audit["observed_axioms"].values()),
            "Original six-endpoint allowed-axiom audit differs")
    require(receipt["verification_script_sha256"] == PINS["policy"]["tools/verify.py"]
            and receipt["verification_support_sha256"]
            == {"lean_source.py": PINS["policy"]["tools/lean_source.py"]},
            "Original canonical verifier differs")
    for path, expected in PINS["policy"].items():
        current = read_regular(repo, path)
        require(digest(current) == expected
                and current == reader.read(PINS["source_commit"], path),
                "Current toolchain/verifier differs: " + path)
    for path in ("lean/lakefile.toml", "lean/lakefile.lean", "lean/lake-manifest.json"):
        require(read_regular(repo, path, missing=True)
                == reader.read(PINS["source_commit"], path, optional=True),
                "Original build configuration changed: " + path)
    for label in ("original_workflow", "original_support"):
        pin = PINS[label]
        check_pin(reader.read(PINS["source_commit"], pin["path"]), pin, label)
    hashes_raw = reader.read(commit, root + "/accepted-objects.hashes.json")
    check_pin(hashes_raw, PINS["hashes"], "original object summary")
    hashes = json_data(hashes_raw)
    acceptance_raw = reader.read(commit, PINS["acceptance"]["path"])
    check_pin(acceptance_raw, PINS["acceptance"], "original acceptance record")
    acceptance = json_data(acceptance_raw)
    require(acceptance["status"] == "MATHEMATICAL_GATE_PASSED_BEFORE_MAINTENANCE"
            and acceptance["original_acceptance"] == hashes,
            "Original acceptance record differs")
    require(hashes["accepted_module_keys"] == PINS["original_module_keys"]
            and hashes["source_sha256"] == PINS["original_source_sha256"]
            and hashes["receipt_sha256"] == PINS["receipt"]["sha256"]
            and hashes["archive_sha256"] == PINS["archive"]["sha256"]
            and hashes["archive_bytes"] == PINS["archive"]["bytes"]
            and hashes["source_commit"] == PINS["source_commit"]
            and hashes["run_id"] == str(PINS["run_id"])
            and hashes["file_count"] == 12 and hashes["object_files"] == 9
            and hashes["source_files"] == 3 and hashes["fresh_replays"] == 3
            and hashes["endpoint_count"] == 6, "Original object summary scope differs")
    archive_raw = reader.read(commit, root + "/accepted-objects.tar.gz")
    check_pin(archive_raw, PINS["archive"], "original accepted Ports archive")
    members = read_archive(archive_raw)
    objects = {}
    for module, expected in PINS["original_source_sha256"].items():
        path = source_path(module)
        require(members[path] == reader.read(PINS["source_commit"], path)
                and digest(members[path]) == expected
                == receipt["source_modules_sha256"][module],
                "Archived original source differs: " + module)
        stem = object_stem(module)
        obj = {s: {"bytes": len(members[stem+s]), "sha256": digest(members[stem+s])}
               for s in SUFFIXES}
        key = U["object_key"](PINS["toolchain"], members[stem+".olean"], members[stem+".trace"])
        require(key == PINS["original_module_keys"][module]
                == replay["accepted_module_keys"][module],
                "Original object/trace/toolchain key differs: " + module)
        objects[module] = {**obj, "accepted_key": key}
    return {"receipt": receipt, "members": members, "objects": objects,
            "original_run": original_run()}


def bind_sources(repo, reader, cfg, bundle):
    require(cfg["ports"] == PINS, "Reviewed Ports intake configuration differs")
    project = cfg["projects"][PINS["final_project"]]
    require(set(project["modules"]) == set(PINS["modules"])
            and set(project["endpoints"]) == set(PINS["final_endpoints"]),
            "Current Ports registration differs")
    syntax = runpy.run_path(str(repo / "tools/lean_source.py"))
    todo, closure = list(PINS["modules"]), {}
    while todo:
        module = todo.pop()
        if module in closure:
            continue
        path = source_path(module)
        raw = read_regular(repo, path)
        require(raw == reader.read(reader.head(), path), "Uncommitted dependency source")
        actual = digest(raw)
        require(actual == cfg["current_import_closure_sha256"][module]
                == bundle["receipt"]["source_modules_sha256"][module],
                "Original Ports import source changed: " + module)
        closure[module] = actual
        for imported in syntax["imports"](raw.decode()):
            if imported.startswith("P196."):
                todo.append(imported)
    return {"source_commit": reader.head(), "toolchain": PINS["toolchain"],
            "import_closure_sha256": closure,
            "final_project": PINS["final_project"], "final_endpoints": PINS["final_endpoints"]}


def resource_bounds(repo, reader, cfg):
    pin = PINS["job_log"]
    path = cfg["gate_root"] + "/" + pin["path"]
    raw = read_regular(repo, path)
    check_pin(raw, pin, "original complete Ports job log")
    require(raw == reader.read(reader.head(), path), "Uncommitted original job evidence")
    text = raw.decode("utf-8")
    observed = re.findall(r"(?m)^\S+ BUILD_ELAPSED_SECONDS=([0-9.]+) BUILD_MAX_RSS_KIB=([0-9]+)$", text)
    require([(float(a), int(b)) for a, b in observed]
            == list(zip(PINS["resource"]["build_elapsed_reported"],
                        PINS["resource"]["build_peak_rss_kib"])),
            "Actual three build resource records differ")
    lines = text.splitlines()
    command = next(i for i, line in enumerate(lines) if
        "timeout --kill-after=30s 1200s python3 tools/verify.py --changed" in line)
    start = max(i for i in range(command) if "##[group]Run " in lines[i])
    end = next(i for i in range(command+1, len(lines)) if
        '##[group]Run python3 "$P196_GATE_SUPPORT" acceptance' in lines[i])
    stamp = lambda line: datetime.fromisoformat(line.split(" ", 1)[0].replace("Z", "+00:00"))
    elapsed = (stamp(lines[end]) - stamp(lines[start])).total_seconds()
    require(0 < elapsed < PINS["resource"]["canonical_window_upper_seconds"],
            "Original complete canonical time window exceeds its conservative bound")
    require("ulimit -v 8388608" in text, "Original memory limit record is missing")
    for i, module in enumerate(PINS["modules"]):
        require(float(observed[i][0]) + 0.01
                + PINS["resource"]["canonical_window_upper_seconds"]
                <= PINS["resource"]["compile_replay_upper_seconds"][module],
                "Prior-resource upper bound is insufficient")
    return {**pin, "path": path, "source_commit": PINS["source_commit"],
            "receipt_commit": PINS["receipt_commit"], "run_id": PINS["run_id"],
            "job_id": PINS["job_id"], "canonical_window_seconds": elapsed}


def installation_plan(repo, bundle):
    old_raw = read_regular(repo, LEDGER)
    old = U["ledger_data"](old_raw)
    outputs = {}
    for module, key in PINS["accepted_module_keys"].items():
        require(module not in old or old[module] == key, "Conflicting current Ports ledger entry")
        for suffix in SUFFIXES:
            path = object_stem(module) + suffix
            current = read_regular(repo, path, missing=True)
            require(current is None or current == bundle["members"][path],
                    "Conflicting current Ports output: " + path)
            outputs[path] = current
    return {"ledger_raw": old_raw, "ledger": old, "outputs": outputs}


def install_selected(repo, bundle, plan):
    require(read_regular(repo, LEDGER) == plan["ledger_raw"], "Current ledger changed")
    for path, old in plan["outputs"].items():
        require(read_regular(repo, path, missing=True) == old, "Ports output changed before install")
    actions = {path: atomic_write(repo, path, bundle["members"][path], old)
               for path, old in plan["outputs"].items()}
    require(read_regular(repo, LEDGER) == plan["ledger_raw"], "Current ledger changed during install")
    merged = dict(plan["ledger"])
    # These exact pairs are a projection of the ORIGINAL canonical saved state,
    # authenticated by its passed receipt and actual object/trace/toolchain bytes.
    # No original serialized ledger is claimed or bulk-restored.
    merged.update(PINS["accepted_module_keys"])
    others = {m: k for m, k in plan["ledger"].items() if m not in PINS["modules"]}
    require({m: k for m, k in merged.items() if m not in PINS["modules"]} == others,
            "Unrelated ledger entries changed")
    raw = plan["ledger_raw"] if merged == plan["ledger"] else json_bytes(merged)
    ledger_action = atomic_write(repo, LEDGER, raw, plan["ledger_raw"])
    for path in actions:
        require(read_regular(repo, path) == bundle["members"][path], "Installed Ports bytes differ")
    require(read_regular(repo, LEDGER) == raw, "Installed Ports ledger differs")
    return {"outputs": actions, "ledger_action": ledger_action,
            "ledger_before_sha256": digest(plan["ledger_raw"]), "ledger_after_sha256": digest(raw),
            "ledger_entries_before": len(plan["ledger"]), "ledger_entries_after": len(merged),
            "unrelated_entries_preserved": len(others),
            "unrelated_entries_sha256": digest(json_bytes(others)),
            "accepted_pairs_copied_from_original_canonical_receipt": PINS["accepted_module_keys"],
            "archived_ledger_available": False}


def main():
    runner = None
    report = {"schema": "p196-selective-ports-intake-v1", "status": "failed",
              "reuse_mode": "RECEIPT_AUTHENTICATED_REUSE", "archived_ledger_available": False,
              "compiler_or_checker_executed": False, "combined_canonical_acceptance_claimed": False}
    try:
        repo, reader, cfg, runner, input_hash = U["load_gate"]()
        relative = cfg["gate_root"] + "/gate/ports_cache.py"
        require(Path(__file__).absolute() == repo / relative, "Unexpected Ports helper path")
        raw = read_regular(repo, relative)
        check_pin(raw, cfg["support_files"]["gate/ports_cache.py"], relative)
        require(raw == reader.read(reader.head(), relative), "Uncommitted Ports helper")
        report.update(source_commit=reader.head(), inputs_sha256=input_hash,
                      helper_sha256=digest(raw), modules=PINS["modules"])
        U["write_receipt"](runner, REPORT, {**report, "status": "in-progress"})
        bundle = authenticate(reader, repo)
        sources = bind_sources(repo, reader, cfg, bundle)
        resources = resource_bounds(repo, reader, cfg)
        plan = installation_plan(repo, bundle)
        installation = install_selected(repo, bundle, plan)
        prior = {}
        for i, module in enumerate(PINS["modules"]):
            obj = bundle["objects"][module]
            prior[module] = {
                "module": module, "accepted_key": obj["accepted_key"],
                "olean_sha256": obj[".olean"]["sha256"], "trace_sha256": obj[".trace"]["sha256"],
                "compile_replay_seconds": PINS["resource"]["compile_replay_upper_seconds"][module],
                "cost_kind": "conservative_upper_bound_not_an_exact_per_module_measurement",
                "build_elapsed_reported_seconds": PINS["resource"]["build_elapsed_reported"][i],
                "build_peak_rss_kib": PINS["resource"]["build_peak_rss_kib"][i],
                "per_module_replay_seconds": None, "per_module_replay_peak_rss_bytes": None,
                "original_virtual_memory_limit_bytes": 8589934592,
                "resource_receipt_pin": resources}
        report.update(
            status="passed", original_run=bundle["original_run"],
            original_receipt=PINS["receipt"], original_archive=PINS["archive"],
            historical_source_commit=PINS["source_commit"], receipt_commit=PINS["receipt_commit"],
            source_binding=sources, accepted_module_keys=PINS["accepted_module_keys"],
            objects={m: bundle["objects"][m] for m in PINS["modules"]},
            archived_member_count_verified=13, archived_data_member_count_verified=12,
            archived_metadata_member_count_verified=1, installed_member_count=6,
            installation=installation, prior_resource=prior,
            canonical_verifier_unchanged=True, original_maintenance_failure_preserved=True)
        U["write_receipt"](runner, REPORT, report)
        print(json.dumps({"status": report["status"], "reuse_mode": report["reuse_mode"],
                          "modules": PINS["modules"], "receipt": str(runner / REPORT)}, sort_keys=True))
    except BaseException as error:
        if runner is not None:
            report.update(status="failed", error=type(error).__name__ + ": " + str(error))
            U["write_receipt"](runner, REPORT, report)
        raise


if __name__ == "__main__":
    main()
