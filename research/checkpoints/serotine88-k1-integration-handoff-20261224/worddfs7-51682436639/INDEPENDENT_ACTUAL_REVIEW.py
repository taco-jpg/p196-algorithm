#!/usr/bin/env python3
"""Read only the exact WordDFS7 run bytes; write this independent intake receipt.
No proof tool, subprocess, network, runtime hydration, or remote operation is allowed.
"""
import sys

def forbid_execution_or_network(event, args):
    if event.startswith(("subprocess.", "socket.", "os.exec", "os.spawn", "os.posix_spawn")) or event in {"os.system", "os.fork", "os.forkpty", "pty.spawn"}:
        raise RuntimeError("METADATA_ONLY_FORBIDDEN:" + event)
sys.addaudithook(forbid_execution_or_network)

from pathlib import Path, PurePosixPath
from datetime import datetime
import hashlib
import json
import re
import zipfile

RUN = 51682436639
JOB = 159760913650
ARTIFACT = 17807542812
COMMIT = "2b54db56f541c5512bc3742e16e9b875fc734567"
PARENT = "7041f9abdebdf9dcd8f3e99e25dce579867be8e8"
ZIP_SHA = "f27efc0ac97d29739d0f7fa1cf959eb414f56a297161d1be74cf7a9ae358b044"
MANIFEST_SHA = "e9f8dde5cab9e40e7d969485e07298dad09282421c4e832a3d641e5a2e0e146d"
GATE_SHA = "d052f8cdb430f54cb24507a5356d672e17be568020afdfce5d5f76af0255632c"
WORKFLOW_SHA = "3ac751b976ffbd6ab127751c69a27d72487fcff1248889770b2b43f18a17d057"
SOURCE_SHA = "4b97b119374ede53748eb05b99678f60236ac9ac52b45d06da61f59f2541edc3"
AUDIT_SHA = "948faca6564b9dd5da3f8420c8b3e3f715fba28249cf1603ee1af11fdd758c3c"
OBJECT_SHA = "3d9ce0328c043c3687875a843eba912edb9fbe48e9edf52efc4d36daa157c95e"
RUNTIME_SHA = "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
LEAN_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
TARGET = "P196.K1WindowRetention.WordDFS"
DFS = "P196.K1WindowRetention.DFS"
FLAGS = ["-j1", "-s65536", "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true"]
ALLOWED = ["propext", "Classical.choice", "Quot.sound"]
POLICY = {"allowed_axioms": ALLOWED, "memory_bytes": 2147483648, "stage_wall_seconds": 30, "threads": 1}
ENDPOINTS = [DFS + "." + n for n in ["fixedBound_put", "dfsWordLeaves64_eq", "searchWordLeaves64_eq", "searchWordLeaves64_toNat", "searchWordLeaves64_zero_iff_of_bound", "searchWordLeaves64_ne_zero_of_concrete", "zero_word_report_excludes_concrete"]]
BASE = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(__file__).resolve().parent
OUT = BASE / "INDEPENDENT_ACTUAL_REVIEW.json"
E = BASE / "extracted"
checks = []
inputs = {}
zip_inventory = []

def sha(data):
    return hashlib.sha256(data).hexdigest()

def check(label, condition, evidence=None):
    row = {"check": label, "pass": bool(condition)}
    if evidence is not None:
        row["evidence"] = evidence
    checks.append(row)
    if not condition:
        raise AssertionError(label)

def read(path):
    data = path.read_bytes()
    inputs[str(path.relative_to(BASE))] = {"bytes": len(data), "sha256": sha(data)}
    return data

def doc(name):
    return json.loads(read(E / name))

def pin(name, expected, size=None):
    data = read(E / name)
    check("artifact pin " + name, sha(data) == expected and (size is None or len(data) == size), {"sha256": sha(data), "bytes": len(data)})
    return data

def axioms(text):
    found = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]|'([^']+)' does not depend on any axioms", text)
    pairs = [(a or c, [x.strip() for x in b.split(",") if x.strip()]) for a, b, c in found]
    check("unique axiom report names", len(pairs) == len(dict(pairs)))
    return dict(pairs)

report = {
    "schema": "p196-manager88-worddfs7-independent-actual-intake-v1",
    "reviewer": "/root/loaded11_gate_prepare",
    "status": "NOT_ACCEPTED",
    "scope": "Exact run artifact, new target stages, reused byte identities, complete seven-contract imported audit",
    "native_processes_started_by_reviewer": 0,
    "network_calls_by_reviewer": 0,
    "old_proof_reviews_repeated": False,
    "canonical_integration": False,
    "original_decimal196_status": "UNDECIDED",
}
try:
    raw_zip = read(BASE / "original_artifact.zip")
    check("exact original artifact ZIP", len(raw_zip) == 25913116 and sha(raw_zip) == ZIP_SHA)
    with zipfile.ZipFile(BASE / "original_artifact.zip") as z:
        members = z.infolist()
        names = [x.filename for x in members]
        check("106 unique regular artifact members", len(names) == 106 and len(set(names)) == 106 and all(not x.is_dir() for x in members))
        check("safe retained ZIP paths", all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts for n in names))
        actual_names = sorted(str(x.relative_to(E)) for x in E.rglob("*") if x.is_file())
        check("extraction exactly covers original archive", sorted(names) == actual_names)
        for item in members:
            raw = z.read(item)
            local = (E / item.filename).read_bytes()
            check("CRC-read and exact extraction " + item.filename, len(raw) == item.file_size and raw == local)
            zip_inventory.append({"path": item.filename, "bytes": len(raw), "sha256": sha(raw), "crc32": item.CRC})
    m = json.loads(pin("manifest.json", MANIFEST_SHA))
    pin("gate.py", GATE_SHA)
    pin("workflow.yml.txt", WORKFLOW_SHA)
    source = pin("WordDFS.lean.txt", SOURCE_SHA, 6998).decode()
    audit = pin("ImportedAudit.lean.txt", AUDIT_SHA, 5190).decode()
    check("released manifest exact activation and scope", m["ready"] is True and m["parent_commit"] == PARENT and m["target_scope"] == [TARGET])
    check("exact frozen new stage/resource contract", m["native_flags"] == FLAGS and m["policy"] == POLICY and m["whole_wall_seconds"] == 110 and m["planned_native_stages"] == ["compile", "replay", "imported-audit"])
    check("manifest prohibits old native work", m["dependency_compilations"] == 0 and m["dependency_replays"] == 0)
    check("manifest original conjecture and integration status", m["canonical_integration"] is False and m["original_decimal196_status"] == "UNDECIDED")
    for name, expected in {**m["controls"], **m["frozen_inputs"]}.items():
        pin(name, expected)
    check("original seven endpoint scope", m["endpoints"] == ENDPOINTS and m["targets"][0]["endpoints"] == ENDPOINTS)
    check("producer declarations exactly seven named endpoints", re.findall(r"(?m)^theorem\s+(\w+)", source) == [x.rsplit(".", 1)[1] for x in ENDPOINTS])
    check("target original imports", re.findall(r"(?m)^import\s+(\S+)", source) == ["P196.K1WindowRetention.WordHorizon", DFS])
    check("audit imports accepted new target", re.findall(r"(?m)^import\s+(\S+)", audit) == [TARGET])
    check("seven full intended examples retained", len(re.findall(r"(?m)^example\b", audit)) == 7)
    check("seven original explicit theorem applications", re.findall(r":=\s*\n\s*(P196[\w.]+)", audit) == ENDPOINTS)
    check("seven original axiom queries", re.findall(r"(?m)^#print axioms\s+(\S+)", audit) == ENDPOINTS)
    check("seven original explicit type queries", re.findall(r"(?m)^#check @(\S+)", audit) == ENDPOINTS)

    pairs = {x["module"]: x for x in m["accepted_word40_pairs"]}
    check("thirteen accepted Word40 pairs", len(pairs) == 13)
    pairs[DFS] = {"module": DFS, "source_sha256": m["dfs16"]["source_sha256"], "object_sha256": m["dfs16"]["object_sha256"], "object_bytes": m["dfs16"]["object_bytes"]}
    check("repaired accepted DFS pair selected", pairs[DFS]["source_sha256"] == "257dc991750bd04db067085e4c3039b94b02c8a8a3339d34e2255a884f1b9b21" and pairs[DFS]["object_sha256"] == "14d9d0e4257f7aefe02de79bc4324ef0da7b5fc879f4eb9b845d163a6f45915d")
    check("exact fourteen accepted dependency names", set(pairs) == set(m["project_dependencies"]) and len(pairs) == 14)
    old_sources = {n: p["source_sha256"] for n, p in pairs.items()}
    old_objects = {n: p["object_sha256"] for n, p in pairs.items()}
    expected_sources = {**old_sources, TARGET: SOURCE_SHA}
    expected_objects = {**old_objects, TARGET: OBJECT_SHA}
    for n, p in pairs.items():
        stem = n.replace(".", "/")
        pin("sources/" + stem + ".lean.txt", p["source_sha256"], p.get("source_bytes"))
        pin("objects/" + stem + ".olean", p["object_sha256"], p["object_bytes"])
    pin("sources/" + TARGET.replace(".", "/") + ".lean.txt", SOURCE_SHA, 6998)
    pin("objects/" + TARGET.replace(".", "/") + ".olean", OBJECT_SHA, 227296)
    check("exact fifteen retained source and object files", len(list((E / "sources").rglob("*.lean.txt"))) == 15 and len(list((E / "objects").rglob("*.olean"))) == 15)
    before, after = doc("before-bindings.json"), doc("after-bindings.json")
    check("zero-process preflight binds fifteen sources and fourteen objects", before == {"sources": expected_sources, "objects": old_objects, "audit_sha256": AUDIT_SHA, "native_processes_started": 0})
    check("three-process after-state binds unchanged old inputs plus new target", after == {"sources": expected_sources, "objects": expected_objects, "audit_sha256": AUDIT_SHA, "native_processes_started": 3})
    word_bind = doc("word40-dependency-bindings.json")
    dfs_bind = doc("dfs16-dependency-bindings.json")
    check("actual Word40 reuse binds exact thirteen pairs", word_bind["sources"] == {n: v for n, v in old_sources.items() if n != DFS} and word_bind["objects"] == {n: v for n, v in old_objects.items() if n != DFS})
    check("Word40 original twelve stages and final audit preserved without new old stages", word_bind["original_producer_stages"] == 12 and word_bind["actual_final_audit_processes"] == 1 and word_bind["dependency_compilations"] == word_bind["dependency_replays"] == 0)
    check("actual DFS reuse selects repaired pair without native work", dfs_bind["source_sha256"] == old_sources[DFS] and dfs_bind["object_sha256"] == old_objects[DFS] and dfs_bind["dependency_compilations"] == dfs_bind["dependency_replays"] == 0)
    check("historical resource qualifications preserved", word_bind["historical_qualification"] == m["historical_qualification"] and "Norm compilation omitted warningAsError" in m["historical_qualification"] and "4GiB/1200" in m["historical_qualification"])
    for dirname, key in [("accepted-word40", "accepted_word40"), ("accepted-dfs16", "dfs16")]:
        conf = m[key]
        pin(dirname + "/original_artifact.zip", conf["artifact_sha256"], conf["artifact_bytes"])
        for rel, digest in conf["evidence_hashes"].items():
            pin(dirname + "/" + rel, digest)

    runtime = doc("runtime-bindings.json")
    runtime_manifest = json.loads(pin("runtime_manifest.json", RUNTIME_SHA))
    prior_runtime = doc("accepted-word40/runtime-bindings.json")
    check("same original selected runtime inventory", runtime["selected"] == prior_runtime["selected"] and len(runtime["selected"]) == 1504)
    selected = {x["path"]: x for x in runtime["selected"]}
    full_runtime = {x["path"]: x for x in runtime_manifest["files"]}
    check("all selected runtime records match pinned original manifest", len(selected) == 1504 and all(full_runtime.get(k) == v for k, v in selected.items()))
    check("runtime selected kinds", sum(x["type"] == "file" for x in selected.values()) == 1492 and sum(x["type"] == "symlink" for x in selected.values()) == 12)
    check("actual compiler checker and source identities", selected["runtime/toolchain/bin/lean"]["sha256"] == LEAN_SHA and selected["runtime/checker/.lake/build/bin/lean4checker"]["sha256"] == CHECKER_SHA and runtime["checker_commit"] == CHECKER_COMMIT and runtime_manifest["checker_commit"] == CHECKER_COMMIT and runtime["manifest_sha256"] == RUNTIME_SHA)
    check("same three original archive providers", [x["provider"] for x in runtime["providers"]] == [m["archives"][k] for k in ["word40_final", "dfs16", "runtime"]])
    check("actual provider digests match exact provider pins", all(x["sha256"] == x["provider"]["sha256"] for x in runtime["providers"]))
    check("runtime archive actual byte binding", runtime["providers"][-1]["bytes"] == 563141676 and runtime["providers"][-1]["sha256"] == "5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8")

    result, acceptance = doc("result.json"), doc("module-acceptance.json")
    start, outcomes = doc("start.json"), doc("workflow-outcomes.json")
    allocation = "github-actions:" + str(RUN) + ":1"
    check("actual exact candidate and attempt", result["carrier_commit"] == start["carrier_commit"] == outcomes["carrier_commit"] == COMMIT and result["allocation"] == start["allocation"] == allocation and start["expected_parent"] == PARENT)
    check("actual run and manifest identity", str(start["run_id"]) == str(outcomes["run_id"]) == str(RUN) and start["manifest_sha256"] == result["manifest_sha256"] == MANIFEST_SHA)
    check("actual success no failure", result["status"] == "PASSED_WORDDFS7_THREE_STAGES_AND_SEVEN_FULL_CONTRACTS" and result["failure"] is None and result["native_processes_started"] == 3 and outcomes["controls"] == outcomes["gate"] == "success")
    check("actual scope and preserved undecided status", result["target_scope"] == [TARGET] and result["canonical_integration"] is False and result["original_decimal196_status"] == "UNDECIDED")
    check("actual no old compilation or replay", result["dependency_compilations"] == result["dependency_replays"] == 0)
    check("result binds exact final inputs", result["sources"] == expected_sources and result["objects"] == expected_objects)
    stage_files = ["01-compile", "02-replay", "03-imported-audit"]
    check("exactly three top-level native receipt files", sorted(p.stem for p in E.glob("*.json") if re.match(r"^\d\d-", p.name)) == stage_files)
    cwd = "/home/runner/work/_temp/p196-r75-worddfs7-" + str(RUN) + "/work"
    tools = cwd.rsplit("/", 1)[0] + "/tools/"
    commands = [
        [tools + "runtime/toolchain/bin/lean", *FLAGS, "-o", "P196/K1WindowRetention/WordDFS.olean", "P196/K1WindowRetention/WordDFS.lean"],
        [tools + "runtime/checker/.lake/build/bin/lean4checker", "--verbose", TARGET],
        [tools + "runtime/toolchain/bin/lean", *FLAGS, "ImportedAudit.lean"],
    ]
    logs, stages = {}, []
    for i, name in enumerate(stage_files):
        s = doc(name + ".json")
        log = read(E / "logs" / (name + ".log"))
        logs[name] = log.decode()
        stages.append(s)
        check(name + " exact stage module kind and argv", s["stage"] == name and s["module"] == TARGET and s["kind"] == ["compile", "replay", "audit"][i] and s["command"] == commands[i] and s["cwd"] == cwd)
        check(name + " passed within strict resources", s["status"] == "PASSED" and s["exit_code"] == 0 and s["timed_out"] is False and s["error_class"] is None and not s.get("integrity_error") and s["policy"] == POLICY and len(s["cpu_affinity"]) == 1 and 0 < s["seconds"] < 30)
        check(name + " raw log bound", sha(log) == s["log_sha256"])
        check(name + " all source hashes unchanged", s["source_hashes"] == expected_sources)
        check(name + " exact prior object identity", s["prior_objects"] == (old_objects if i == 0 else expected_objects))
        check(name + " no failure or recovery diagnostics", not re.search(r"\b(sorryAx|sorry|admit)\b|(?im:^\s*(error|warning):)", logs[name]))
        if i:
            check(name + " chronological serial execution", datetime.fromisoformat(stages[i-1]["finished_at_utc"]) <= datetime.fromisoformat(s["started_at_utc"]))
    check("result stage receipts match actual raw receipts", result["stages"] == stages)
    check("compile produces exact accepted object", stages[0]["produced_object_sha256"] == OBJECT_SHA)
    check("official replay names exact produced module", logs["02-replay"] == "replaying " + TARGET + "\n")
    elapsed = (datetime.fromisoformat(stages[-1]["finished_at_utc"]) - datetime.fromisoformat(stages[0]["started_at_utc"])).total_seconds()
    check("native phase within 110-second cap", 0 < elapsed < 110)

    compile_axioms = axioms(logs["01-compile"])
    audit_axioms = axioms(logs["03-imported-audit"])
    check("seven matching compile and actual imported axiom reports", set(audit_axioms) == set(ENDPOINTS) and compile_axioms == audit_axioms)
    check("only permitted actual axioms", all(set(v) <= set(ALLOWED) for v in audit_axioms.values()) and audit_axioms[ENDPOINTS[0]] == ["propext", "Quot.sound"])
    check("actual audit records match result and acceptance", result["imported_axioms"] == acceptance["observed_axioms"] == audit_axioms)
    type_blocks = re.findall(r"(?m)^@?([\w.]+)\s*:\s*([\s\S]*?)(?=^'[^']+' (?:depends|does not depend)|\Z)", logs["03-imported-audit"])
    check("seven full printed types in original order", [n.rsplit(".", 1)[-1] for n, _ in type_blocks] == [n.rsplit(".", 1)[-1] for n in ENDPOINTS] and len(type_blocks) == 7)
    check("every printed type retains explicit quantification", all(t.startswith("∀ ") for _, t in type_blocks))
    expected_hypotheses = {
        "searchWordLeaves64_zero_iff_of_bound": ["2 ≤ E.base", "E.base ≤ 32", "FixedBound E assigned digits", "FrameLegal (frame E k)", "searchLeaves E H assigned digits < UInt64.size", "↔ searchLeaves E H assigned digits = 0"],
        "zero_word_report_excludes_concrete": ["1 ≤ H", "FrameLegal (frame E 0)", "searchLeaves E H assigned digits < UInt64.size", "(searchWordLeaves64 E H assigned digits).toNat = 0", "¬∃ X", "PrefixFits E assigned digits (X 0)", "ConcreteStep (frame E k) (X k) (X (k + 1))"],
    }
    normalized_types = {n.rsplit(".", 1)[-1]: " ".join(t.split()) for n, t in type_blocks}
    for name, fragments in expected_hypotheses.items():
        check("critical conditional type " + name, all(x in normalized_types[name] for x in fragments))
    check("accepted new module source object and audit", acceptance["status"] == "FULLY_ACCEPTED_MODULE" and acceptance["module"] == TARGET and acceptance["source_sha256"] == SOURCE_SHA and acceptance["object_sha256"] == OBJECT_SHA and acceptance["audit_source_sha256"] == AUDIT_SHA and acceptance["audit_log_sha256"] == stages[-1]["log_sha256"])
    check("accepted exact seven endpoints axioms and objects", acceptance["endpoints"] == ENDPOINTS and set(acceptance["allowed_axioms"]) == set(ALLOWED) and acceptance["dependency_object_bindings"] == expected_objects)
    for key, name in zip(["compile", "replay", "imported-audit"], stage_files):
        rec = acceptance["receipts"][key]
        check("acceptance pins actual " + key + " receipt", rec == {"path": name + ".json", "sha256": inputs["extracted/" + name + ".json"]["sha256"]})

    jobs = json.loads(read(BASE / "github-jobs.json"))["jobs"]
    artifacts = json.loads(read(BASE / "github-artifacts.json"))["artifacts"]
    runs = json.loads(read(BASE / "github-runs-completed.json"))["workflow_runs"]
    check("actual single successful job and all recorded steps", len(jobs) == 1 and jobs[0]["id"] == JOB and jobs[0]["run_id"] == RUN and jobs[0]["status"] == "completed" and jobs[0]["conclusion"] == "success" and all(x["status"] == "completed" and x["conclusion"] == "success" for x in jobs[0]["steps"]))
    match = [a for a in artifacts if a["id"] == ARTIFACT]
    check("actual artifact API digest source and size", len(match) == 1 and match[0]["digest"] == "sha256:" + ZIP_SHA and match[0]["size_in_bytes"] == 25913116 and match[0]["workflow_run"]["id"] == RUN and match[0]["workflow_run"]["head_sha"] == COMMIT and match[0]["workflow_run"]["head_branch"] == m["branch"] and match[0]["name"] == "p196-r88-worddfs7-" + str(RUN) + "-1")
    check("actual completed run success", len([x for x in runs if x["id"] == RUN and x["status"] == "completed" and x["conclusion"] == "success"]) == 1)
    github_log = read(BASE / "github-job.log").decode()
    check("raw GitHub job log source and actual outcome", len(github_log.encode()) == 53611 and COMMIT in github_log and '"status": "PASSED_WORDDFS7_THREE_STAGES_AND_SEVEN_FULL_CONTRACTS"' in github_log and '"allocation": "' + allocation + '"' in github_log)
    clean_github = re.sub(r"(?m)^\d{4}-\d\d-\d\dT[0-9:.]+Z\s?", "", github_log)
    check("all actual axiom and type log lines occur in retained GitHub log", all(line.strip() in clean_github for name in ["01-compile", "03-imported-audit"] for line in logs[name].splitlines() if line.strip()))
    report.update({
        "status": "PASS_ACTUAL_WORDDFS7_ACCEPTANCE",
        "run_id": RUN, "job_id": JOB, "run_attempt": 1, "source_commit": COMMIT, "publication_parent": PARENT,
        "artifact": {"id": ARTIFACT, "bytes": len(raw_zip), "sha256": ZIP_SHA, "members": 106},
        "module": TARGET, "source_sha256": SOURCE_SHA, "object_sha256": OBJECT_SHA, "object_bytes": 227296,
        "audit_sha256": AUDIT_SHA, "endpoints": ENDPOINTS, "observed_axioms": audit_axioms,
        "full_printed_types": {ENDPOINTS[i]: t.strip() for i, (_, t) in enumerate(type_blocks)},
        "retained_full_intended_audit": audit,
        "native_stage_count": 3, "dependency_compilations": 0, "dependency_replays": 0,
        "actual_stage_seconds": {s["stage"]: s["seconds"] for s in stages}, "native_phase_seconds": elapsed,
        "policy": POLICY, "whole_native_phase_cap_seconds": 110, "before_objects": old_objects, "after_objects": expected_objects,
        "runtime_selected_entries": 1504, "runtime_manifest_sha256": RUNTIME_SHA, "compiler_sha256": LEAN_SHA, "checker_sha256": CHECKER_SHA, "checker_source": CHECKER_COMMIT,
        "historical_qualification": m["historical_qualification"],
        "interpretation": "The seven original conditional WordDFS refinement/exclusion contracts are accepted for this exact source/object. This does not resolve original decimal P196 or establish canonical integration.",
        "prior_review_reuse": "Frozen held and released controls and already accepted dependency proofs were not re-executed or re-proved; their exact bytes and actual reuse bindings were checked.",
    })
except Exception as exc:
    report["failure"] = type(exc).__name__ + ": " + str(exc)
finally:
    report["checks"] = checks
    report["check_count"] = len(checks)
    report["failed_check_count"] = sum(not x["pass"] for x in checks)
    report["input_files"] = inputs
    report["original_zip_inventory"] = zip_inventory
    report["review_executable_sha256"] = sha(Path(__file__).read_bytes())
    OUT.write_text(json.dumps(report, indent=2, ensure_ascii=False, sort_keys=True) + "\n")
    raw = OUT.read_bytes()
    print(json.dumps({"status": report["status"], "checks": len(checks), "failures": report["failed_check_count"], "failure": report.get("failure"), "review_path": str(OUT), "review_bytes": len(raw), "review_sha256": sha(raw), "executable_sha256": report["review_executable_sha256"]}))
if report["status"] != "PASS_ACTUAL_WORDDFS7_ACCEPTANCE":
    sys.exit(1)

