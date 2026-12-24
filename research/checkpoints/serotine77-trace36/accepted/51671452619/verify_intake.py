#!/usr/bin/env python3
"""Read-only byte, receipt, source-type, and provenance intake. Never executes Lean."""
import ast
import hashlib
import json
import pathlib
import re
import zipfile

ROOT = pathlib.Path("/tmp/p196_r77_trace36_acceptance_review")
ZIP = ROOT / "Trace36_Original_Run_51671452619.zip"
MODULE = "P196.Actual196NongrowthAdjacency.OuterElevenTrace36"
ENDPOINT = "P196.Actual196NongrowthAdjacency.OuterElevenSupport.trace36_fourth_contradiction"
SOURCE_SHA = "eb9a7e87253c374e9f4a1a59e7f2f2cb3918d7ae8c98a45957cdae14ae3cb4ca"
AUDIT_SHA = "c10ad9250bde12601ee8087b8f2e810fa789127c63da17c571eef0efdc084428"
OBJECT_SHA = "2cc596527d8f36211870c01a17dc659d69ccf1a3ada0b6bc163c0c82a91fb022"
SOURCE_COMMIT = "62fea42a11bd587f3a4785596cad53393dfbf147"
EVIDENCE_COMMIT = "9ff68c4a7ed18deb37c0ba407cdeb96e25a7227e"
SOURCE_MEMBER = "native-source/P196/Actual196NongrowthAdjacency/OuterElevenTrace36.lean"
AUDIT_MEMBER = "native-ImportedAuditTrace36.lean"
OBJECT_MEMBER = "actual-files/lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/OuterElevenTrace36.olean"
STAGES = [
    ("strict_compile", "native-build-OuterElevenTrace36"),
    ("same_object_official_replay", "native-replay-OuterElevenTrace36"),
    ("imported_full_type_axiom_audit", "native-audit-ImportedAuditTrace36.lean"),
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
checks = []
evidence = {}

def check(name, condition):
    if not condition:
        raise AssertionError(name)
    checks.append(name)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def binding(data):
    return {"sha256": sha(data), "bytes": len(data)}

z = zipfile.ZipFile(ZIP)
names = z.namelist()
check("original GitHub artifact size", ZIP.stat().st_size == 8958124)
check("original GitHub artifact digest", sha(ZIP.read_bytes()) == "857a18ac9f434fac20da6c037aa564fbc59ce3766dd8b8e12db8c3ecc89c6eb1")
check("unique archive member paths", len(names) == len(set(names)))
check("safe archive member paths", all(not pathlib.PurePosixPath(n).is_absolute() and ".." not in pathlib.PurePosixPath(n).parts for n in names))
github = json.loads((ROOT / "raw/github_intake.json").read_text())
artifact_sums = json.loads(z.read("SHA256SUMS.json"))
permanent_sums = json.loads(github["files"]["SHA256SUMS.json"]["content"])
check("permanent evidence index retained", set(permanent_sums) <= set(artifact_sums))
check("all shared permanent/artifact pins unchanged", all(permanent_sums[n] == artifact_sums[n] for n in permanent_sums))

def read(name, permanent=True, extract=False):
    data = z.read(name)
    check(name + " artifact manifest", artifact_sums[name] == binding(data))
    if permanent:
        check(name + " permanent manifest", permanent_sums[name] == binding(data))
    evidence[name] = binding(data)
    if extract:
        p = ROOT / "raw/artifact" / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(data)
    return data

def jread(name, permanent=True, extract=True):
    return json.loads(read(name, permanent, extract))

for name in ["acceptance.json", "offline-verification.json", "native-module-results.json", "import-intake.json", "preflight.json", "official-checker-identity.json"]:
    data = read(name, extract=True)
    remote = github["files"][name]
    check(name + " immutable GitHub content", data == remote["content"].encode())
    check(name + " immutable GitHub blob", git_blob(data) == remote["git_blob"])
gate_member = "actual-files/research/checkpoints/serotine92-outer11-consumers/gate.py"
gate = read(gate_member).decode()
check("actual executed gate equals source candidate", gate == github["files"]["gate.py"]["content"])
check("gate Git blob", git_blob(gate.encode()) == github["files"]["gate.py"]["git_blob"])
workflow_member = "actual-files/.github/workflows/research-r92-outer11-consumers.yml"
workflow = read(workflow_member).decode()
check("actual workflow equals source candidate", workflow == github["files"]["workflow.yml"]["content"])
check("workflow Git blob", git_blob(workflow.encode()) == github["files"]["workflow.yml"]["git_blob"])

source = read(SOURCE_MEMBER, extract=True)
audit = read(AUDIT_MEMBER, extract=True)
obj = read(OBJECT_MEMBER, extract=True)
check("original source exact hash/size", binding(source) == {"sha256": SOURCE_SHA, "bytes": 2743})
check("original audit exact hash/size", binding(audit) == {"sha256": AUDIT_SHA, "bytes": 805})
check("same object exact hash/size", binding(obj) == {"sha256": OBJECT_SHA, "bytes": 386216})
check("original source Git blob", git_blob(source) == "856942dd2216b5c87b787992964bf46c1869ede5")
check("original audit Git blob", git_blob(audit) == "6a2bf1471caeb661e46ce873ee1d7b1875c688f1")
check("executed/checkpoint source bytes agree", source == read("actual-files/research/checkpoints/serotine92-outer11-consumers/OuterElevenTrace36.lean.txt"))
check("executed/checkpoint audit bytes agree", audit == read("actual-files/research/checkpoints/serotine92-outer11-consumers/ImportedAuditTrace36.lean.txt"))
check("original Git show source exact", source == read("original-source-show-OuterElevenTrace36.log"))
original_audit_show = [n for n in names if n.startswith("original-audit-show-") and "Trace36" in n and n.endswith(".log")]
if not original_audit_show:
    original_audit_show = [n for n in names if n.startswith("original-audit-show-") and n.endswith(".log") and z.read(n) == audit]
check("exact original audit Git show available", len(original_audit_show) == 1)
check("original Git show audit exact", read(original_audit_show[0]) == audit)
type_bytes = (ROOT / "source_type_review.json").read_bytes()
type_review = json.loads(type_bytes)
check("independent original type review pin", binding(type_bytes) == {"sha256": "16820daf43f8393113ade0f9fce71a92cec422777fbef0a86ab9b7c1157e7339", "bytes": 5394})
check("all thirteen original premises retained", len(type_review["premises"]) == 13 and all(p["status"] == "MATCH" for p in type_review["premises"]))
check("original explicit type conclusion False", type_review["conclusion"] == "False" and type_review["full_type_correspondence"] is True)
check("type review source/audit pins", type_review["source"]["sha256"] == SOURCE_SHA and type_review["audit"]["sha256"] == AUDIT_SHA)
check("no sorry/admit/custom axiom token in target source/audit", not re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", source.decode() + audit.decode()))

run = github["run"]
job = next(j for j in github["jobs"] if j["id"] == 159724586483)
check("actual run source candidate", run["id"] == 51671452619 and run["head_sha"] == SOURCE_COMMIT and run["run_attempt"] == 1)
check("actual job matches run", job["run_id"] == 51671452619)
check("whole workflow failure preserved", run["conclusion"] == "failure" and job["conclusion"] == "failure")
steps = {s["number"]: s for s in job["steps"]}
check("native step succeeded", steps[9]["conclusion"] == "success")
check("later metadata step failed", steps[12]["conclusion"] == "failure")
joblog = (ROOT / "raw/actual_job_159724586483.log").read_bytes()
job_records = {}
for line in joblog.decode().splitlines():
    marker = line.find('{"stage":')
    if marker < 0:
        continue
    try:
        row = json.loads(line[marker:])
    except json.JSONDecodeError:
        continue
    name = row.pop("stage")
    job_records.setdefault(name, []).append(row)
stage_rows = []
for role, name in STAGES:
    recdata = read(name + ".json", extract=True)
    rec = json.loads(recdata)
    log = read(name + ".log", extract=True)
    started = jread(name + ".started.json")
    check(name + " genuine recorded exit zero", rec["returncode"] == 0 and rec["timeout"] is False)
    check(name + " exact logged receipt", job_records.get(name) == [rec])
    check(name + " stage-start consistency", all(rec[k] == v for k, v in started.items()))
    check(name + " raw stdout binding", sha(log) == rec["log_sha256"])
    check(name + " one Lean thread", rec["LEAN_NUM_THREADS"] == "1")
    check(name + " original toolchain sysroot", rec["LEAN_SYSROOT"].endswith("leanprover--lean4---v4.19.0"))
    check(name + " positive bounded duration", 0 < rec["elapsed_seconds"] < rec["effective_timeout_seconds"] <= 1200)
    if role != "same_object_official_replay":
        check(name + " strict warning flag", "-DwarningAsError=true" in rec["command"] and "-j1" in rec["command"])
    stage_rows.append({"role": role, "receipt_member": name + ".json", "receipt": binding(recdata),
        "log_member": name + ".log", "log": binding(log), "actual_record": rec,
        "local_receipt": str(ROOT / "raw/artifact" / (name + ".json")),
        "local_log": str(ROOT / "raw/artifact" / (name + ".log"))})
recs = [r["actual_record"] for r in stage_rows]
check("shared object search root", len({r["LEAN_PATH"] for r in recs}) == 1)
check("shared working directory", len({r["cwd"] for r in recs}) == 1)
check("compile output equals replay import path", recs[0]["command"][recs[0]["command"].index("-o")+1] == recs[0]["LEAN_PATH"] + "/" + MODULE.replace(".", "/") + ".olean")
check("official replay exact module", recs[1]["command"][1:] == ["-v", MODULE])
check("compile original source location", recs[0]["command"][-1].endswith("/" + SOURCE_MEMBER))
check("audit original full-type file", recs[2]["command"][-1].endswith("/" + AUDIT_MEMBER))
check("strict compile then replay then audit", all(recs[i]["started_at"] + recs[i]["elapsed_seconds"] < recs[i+1]["started_at"] for i in range(2)))
audit_log = z.read(STAGES[2][1] + ".log").decode()
rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", audit_log)
check("exactly one imported axiom endpoint", len(rows) == 1 and rows[0][0] == ENDPOINT)
axioms = re.findall(r"[A-Za-z_][A-Za-z_0-9.]*", rows[0][1])
check("only three standard axioms", len(axioms) == 3 and set(axioms) == ALLOWED)
check("compile/audit axiom stdout identical", z.read(STAGES[0][1] + ".log") == z.read(STAGES[2][1] + ".log"))
check("official replay raw log exact", z.read(STAGES[1][1] + ".log") == ("replaying " + MODULE + "\n").encode())

acceptance = jread("acceptance.json")
native = jread("native-module-results.json")
offline = jread("offline-verification.json")
row = native[MODULE]
check("three native records same target", row == acceptance["module_results"][MODULE] == offline["module_results"][MODULE])
check("native target accepted", row["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS")
check("native target pins actual bytes", row["source_sha256"] == SOURCE_SHA and row["object_sha256"] == OBJECT_SHA and row["object_bytes"] == len(obj))
check("native receipt source revision", acceptance["source_commit"] == offline["source_commit"] == SOURCE_COMMIT)
check("native target original source revision", acceptance["original_source_commits"][MODULE] == "a0d3f24c1dc9fee01bd75a0d6f55de1b56c478e9")
check("native target exact axiom set", row["axioms"] == {ENDPOINT: axioms})
check("offline-only status retained", acceptance["active_source_integration"] is False and acceptance["canonical_active_acceptance"] is False)
check("no P196 resolution claim", acceptance["p196"] == "UNRESOLVED")
identity = jread("official-checker-identity.json")
check("official checker source pin", identity["source_commit"] == "e11f65c651edd58d68ba260015d2bfde5102cd7f")
check("official checker executable pin", identity["executable_sha256"] == "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9")
check("checker fresh clean tree", identity["fresh_clone"] is True and identity["tracked_tree_clean"] is True)
for label in ["before-build", "after-build", "after-verification"]:
    head = read("official-checker-head-" + label + ".log")
    check("checker head " + label, head.decode().strip() == identity["source_commit"])
    for kind in ["head", "clean"]:
        rec = jread("official-checker-" + kind + "-" + label + ".json")
        check("checker " + kind + " success " + label, rec["returncode"] == 0 and rec["timeout"] is False)
check("recorded compiler version", read("native-lean-version.log").decode().strip() == "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)")
for stage in ["native-lean-location", "native-lean-version", "native-lean-sysroot"]:
    rec = jread(stage + ".json")
    check(stage + " actual success", rec["returncode"] == 0 and rec["timeout"] is False)

constants = {}
for node in ast.parse(gate).body:
    if isinstance(node, ast.Assign):
        for target in node.targets:
            if isinstance(target, ast.Name) and target.id in {"DEPS", "BARE_DEPS", "LEDGER_SHA"}:
                constants[target.id] = ast.literal_eval(node.value)
deps = constants["DEPS"]
bare = constants["BARE_DEPS"]
check("exact nine accepted imports", len(deps) == 6 and len(bare) == 3 and not set(deps) & set(bare))
intake = jread("import-intake.json")
check("accepted import intake succeeded", intake["status"] == "passed" and intake["bare_intake_completed"] is True)
check("accepted imports never rebuilt/replayed", intake["old_modules_built"] == intake["old_modules_replayed"] == [] and acceptance["dependency_compilations"] == acceptance["dependency_replays"] == 0)
toolchain = read("actual-files/lean/lean-toolchain").decode().strip().encode()
check("accepted objects original toolchain", toolchain == b"leanprover/lean4:v4.19.0")
for name, pin in intake["restored_files"].items():
    data = read("actual-files/" + name)
    check(name + " import intake unchanged", binding(data) == pin)
import_rows = []
for m, pin in {**deps, **bare}.items():
    relative = m.replace(".", "/")
    sp = "actual-files/lean/" + relative + ".lean" if m in deps else "accepted-bare-sources/" + relative + ".lean"
    op = "actual-files/lean/.lake/build/lib/lean/" + relative + ".olean"
    sb = read(sp)
    ob = read(op)
    check(m + " accepted source unchanged", sha(sb) == pin["source_sha256"])
    item = {"module": m, "source_member": sp, "source": binding(sb), "object_member": op, "object": binding(ob)}
    if m in deps:
        trace = read(op.removesuffix(".olean") + ".trace")
        actual_key = sha(toolchain + ob + trace)
        check(m + " accepted canonical key unchanged", actual_key == pin["key"] == acceptance["reused_import_keys"][m])
        item["accepted_key"] = actual_key
    else:
        check(m + " accepted bare object unchanged", sha(ob) == pin["object_sha256"] == acceptance["reused_bare_objects"][m])
    import_rows.append(item)
for phase in ["restore", "official_checker", "verify"]:
    post = jread("poststate-" + phase + ".json")
    check(phase + " all nine import poststate passed", post["status"] == "passed" and post["failures"] == [] and set(post["dependencies"]) == set(deps) | set(bare))
    for m, pin in deps.items():
        check(phase + " " + m + " exact source/key", post["dependencies"][m] == pin)
    for m, pin in bare.items():
        check(phase + " " + m + " exact source/object", post["dependencies"][m] == {k: pin[k] for k in ["source_sha256", "object_sha256"]})
original_ledger = read("original-kernel-replay-ok.json")
actual_ledger = read("actual-kernel-replay-ok.json")
check("accepted ledger byte-identical", original_ledger == actual_ledger and sha(actual_ledger) == constants["LEDGER_SHA"] == acceptance["original_ledger_sha256"])

failure = jread("failure-publication.json", permanent=False)
failure_log = read("failure-publication.log", permanent=False, extract=True)
publication = jread("publication-result.json", permanent=False)
check("later metadata failure retained", failure["status"] == "failed" and "canonical metadata remains incomplete" in failure["exception"])
check("permanent actual evidence revision", publication["permanent_evidence_commit"] == EVIDENCE_COMMIT and publication["metadata_status"] == "incomplete-evidence-checkpoint-only")

report = {
    "schema": "p196-r77-original-trace36-native-acceptance-intake-v1",
    "status": "PASS_ORIGINAL_TRACE36_OFFLINE_NATIVE_ACCEPTANCE",
    "review_scope": {"module": MODULE, "endpoint": ENDPOINT, "endpoints_reviewed": 1, "premises": 13,
        "other_cohort_theorems_reviewed": False, "accepted_import_pairs_checked": 9},
    "provenance": {"repository": github["repository"], "original_source_commit": type_review["source_checkpoint"],
        "source_candidate": SOURCE_COMMIT, "evidence_commit": EVIDENCE_COMMIT,
        "evidence_prefix": "research/checkpoints/serotine92-outer11-consumers/evidence/run-51671452619-1",
        "run_id": 51671452619, "run_attempt": 1, "job_id": 159724586483, "artifact_id": 17801958833,
        "artifact_file_id": "file_00000000a56892a796b4031a5be57e7f",
        "artifact": binding(ZIP.read_bytes()), "artifact_local": str(ZIP),
        "actual_job_log": {**binding(joblog), "local_path": str(ROOT / "raw/actual_job_159724586483.log")}},
    "original_source": {**binding(source), "git_blob": git_blob(source), "member": SOURCE_MEMBER},
    "original_imported_audit": {**binding(audit), "git_blob": git_blob(audit), "member": AUDIT_MEMBER},
    "same_object": {**binding(obj), "member": OBJECT_MEMBER,
        "compile_output_selected_by_same_LEAN_PATH_for_replay_and_audit": True,
        "source_candidate_controller_rehashes_after_replay_and_audit": True,
        "final_archived_bytes_match_original_native_acceptance": True},
    "source_type_review": {**binding(type_bytes), "file": "source_type_review.json",
        "full_type_correspondence": True, "data_binders": type_review["data_binders"],
        "premises": type_review["premises"], "conclusion": "False", "semantic_scope": type_review["semantic_scope"]},
    "native_stages": stage_rows,
    "axioms": {ENDPOINT: axioms},
    "runtime": {"compiler_version": z.read("native-lean-version.log").decode().strip(),
        "compiler_binary_sha256_recorded": False, "official_checker": identity,
        "compiler_binary_not_archived_or_rehashed_by_this_review": True,
        "source_candidate_gate_blob": github["files"]["gate.py"]["git_blob"],
        "source_candidate_workflow_blob": github["files"]["workflow.yml"]["git_blob"]},
    "accepted_imports": import_rows,
    "accepted_import_invariants": {"all_nine_source_object_pairs_match": True,
        "all_intake_restored_files_checked": len(intake["restored_files"]),
        "before_after_poststates_match": ["restore", "official_checker", "verify"],
        "ledger_unchanged_sha256": sha(actual_ledger), "dependency_compilations": 0, "dependency_replays": 0},
    "raw_primary_receipt": {"member": "acceptance.json", **binding(z.read("acceptance.json")),
        "git_blob": github["files"]["acceptance.json"]["git_blob"],
        "local_path": str(ROOT / "raw/artifact/acceptance.json")},
    "evidence_index_relationship": {"permanent_members": len(permanent_sums), "artifact_members": len(artifact_sums),
        "shared_bindings_identical": True, "artifact_additional_publication_records": len(set(artifact_sums) - set(permanent_sums)),
        "note": "The final artifact manifest adds publication receipts after the immutable evidence manifest; no shared member binding changed."},
    "qualification": {"whole_workflow_conclusion": run["conclusion"], "whole_job_conclusion": job["conclusion"],
        "native_step_9_conclusion": steps[9]["conclusion"], "publication_step_12_conclusion": steps[12]["conclusion"],
        "publication_failure": failure, "metadata_status": publication["metadata_status"],
        "active_source_integration": False, "canonical_active_acceptance": False, "p196": "UNRESOLVED",
        "interpretation": "The unchanged original conditional Trace36 theorem passed actual strict compile, same-object official replay, and imported full-type/axiom audit. Canonical metadata integration remains incomplete. This is not a proof of the full P196 conjecture."},
    "reviewer_actions": {"native_calls": 0, "compiler_calls": 0, "checker_calls": 0,
        "remote_mutations": 0, "source_or_audit_edits": 0, "old_original_directories_reconstructed": 0,
        "static_controller_read": True, "actual_receipt_log_object_bytes_read": True},
    "unresolved_native_or_source_type_findings": [],
    "checked_assertions": len(checks),
    "checks": checks,
    "evidence_files": evidence,
}
out = ROOT / "independent_trace36_acceptance_review.json"
out.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
print(json.dumps({"status": report["status"], "checks": len(checks), "review": str(out), **binding(out.read_bytes()), "git_blob": git_blob(out.read_bytes())}))

