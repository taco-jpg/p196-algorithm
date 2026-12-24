#!/usr/bin/env python3
"""One source-pinned isolated S0H8 compilation and same-object kernel replay."""
from pathlib import Path, PurePosixPath
import hashlib, importlib.util, io, json, os, re, resource, signal, stat
import subprocess, sys, time, urllib.error, urllib.parse, urllib.request, zipfile
sys.dont_write_bytecode = True
REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "research/f86-left5-s0h8-calibration-repair2-20261224"
PACKET = "research/checkpoints/f86-left5-s0h8-calibration-repair2-20261224"
ROOT = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
HERE = ROOT / PACKET
LEAN = ROOT / "lean"
OUT = Path(os.environ["RUNNER_TEMP"]) / "f86-left5-s0h8-calibration-repair2"
WORK = OUT / "isolated_lean"
MODULE = "P196.PeriodicCapReturn.LeftFiveS0H8"
ENDPOINT = "PeriodicCapReturn.LeftFiveCheck.checked_s0_h8"
SOURCE_SHA = "74e3c19930cc0fee41e2c1ec23fc24b682ff0c447eb8a159cd3c406246097f95"
EVAL_SHA = "d1e6e6e5d4ee38cd019f8f701369f38c4a00e44ce02142e1c348b4d14b92676b"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
GENERATED = {
    "docs/FILE_INDEX.md", "docs/FORMALIZATION_BACKLOG.md", "docs/RESEARCH_INDEX.md",
    "docs/catalog/files.csv", "docs/catalog/projects.json", "docs/catalog/sources.json",
    "docs/catalog/summary.json", "docs/catalog/duplicates.json", "docs/catalog/archives.csv.gz",
    "docs/DRAFT_INDEX.md", "docs/ARCHIVE_CONTENTS.md", "docs/COMPUTATION_INDEX.md",
    "docs/catalog/audits.json", "docs/catalog/endpoints.csv",
}
receipt = {"status": "PREPARING", "module": MODULE, "endpoint": ENDPOINT,
           "numeric_compilation_started": False, "steps": [],
           "canonical_source_gate_for_numeric_leaf": False,
           "full_left5_exclusion": False, "cap_witness": False, "P196_resolved": False}

def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""): h.update(b)
    return h.hexdigest()

def record(path):
    p = Path(path)
    return {"path": str(p), "bytes": p.stat().st_size, "sha256": digest(p),
            "mode": stat.S_IMODE(p.stat().st_mode)}

def write_new(path, data):
    p = Path(path); p.parent.mkdir(parents=True, exist_ok=True)
    raw = data if isinstance(data, bytes) else (json.dumps(data, indent=2, sort_keys=True) + "\n").encode()
    with p.open("xb") as f:
        f.write(raw); f.flush(); os.fsync(f.fileno())

def save():
    p = OUT / "CHECKPOINT.json"; q = p.with_suffix(".partial")
    write_new(q, receipt); os.replace(q, p)

def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args], text=True).strip()

def guard(condition, message):
    if not condition: raise RuntimeError(message)

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))
    cpus = sorted(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpus[0]})

def run(label, command, cwd=ROOT, env=None, wall=1200):
    p = OUT / "commands" / label
    p.mkdir(parents=True, exist_ok=False)
    command = [str(x) for x in command]
    write_new(p / "command.json", {"command": command, "cwd": str(cwd),
        "wall_seconds": wall, "cpu_seconds": 1200, "address_space_bytes": 8 * 1024**3,
        "status": "ABOUT_TO_START"})
    child_env = dict(os.environ if env is None else env)
    child_env.pop("GH_TOKEN", None)
    child_env["LEAN_NUM_THREADS"] = "1"
    started = time.monotonic(); timed_out = False; failure = None
    code = None; usage = None; process = None
    try:
        with (p / "stdout.log").open("xb") as stdout, (p / "stderr.log").open("xb") as stderr:
            process = subprocess.Popen(command, cwd=cwd, env=child_env, stdout=stdout, stderr=stderr,
                preexec_fn=limits, start_new_session=True)
            while True:
                pid, status, used = os.wait4(process.pid, os.WNOHANG)
                if pid:
                    code = os.waitstatus_to_exitcode(status); usage = used
                    process.returncode = code
                    break
                if time.monotonic() - started >= wall:
                    timed_out = True
                    os.killpg(process.pid, signal.SIGKILL)
                    _, status, usage = os.wait4(process.pid, 0)
                    code = os.waitstatus_to_exitcode(status); process.returncode = code
                    break
                time.sleep(0.25)
            stdout.flush(); os.fsync(stdout.fileno())
            stderr.flush(); os.fsync(stderr.fileno())
    except BaseException as e:
        failure = type(e).__name__ + ": " + str(e)
        if process is not None and process.returncode is None:
            try:
                os.killpg(process.pid, signal.SIGKILL)
                _, status, usage = os.wait4(process.pid, 0)
                code = os.waitstatus_to_exitcode(status); process.returncode = code
            except ProcessLookupError:
                pass
    observed = {"command": command, "cwd": str(cwd), "exit_code": code,
        "timed_out": timed_out, "failure": failure, "seconds": time.monotonic()-started,
        "maxrss_kib": None if usage is None else usage.ru_maxrss,
        "user_cpu_seconds": None if usage is None else usage.ru_utime,
        "system_cpu_seconds": None if usage is None else usage.ru_stime,
        "stdout": record(p/"stdout.log") if (p/"stdout.log").exists() else None,
        "stderr": record(p/"stderr.log") if (p/"stderr.log").exists() else None}
    write_new(p / "exit_receipt.json", observed)
    receipt["steps"].append({"label": label, **observed})
    save()
    guard(code == 0 and not timed_out and failure is None,
          label + " failed; exact raw evidence retained, with no automatic retry")
    return p

def api_request(path):
    return urllib.request.Request("https://api.github.com/repos/" + REPOSITORY + path,
        headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"],
                 "Accept": "application/vnd.github+json"})

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl): return None

def authenticated_gate(gate):
    with urllib.request.urlopen(api_request("/actions/runs/" + str(gate["run_id"])), timeout=60) as r:
        run_data = json.load(r)
    guard(run_data["status"] == "completed" and run_data["conclusion"] == "success",
          "The prerequisite canonical run has not succeeded")
    guard(run_data["head_sha"] == gate["head_sha"] and run_data["run_attempt"] == gate["run_attempt"],
          "Prerequisite workflow head or attempt mismatch")
    guard(gate["cache_key"].endswith("-"+gate["head_sha"]+"-"+str(gate["run_id"])+"-"+str(gate["run_attempt"])),
          "Prerequisite cache key is not bound to the accepted workflow")
    write_new(OUT / "accepted_run.json", run_data)
    with urllib.request.urlopen(api_request("/actions/artifacts/" + str(gate["artifact_id"])), timeout=60) as r:
        artifact = json.load(r)
    guard(artifact["workflow_run"]["id"] == gate["run_id"] and not artifact["expired"],
          "Wrong or expired prerequisite artifact")
    guard(artifact["size_in_bytes"] == gate["artifact_bytes"], "Prerequisite artifact length mismatch")
    if artifact.get("digest") is not None:
        guard(artifact["digest"] == "sha256:" + gate["artifact_sha256"], "Prerequisite artifact digest mismatch")
    write_new(OUT / "accepted_artifact_metadata.json", artifact)
    response = None
    try:
        response = urllib.request.build_opener(NoRedirect).open(
            api_request("/actions/artifacts/" + str(gate["artifact_id"]) + "/zip"), timeout=60)
    except urllib.error.HTTPError as e:
        if e.code not in (301,302,303,307,308): raise
        location = e.headers["Location"]; u = urllib.parse.urlsplit(location)
        guard(u.scheme == "https" and not u.username and not u.password and
              (u.hostname.endswith(".blob.core.windows.net") or
               u.hostname.endswith(".githubusercontent.com")), "Unexpected artifact redirect")
        response = urllib.request.urlopen(location, timeout=60)
    artifact_file = OUT / "accepted_gate_artifact.zip"
    size = 0
    with response, artifact_file.open("xb") as f:
        while True:
            block = response.read(min(1 << 20, gate["artifact_bytes"] - size + 1))
            if not block: break
            size += len(block); f.write(block)
            guard(size <= gate["artifact_bytes"], "Prerequisite artifact exceeds the pinned size")
        f.flush(); os.fsync(f.fileno())
    guard(size == gate["artifact_bytes"] and digest(artifact_file) == gate["artifact_sha256"],
          "Prerequisite artifact bytes do not match")
    with zipfile.ZipFile(artifact_file) as z:
        names = [i.filename for i in z.infolist()]
        guard(len(names) == len(set(names)), "Duplicate prerequisite archive members")
        for info in z.infolist():
            p = PurePosixPath(info.filename)
            guard(not p.is_absolute() and ".." not in p.parts and "\\" not in info.filename
                  and not stat.S_ISLNK(info.external_attr >> 16), "Unsafe prerequisite archive member")
        raw = z.read(gate["report_member"])
    guard(hashlib.sha256(raw).hexdigest() == gate["report_sha256"], "Prerequisite report hash mismatch")
    write_new(OUT / "accepted_verification.json", raw)
    report = json.loads(raw)
    guard(report["status"] == "passed" and report["errors"] == [], "Prerequisite report is not a pass")
    guard(report["source_commit"] == gate["source_commit"] and report["base"] == gate["base"]
          and report["mode"] == "changed", "Prerequisite source or mode mismatch")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        guard(report["phases"][phase]["status"] == "passed", "Prerequisite phase not passed: " + phase)
    guard(report["phases"]["kernel_replay"]["incomplete_count"] == 0, "Incomplete prerequisite replay")
    guard(report["verification_script_sha256"] == digest(ROOT/"tools/verify.py") and
          report["verification_support_sha256"]["lean_source.py"] == digest(ROOT/"tools/lean_source.py"),
          "Prerequisite verifier source mismatch")
    guard(report["toolchain"] == "leanprover/lean4:v4.19.0" and
          set(report["allowed_axioms"]) == ALLOWED, "Prerequisite policy mismatch")
    guard(report["source_modules_sha256"]["P196.PeriodicCapReturn.LeftFiveEval"] == EVAL_SHA,
          "Wrong evaluator source in the accepted report")
    guard("P196.PeriodicCapReturn.LeftFiveEval" in
          report["phases"]["kernel_replay"]["accepted_module_keys"], "Evaluator replay is absent")
    return report

def dependency_snapshot(imports):
    todo = list(imports); seen = {}
    while todo:
        m = todo.pop()
        if not m.startswith("P196.") or m in seen: continue
        source = LEAN.joinpath(*m.split(".")).with_suffix(".lean")
        obj = LEAN / ".lake/build/lib/lean" / (m.replace(".", "/") + ".olean")
        trace = obj.with_suffix(".trace")
        guard(source.is_file() and obj.is_file(), "Missing accepted runtime dependency: " + m)
        text = source.read_text()
        seen[m] = {"source": record(source), "object": record(obj),
                   "lake_trace": record(trace) if trace.exists() else None}
        todo.extend(lex.imports(text))
    return seen

def main():
    global lex
    guard(os.environ["GITHUB_REF_NAME"] == BRANCH and os.environ["GITHUB_RUN_ATTEMPT"] == "1",
          "Fresh branch/run required; reconcile outcomes before a retry")
    OUT.mkdir(exist_ok=False); save()
    manifest = json.loads((HERE/"inputs.json").read_bytes())
    review = json.loads((HERE/"SOURCE_REVIEW.json").read_bytes())
    guard(manifest["ready"] is True, "Calibration inputs are not activated")
    guard(review["status"] == "PASS_LEFT5_S0H8_CALIBRATION_SOURCE_REVIEW" and
          review["source_manifest_sha256"] == digest(HERE/"inputs.json"), "Missing exact source review")
    approved = {r["path"]: r["sha256"] for r in manifest["files"]}
    guard(review["approved_source_sha256"] == approved, "Reviewed payload pins differ")
    for row in manifest["files"]:
        p = ROOT/row["path"]
        guard(p.is_file() and not p.is_symlink() and p.stat().st_size == row["bytes"]
              and digest(p) == row["sha256"], "Payload pin mismatch: " + row["path"])
    base = manifest["accepted_gate"]["source_commit"]
    guard(re.fullmatch("[0-9a-f]{40}", base) is not None, "Invalid accepted commit")
    guard(git("rev-parse","HEAD") == os.environ["GITHUB_SHA"], "Wrong checkout")
    guard(git("show","-s","--format=%P","HEAD") == base, "Calibration must have exactly the accepted parent")
    expected = set(approved) | {PACKET+"/inputs.json", PACKET+"/SOURCE_REVIEW.json"}
    changed = set(filter(None, git("diff","--name-only",base,"HEAD").splitlines()))
    guard(changed == expected, "Unexpected bootstrap path changes")
    guard(not git("diff","--name-only") and not git("diff","--cached","--name-only"), "Dirty checkout")
    guard(not git("ls-files","--others","--exclude-standard"), "Untracked checkout files")
    for p in expected:
        guard(subprocess.run(["git","-C",str(ROOT),"cat-file","-e",base+":"+p],
              stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode != 0,
              "Calibration unexpectedly modifies an existing accepted path")
    for path, expected_sha in manifest["protected_inputs"].items():
        guard(digest(ROOT/path) == expected_sha, "Protected input changed: " + path)
    for p in sorted(expected):
        write_new(OUT/"source_packet"/p, (ROOT/p).read_bytes())
    receipt.update(source=record(HERE/"LeftFiveS0H8.lean.txt"), source_commit=os.environ["GITHUB_SHA"],
                   accepted_source_commit=base, source_manifest_sha256=digest(HERE/"inputs.json"),
                   source_review_sha256=digest(HERE/"SOURCE_REVIEW.json"),
                   cache_restore_key=os.environ.get("CACHE_MATCHED_KEY",""))
    guard(receipt["source"]["sha256"] == SOURCE_SHA, "Numeric source changed")
    save()
    accepted = authenticated_gate(manifest["accepted_gate"])
    receipt["accepted_report_sha256"] = manifest["accepted_gate"]["report_sha256"]; save()
    spec = importlib.util.spec_from_file_location("f86_calibration_lean_source", ROOT/"tools/lean_source.py")
    lex = importlib.util.module_from_spec(spec); spec.loader.exec_module(lex)
    numeric = (HERE/"LeftFiveS0H8.lean.txt").read_text()
    stripped = lex.strip(numeric)
    guard(not list(lex.banned_matches(stripped)) and not list(lex.meta_matches(stripped)),
          "Forbidden numeric source construct")
    guard(lex.imports(numeric) == ["P196.PeriodicCapReturn.LeftFiveEval"], "Numeric imports changed")
    for label, cmd in [
        ("maintenance_tests", ["python3","-B","-m","unittest","discover","-s","tools","-p","test_*.py"]),
        ("alert_tests", ["python3","calculation/new_structures/U44/test_alert_check.py"]),
        ("catalog_write", ["python3","tools/research_catalog.py","--write"]),
        ("catalog_check", ["python3","tools/research_catalog.py","--check"]),
        ("references", ["python3","tools/check_references.py","--check"]),
        ("checkpoint_audit", ["python3","tools/audit_checkpoints.py","--check"]),
        ("preservation_audit", ["python3","tools/audit_preservation.py","--check"]),
    ]: run(label,cmd)
    changed_worktree = set(filter(None,git("diff","--name-only").splitlines()))
    guard(changed_worktree <= GENERATED, "Maintenance changed a protected or unrelated file")
    write_new(OUT/"generated_catalog.patch", subprocess.check_output(["git","-C",str(ROOT),"diff","--binary"]))
    maintenance_report = OUT/"unchanged_active_source_gate.json"
    run("unchanged_active_source_gate",["python3","tools/verify.py","--changed",base,
                                      "--report-json",maintenance_report])
    maintenance = json.loads(maintenance_report.read_bytes())
    guard(maintenance["status"] == "passed" and maintenance["errors"] == [] and
          maintenance["mode"] == "changed" and maintenance["requested_build_modules"] == [],
          "Maintenance gate unexpectedly selects mathematical modules")
    receipt["maintenance_gate_scope"] = "Unchanged active Lean tree; the isolated numeric leaf is checked separately below."
    run("accepted_dependency_runtime",["lake","build","P196.PeriodicCapReturn.LeftFiveEval"],cwd=LEAN)
    dependency_before = dependency_snapshot(lex.imports(numeric))
    for m, row in dependency_before.items():
        guard(row["source"]["sha256"] == accepted["source_modules_sha256"][m],
              "Dependency source is not the accepted source: " + m)
    write_new(OUT/"dependency_snapshot_before.json",dependency_before)
    # Preserve the authenticated transitive P196 objects in the isolated prefix.
    isolated_dependencies = {}
    for m, row in dependency_before.items():
        target = WORK.joinpath(*m.split(".")).with_suffix(".olean")
        write_new(target, Path(row["object"]["path"]).read_bytes())
        os.chmod(target, row["object"]["mode"])
        copied = record(target)
        guard(all(copied[k] == row["object"][k] for k in ("bytes", "sha256", "mode")),
              "Isolated dependency copy differs from the authenticated runtime: " + m)
        isolated_dependencies[m] = copied
    write_new(OUT/"isolated_dependencies_before.json", isolated_dependencies)
    tool_output = run("lean_location",["elan","which","lean"],cwd=LEAN)
    lean = Path((tool_output/"stdout.log").read_text().strip()).resolve()
    version = run("lean_version",[lean,"--version"],cwd=LEAN)
    guard("version 4.19.0" in (version/"stdout.log").read_text(), "Wrong Lean version")
    lp_output = run("lean_path",["lake","env","printenv","LEAN_PATH"],cwd=LEAN)
    lean_env = dict(os.environ)
    lean_env["LEAN_PATH"] = str(WORK) + os.pathsep + (lp_output/"stdout.log").read_text().strip()
    lean_env["LEAN_NUM_THREADS"] = "1"
    checker_root = LEAN/".lake/lean4checker"
    if not checker_root.exists():
        run("checker_clone",["git","-c","advice.detachedHead=false","clone","--depth","1",
             "--branch","v4.19.0","https://github.com/leanprover/lean4checker",checker_root])
    checker_head = subprocess.check_output(["git","-C",str(checker_root),"rev-parse","HEAD"],text=True).strip()
    guard(checker_head == CHECKER_COMMIT, "Wrong official checker commit")
    guard(not subprocess.check_output(["git","-C",str(checker_root),"status","--porcelain"],text=True).strip(),
          "Official checker sources are dirty")
    run("checker_library",["lake","build","Lean4Checker"],cwd=checker_root)
    run("checker_binary",["lake","build","lean4checker"],cwd=checker_root)
    checker = checker_root/".lake/build/bin/lean4checker"
    guard(checker.is_file(), "Official checker binary missing")
    run("checker_smoke",[checker,"Init.Prelude"],cwd=LEAN,env=lean_env)
    checker_sources = {}
    for p in subprocess.check_output(["git","-C",str(checker_root),"ls-files"],text=True).splitlines():
        if (checker_root/p).is_file(): checker_sources[p] = record(checker_root/p)
    write_new(OUT/"official_checker_sources.json",checker_sources)
    receipt.update(lean=record(lean), official_checker=record(checker),
                   official_checker_commit=checker_head, environment={"LEAN_PATH":lean_env["LEAN_PATH"],
                   "LEAN_NUM_THREADS":"1"})
    source = WORK.joinpath(*MODULE.split(".")).with_suffix(".lean")
    obj = source.with_suffix(".olean")
    write_new(source, (HERE/"LeftFiveS0H8.lean.txt").read_bytes())
    guard(not obj.exists(), "The isolated numeric object already exists")
    receipt["status"] = "COMPILING_EXISTING_EAGER_SOURCE"
    receipt["numeric_compilation_started"] = True; save()
    compile_dir = run("compile",[lean,"-j1","--profile","--root="+str(WORK),"-o",obj,source],
                      cwd=LEAN,env=lean_env)
    guard(obj.is_file(), "Compiler exited zero without the requested object")
    receipt["compiled_object"] = record(obj)
    receipt["status"] = "COMPILED_KERNEL_REPLAY_PENDING"; save()
    run("official_kernel_replay",[checker,MODULE],cwd=LEAN,env=lean_env)
    guard(record(obj) == receipt["compiled_object"], "Object changed during official replay")
    receipt["status"] = "REPLAYED_AXIOM_AUDIT_PENDING"; save()
    audit_source = WORK/"CalibrationAxiomAudit.lean"
    write_new(audit_source,("import "+MODULE+"\n#print axioms "+ENDPOINT+"\n").encode())
    ax = run("axiom_audit",[lean,"-j1","--root="+str(WORK),audit_source],cwd=LEAN,env=lean_env)
    audit_text = (ax/"stdout.log").read_text() + (ax/"stderr.log").read_text()
    pattern = re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",re.M)
    got = {m.group(1):[a.strip() for a in (m.group(2) or "").split(",") if a.strip()]
           for m in pattern.finditer(audit_text.replace("\n "," "))}
    guard(ENDPOINT in got and set(got[ENDPOINT]) <= ALLOWED, "Missing or disallowed endpoint axioms")
    for p in [compile_dir/"stdout.log",compile_dir/"stderr.log",ax/"stdout.log",ax/"stderr.log"]:
        guard("declaration uses 'sorry'" not in p.read_text(), "Lean reported an incomplete declaration")
    guard(record(obj) == receipt["compiled_object"] and digest(source) == SOURCE_SHA,
          "Checked source or object changed")
    dependency_after = dependency_snapshot(lex.imports(numeric))
    guard(dependency_before == dependency_after, "Dependencies changed during numeric verification")
    for m, row in isolated_dependencies.items():
        guard(record(row["path"]) == row, "An isolated imported object changed: " + m)
    write_new(OUT/"isolated_dependencies_after.json", isolated_dependencies)
    write_new(OUT/"dependency_snapshot_after.json",dependency_after)
    receipt.update(status="COMPILE_REPLAY_AXIOM_AUDIT_PASS", passed=True, axioms={ENDPOINT:got[ENDPOINT]},
                   isolated_numeric_source_unchanged=True, same_object_replayed=True,
                   predicate="PeriodicCapReturn.LeftFiveCheck.certificate 0 8 = true",
                   decision_slices=361, roots_per_slice=19, total_roots=6859, physical_edges=list(range(9)))
    save()
    write_new(OUT/"ACCEPTED.json",receipt)
    print(json.dumps({"status":receipt["status"],"source_sha256":SOURCE_SHA,
        "object_sha256":receipt["compiled_object"]["sha256"],"axioms":receipt["axioms"],
        "checkpoint_sha256":digest(OUT/"CHECKPOINT.json")}),flush=True)

if __name__ == "__main__":
    try:
        main()
    except BaseException as e:
        if OUT.exists():
            receipt.update(status="FAILED_OR_INCOMPLETE", passed=False,
                           failure=type(e).__name__+": "+str(e))
            try:
                save()
                write_new(OUT/"FAILURE.json",receipt)
            except BaseException as secondary:
                print("Evidence-write failure: "+type(secondary).__name__+": "+str(secondary),file=sys.stderr,flush=True)
        raise
