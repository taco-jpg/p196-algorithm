#!/usr/bin/env python3
"""One bounded canonical gate for the four fixed Serotine68 K1 modules."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import sys
import time

BASE = "df7a153ff187ed7744393fe5a8e69901988749dd"
TOOLCHAIN = "leanprover/lean4:v4.19.0"
COMPILER_VERSION = "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
OLD = "P196.K1Finite.K1Twist"
NEW = ["P196.K1Finite.ParityFlipReduction", "P196.K1Finite.ParityFlipScan",
       "P196.K1Finite.ParityFlipClassification"]
MODULES = [OLD, *NEW]
ENDPOINTS = ["K1Twist." + x for x in (
    "reduce_positive_remainder", "half_shift_mod", "oddComplement_congr",
    "oddComplement_positive_iff", "mis_start_mod", "oddComplement_start_mod",
    "flipList_scan_iff", "odd_complement_iff_mem_flipList_scan",
    "rec0_oddComplement_all_d_iff", "rec1_oddComplement_all_d_iff",
    "rec2_no_oddComplement_all_d", "p12m9_no_oddComplement_all_d",
    "rec0_two_stage_lower_bound", "rec1_two_stage_lower_bound",
    "rec0_two_stage_sharp", "rec1_two_stage_sharp")]
OLD_SOURCE = "1623fc8d3767301692901815f824f90a2bd3494c215c53a6394e877f94fe00f8"
OLD_REPORT = "8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d"
OLD_KEY = "fceffae4be2ba3844533910d6c7f661e36714f675de2964ec8190a83f542c2ff"
CHECKPOINT = "research/checkpoints/serotine68-k1-parityflip"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
LIMIT = 1200
AS_LIMIT = 8 * 1024**3
AX = re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.M)


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def utc():
    return datetime.now(timezone.utc).isoformat()


def dump(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + ".pending")
    tmp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    os.replace(tmp, path)


def checked_read(path, maximum=64 * 1024**2):
    require(path.is_file() and not path.is_symlink(), f"Missing regular file: {path}")
    require(path.stat().st_size <= maximum, f"Oversized file: {path}")
    data = path.read_bytes()
    require(len(data) <= maximum, f"Oversized read: {path}")
    return data


def module_path(repo, module, suffix):
    prefix = repo / ("lean" if suffix == ".lean" else "lean/.lake/build/lib/lean")
    return prefix / (module.replace(".", "/") + suffix)


def source_hashes(repo):
    return {m: sha(checked_read(module_path(repo, m, ".lean"))) for m in MODULES}


def object_snapshot(repo):
    result = {}
    for module in MODULES:
        result[module] = {}
        for suffix in (".olean", ".trace"):
            path = module_path(repo, module, suffix)
            if path.is_file():
                data = checked_read(path)
                result[module][suffix] = {"sha256": sha(data), "bytes": len(data)}
    return result


def git_bytes(repo, *args):
    out = subprocess.run(["git", "-C", str(repo), *args], capture_output=True, timeout=30)
    require(out.returncode == 0, "git " + " ".join(args) + ": " + out.stderr.decode(errors="replace"))
    return out.stdout


def child_limits():
    resource.setrlimit(resource.RLIMIT_AS, (AS_LIMIT, AS_LIMIT))
    resource.setrlimit(resource.RLIMIT_CPU, (LIMIT, LIMIT))
    resource.setrlimit(resource.RLIMIT_STACK, (64 * 1024**2, 64 * 1024**2))
    if hasattr(os, "sched_getaffinity"):
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})


def stop_group(proc):
    if proc is None:
        return
    try:
        os.killpg(proc.pid, signal.SIGTERM)
    except ProcessLookupError:
        return
    try:
        proc.wait(timeout=3)
    except subprocess.TimeoutExpired:
        pass
    # Also terminate any surviving descendants when the group leader has exited.
    try:
        os.killpg(proc.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    try:
        proc.wait(timeout=3)
    except subprocess.TimeoutExpired:
        pass


def run_stage(name, command, cwd, env, output, receipt):
    row = receipt["stages"][name]
    log = output / "logs" / (name + ".log")
    log.parent.mkdir(parents=True, exist_ok=True)
    row.update(status="running", command=command, cwd=str(cwd), started_at=utc(),
               log=str(log.relative_to(output)), wall_limit_seconds=LIMIT,
               address_space_limit_bytes=AS_LIMIT, cpu_count=1)
    dump(output / "run.json", receipt)
    proc = None
    before = time.monotonic()
    timed_out = False
    interrupted = False
    try:
        with log.open("wb") as raw:
            proc = subprocess.Popen(command, cwd=cwd, env=env, stdout=raw,
                                    stderr=subprocess.STDOUT, start_new_session=True,
                                    preexec_fn=child_limits)
            try:
                proc.wait(timeout=LIMIT)
            except subprocess.TimeoutExpired:
                timed_out = True
                stop_group(proc)
            except BaseException:
                interrupted = True
                stop_group(proc)
                raise
    finally:
        stop_group(proc)
        row.update(returncode=proc.returncode if proc else None,
                   wall_seconds=time.monotonic() - before, wall_timeout=timed_out,
                   interrupted=interrupted, finished_at=utc())
        if log.exists():
            data = log.read_bytes()
            row.update(log_sha256=sha(data), log_bytes=len(data))
        row["status"] = "passed" if proc and proc.returncode == 0 and not timed_out and not interrupted else "failed"
        dump(output / "run.json", receipt)
    require(row["status"] == "passed", f"Stage {name} failed; preserve {log}")


def preflight(repo, output, audit, receipt):
    require(git_bytes(repo, "rev-parse", BASE + "^{commit}").decode().strip() == BASE,
            "Exact canonical baseline not fetched")
    receipt["source_commit"] = git_bytes(repo, "rev-parse", "HEAD").decode().strip()
    protected = ["tools/verify.py", "tools/lean_source.py", "lean/lean-toolchain",
                 "lean/lakefile.toml", "lean/registry.json", ".github/workflows/verify.yml"]
    for relative in protected:
        require(checked_read(repo / relative) == git_bytes(repo, "show", BASE + ":" + relative),
                "Protected canonical input differs: " + relative)
    for relative in ("lean/lakefile.lean", "lean/lake-manifest.json"):
        old = subprocess.run(["git", "-C", str(repo), "show", BASE + ":" + relative], capture_output=True)
        if old.returncode == 0:
            require((repo / relative).is_file() and (repo / relative).read_bytes() == old.stdout,
                    "Optional protected input changed: " + relative)
        else:
            require(not (repo / relative).exists(), "New protected input: " + relative)
    require((repo / "lean/lean-toolchain").read_text().strip() == TOOLCHAIN, "Wrong toolchain")
    hashes = source_hashes(repo)
    require(hashes[OLD] == OLD_SOURCE, "Old K1Twist source changed")
    receipt["source_sha256"] = hashes
    require(sha(checked_read(repo / "docs/audit/active_full_92af_verification.json")) == OLD_REPORT,
            "Original accepted report mismatch")
    changed = set(git_bytes(repo, "diff", "--name-only", "--no-renames", BASE, "--", "lean/P196").decode().splitlines())
    untracked = set(git_bytes(repo, "ls-files", "--others", "--exclude-standard", "--", "lean/P196").decode().splitlines())
    expected = {"lean/" + m.replace(".", "/") + ".lean" for m in NEW}
    require(changed | untracked == expected, "Unexpected changed active Lean source set")
    changed_fragments = set(git_bytes(repo, "diff", "--name-only", "--no-renames", BASE, "--", "lean/registry.d").decode().splitlines())
    untracked_fragments = set(git_bytes(repo, "ls-files", "--others", "--exclude-standard", "--", "lean/registry.d").decode().splitlines())
    require(changed_fragments | untracked_fragments == {"lean/registry.d/K1ParityFlip.json"},
            "Unexpected changed registry fragment")
    fragment_path = repo / "lean/registry.d/K1ParityFlip.json"
    fragment = json.loads(checked_read(fragment_path))
    require(set(fragment) == {"K1ParityFlip"}, "Wrong registry group")
    group = fragment["K1ParityFlip"]
    require(set(group["modules"]) == set(NEW), "Registry modules differ")
    require(set(group["roots"]) == set(MODULES), "Registry roots must include the original dependency")
    require(not group.get("endpoint_modules"), "Unexpected per-endpoint root override")
    require(len(group["endpoints"]) == 16 and set(group["endpoints"]) == set(ENDPOINTS),
            "Exact sixteen endpoint contract differs")
    audit_text = checked_read(audit, 1 << 20).decode()
    sys.path.insert(0, str(repo / "tools"))
    import lean_source
    stripped = lean_source.strip(audit_text)
    require(not list(lean_source.banned_matches(stripped)) and not list(lean_source.meta_matches(stripped)),
            "Forbidden construct in imported type audit")
    require(set(lean_source.imports(stripped)) <= set(MODULES), "Unexpected audit import")
    require(set(re.findall(r"^\s*#print\s+axioms\s+(\S+)", stripped, re.M)) == set(ENDPOINTS),
            "Imported audit must print exactly the sixteen endpoint axioms")
    require(len(re.findall(r"^\s*example\b", stripped, re.M)) == 16,
            "Imported explicit-type audit must contain sixteen examples")
    receipt["audit_sha256"] = sha(audit_text.encode())
    receipt["registry_fragment_sha256"] = sha(checked_read(fragment_path))
    receipt["objects_before"] = object_snapshot(repo)


def prepare_dependency(repo, output, env, receipt):
    ledger_path = repo / "lean/.lake/kernel-replay-ok.json"
    ledger = {}
    if ledger_path.is_file():
        raw = checked_read(ledger_path, 8 << 20)
        (output / "ledger-before.json").write_bytes(raw)
        ledger = json.loads(raw)
        require(isinstance(ledger, dict), "Malformed cached replay ledger")
    obj = module_path(repo, OLD, ".olean")
    trace = module_path(repo, OLD, ".trace")
    key = sha(TOOLCHAIN.encode() + checked_read(obj) + checked_read(trace)) if obj.is_file() and trace.is_file() else None
    exact = key == OLD_KEY and ledger.get(OLD) == OLD_KEY
    receipt["old_dependency"] = {"original_key": OLD_KEY, "restored_key": key,
        "original_exact_reuse": exact,
        "reason_if_rebuilt": "Original object unavailable after actual cache miss51657417639/job159678131870; unchanged dependency restoration only",
        "new_mathematical_credit": False}
    if exact:
        command = [sys.executable, str(repo / CHECKPOINT / "export_k1twist_cache.py"),
                   "--repo", str(repo), "--output", str(output / "accepted-original")]
        out = subprocess.run(command, cwd=repo, env=env, capture_output=True, timeout=60)
        (output / "logs/original-cache-bind.log").write_bytes(out.stdout + out.stderr)
        require(out.returncode == 0, "Exact cache exporter failed")
    elif OLD in ledger:
        del ledger[OLD]
        dump(ledger_path, ledger)
        receipt["old_dependency"]["removed_only_old_ledger_entry"] = True
    receipt["ledger_prepared_sha256"] = sha(checked_read(ledger_path, 8 << 20)) if ledger_path.is_file() else None
    dump(output / "run.json", receipt)


def validate_canonical(repo, output, receipt):
    report = json.loads(checked_read(output / "canonical.json", 16 << 20))
    require(report["status"] == "passed" and report["mode"] == "changed" and report["base"] == BASE,
            "Canonical report did not pass exact changed mode")
    require(report["source_commit"] == receipt["source_commit"], "Canonical commit changed")
    require(report["compiler_version"] == COMPILER_VERSION, "Unexpected actual compiler version")
    require(not report.get("errors"), "Canonical report contains errors")
    require(set(report["requested_build_modules"]) == set(MODULES), "Wrong canonical module scope")
    require(report["requested_audit_projects"] == ["K1ParityFlip"], "Wrong canonical audit scope")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        require(report["phases"][phase]["status"] == "passed", "Canonical phase failed: " + phase)
        require(not report["phases"][phase].get("errors"), "Canonical phase errors: " + phase)
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == 4 and replay["incomplete_count"] == 0, "Incomplete or widened replay")
    require(set(replay["accepted_module_keys"]) == set(MODULES), "Missing accepted module key")
    require(report["phases"]["axioms"]["endpoint_entries_checked"] == 16, "Wrong endpoint count")
    require(set(report["endpoint_audits"]) == {"K1ParityFlip"}, "Unexpected endpoint group")
    audit = report["endpoint_audits"]["K1ParityFlip"]
    require(set(audit["requested"]) == set(ENDPOINTS) and set(audit["observed_axioms"]) == set(ENDPOINTS),
            "Missing or unexpected endpoint")
    require(all(set(a) <= ALLOWED for a in audit["observed_axioms"].values()), "Unapproved endpoint axiom")
    require(source_hashes(repo) == receipt["source_sha256"], "Source changed during gate")
    require(all(report["source_modules_sha256"][m] == receipt["source_sha256"][m] for m in MODULES),
            "Canonical source binding differs")
    if receipt["old_dependency"]["original_exact_reuse"]:
        require(object_snapshot(repo)[OLD] == receipt["objects_before"][OLD], "Accepted old dependency bytes changed")
    receipt["objects_after_canonical"] = object_snapshot(repo)
    checker = repo / "lean/.lake/lean4checker"
    require(git_bytes(checker, "rev-parse", "HEAD").decode().strip() == CHECKER_COMMIT,
            "Official checker source commit differs")
    require(not git_bytes(checker, "status", "--porcelain", "--untracked-files=no").strip(),
            "Official checker tracked sources changed")
    receipt["checker_source_commit"] = CHECKER_COMMIT
    binary = checker / ".lake/build/bin/lean4checker"
    if binary.is_file():
        receipt["checker_binary_sha256"] = sha(checked_read(binary, 256 * 1024**2))


def preserve(repo, audit, output, receipt):
    retained = {}
    candidates = {}
    for module in MODULES:
        for suffix in (".lean", ".olean", ".trace", ".ilean", ".olean.hash", ".ilean.hash"):
            path = module_path(repo, module, suffix)
            if path.is_file() and not path.is_symlink():
                relative = ("sources/" if suffix == ".lean" else "objects/") + module.replace(".", "/") + suffix
                candidates[relative] = path
    for relative, path in {
        "Audit.lean": audit,
        "K1ParityFlip.json": repo / "lean/registry.d/K1ParityFlip.json",
        "kernel-replay-ok.json": repo / "lean/.lake/kernel-replay-ok.json",
        "lean-toolchain": repo / "lean/lean-toolchain",
    }.items():
        if path.is_file() and not path.is_symlink():
            candidates[relative] = path
    for relative, path in candidates.items():
        data = checked_read(path)
        target = output / "selected" / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        retained[relative] = {"sha256": sha(data), "bytes": len(data)}
    receipt["retained_files"] = retained
    receipt["objects_at_end"] = object_snapshot(repo)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    repo, output = args.repo.resolve(), args.output.absolute()
    require(not output.exists(), "Use a fresh run evidence directory")
    output.mkdir(parents=True)
    (output / "logs").mkdir()
    audit = repo / CHECKPOINT / "Audit.lean"
    receipt = {"status": "incomplete", "started_at": utc(), "base": BASE,
               "modules": MODULES, "endpoints": ENDPOINTS,
               "stages": {n: {"status": "not-started"} for n in
                          ("01_rules", "02_build", "03_canonical", "04_imported_types")},
               "limits": {"wall_seconds_per_stage": LIMIT, "address_space_bytes": AS_LIMIT,
                          "cpu_count": 1, "lean_threads": 1}}
    env = dict(os.environ, LEAN_NUM_THREADS="1", KERNEL_REPLAY_JOBS="1",
               KERNEL_REPLAY_BATCH_SIZE="1", KERNEL_REPLAY_BUDGET_MIN="19")
    for name in ("LEAN_PATH", "LEAN_SYSROOT", "LEAN4CHECKER", "KERNEL_REPLAY_CHUNK_SIZE"):
        env.pop(name, None)
    failure = None
    def interrupted(signum, frame):
        raise KeyboardInterrupt(f"Received signal {signum}")
    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGINT, interrupted)
    try:
        dump(output / "run.json", receipt)
        preflight(repo, output, audit, receipt)
        prepare_dependency(repo, output, env, receipt)
        run_stage("01_rules", [sys.executable, "tools/verify.py", "--rules-only", "--report-json", str(output / "rules.json")], repo, env, output, receipt)
        run_stage("02_build", ["lake", "build", *MODULES], repo / "lean", env, output, receipt)
        run_stage("03_canonical", [sys.executable, "tools/verify.py", "--changed", BASE, "--report-json", str(output / "canonical.json")], repo, env, output, receipt)
        validate_canonical(repo, output, receipt)
        run_stage("04_imported_types", ["lake", "env", "lean", "-DwarningAsError=true", str(audit)], repo / "lean", env, output, receipt)
        text = (output / "logs/04_imported_types.log").read_text(errors="replace").replace("\n ", " ")
        got = {m.group(1): [a.strip() for a in (m.group(2) or "").split(",") if a.strip()] for m in AX.finditer(text)}
        require(set(got) == set(ENDPOINTS) and all(set(a) <= ALLOWED for a in got.values()), "Imported audit endpoint/axiom mismatch")
        require(object_snapshot(repo) == receipt["objects_after_canonical"], "Audited objects changed after canonical replay")
        require(source_hashes(repo) == receipt["source_sha256"], "Source changed after canonical replay")
        require(sha(checked_read(audit)) == receipt["audit_sha256"], "Imported type audit source changed")
        receipt.update(status="passed", imported_type_axioms=got)
    except BaseException as exc:
        failure = exc
        receipt.update(status="failed", error=type(exc).__name__ + ": " + str(exc))
    finally:
        try:
            preserve(repo, audit, output, receipt)
        except BaseException as exc:
            receipt.update(status="failed", preservation_error=type(exc).__name__ + ": " + str(exc))
            failure = failure or exc
        receipt["finished_at"] = utc()
        dump(output / "run.json", receipt)
        print(json.dumps({"status": receipt["status"], "evidence": str(output), "error": receipt.get("error")}))
    return 0 if failure is None and receipt["status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
