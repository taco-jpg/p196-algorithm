"""Source-bound hosted orchestration; no canonical verifier or policy changes.

Only prepare and collect may run outside GitHub Actions. This file does not
contain a proof, graph producer, or mathematical search. The pinned portable
runner owns every missing Lean compile/replay/imported-audit stage.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import resource
import shutil
import signal
import subprocess
import sys
import tarfile
import time

ARCHIVE_SHA = "3fe6fb463d0c77f7f247480eb4b024a769e5d21e9286589ce683078f482fe812"
LEAN_ARCHIVE_SHA = "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"
LEAN_EXE_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
PACKET_COMMIT = "4f25726052a873b714239fe591b95a1c9a4e6957"
LEAN_VERSION = "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"
BRANCH = "research/serotine3-stationary-coverage-20261224"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PREFIX = "P196.UniformSixRelaxationProbe."
FQN_PREFIX = "UniformSixRelaxationProbe.StationaryGraphCertificate."


def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        for b in iter(lambda: f.read(1024 * 1024), b""):
            h.update(b)
    return h.hexdigest()


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()


def digest(obj):
    return hashlib.sha256(canonical(obj)).hexdigest()


def atomic_json(path, obj):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_suffix(path.suffix + ".tmp")
    with temp.open("w") as f:
        json.dump(obj, f, indent=2, sort_keys=True)
        f.write("\n")
        f.flush()
        os.fsync(f.fileno())
    os.replace(temp, path)


def checked_path(base, relative):
    rel = PurePosixPath(relative)
    if (rel.is_absolute() or str(rel) != relative or not rel.parts
            or any(x in ("", ".", "..") for x in rel.parts)):
        raise ValueError("Unsafe or noncanonical path: " + relative)
    path = Path(base).joinpath(*rel.parts)
    if not path.resolve().is_relative_to(Path(base).resolve()):
        raise ValueError("Path escapes root: " + relative)
    return path


def check_file(base, row):
    path = checked_path(base, row["path"])
    if not path.is_file() or path.is_symlink():
        raise ValueError("Missing regular input: " + str(path))
    if path.stat().st_size != row["bytes"] or sha(path) != row["sha256"]:
        raise ValueError("Input bytes changed: " + str(path))
    return path


def require_ci():
    if os.environ.get("GITHUB_ACTIONS") != "true":
        raise ValueError("Runtime bootstrap and proof execution are hosted-only.")
    if os.environ.get("GITHUB_REF") != "refs/heads/" + BRANCH:
        raise ValueError("Unexpected branch for this isolated CI lane.")
    if os.environ.get("GITHUB_EVENT_NAME") != "push":
        raise ValueError("This workflow accepts only its frozen-input push.")


def process(work, label, command, cwd, env=None, timeout=1200,
            memory=8 * 1024**3, accepted_codes=(0,)):
    directory = work / "evidence" / "controller"
    directory.mkdir(parents=True, exist_ok=True)
    # A fresh workspace and exclusive create preserve the original attempt.
    log = directory / (label + ".log")
    receipt = directory / (label + ".json")
    if receipt.exists():
        raise ValueError("Refusing to overwrite a controller receipt: " + label)
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    started = time.monotonic()
    timed_out = False

    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (memory, memory))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

    def stop_owned_group(child):
        # The runner cleans its separately-sessioned children on TERM.
        # Its child cleanup has a five-second grace period.
        if child.poll() is not None:
            return child.wait()
        try:
            os.killpg(child.pid, signal.SIGTERM)
        except ProcessLookupError:
            return child.wait()
        try:
            return child.wait(timeout=10)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            return child.wait()

    with log.open("xb") as output:
        child = subprocess.Popen(command, cwd=cwd, env=env, stdout=output,
                                 stderr=subprocess.STDOUT, start_new_session=True,
                                 preexec_fn=limits)
        try:
            code = child.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            code = stop_owned_group(child)
        except BaseException:
            stop_owned_group(child)
            raise
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    row = {
        "label": label, "command": command, "cwd": str(cwd),
        "returncode": code, "timed_out": timed_out,
        "status": ("PASS" if code == 0 and not timed_out else
                   "INCOMPLETE" if code == 3 and not timed_out else "FAILED"),
        "wall_seconds": time.monotonic() - started,
        "user_cpu_seconds": after.ru_utime - before.ru_utime,
        "system_cpu_seconds": after.ru_stime - before.ru_stime,
        "wall_limit_seconds": timeout, "memory_cap_bytes": memory,
        "log_sha256": sha(log), "log_bytes": log.stat().st_size,
    }
    atomic_json(receipt, row)
    if code not in accepted_codes or timed_out:
        raise RuntimeError("Controller stage failed: " + label)
    return row


def read_inputs(args):
    repo = args.repo_root.resolve()
    manifest_path = args.manifest.resolve()
    if not manifest_path.is_relative_to(repo):
        raise ValueError("Input manifest is outside the checked-out repository.")
    m = json.loads(manifest_path.read_text())
    if m["schema"] != "p196-stationary-hosted-input-v1":
        raise ValueError("Unknown hosted manifest.")
    if m["branch"] != BRANCH or m["archive"]["sha256"] != ARCHIVE_SHA:
        raise ValueError("Wrong branch or frozen archive.")
    if m["packet_source_commit"] != PACKET_COMMIT:
        raise ValueError("Changed frozen packet commit.")
    if m["toolchain"]["archive_sha256"] != LEAN_ARCHIVE_SHA:
        raise ValueError("Wrong Lean distribution.")
    if m["toolchain"]["lean_executable_sha256"] != LEAN_EXE_SHA:
        raise ValueError("Wrong Lean executable.")
    if m["checker"]["commit"] != CHECKER_COMMIT:
        raise ValueError("Wrong official checker source.")
    if set(m["allowed_axioms"]) != ALLOWED:
        raise ValueError("Changed axiom policy.")
    for row in m["pinned_files"] + m["canonical_inputs"]:
        check_file(repo, row)
    check_file(repo, m["archive"])
    if os.environ.get("GITHUB_ACTIONS") == "true":
        require_ci()
        active = checked_path(repo, m["workflow"]["active_path"])
        if sha(active) != m["workflow"]["sha256"]:
            raise ValueError("Active workflow differs from reviewed draft bytes.")
        commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo,
                                         text=True).strip()
        if commit != os.environ["GITHUB_SHA"]:
            raise ValueError("Checkout is not the workflow trigger commit.")
    registry = json.loads((repo / "lean/registry.json").read_text())
    if set(registry["allowed_axioms"]) != ALLOWED:
        raise ValueError("Canonical axiom policy differs.")
    limits = m["limits"]
    if not 0 < limits["per_file_wall_seconds"] <= 1200:
        raise ValueError("Per-file wall limit exceeds repository policy.")
    if not 0 < limits["per_file_memory_bytes"] <= 8 * 1024**3:
        raise ValueError("Per-file memory limit exceeds repository policy.")
    if not 0 < limits["total_seconds"] <= 18000:
        raise ValueError("Unexpected hosted total budget.")
    if not 0 < limits["batch_wall_seconds"] <= 900:
        raise ValueError("Batch proof work exceeds remote checkpoint interval.")
    if not 0 < limits["batches"] <= 20:
        raise ValueError("Unexpected hosted batch count.")
    if limits["batches"] * limits["batch_wall_seconds"] > limits["total_seconds"]:
        raise ValueError("Combined proof batches exceed the frozen total budget.")
    return repo, m


def closure_from_restored(repo, source, selected, toolchain):
    spec = importlib.util.spec_from_file_location(
        "canonical_lean_source", repo / "tools/lean_source.py")
    parser = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parser)
    for path in sorted((source / "P196").rglob("*.lean")):
        clean = parser.strip(path.read_text())
        if list(parser.banned_matches(clean)) or list(parser.meta_matches(clean)):
            raise ValueError("Canonical source-rule failure: " + str(path))
    required = [PREFIX + r["module"] for r in selected]
    required += [PREFIX + n for n in (
        "StationaryTripleCycle", "StationaryTripleProjection",
        "StationaryGraphCertificateCore", "StationaryGraphCertificateLinear",
        "StationaryGraphCertificateAppend", "StationaryGraphSemantics",
        "StationaryGraphCertificate", "StationaryGraphCoverage")]
    if len(required) != len(set(required)) or len(required) != 122:
        raise ValueError("Unexpected source closure scope.")
    modules = {}
    for name in required:
        stem = source / name.replace(".", "/")
        src = stem.with_suffix(".lean")
        obj = stem.with_suffix(".olean")
        modules[name] = {
            "source_sha256": sha(src),
            "object_sha256": sha(obj) if obj.is_file() else None,
            "imports": list(parser.imports(parser.strip(src.read_text()))),
        }

    def dependencies(name, active=()):
        if name in active:
            raise ValueError("Frozen P196 import cycle.")
        result = set()
        for dep in modules[name]["imports"]:
            if dep.startswith("P196."):
                if dep not in modules:
                    raise ValueError("Unbound P196 import: " + dep)
                result.add(dep)
                result.update(dependencies(dep, active + (name,)))
            elif not dep.startswith(("Init", "Std", "Lean")):
                raise ValueError("Import outside pinned toolchain or closure: " + dep)
        return result

    for name, row in modules.items():
        deps = sorted(dependencies(name))
        binding = [{"module": dep,
                    "source_sha256": modules[dep]["source_sha256"],
                    "object_sha256": modules[dep]["object_sha256"]}
                   for dep in deps]
        row["transitive_p196_dependencies"] = deps
        row["dependency_bindings"] = binding
        row["dependency_digest_sha256"] = digest(
            {"toolchain": toolchain, "dependencies": binding})
    record = {"schema": "p196-hosted-import-closure-v1",
              "toolchain": toolchain, "modules": modules}
    record["manifest_digest_sha256"] = digest(record)
    return record


def prepare(args):
    work = args.work_root.resolve()
    work.mkdir(parents=True, exist_ok=True)
    (work / "evidence").mkdir(exist_ok=True)
    repo, m = read_inputs(args)
    source = work / "source"
    restorer = checked_path(repo, m["restorer_path"])
    process(work, "restore_frozen_packet",
            [sys.executable, str(restorer), "--archive",
             str(checked_path(repo, m["archive"]["path"])),
             "--destination", str(source)], repo, timeout=120)
    archive_manifest = source / "ARCHIVE_MANIFEST.json"
    status_path = source / "evidence/selected_graph_status.json"
    if sha(archive_manifest) != m["archive_manifest_sha256"]:
        raise ValueError("Archive manifest identity mismatch.")
    if sha(status_path) != m["source_status_sha256"]:
        raise ValueError("Frozen selected-stage status mismatch.")
    for row in m["supplements"]:
        src = check_file(repo, row)
        dest = checked_path(source, row["destination"])
        if dest.exists() and sha(dest) != row["sha256"]:
            raise ValueError("Supplement would replace different frozen bytes.")
        dest.parent.mkdir(parents=True, exist_ok=True)
        if not dest.exists():
            shutil.copyfile(src, dest)
        if sha(dest) != row["sha256"]:
            raise ValueError("Supplement copy mismatch.")
    selected = json.loads(status_path.read_text())["selected"]
    if len(selected) != 114:
        raise ValueError("Missing selected blocks.")
    for block, row in enumerate(selected):
        start = block * 722
        variant = "Chunk" if start in (11552, 23826) else "Linear"
        expected = "StationaryGraphData%s%06d" % (variant, start)
        if (row["block"], row["start"], row["span"], row["module"]) != (
                block, start, 722, expected):
            raise ValueError("Selected block identity mismatch.")
    seed = json.loads(check_file(repo, m["closure_bindings"]).read_text())
    actual = closure_from_restored(repo, source, selected, seed["toolchain"])
    if actual != seed:
        raise ValueError("Source/object import closure differs from frozen review.")
    atomic_json(source / "HOSTED_CLOSURE_BINDINGS.json", actual)
    if sha(source / "HOSTED_CLOSURE_BINDINGS.json") != m["closure_bindings_restored_sha256"]:
        raise ValueError("Unexpected canonical closure serialization.")
    inputs_dir = work / "evidence/inputs"
    inputs_dir.mkdir()
    shutil.copyfile(args.manifest, inputs_dir / "hosted_input_manifest.json")
    for role in ("runner_path", "runner_manifest_path"):
        src = checked_path(repo, m[role])
        shutil.copyfile(src, inputs_dir / src.name)
    atomic_json(work / "evidence/INPUT_BINDING.json", {
        "status": "PREPARED_NO_NEW_MATHEMATICAL_ACCEPTANCE",
        "trigger_commit": os.environ.get("GITHUB_SHA"),
        "github_run_id": os.environ.get("GITHUB_RUN_ID"),
        "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "input_manifest_sha256": sha(args.manifest),
        "packet_source_commit": PACKET_COMMIT,
        "archive_sha256": ARCHIVE_SHA,
        "closure_manifest_digest_sha256": actual["manifest_digest_sha256"],
        "selected_modules": [PREFIX + r["module"] for r in selected],
        "allowed_axioms": sorted(ALLOWED),
        "prepared_at_unix": time.time(),
    })


def runtime(args):
    require_ci()
    repo, m = read_inputs(args)
    work = args.work_root.resolve()
    if not (work / "evidence/INPUT_BINDING.json").is_file():
        raise ValueError("Packet preflight has not completed.")
    rt = work / "runtime"
    rt.mkdir(exist_ok=False)
    archive = rt / "lean-4.19.0-linux.tar.zst"
    process(work, "download_pinned_lean", [
        "curl", "--fail", "--silent", "--show-error", "--location",
        "--retry", "3", "--max-time", "600", "--output", str(archive),
        "https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst",
    ], repo, timeout=650)
    if sha(archive) != LEAN_ARCHIVE_SHA or archive.stat().st_size != 343842845:
        raise ValueError("Downloaded Lean distribution does not match exact pin.")
    process(work, "extract_pinned_lean",
            ["tar", "--zstd", "-xf", str(archive), "-C", str(rt)],
            repo, timeout=120)
    bin_dir = rt / "lean-4.19.0-linux/bin"
    lean = bin_dir / "lean"
    if sha(lean) != LEAN_EXE_SHA:
        raise ValueError("Lean executable identity mismatch.")
    env = dict(os.environ)
    for key in ("LEAN_PATH", "LEAN_SYSROOT", "LEAN4CHECKER"):
        env.pop(key, None)
    env["PATH"] = str(bin_dir) + os.pathsep + env["PATH"]
    env["LEAN_NUM_THREADS"] = "1"
    process(work, "lean_version", [str(lean), "--version"], repo, env)
    observed_version = (work / "evidence/controller/lean_version.log").read_text().strip()
    if observed_version != LEAN_VERSION:
        raise ValueError("Lean version string mismatch.")
    checker_root = rt / "lean4checker"
    process(work, "checker_clone", [
        "git", "clone", "--no-checkout", "--filter=blob:none",
        "https://github.com/leanprover/lean4checker", str(checker_root),
    ], repo, env, timeout=300)
    process(work, "checker_checkout",
            ["git", "checkout", "--detach", CHECKER_COMMIT],
            checker_root, env, timeout=300)
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"],
                                     cwd=checker_root, text=True).strip()
    if commit != CHECKER_COMMIT:
        raise ValueError("Official checker commit mismatch.")
    if (checker_root / "lean-toolchain").read_bytes() != b"leanprover/lean4:v4.19.0\n":
        raise ValueError("Official checker toolchain mismatch.")
    for name, expected in m["checker"]["source_sha256"].items():
        if sha(checked_path(checker_root, name)) != expected:
            raise ValueError("Official checker source mismatch: " + name)
    process(work, "build_official_checker",
            [str(bin_dir / "lake"), "build", "Lean4Checker", "lean4checker"],
            checker_root, env, timeout=1200)
    if subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"],
                               cwd=checker_root, text=True).strip():
        raise ValueError("Official checker tracked sources were modified.")
    checker = checker_root / ".lake/build/bin/lean4checker"
    if not checker.is_file():
        raise ValueError("Official checker executable missing.")
    process(work, "official_checker_smoke", [str(checker), "Init.Prelude"],
            checker_root, env, timeout=120)
    atomic_json(work / "evidence/RUNTIME_BINDING.json", {
        "status": "PINNED_RUNTIME_READY",
        "lean_archive_sha256": sha(archive),
        "lean_executable_sha256": sha(lean),
        "lean_version": observed_version,
        "checker_commit": commit,
        "checker_executable_sha256": sha(checker),
        "checker_source_sha256": m["checker"]["source_sha256"],
        "bin_dir": str(bin_dir), "checker": str(checker),
        "canonical_inputs": m["canonical_inputs"],
        "mathematical_sources_recompiled_during_bootstrap": 0,
    })


def execute(args):
    require_ci()
    repo, m = read_inputs(args)
    work = args.work_root.resolve()
    binding = json.loads((work / "evidence/RUNTIME_BINDING.json").read_text())
    source = work / "source"
    evidence = work / "evidence/graph_gate"
    batch = args.batch
    if not 1 <= batch <= m["limits"]["batches"]:
        raise ValueError("Batch index is outside the frozen execution plan.")
    last_path = work / "evidence/LAST_RUNNER.json"
    if batch == 1:
        if evidence.exists() or last_path.exists():
            raise ValueError("First batch requires a fresh graph evidence directory.")
    else:
        previous = json.loads(last_path.read_text())
        if (previous["batch"] != batch - 1 or previous["returncode"] != 3
                or previous["timed_out"]):
            raise ValueError("Continuation requires the preceding clean budget cutoff.")
    env = dict(os.environ, LEAN_NUM_THREADS="1",
               P196_GRAPH_SOURCE_ROOT=str(source),
               P196_GRAPH_EVIDENCE_ROOT=str(evidence),
               P196_LEAN_BIN=binding["bin_dir"],
               P196_LEAN4CHECKER=binding["checker"],
               P196_GRAPH_WALL_SECONDS=str(m["limits"]["per_file_wall_seconds"]),
               P196_GRAPH_MEMORY_BYTES=str(m["limits"]["per_file_memory_bytes"]),
               P196_GRAPH_TOTAL_SECONDS=str(m["limits"]["batch_wall_seconds"]))
    command = [sys.executable, str(checked_path(repo, m["runner_path"])),
               "--manifest", str(checked_path(repo, m["runner_manifest_path"]))]
    label = "portable_runner_batch%02d" % batch
    row = None
    try:
        # Each invocation resumes immutable successful receipts. Exit3 means
        # a bounded incomplete batch, never mathematical acceptance.
        row = process(work, label, command, repo, env,
                      timeout=m["limits"]["batch_wall_seconds"] + 30,
                      accepted_codes=(0, 3))
        if row["returncode"] == 0 and not (evidence / "ACCEPTED.json").is_file():
            raise ValueError("Runner exited zero without its full accepted receipt.")
    finally:
        receipt_path = work / "evidence/controller" / (label + ".json")
        if receipt_path.exists():
            observed = json.loads(receipt_path.read_text())
            atomic_json(last_path, {**observed, "batch": batch,
                                   "receipt_sha256": sha(receipt_path)})
        output = os.environ.get("GITHUB_OUTPUT")
        if output:
            with open(output, "a") as f:
                print("needs_continuation=" + str(
                    row is not None and row["returncode"] == 3).lower(), file=f)


def validate_acceptance(work, m):
    wrapper = json.loads((work / "evidence/LAST_RUNNER.json").read_text())
    if wrapper["status"] != "PASS" or wrapper["returncode"] != 0 or wrapper["timed_out"]:
        raise ValueError("Portable runner did not terminate successfully.")
    record = json.loads((work / "evidence/graph_gate/ACCEPTED.json").read_text())
    if record.get("status") != "ACCEPTED":
        raise ValueError("Final receipt is not accepted.")
    selected = json.loads((work / "source/evidence/selected_graph_status.json").read_text())["selected"]
    expected_modules = {PREFIX + r["module"] for r in selected}
    leaves = record["selected_modules"]
    finals = record["final_modules"]
    if (len(leaves) != 114 or {r["module"] for r in leaves} != expected_modules
            or len(finals) != 2
            or {r["module"] for r in finals} != {
                PREFIX + "StationaryGraphCertificate", PREFIX + "StationaryGraphCoverage"}):
        raise ValueError("Final receipt module coverage differs.")
    for row in leaves + finals:
        stem = work / "source" / row["module"].replace(".", "/")
        if sha(stem.with_suffix(".lean")) != row["source_sha256"]:
            raise ValueError("Final receipt source hash differs.")
        if sha(stem.with_suffix(".olean")) != row["object_sha256"]:
            raise ValueError("Final receipt object hash differs.")
        for stage in ("compile", "replay", "audit"):
            receipt = row[stage]
            if receipt["status"] != "PASS":
                raise ValueError("A reported accepted module contains a failed stage.")
            if stage == "audit":
                reference = Path(receipt["receipt_path"]).resolve()
                if not reference.is_relative_to((work / "evidence/graph_gate").resolve()):
                    raise ValueError("Imported audit reference escapes this hosted attempt.")
                if sha(reference) != receipt["receipt_sha256"]:
                    raise ValueError("Imported audit receipt reference changed.")
                receipt = json.loads(reference.read_text())
            if (receipt["status"] != "PASS" or receipt["returncode"] != 0
                    or receipt.get("timed_out", False)):
                raise ValueError("A reported accepted module contains a failed stage.")
    expected_endpoints = set(m["expected_endpoints"])
    observed = record["endpoint_axioms"]
    if len(expected_endpoints) != 130 or set(observed) != expected_endpoints:
        raise ValueError("Expected 114+5+11 exact imported endpoints are not covered.")
    if any(not set(axioms).issubset(ALLOWED) for axioms in observed.values()):
        raise ValueError("Endpoint depends on a disallowed axiom.")
    closure = json.loads((work / "source/HOSTED_CLOSURE_BINDINGS.json").read_text())
    if record["closure_manifest_digest_sha256"] != closure["manifest_digest_sha256"]:
        raise ValueError("Final receipt does not bind the frozen import closure.")
    # Freeze every final source against the initially verified packet; new objects
    # are allowed, changed source text is not.
    for module, row in closure["modules"].items():
        src = work / "source" / (module.replace(".", "/") + ".lean")
        if sha(src) != row["source_sha256"]:
            raise ValueError("A frozen source changed during hosted execution.")
        if row["object_sha256"] is not None:
            if sha(src.with_suffix(".olean")) != row["object_sha256"]:
                raise ValueError("An initially established object changed during hosted execution.")
    return record


def collect(args):
    work = args.work_root.resolve()
    artifact = work / "artifact" / ("batch%02d" % args.batch if args.batch else "final")
    artifact.mkdir(parents=True, exist_ok=True)
    result = {"schema": "p196-hosted-result-v1", "status": "INCOMPLETE",
              "p196_resolved": False, "canonical_repository_integration": "NOT_PERFORMED",
              "trigger_commit": os.environ.get("GITHUB_SHA"),
              "run_id": os.environ.get("GITHUB_RUN_ID"),
              "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT")}
    try:
        repo, m = read_inputs(args)
        record = validate_acceptance(work, m)
        result["status"] = "EXACT_PACKET_ALL_REQUESTED_GATES_PASS"
        result["accepted_receipt_sha256"] = sha(work / "evidence/graph_gate/ACCEPTED.json")
        result["input_manifest_sha256"] = sha(args.manifest)
        result["endpoint_count"] = len(record["endpoint_axioms"])
    except Exception as exc:
        result["reason"] = str(exc)
    atomic_json(artifact / "HOSTED_RESULT.json", result)
    entries = []
    roots = [p for p in (work / "source", work / "evidence") if p.exists()]
    for root in roots:
        for path in sorted(root.rglob("*")):
            if path.is_symlink():
                raise ValueError("Unexpected output symlink.")
            if path.is_file():
                entries.append({"path": str(path.relative_to(work)),
                                "bytes": path.stat().st_size, "sha256": sha(path)})
    atomic_json(artifact / "ARTIFACT_MANIFEST.json", {
        "schema": "p196-hosted-artifact-v1", "files": entries,
        "result": result, "artifact_scope": "Exact frozen/restored sources, resulting objects, actual receipts and logs. Pinned runtime distribution is reproducible by its recorded hash."})
    bundle = artifact / "RESULTS.tar.gz"
    with tarfile.open(bundle, "w:gz") as archive:
        for row in entries:
            archive.add(work / row["path"], arcname=row["path"], recursive=False)
        archive.add(artifact / "HOSTED_RESULT.json", arcname="HOSTED_RESULT.json")
        archive.add(artifact / "ARTIFACT_MANIFEST.json", arcname="ARTIFACT_MANIFEST.json")
    atomic_json(artifact / "BUNDLE_BINDING.json", {
        "path": bundle.name, "sha256": sha(bundle), "bytes": bundle.stat().st_size,
        "result_status": result["status"]})
    if result["status"] != "EXACT_PACKET_ALL_REQUESTED_GATES_PASS" and not args.allow_incomplete:
        raise RuntimeError("Incomplete hosted result retained without an acceptance claim.")


def assert_complete(args):
    _, manifest = read_inputs(args)
    validate_acceptance(args.work_root.resolve(), manifest)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("stage", choices=("prepare", "runtime", "execute", "collect", "assert_complete"))
    parser.add_argument("--repo-root", type=Path, required=True)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--work-root", type=Path, required=True)
    parser.add_argument("--batch", type=int, default=0)
    parser.add_argument("--allow-incomplete", action="store_true")
    args = parser.parse_args()
    stop_requested = False

    def request_stop(signum, _frame):
        nonlocal stop_requested
        if not stop_requested:
            stop_requested = True
            raise InterruptedError("Hosted controller interrupted by signal " + str(signum))

    signal.signal(signal.SIGTERM, request_stop)
    signal.signal(signal.SIGINT, request_stop)
    args.work_root.mkdir(parents=True, exist_ok=True)
    try:
        globals()[args.stage](args)
    except Exception as exc:
        atomic_json(args.work_root / "evidence" / (args.stage + "_failure.json"), {
            "status": "FAILED_OR_INCOMPLETE", "stage": args.stage,
            "error_type": type(exc).__name__, "message": str(exc),
            "time_unix": time.time(), "acceptance_claimed": False})
        raise


if __name__ == "__main__":
    main()

