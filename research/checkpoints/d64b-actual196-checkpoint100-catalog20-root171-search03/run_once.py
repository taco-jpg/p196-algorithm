"""Minimal release-bound launcher; one worker, no retry, complete local artifacts."""
from pathlib import Path, PurePosixPath
import base64
import hashlib
import json
import os
import resource
import signal
import subprocess
import sys
import time
import traceback

CASE_ID = "d64b-actual196-checkpoint100-catalog20-root171-search03"
BRANCH = "research/" + CASE_ID
CAP_BYTES = 8*1024*1024*1024
CPU_SECONDS = 1200
WALL_SECONDS = 1200

def pin(data):
    git_input = b"blob " + str(len(data)).encode("ascii") + b"\0" + data
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(git_input).hexdigest()}

def file_pin(path):
    size = path.stat().st_size
    sha256, git = hashlib.sha256(), hashlib.sha1()
    git.update(b"blob " + str(size).encode("ascii") + b"\0")
    with path.open("rb") as handle:
        while True:
            part = handle.read(1024*1024)
            if not part:
                break
            sha256.update(part)
            git.update(part)
    return {"bytes": size, "sha256": sha256.hexdigest(), "git_blob": git.hexdigest()}

def write_json(path, value):
    data = (json.dumps(value, indent=2) + "\n").encode("utf-8")
    with path.open("xb") as handle:
        handle.write(data)
    return pin(data)

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (CAP_BYTES, CAP_BYTES))
    resource.setrlimit(resource.RLIMIT_CPU, (CPU_SECONDS, CPU_SECONDS))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

def emit_saved_evidence(out):
    files, artifact_only = {}, {}
    for path in sorted(out.rglob("*")):
        if not path.is_file() or path.name.startswith("evidence_envelope"):
            continue
        rel = path.relative_to(out).as_posix()
        if rel in ("build/query.cnf", "build/clauses.body", "build/variables.json",
                   "sat_model.json", "sat_model.dimacs"):
            artifact_only[rel] = file_pin(path)
            continue
        data = path.read_bytes()
        try:
            body, encoding = data.decode("utf-8"), "utf-8"
        except UnicodeDecodeError:
            body, encoding = base64.b64encode(data).decode("ascii"), "base64"
        files[rel] = {"pin": pin(data), "encoding": encoding, "body": body}
    envelope = {
        "schema": "d64b-new-construction-search-evidence-v1",
        "case_id": CASE_ID, "files": files,
        "artifact_only_files": artifact_only,
        "artifact_only_qualification":
            "The complete CNF, clause-body spool, variable map and SAT model, if produced, "
            "are in the uploaded artifact with exact identities here. All numeric candidate "
            "checks, witnesses, raw worker outputs, source snapshots and generated Lean "
            "source are included here. No compiler was invoked.",
    }
    raw = (json.dumps(envelope, separators=(",", ":"), ensure_ascii=False)+"\n").encode("utf-8")
    with (out / "evidence_envelope.json").open("xb") as handle:
        handle.write(raw)
    metadata = {"pin": pin(raw), "encoding": "base64-utf8-json",
                "chunk_characters": 12000, "artifact": "evidence_envelope.json"}
    if len(raw) > 2*1024*1024:
        metadata["status"] = "ENVELOPE_OVERSIZE_FULL_BODY_ARTIFACT_ONLY"
        print("D64B_NEW_SEARCH_EVIDENCE_OVERSIZE", json.dumps(metadata, sort_keys=True), flush=True)
        return
    encoded = base64.b64encode(raw).decode("ascii")
    chunks = [encoded[i:i+12000] for i in range(0, len(encoded), 12000)]
    metadata["chunks"] = len(chunks)
    print("D64B_NEW_SEARCH_EVIDENCE_BEGIN", json.dumps(metadata, sort_keys=True), flush=True)
    for index, chunk in enumerate(chunks, 1):
        print("D64B_NEW_SEARCH_EVIDENCE_CHUNK %d/%d %s" % (index, len(chunks), chunk), flush=True)
    print("D64B_NEW_SEARCH_EVIDENCE_END", metadata["pin"]["sha256"], flush=True)

def main():
    case_dir = Path(__file__).resolve().parent
    repo = Path(os.environ.get("GITHUB_WORKSPACE", ".")).resolve()
    out = case_dir / "evidence"
    out.mkdir(exist_ok=False)
    raw = {"case_id": CASE_ID, "status": "PREPARING", "worker_started": False,
           "returncode": None, "wall_timeout": False, "error": None,
           "max_worker_calls": 1, "max_solver_calls": 1, "compiler_calls": 0,
           "mathematical_witness_accepted": False}
    result_code = 1
    start = time.monotonic()
    try:
        if (os.environ.get("GITHUB_EVENT_NAME") != "push"
                or os.environ.get("GITHUB_REF_NAME") != BRANCH
                or os.environ.get("GITHUB_RUN_ATTEMPT") != "1"):
            raise RuntimeError("Only the exact new-branch first push attempt is allowed")
        manifest_bytes = (case_dir / "source_manifest.json").read_bytes()
        manifest = json.loads(manifest_bytes)
        release_bytes = (case_dir / "root_search_release.json").read_bytes()
        release = json.loads(release_bytes)
        if (release.get("case_id") != CASE_ID
                or release.get("execution_authorized") is not True
                or release.get("operation") != "ONE_NEW_ROOT171_CANONICAL_LABEL_SEARCH"
                or release.get("maximum_solver_calls") != 1
                or release.get("source_manifest") != pin(manifest_bytes)):
            raise RuntimeError("Missing exact independent Root release")
        if (manifest.get("case_id") != CASE_ID
                or manifest.get("schema") != "d64b-seed100-catalog-root171-search-source-manifest-v1"
                or manifest.get("operation") != "ONE_NEW_ROOT171_CANONICAL_LABEL_SEARCH"
                or manifest.get("source_peer") != release.get("source_peer")
                or manifest.get("predicate", {}).get("encoding") != "shared_prefix_catalog_root171_v1"):
            raise RuntimeError("Manifest case, source authority or material encoding mismatch")
        if release.get("resource_caps") != {
                "address_space_bytes": CAP_BYTES, "cpu_seconds": CPU_SECONDS,
                "wall_seconds": WALL_SECONDS, "threads": 1}:
            raise RuntimeError("Release changed the fixed resource caps")
        for item in manifest["files"]:
            rel = PurePosixPath(item["path"])
            if rel.is_absolute() or ".." in rel.parts:
                raise RuntimeError("Unsafe manifest path")
            source = repo / str(rel)
            if not source.is_file() or source.is_symlink() or not source.resolve().is_relative_to(repo):
                raise RuntimeError("Manifest input is not a contained regular file")
            data = source.read_bytes()
            if pin(data) != item["pin"]:
                raise RuntimeError("Exact source mismatch: " + str(rel))
            target = out / "input_snapshot" / str(rel)
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as handle:
                handle.write(data)
        source_peer_bytes = (case_dir / "reviews" / "independent_source_review.json").read_bytes()
        source_peer = json.loads(source_peer_bytes)
        if (pin(source_peer_bytes) != manifest["source_peer"]
                or source_peer.get("source_review_passed") is not True
                or source_peer.get("predicate_source_review_passed") is not True
                or source_peer.get("source") != manifest.get("primary_source")
                or source_peer.get("source_packet") != manifest.get("source_packet")
                or source_peer.get("complete_input") != manifest.get("source_complete_input")
                or source_peer.get("sources") != manifest.get("source_input_files")):
            raise RuntimeError("Missing exact root-unit integration SOURCE/API authority")
        units_bytes = (case_dir / "reviews" / "root_units_outcome.json").read_bytes()
        units = json.loads(units_bytes)
        if (pin(units_bytes) != manifest["root_units_accepted_outcome"]
                or release.get("root_units_accepted_outcome") != manifest["root_units_accepted_outcome"]
                or units.get("status") != "KERNEL_ACCEPTED_ROOT_UNITS_EQUIVALENCE"
                or units.get("source") != manifest.get("root_units_source")
                or units.get("result", {}).get("returncode") != 0
                or units.get("result", {}).get("wall_timeout") is not False
                or units.get("audits") != 3):
            raise RuntimeError("Missing exact accepted RootUnits kernel authority")
        if (manifest.get("predicate", {}).get("root_units") != 171
                or manifest.get("predicate", {}).get("new_variables") != 0
                or manifest.get("predicate", {}).get("vendor_bfs") is not False
                or manifest.get("predicate", {}).get("earlier_parents") is not False
                or CASE_ID in manifest.get("consumed_query_cases", [])
                or manifest.get("old_query_replays") != 0):
            raise RuntimeError("Invalid new root-unit relation or consumed-query scope")
        (out / "source_manifest.json").write_bytes(manifest_bytes)
        (out / "root_search_release.json").write_bytes(release_bytes)
        invocation = {
            "case_id": CASE_ID, "branch": BRANCH,
            "candidate": os.environ.get("GITHUB_SHA"),
            "run_id": os.environ.get("GITHUB_RUN_ID"),
            "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
            "release": pin(release_bytes), "source_manifest": pin(manifest_bytes),
            "maximum_worker_calls": 1, "maximum_solver_calls": 1,
            "resource_caps": release["resource_caps"],
            "automatic_retry": False, "old_query_replay": False,
        }
        write_json(out / "invocation.json", invocation)
        environment = {key: os.environ[key] for key in
                       ("PATH", "LANG", "LC_ALL", "TZ", "TMPDIR", "TMP", "TEMP", "SYSTEMROOT")
                       if key in os.environ}
        environment.update({"OMP_NUM_THREADS": "1", "OPENBLAS_NUM_THREADS": "1",
                            "PYTHONHASHSEED": "0", "PYTHONUNBUFFERED": "1"})
        with (out / "worker.stdout").open("xb") as stdout, (out / "worker.stderr").open("xb") as stderr:
            process = subprocess.Popen(
                [sys.executable, str(case_dir / "worker.py"), str(repo), str(out)],
                cwd=repo, stdin=subprocess.DEVNULL, stdout=stdout, stderr=stderr,
                env=environment, preexec_fn=limits, start_new_session=True)
            raw["worker_started"] = True
            raw["pid"] = process.pid
            try:
                raw["returncode"] = process.wait(timeout=WALL_SECONDS)
            except subprocess.TimeoutExpired:
                raw["wall_timeout"] = True
                os.killpg(process.pid, signal.SIGKILL)
                raw["returncode"] = process.wait()
        raw["status"] = ("WALL_TIMEOUT_UNKNOWN_MATHEMATICAL_RESULT"
                         if raw["wall_timeout"] else "WORKER_TERMINATED")
        if raw["returncode"] is not None and raw["returncode"] < 0:
            raw["signal"] = -raw["returncode"]
            raw["signal_cause"] = ("WRAPPER_WALL_TIMEOUT" if raw["wall_timeout"]
                                   else "UNKNOWN_NO_OOM_INFERENCE")
        worker_result = out / "worker_result.json"
        if worker_result.is_file():
            raw["worker_result"] = file_pin(worker_result)
            raw["reported_status"] = json.loads(worker_result.read_bytes()).get("status")
        result_code = 0 if raw["returncode"] == 0 and not raw["wall_timeout"] else 1
    except BaseException as exc:
        raw["status"] = "PREFLIGHT_OR_LAUNCH_ERROR"
        raw["error"] = {"type": type(exc).__name__, "message": str(exc)}
        with (out / "launcher_error.txt").open("x", encoding="utf-8") as handle:
            traceback.print_exc(file=handle)
    finally:
        raw["wall_seconds"] = time.monotonic()-start
        write_json(out / "raw_result.json", raw)
        emit_saved_evidence(out)
    return result_code

if __name__ == "__main__":
    raise SystemExit(main())
