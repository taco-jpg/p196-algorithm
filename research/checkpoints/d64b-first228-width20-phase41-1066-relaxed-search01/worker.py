"""One future bounded query. Launched only by the reviewed release-checking wrapper."""
from pathlib import Path
import hashlib
import importlib.metadata
import json
import resource
import sys
import time
import traceback

from build_predicate import CASE_ID, WIDTH, DEPTH, build_problem, decode_model
from check_candidate import check_candidate_bytes, PREDICATE_GIT_BLOB, BUILDER_GIT_BLOB
from emit_certificate import emit_certificate

def body_pin(data):
    prefix = b"blob " + str(len(data)).encode("ascii") + b"\0"
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(prefix + data).hexdigest()}

def save_json(path, value):
    data = (json.dumps(value, indent=2) + "\n").encode("utf-8")
    with path.open("xb") as handle:
        handle.write(data)
    return body_pin(data)

def file_pin(path):
    sha256 = hashlib.sha256()
    git = hashlib.sha1()
    size = path.stat().st_size
    git.update(b"blob " + str(size).encode("ascii") + b"\0")
    with path.open("rb") as handle:
        while True:
            data = handle.read(1024*1024)
            if not data:
                break
            sha256.update(data)
            git.update(data)
    return {"bytes": size, "sha256": sha256.hexdigest(), "git_blob": git.hexdigest()}

def main():
    if len(sys.argv) != 3:
        raise SystemExit("Expected exact repository root and fresh evidence directory")
    repo, out = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
    if not out.is_dir() or not (out / "invocation.json").is_file():
        raise SystemExit("Missing wrapper invocation intent")
    start = time.monotonic()
    result = {"case_id": CASE_ID, "status": "STARTING_NEW_QUERY",
              "solver_instances": 0, "solve_calls": 0, "cnf_build_calls": 0,
              "candidate_checks": 0, "lean_invocations": 0,
              "reachability_from_196_claimed": False}
    solver = None
    exit_code = 1
    try:
        version = importlib.metadata.version("python-sat")
        if version != "1.9.dev27":
            raise RuntimeError("python-sat version differs from the reviewed pin")
        if sys.version_info[:2] != (3, 12):
            raise RuntimeError("Expected the reviewed Python3.12 runtime")
        save_json(out / "runtime.json", {
            "python": sys.version, "python_sat": version, "solver": "Cadical153",
            "address_space_limit": resource.getrlimit(resource.RLIMIT_AS),
            "cpu_limit": resource.getrlimit(resource.RLIMIT_CPU),
            "threads": 1,
        })
        print("D64B_CONSTRUCTION_BUILD_BEGIN", flush=True)
        result["cnf_build_calls"] = 1
        clauses, pool, words, metadata, encoder, reference = build_problem(repo)
        save_json(out / "build_metadata.json", metadata)
        dimacs = out / "predicate.cnf"
        with dimacs.open("x", encoding="ascii", newline="\n") as handle:
            handle.write("p cnf %d %d\n" % (pool.top, len(clauses)))
            for clause in clauses:
                handle.write(" ".join(map(str, clause)) + " 0\n")
        cnf_pin = file_pin(dimacs)
        result["cnf"] = cnf_pin
        save_json(out / "cnf_pin.json", cnf_pin)
        print("D64B_CONSTRUCTION_BUILD_END", json.dumps(cnf_pin, sort_keys=True), flush=True)
        save_json(out / "solver_construction_intent.json", {
            "case_id": CASE_ID, "provider": "Cadical153", "maximum_instances": 1,
            "cnf": cnf_pin, "automatic_retry": False,
        })
        result["solver_instances"] = 1
        solver = encoder.Cadical153(bootstrap_with=clauses)
        del clauses
        save_json(out / "solve_intent.json", {
            "case_id": CASE_ID, "solve_call": 1, "maximum_solve_calls": 1,
            "cnf": cnf_pin, "predicate_git_blob": PREDICATE_GIT_BLOB,
            "builder_git_blob": BUILDER_GIT_BLOB,
        })
        result["solve_calls"] = 1
        print("D64B_CONSTRUCTION_SOLVE_BEGIN", flush=True)
        solved = solver.solve()
        result["solver_return"] = solved
        result["solver_statistics"] = solver.accum_stats()
        print("D64B_CONSTRUCTION_SOLVE_END", repr(solved), flush=True)
        if solved is True:
            model = solver.get_model()
            if model is None:
                raise RuntimeError("SAT return without a complete model")
            save_json(out / "sat_model.json", {"literals": model})
            decoded = decode_model(model, words)
            candidate = {
                "case_id": CASE_ID, "width": WIDTH, "depth": DEPTH,
                "predicate_git_blob": PREDICATE_GIT_BLOB,
                "builder_git_blob": BUILDER_GIT_BLOB,
                "solver_claim": "SAT", "cnf": cnf_pin, "rows": decoded,
            }
            save_json(out / "candidate.json", candidate)
            solver.delete()
            solver = None
            result["candidate_checks"] = 1
            report = check_candidate_bytes(repo, (out / "candidate.json").read_bytes(),
                                           reference=reference)
            save_json(out / "candidate_check.json", report)
            if report["status"] != "PASS_PYTHON_CANDIDATE_ONLY_REQUIRES_LEAN":
                result["status"] = "SAT_MODEL_REJECTED_BY_DIRECT_CANDIDATE_CHECK"
            else:
                emit_certificate((out / "candidate.json").read_bytes(),
                                 (out / "candidate_check.json").read_bytes(),
                                 out / "lean_candidate")
                result["status"] = "SAT_CANDIDATE_CHECKED_LEAN_CERTIFICATE_UNCOMPILED"
                result["mathematical_witness_accepted"] = False
                exit_code = 0
        elif solved is False:
            result["status"] = "UNSAT_OBSERVATION_FOR_SELECTED_BRANCH_ONLY"
            result["lean_exclusion_claimed"] = False
            result["unsat_certificate_checked"] = False
            exit_code = 0
        else:
            result["status"] = "UNKNOWN_SOLVER_RETURN"
    except BaseException as exc:
        result["status"] = "QUERY_OR_CHECK_ERROR"
        result["exception_type"] = type(exc).__name__
        result["exception"] = str(exc)
        traceback.print_exc()
    finally:
        if solver is not None:
            solver.delete()
        result["seconds"] = time.monotonic()-start
        result["max_rss_kib"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        save_json(out / "worker_result.json", result)
        print("D64B_CONSTRUCTION_WORKER_RESULT", json.dumps(result, sort_keys=True), flush=True)
    return exit_code

if __name__ == "__main__":
    raise SystemExit(main())
