"""One future bounded query. Launched only by the reviewed release-checking wrapper."""
from pathlib import Path
import hashlib
import importlib.metadata
import json
import resource
import sys
import time
import traceback

from seed100_common import CASE as PREDICATE_CASE, STATES, ROOT_ROW_UNITS, require
from seed100_native_adapter import build as build_seed100
from seed100_candidate import check as check_seed100
from seed100_export import emit as emit_seed100
from pysat.solvers import Cadical153

CASE_ID = "d64b-actual196-checkpoint100-catalog20-root171-search03"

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
              "candidate_checks": 0, "certificate_emissions": 0, "lean_invocations": 0,
              "predicate_case": PREDICATE_CASE, "states": STATES,
              "p196_conclusion": False, "kernel_checked": False,
              "mathematical_witness_accepted": False}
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
        case_dir = Path(__file__).resolve().parent
        scope_path = case_dir / "seed100_scope.json"
        vendor_dir = case_dir / "vendor"
        build_dir = out / "build"
        print("D64B_CONSTRUCTION_BUILD_BEGIN", flush=True)
        result["cnf_build_calls"] = 1
        metadata = build_seed100(scope_path, vendor_dir, build_dir)
        require(metadata["case"] == PREDICATE_CASE and metadata["states"] == STATES,
                "exact source-approved seed100 relation")
        require(metadata["schema"] == "d64b-seed100-catalog-root171-build-result-v1"
                and metadata["catalog_negative_units"] == 1491
                and metadata["catalog_implications"] == 877
                and metadata["seed_clause_count"] == 1
                and metadata["root_row_units_authority"] == ROOT_ROW_UNITS
                and metadata["root_row_units"]["unit_clauses"] == 171
                and metadata["root_row_units"]["new_variables"] == 0
                and metadata["root_row_units"]["vendor_bfs_sb_called"] is False
                and metadata["root_row_units"]["all_states_reachable_required"] is False,
                "complete reviewed Catalog plus accepted root-unit representation")
        save_json(out / "build_metadata.json", metadata)
        dimacs = build_dir / "query.cnf"
        cnf_pin = file_pin(dimacs)
        require(cnf_pin["bytes"] == metadata["query_cnf"]["bytes"]
                and cnf_pin["sha256"] == metadata["query_cnf"]["sha256"],
                "complete built CNF identity")
        result["cnf"] = cnf_pin
        save_json(out / "cnf_pin.json", cnf_pin)
        print("D64B_CONSTRUCTION_BUILD_END", json.dumps(cnf_pin, sort_keys=True), flush=True)
        save_json(out / "solver_construction_intent.json", {
            "case_id": CASE_ID, "predicate_case": PREDICATE_CASE,
            "provider": "Cadical153", "maximum_instances": 1,
            "cnf": cnf_pin, "automatic_retry": False,
        })
        result["solver_instances"] = 1
        solver = Cadical153()
        # Feed the same complete DIMACS stream without retaining a second
        # Python list of millions of clauses. This is not another build.
        ingest_sha256 = hashlib.sha256()
        count = 0
        with dimacs.open("rb") as handle:
            header = handle.readline()
            ingest_sha256.update(header)
            require(header == ("p cnf %d %d\n" %
                    (metadata["variables"], metadata["clauses"])).encode("ascii"),
                    "exact complete DIMACS header")
            for line in handle:
                ingest_sha256.update(line)
                require(0 < len(line) <= 1024, "bounded clause line")
                fields = line.decode("ascii").split()
                require(fields and fields[-1] == "0" and len(fields) <= 65,
                        "complete bounded clause terminator")
                clause = [int(token) for token in fields[:-1]]
                require(clause and all(0 < abs(x) <= metadata["variables"] for x in clause),
                        "clause literal bounds")
                require(count < metadata["clauses"], "no additional CNF clause")
                solver.add_clause(clause)
                count += 1
        require(count == metadata["clauses"] and ingest_sha256.hexdigest() == cnf_pin["sha256"],
                "same full CNF loaded before sole solve")
        save_json(out / "solve_intent.json", {
            "case_id": CASE_ID, "predicate_case": PREDICATE_CASE,
            "solve_call": 1, "maximum_solve_calls": 1, "cnf": cnf_pin,
            "scope": file_pin(scope_path),
            "builder": file_pin(case_dir / "seed100_native_adapter.py"),
        })
        result["solve_calls"] = 1
        print("D64B_CONSTRUCTION_SOLVE_BEGIN", flush=True)
        solved = solver.solve()
        result["solver_return"] = solved
        result["solver_statistics"] = solver.accum_stats()
        save_json(out / "solver_return.json", {
            "case_id": CASE_ID, "return": solved,
            "statistics": result["solver_statistics"], "solve_calls": 1,
        })
        print("D64B_CONSTRUCTION_SOLVE_END", repr(solved), flush=True)
        if solved is True:
            model = solver.get_model()
            if model is None:
                raise RuntimeError("SAT return without a complete model")
            save_json(out / "sat_model.json", {"literals": model})
            require(len(model) == metadata["variables"]
                    and {abs(v) for v in model} == set(range(1, metadata["variables"]+1)),
                    "complete assignment to every allocated variable")
            model_path = out / "sat_model.dimacs"
            with model_path.open("x", encoding="ascii", newline="\n") as handle:
                handle.write("s SATISFIABLE\n")
                for begin in range(0, len(model), 4096):
                    group = model[begin:begin+4096]
                    handle.write("v " + " ".join(map(str, group)))
                    handle.write(" 0\n" if begin+4096 >= len(model) else "\n")
            solver.delete()
            solver = None
            del model
            # The reviewed checker requires a fresh verified vendor-module
            # context; the builder's modules have completed their work.
            for name in ("folded", "_seed100_synth", "_seed100_check"):
                sys.modules.pop(name, None)
            result["candidate_checks"] = 1
            checked = out / "checked"
            report = check_seed100(scope_path, vendor_dir, build_dir, model_path,
                                  case_dir / "canonical_rows.json", checked)
            require(report["status"] == "PASS_NUMERIC_CANDIDATE_KERNEL_PENDING",
                    "all reviewed native and canonical candidate gates")
            result["certificate_emissions"] = 1
            emit_seed100(scope_path, checked, out / "lean_candidate")
            result["status"] = "SAT_CANDIDATE_CHECKED_LEAN_CERTIFICATE_UNCOMPILED"
            result["kernel_gate_held"] = "All 51 exact dependency objects, interface compilation and seven generated audits remain required"
            exit_code = 0
        elif solved is False:
            result["status"] = "SOLVER_FALSE_UNCHECKED_NO_UNSAT_CONCLUSION"
            result["unsat_conclusion_claimed"] = False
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
