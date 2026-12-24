#!/usr/bin/env python3
"""Losslessly preserve a completed or partially completed native proof batch.

This is an evidence packager only. It invokes no compiler, checker or query.
Only targets with all three accepted stages enter verified_modules.
"""
from pathlib import Path
import base64
import hashlib
import json
import sys
import types
import zlib

US = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"


def digest(body):
    return hashlib.sha256(body).hexdigest()


def main():
    assert __debug__ and len(sys.argv) == 4
    controls, out, destination = map(lambda x: Path(x).resolve(), sys.argv[1:])
    assert not destination.exists()
    snapshots = {}
    def read(path):
        path = Path(path).resolve()
        if path not in snapshots:
            snapshots[path] = path.read_bytes()
        return snapshots[path]
    utility = controls / "utility.py"
    utility_bytes = read(utility)
    assert digest(utility_bytes) == US
    util = types.ModuleType("increment_unchanged_utility")
    util.__file__ = str(utility)
    exec(compile(utility_bytes, str(utility), "exec"), util.__dict__)
    raw_master = read(out / "strict-object-verification.json")
    master = json.loads(raw_master)
    assert master["status"] in ("passed", "failed", "pending_symbolic_strict_gate_running")
    live_snapshot = master["status"] == "pending_symbolic_strict_gate_running"
    plan_raw = read(out / "native_plan.json")
    plan = json.loads(plan_raw)
    assert digest(plan_raw) == master["source_plan_sha256"]
    assert plan_raw == read(controls / "native_plan.json")
    assert digest(read(controls / "native_gate.py")) == plan["controller_sha256"]
    completed = master["completed_targets"]
    assert completed == plan["target_order"][:len(completed)]
    verified = []
    previous = {}
    for index, name in enumerate(completed):
        binding, target = plan["targets"][name], master["targets"][name]
        assert target["status"] == "passed" and target["stage"] == "complete"
        assert target["module"] == name and target["endpoints"] == binding["endpoints"]
        assert target["completed_predecessors"] == completed[:index]
        assert target["predecessor_objects"] == previous
        for flag in ("source_unchanged", "object_unchanged", "object_unchanged_after_replay",
                     "strict_object_and_replayed_object_identical"):
            assert target[flag] is True
        assert json.loads(read(out / ("target-" + str(index) + ".json"))) == target
        source = out / "payload" / binding["source"]
        obj = out / "payload" / binding["object"]
        assert digest(read(source)) == binding["source_sha256"] == target["source_sha256"]
        assert digest(read(obj)) == target["object_sha256"]
        for key, prefix in (("build", "strict-build-"),
                            ("replay", "official-same-object-replay-"),
                            ("endpoint_audit", "audit-imported-endpoints-")):
            stage = target[key]
            stem = prefix + str(index)
            assert stage["name"] == stem
            assert stage["status"] == "passed" and stage["exit_code"] == 0
            assert stage["wall_timeout"] is False
            assert stage["cpu_limit_seconds"] == 1200 and stage["wall_limit_seconds"] == 1210
            assert stage["address_space_limit_bytes"] == 8 * 1024**3
            assert stage["LEAN_NUM_THREADS"] == "1" and len(stage["cpu_affinity"]) == 1
            assert json.loads(read(out / (stem + ".json"))) == stage
            log = read(out / (stem + ".log"))
            assert digest(log) == stage["log_sha256"]
            if key != "replay":
                axioms = util.audit_axioms(log.decode(), binding["endpoints"])
                assert axioms == target["axioms"] == target["build_axioms"]
        audit = ("import " + name + "\n" +
                 "".join("#print axioms " + e + "\n" for e in binding["endpoints"])).encode()
        assert read(out / ("AuditTarget" + str(index) + ".lean")) == audit
        assert digest(audit) == target["audit_source_sha256"]
        verified.append({"module": name, "source_sha256": target["source_sha256"],
                         "object_sha256": target["object_sha256"],
                         "receipt_sha256": digest(read(out / ("target-" + str(index) + ".json"))),
                         "endpoints": target["endpoints"], "axioms": target["axioms"],
                         "classification": ("new_mathematical_result" if name in plan["new_math_targets"]
                                            else "existing_source_restoration")})
        previous[name] = target["object_sha256"]
    files = {}
    def include(label, path):
        body = read(path)
        compressed = base64.b64encode(zlib.compress(body, 9)).decode()
        assert zlib.decompress(base64.b64decode(compressed)) == body
        assert label not in files
        files[label] = {"bytes": len(body), "sha256": digest(body),
                        "encoding": "zlib-base64", "body": compressed}
    for path in sorted(controls.rglob("*")):
        if path.is_file() and "__pycache__" not in path.parts and path.suffix != ".pyc":
            include("controls/" + path.relative_to(controls).as_posix(), path)
    for path in sorted(out.rglob("*")):
        if not path.is_file():
            continue
        rel = path.relative_to(out).as_posix()
        if live_snapshot:
            allowed = {"strict-object-verification.json", "native_plan.json"}
            for index, name in enumerate(completed):
                allowed.update({"target-" + str(index) + ".json", "AuditTarget" + str(index) + ".lean"})
                for stem in ("strict-build-", "official-same-object-replay-", "audit-imported-endpoints-"):
                    allowed.update({stem + str(index) + ".json", stem + str(index) + ".log"})
                allowed.update("payload/" + plan["targets"][name][key] for key in ("source", "object"))
            if rel not in allowed and not rel.startswith("evidence/"):
                continue
        if rel.startswith("payload/"):
            wanted = {"payload/" + b[k] for b in plan["targets"].values() for k in ("source", "object")}
            if rel not in wanted:
                continue
        include("output/" + rel, path)
    value = {"schema": "p196.native.symbolic.strict_increment.v2", "batch_status": master["status"],
             "snapshot_scope": "completed_prefix_of_running_batch" if live_snapshot else "terminal_batch",
             "remaining_targets": plan["target_order"][len(completed):],
             "p196_status": "UNDECIDED", "query_executions": 0,
             "source_plan_sha256": digest(plan_raw), "master_receipt_sha256": digest(raw_master),
             "verified_modules": verified, "completed_targets": completed,
             "blocked_targets": master.get("blocked_targets", []),
             "nonpassed_targets": {n: r for n, r in master["targets"].items() if r["status"] != "passed"},
             "accepted_input_artifact": plan["artifact"],
             "accepted_input_pairs": 200, "existing_proof_rebuilds": 0,
             "files": files, "packager_sha256": digest(read(Path(__file__)))}
    destination.write_text(json.dumps(value, indent=2) + "\n")
    print(json.dumps({"path": str(destination), "sha256": digest(destination.read_bytes()),
                      "bytes": destination.stat().st_size, "verified_modules": len(verified),
                      "batch_status": master["status"]}))


if __name__ == "__main__":
    main()
