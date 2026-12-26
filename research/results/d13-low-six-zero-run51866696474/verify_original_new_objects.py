#!/usr/bin/env python3
"""One verification of the 21 originally published new objects. No proof imports."""
import base64, hashlib, json, zlib
from pathlib import Path

ROOT = Path("/dev/shm/d13-frontier-low6-original51866696474")
PLAN = ROOT / "BYTE_PLAN.json"
def digest(b): return hashlib.sha256(b).hexdigest()
def save_exclusive(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("x") as f:
        f.write(json.dumps(value, sort_keys=True, indent=2) + "\n")
def main():
    terminal = ROOT / "BYTE_TERMINAL.json"
    if terminal.exists():
        d = json.loads(terminal.read_text())
        print(json.dumps({"status": d["status"], "targets": len(d["targets"]), "read_existing": True}))
        return
    plan = json.loads(PLAN.read_text())
    assert plan["run_id"] == 51866696474 and plan["job_id"] == 160353997835
    assert plan["source_commit"] == "4d1379cbf113e1ec9998b77173be419638ede56c"
    assert plan["receipt_commit"] == "b11ff119181051645d421755c0969f90b63eb6b4"
    assert len(plan["targets"]) == 21 and plan["old_object_decodes"] == 0
    results = []
    for row in plan["targets"]:
        name, spec = row["module"], row["metadata"]
        folder = ROOT / "byte_records" / name
        done, started = folder / "TERMINAL.json", folder / "STARTED.json"
        if done.exists():
            result = json.loads(done.read_text())
            assert result["module"] == name and result["status"] == "PASS"
            assert result["object"]["sha256"] == spec["object_sha256"]
            results.append(result)
            continue
        if started.exists():
            raise RuntimeError("Prior intake is incomplete; reconcile saved bytes without redispatch: " + name)
        raw = Path(row["encoded"]["local_path"]).read_bytes()
        assert len(raw) == spec["base64_bytes"] == row["encoded"]["bytes"]
        assert digest(raw) == spec["base64_sha256"] == row["encoded"]["sha256"]
        assert 0 < spec["object_bytes"] <= 33554432
        assert 0 < spec["gzip_bytes"] <= 33554432
        save_exclusive(started, {"status":"CONSUMED_ONCE","module":name,"new_object_decodes":1,
                                 "old_object_decodes":0,"run_id":51866696474,
                                 "receipt_commit":plan["receipt_commit"],"encoded":row["encoded"]})
        compressed = base64.b64decode(b"".join(raw.splitlines()), validate=True)
        assert len(compressed) == spec["gzip_bytes"] and digest(compressed) == spec["gzip_sha256"]
        assert compressed[:3] == bytes([31,139,8]) and compressed[4:8] == bytes(4)
        compressed_path = folder / "original.olean.gz"
        with compressed_path.open("xb") as f: f.write(compressed)
        decoder = zlib.decompressobj(16 + zlib.MAX_WBITS)
        obj = decoder.decompress(compressed, spec["object_bytes"] + 1)
        assert decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail
        assert len(obj) == spec["object_bytes"] and digest(obj) == spec["object_sha256"]
        object_path = folder / "original.olean"
        with object_path.open("xb") as f: f.write(obj)
        result = {"schema":"p196.original-new-object-byte-verification.v1","status":"PASS",
                  "module":name,"source_commit":plan["source_commit"],"receipt_commit":plan["receipt_commit"],
                  "run_id":plan["run_id"],"job_id":plan["job_id"],"run_attempt":1,
                  "source":row["source"],
                  "encoded":{"blob":row["encoded"]["blob"],"sha256":digest(raw),"bytes":len(raw),"path":row["encoded"]["local_path"]},
                  "gzip":{"sha256":digest(compressed),"bytes":len(compressed),"mtime":0,"path":str(compressed_path)},
                  "object":{"sha256":digest(obj),"bytes":len(obj),"path":str(object_path)},
                  "original_publication_roundtrip_agrees":spec["roundtrip_sha256"]==digest(obj) and spec["roundtrip_bytes"]==len(obj),
                  "new_object_decodes":1,"old_object_decodes":0,"compiler_calls":0,"checker_calls":0,
                  "replay_calls":0,"query_calls":0}
        assert result["original_publication_roundtrip_agrees"]
        save_exclusive(done, result)
        results.append(result)
    result = {"schema":"p196.original-new-objects-byte-intake.v1","status":"PASS",
              "source_commit":plan["source_commit"],"receipt_commit":plan["receipt_commit"],
              "run_id":plan["run_id"],"job_id":plan["job_id"],"run_attempt":1,
              "original_master_status":"passed","selected_completed_prefix":True,
              "targets":results,"new_object_decodes":len(results),"old_object_decodes":0,
              "compiler_calls":0,"checker_calls":0,"replay_calls":0,"query_calls":0}
    save_exclusive(terminal, result)
    print(json.dumps({"status":"PASS","targets":len(results),"new_object_decodes":len(results),"old_object_decodes":0}))
if __name__ == "__main__": main()
