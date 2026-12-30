import base64
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent

def pin(raw):
    return {"git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}

def main():
    name = sys.argv[1]
    if name not in {"Terminal29N12BadPhase36Support"} | {"Terminal29N12BadStep" + str(s) for s in range(29, 36)}:
        raise RuntimeError("Unowned module")
    records = [p for p in ROOT.glob(name + ".attempt-*.run.json")
               if json.loads(p.read_bytes()).get("exit_code") == 0]
    if len(records) != 1:
        raise RuntimeError("Require exactly one recorded successful original invocation")
    record_path = records[0]
    record_raw = record_path.read_bytes()
    record = json.loads(record_raw)
    stem = record_path.name.removesuffix(".run.json")
    files = {stem + "." + suffix: (ROOT / (stem + "." + suffix)).read_text()
             for suffix in ("run.json", "started.json", "stdout", "stderr", "source.lean")}
    raw = Path(record["object_path"]).read_bytes()
    if pin(raw) != record["object"]:
        raise RuntimeError("Original output differs from its completed record")
    envelope = {"schema": "p196-original-lean-object-base64-v1", "module": record["module"],
                "object": record["object"], "encoding": "base64", "content": base64.b64encode(raw).decode(),
                "source": record["source_before"], "original_run_record": pin(record_raw),
                "official_acceptance": False, "ledger_adoption": False}
    envelope_raw = (json.dumps(envelope, sort_keys=True, indent=2) + "\n").encode()
    path = ROOT / (name + ".OBJECT_BASE64.json")
    if path.exists() and path.read_bytes() != envelope_raw:
        raise RuntimeError("A previous envelope is preserved; refusing replacement")
    if not path.exists():
        path.write_bytes(envelope_raw)
    files[path.name] = envelope_raw.decode()
    print(json.dumps(files))

if __name__ == "__main__":
    main()
