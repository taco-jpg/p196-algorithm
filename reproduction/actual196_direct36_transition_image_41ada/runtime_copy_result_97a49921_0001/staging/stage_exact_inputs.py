#!/usr/bin/env python3
"""Stage only the frozen Image assembly inputs; never import or call the subject."""
from pathlib import Path
import hashlib
import json
import os
import stat
import subprocess

ROOT = Path(__file__).resolve().parent
WORK = Path("/workspace/scratch/41adaf5a294f")
manifest = json.loads((ROOT / "staging_manifest.json").read_bytes())
rows = manifest["expected"]
assert len(rows) == 388 and len({r["path"] for r in rows}) == 388
assert not (ROOT / "staging_complete.json").exists()
needed = {(r["sha256"], r["bytes"]) for r in rows}
content = {}
origins = {}
for chunk in sorted(ROOT.glob("cached_payloads_*.json")):
    for item in json.loads(chunk.read_bytes())["contents"]:
        raw = item["raw"].encode("utf-8")
        key = (hashlib.sha256(raw).hexdigest(), len(raw))
        assert key == (item["sha256"], item["bytes"])
        if key in needed:
            if key in content:
                assert content[key] == raw
            content[key] = raw
            origins[key] = {"kind": "retained_raw_text", "path": str(chunk)}
wanted_sizes = {n for h, n in needed if (h, n) not in content}
listing = subprocess.run(["rg", "--files", str(WORK), "/tmp/p196-local-13b"],
                         check=True, capture_output=True, text=True).stdout.splitlines()
examined = 0
for name in listing:
    p = Path(name)
    if p.is_relative_to(ROOT) or p.is_symlink():
        continue
    try:
        info = p.stat()
    except FileNotFoundError:
        continue
    if not stat.S_ISREG(info.st_mode) or info.st_size not in wanted_sizes:
        continue
    raw = p.read_bytes()
    examined += 1
    key = (hashlib.sha256(raw).hexdigest(), len(raw))
    if key in needed and key not in content:
        content[key] = raw
        origins[key] = {"kind": "existing_exact_local_file", "path": str(p)}
missing = [r for r in rows if (r["sha256"], r["bytes"]) not in content]
index = {"schema": "p196-transition-image-owned-staging-input-index-v1",
    "status": "ALL_REQUIRED_BYTES_AVAILABLE" if not missing else "MISSING_BYTES_NO_SUBJECT_CALL",
    "expected_files": len(rows), "unique_contents": len(needed),
    "available_unique_contents": len(content), "local_files_examined": examined,
    "missing": missing, "compiler_calls": 0, "guard_calls": 0,
    "assembler_calls": 0, "proof_calls": 0, "network_calls": 0,
    "origins": [{"sha256": key[0], "bytes": key[1], **value}
                for key, value in sorted(origins.items())]}
index_path = ROOT / "staging_input_index_0001.json"
with index_path.open("xb") as f:
    f.write((json.dumps(index, indent=2, sort_keys=True) + "\n").encode())
if missing:
    print(json.dumps({k:v for k,v in index.items() if k != "origins"}))
    raise SystemExit(2)
observed = []
for row in rows:
    rel = Path(row["path"])
    assert not rel.is_absolute() and rel.as_posix() == row["path"]
    assert all(x not in ("", ".", "..") for x in rel.parts)
    raw = content[(row["sha256"], row["bytes"])]
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    assert blob == row["git_blob"]
    p = ROOT / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    assert p.parent.resolve().is_relative_to(ROOT)
    with p.open("xb") as f:
        f.write(raw); f.flush(); os.fsync(f.fileno())
    observed_raw = p.read_bytes()
    assert observed_raw == raw
    observed.append({"path": row["path"], "bytes": len(raw),
                     "sha256": hashlib.sha256(raw).hexdigest(), "git_blob": blob})
receipt = {"schema": "p196-transition-image-owned-source-staging-receipt-v1",
    "status": "PASS_EXACT_388_INPUTS_ZERO_SUBJECT_CALLS",
    "source_commit": manifest["commit"], "files": observed,
    "file_count": len(observed), "network_calls": 0,
    "assembler_calls": 0, "guard_calls": 0, "compiler_calls": 0,
    "checker_calls": 0, "proof_calls": 0, "native_queries": 0}
raw = (json.dumps(receipt, indent=2, sort_keys=True) + "\n").encode()
with (ROOT / "staging_complete.json").open("xb") as f:
    f.write(raw); f.flush(); os.fsync(f.fileno())
print(json.dumps({"status": receipt["status"], "file_count": len(observed),
                  "receipt_sha256": hashlib.sha256(raw).hexdigest()}))
