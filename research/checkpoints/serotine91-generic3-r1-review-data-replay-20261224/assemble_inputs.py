#!/usr/bin/env python3
"""Materialize exact text-only inputs for the unchanged independent reviewer."""
import hashlib
import json
from pathlib import Path, PurePosixPath

HERE = Path(__file__).resolve().parent

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def checked(path, expected):
    raw = path.read_bytes()
    if pin(raw) != expected:
        raise ValueError("Input identity mismatch: " + str(path))
    raw.decode("utf-8", errors="strict")
    return raw

def safe(path):
    p = PurePosixPath(path)
    if p.is_absolute() or not p.parts or "\\" in path or any(x in ("", ".", "..") for x in p.parts) or p.as_posix() != path:
        raise ValueError("Unsafe relative path")
    return path

def main():
    config = json.loads((HERE / "REPLAY_INPUTS.json").read_bytes())
    if config["schema"] != "p196-generic3-r1-independent-data-replay-v1":
        raise ValueError("Unknown replay schema")
    layout = json.loads(checked(HERE / "EXACT_REPLAY_LAYOUT.json", config["layout"]))
    checked(HERE / "ORIGINAL_REPRODUCTION.json", config["original_reproduction"])
    for path, expected in config["separate_files"].items():
        checked(HERE / safe(path), expected)
    target = HERE / "replay-inputs"
    if target.exists():
        raise ValueError("Replay input directory already exists")
    target.mkdir()
    copied = {}
    for path, expected in config["root_files"].items():
        raw = checked(HERE / "raw-inputs" / safe(path), expected)
        destination = target / safe(path)
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(raw)
        copied[path] = pin(checked(destination, expected))
    for item in config["assemblies"]:
        chunks = [checked(HERE / safe(part["path"]), part["pin"]) for part in item["parts"]]
        raw = b"".join(chunks)
        if pin(raw) != item["pin"]:
            raise ValueError("Assembled proposal identity mismatch")
        raw.decode("utf-8", errors="strict")
        path = safe(item["path"])
        destination = target / path
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(raw)
        copied[path] = pin(checked(destination, item["pin"]))
    expected = {path: row["pin"] for path, row in layout["root_files"].items()}
    if copied != expected or len(copied) != 12:
        raise ValueError("Exact replay input membership mismatch")
    print(json.dumps({"status": "EXACT_TEXT_INPUTS_READY", "files": len(copied),
                      "checker": config["checker"], "expected_report": config["expected_report"],
                      "native": 0, "old_binary_reads": 0, "provider_original_acquisitions": 0}))

if __name__ == "__main__":
    main()
