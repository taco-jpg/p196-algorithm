"""Check recorded hashes and public endpoint coverage. This does not execute Lean."""
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def checked_source(stem):
    archive = ROOT / (stem + ".lean.in")
    return archive if archive.is_file() else ROOT / (stem + ".lean")

def check(objects=None):
    if not __debug__:
        raise RuntimeError('Run this checker without Python optimization')
    attempts = ROOT / "evidence/attempts"
    accepted = {}
    failed = []
    for folder in sorted(attempts.iterdir()):
        if not folder.is_dir():
            continue
        if folder.name == "l04":
            assert (folder / "interrupted.log").is_file()
            continue
        data = json.loads((folder / "receipt.json").read_bytes())
        name, op = data["module"], data["op"]
        assert digest(folder / "output.log") == data["log_sha256"], folder
        if data["returncode"] != 0:
            assert digest(folder / "failed.lean.in") == data["source_sha256"], folder
            failed.append(folder.name)
            continue
        source = checked_source("Audit" + name if op == "audit" else "W20Spatial/" + name)
        assert digest(source) == data["source_sha256"], folder
        assert op not in accepted.setdefault(name, {}), folder
        accepted[name][op] = (folder, data)
    sources = {path.name.split(".")[0] for path in (ROOT / "W20Spatial").glob("*.lean*")}
    assert sources == set(accepted), sources.symmetric_difference(accepted)
    endpoints = 0
    all_axioms = set()
    for name, records in sorted(accepted.items()):
        assert set(records) == {"build", "replay", "audit"}, name
        hashes = {data["object_sha256"] for folder, data in records.values()}
        assert len(hashes) == 1 and None not in hashes, name
        if objects:
            assert digest(objects / "W20Spatial" / (name + ".olean")) in hashes, name
        text = checked_source("W20Spatial/" + name).read_text()
        assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", text), name
        names = set(re.findall(r"^theorem\s+(\w+)", text, re.M))
        audit = checked_source("Audit" + name).read_text()
        assert len(re.findall(r"^#check\b", audit, re.M)) == len(names), name
        log = (records["audit"][0] / "output.log").read_text()
        audited = set()
        for line in log.splitlines():
            match = re.fullmatch(r"'([\w.]+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", line)
            if not match:
                continue
            audited.add(match[1].split(".")[-1])
            axioms = set(match[2].split(", ")) if match[2] else set()
            assert axioms <= ALLOWED, (name, axioms)
            all_axioms.update(axioms)
        assert names == audited, (name, names.symmetric_difference(audited))
        endpoints += len(names)
        print(name, len(names), *(records[op][0].name for op in ("build", "replay", "audit")))
    print("Verified receipt sets", len(accepted), "audited public theorems", endpoints)
    print("Axiom union", sorted(all_axioms))
    print("Retained failed inputs", len(failed), *failed)
    print("Interrupted before receipt", "l04")

if __name__ == "__main__":
    import sys
    check(Path(sys.argv[1]) if len(sys.argv) > 1 else None)
