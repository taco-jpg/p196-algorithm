"""Restore only the verified stationarity modules. Retain the original shared imports."""
from pathlib import Path
from base64 import b64decode
import hashlib, json, lzma, sys

def sha(data):
    return hashlib.sha256(data).hexdigest()

home = Path(__file__).resolve().parent
out = Path(sys.argv[1])
for folder in sorted((home / "evidence").glob("*/*/run.json")):
    run = json.loads(folder.read_text())
    if run.get("status") != "PASS":
        continue
    name = run["module"]
    source = (folder.parent / (name + ".lean.txt")).read_bytes()
    obj = lzma.decompress(b64decode((home / "objects" / (name + ".olean.xz.b64")).read_bytes()))
    assert sha(source) == run["source_sha256"] and sha(obj) == run["object_sha256"]
    assert [a["stage"] for a in run["actions"]] == ["compile", "replay", "audit"]
    for stage in run["actions"]:
        assert stage["exit"] == 0 and stage["object_sha256"] == sha(obj)
        assert sha((folder.parent / (stage["stage"] + ".log")).read_bytes()) == stage["log_sha256"]
    for path, data in ((out / "src" / (name + ".lean"), source),
                       (out / "lib" / (name + ".olean"), obj)):
        path.parent.mkdir(parents=True, exist_ok=True)
        if path.exists():
            assert path.read_bytes() == data
        else:
            with path.open("xb") as f:
                f.write(data)
    print(name, sha(source), sha(obj))
