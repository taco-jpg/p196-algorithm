"""Restore the closed failed setup diagnostic without extraction or execution."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import zipfile
import io

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output", type=Path, required=True)
    a = p.parse_args()
    here = Path(__file__).resolve().parent
    manifest = json.loads((here / "INTEGRITY.json").read_text())
    raw = base64.b64decode((here / "evidence.zip.b64").read_bytes(), validate=True)
    if identity(raw) != manifest["archive"]:
        raise ValueError("Whole original archive identity")
    expected = {r["path"]: r["identity"] for r in manifest["members"]}
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        if len(z.infolist()) != len(expected) or set(z.namelist()) != set(expected):
            raise ValueError("Complete original member domain")
        for name, wanted in expected.items():
            if identity(z.read(name)) != wanted:
                raise ValueError("Complete original member identity: " + name)
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL
    if hasattr(os, "O_NOFOLLOW"):
        flags |= os.O_NOFOLLOW
    fd = os.open(a.output, flags, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(raw)
    if identity(a.output.read_bytes()) != manifest["archive"]:
        raise ValueError("Actual restored archive readback")
    print(json.dumps({"status": "RESTORED_CLOSED_DIAGNOSTIC_ONLY", "archive": identity(raw),
                      "members": len(expected), "new_original_requests": 0,
                      "native_acceptance": False}, sort_keys=True))

if __name__ == "__main__":
    main()
