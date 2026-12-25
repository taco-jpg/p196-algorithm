#!/usr/bin/env python3
"""Restore the original accepted50 ZIP files; this does not install a cache."""
import argparse, hashlib, json, os, pathlib, tempfile, zipfile
def digest(data):
    return hashlib.sha256(data).hexdigest()
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--output", required=True)
    ap.add_argument("--only", choices=("accepted", "closure", "evidence"))
    args = ap.parse_args()
    base = pathlib.Path(__file__).resolve().parent
    document = json.loads((base / "ARCHIVES.json").read_text())
    assert document["schema"] == "p196-original-actions-zip-parts-v1"
    out = pathlib.Path(args.output)
    assert not out.is_symlink()
    out.mkdir(parents=True, exist_ok=True)
    out = out.resolve()
    results = []
    for row in document["archives"]:
        if args.only and row["name"] != args.only:
            continue
        name = row["name"] + ".zip"
        target = out / name
        assert not target.is_symlink()
        fd, temp_name = tempfile.mkstemp(prefix="." + name + ".", dir=out)
        h = hashlib.sha256()
        count = 0
        try:
            with os.fdopen(fd, "wb") as stream:
                for index, part in enumerate(row["parts"]):
                    assert part["index"] == index
                    rel = pathlib.PurePosixPath(part["path"])
                    assert not rel.is_absolute() and ".." not in rel.parts
                    path = base.joinpath(*rel.parts)
                    assert not path.is_symlink() and path.resolve().is_relative_to(base)
                    raw = path.read_bytes()
                    assert len(raw) == part["bytes"] and digest(raw) == part["sha256"]
                    git_blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
                    assert git_blob == part["git_blob"]
                    stream.write(raw)
                    h.update(raw)
                    count += len(raw)
                stream.flush()
                os.fsync(stream.fileno())
            assert count == row["zip_bytes"] and h.hexdigest() == row["zip_sha256"]
            with zipfile.ZipFile(temp_name) as archive:
                names = [entry.filename for entry in archive.infolist()]
                assert len(names) == row["zip_members"]
                assert len({name.casefold() for name in names}) == len(names)
                assert archive.testzip() is None
            if target.exists():
                assert target.is_file() and target.stat().st_size == count
                assert digest(target.read_bytes()) == row["zip_sha256"]
                os.unlink(temp_name)
            else:
                os.replace(temp_name, target)
            results.append({"name": row["name"], "bytes": count, "sha256": h.hexdigest(),
                            "zip_members": row["zip_members"]})
        finally:
            if os.path.exists(temp_name):
                os.unlink(temp_name)
    print(json.dumps({"status": "ORIGINAL_ZIP_BYTES_RESTORED", "archives": results,
                      "cache_installed": False, "ledger_modified": False,
                      "acceptance_inferred": False}, sort_keys=True))
if __name__ == "__main__":
    main()
