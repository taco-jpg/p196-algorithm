#!/usr/bin/env python3
"""Byte-exact accepted-intake transport; never invokes an intake or proof tool."""
from pathlib import Path, PurePosixPath
import argparse, hashlib, json, os, shutil, stat, time, zipfile

SCHEMA = "e8-exact-intake-content-transport-v1"
B = 1048576
STAMP = (1980, 1, 1, 0, 0, 0)

def sha(p):
    h = hashlib.sha256()
    with Path(p).open("rb") as f:
        for b in iter(lambda: f.read(B), b""): h.update(b)
    return h.hexdigest()

def encoded(x):
    return (json.dumps(x, sort_keys=True, separators=(",", ":")) + "\n").encode()

def record(p, x):
    with p.open("xb") as f: f.write(encoded(x))

def rel(name):
    assert isinstance(name, str) and name and "\x00" not in name and "\\" not in name
    p = PurePosixPath(name)
    assert p.as_posix() == name and not p.is_absolute()
    assert all(x not in ("", ".", "..", ".git") for x in p.parts)
    return p

def tree(root):
    assert root.is_dir() and not root.is_symlink()
    files, dirs = {}, {}
    for base, ds, fs in os.walk(root, followlinks=False):
        ds.sort(); fs.sort()
        for name in ds:
            p = Path(base) / name; s = p.lstat()
            assert stat.S_ISDIR(s.st_mode) and not p.is_symlink()
            n = p.relative_to(root).as_posix(); rel(n); dirs[n] = stat.S_IMODE(s.st_mode)
        for name in fs:
            p = Path(base) / name; s = p.lstat()
            assert stat.S_ISREG(s.st_mode) and not p.is_symlink()
            n = p.relative_to(root).as_posix(); rel(n)
            files[n] = {"bytes": s.st_size, "sha256": sha(p), "mode": stat.S_IMODE(s.st_mode)}
    return files, dirs

def validate(m):
    assert set(m) == {"schema", "accepted_pairs", "root_mode", "files", "directories", "objects", "input_pins", "inventory_sha256"}
    assert m["schema"] == SCHEMA and m["accepted_pairs"] == 243 and m["files"]
    assert type(m["root_mode"]) is int and 0 <= m["root_mode"] <= 0o777
    for n, mode in m["directories"].items():
        rel(n); assert type(mode) is int and 0 <= mode <= 0o777
    used = {}
    for n, b in m["files"].items():
        p = rel(n); assert n not in m["directories"]
        assert set(b) == {"bytes", "sha256", "mode"}
        assert type(b["bytes"]) is int and b["bytes"] >= 0
        assert type(b["mode"]) is int and 0 <= b["mode"] <= 0o777
        h = b["sha256"]; assert len(h) == 64 and all(c in "0123456789abcdef" for c in h)
        if h in used: assert used[h] == b["bytes"]
        used[h] = b["bytes"]
        for parent in p.parents:
            if parent.as_posix() != ".": assert parent.as_posix() in m["directories"]
    assert used == m["objects"]
    assert set(m["input_pins"]) == {"source_pins.json", "modules.json", "intake_receipt.json"}
    assert all(m["files"][p] == b for p, b in m["input_pins"].items())

def obj(h): return "objects/" + h[:2] + "/" + h

def inspect(z, wanted):
    names = z.namelist(); assert len(names) == len(set(names))
    raw = z.read("MANIFEST.json"); assert hashlib.sha256(raw).hexdigest() == wanted
    m = json.loads(raw); validate(m)
    assert set(names) == {"MANIFEST.json"} | {obj(h) for h in m["objects"]}
    for i in z.infolist():
        rel(i.filename)
        assert not i.is_dir() and not i.flag_bits & 1
        assert stat.S_IFMT(i.external_attr >> 16) == stat.S_IFREG
    for h, n in m["objects"].items(): assert z.getinfo(obj(h)).file_size == n
    return m

def stream_check(source, size, wanted, output=None):
    h = hashlib.sha256(); n = 0
    for block in iter(lambda: source.read(B), b""):
        n += len(block); assert n <= size; h.update(block)
        if output is not None: output.write(block)
    assert n == size and h.hexdigest() == wanted

def pack(a):
    source = Path(a.input).resolve(); ip = Path(a.inventory).resolve()
    assert sha(ip) == a.inventory_sha256
    inv = json.loads(ip.read_text())
    assert inv["schema"] == "e8-exact-intake-content-inventory-v1" and inv["reused_pairs"] == 243
    assert Path(inv["input_root"]).resolve() == source
    files, dirs = tree(source); assert files == inv["files"] and dirs == inv["directories"]
    assert stat.S_IMODE(source.stat().st_mode) == inv["input_root_mode"]
    assert len(json.loads((source / "modules.json").read_text())) == 243
    first = {}
    for p, b in sorted(files.items()): first.setdefault(b["sha256"], p)
    m = {"schema": SCHEMA, "accepted_pairs": 243, "root_mode": inv["input_root_mode"],
         "files": files, "directories": dirs, "objects": {h: files[p]["bytes"] for h, p in first.items()},
         "input_pins": inv["input_pins"], "inventory_sha256": a.inventory_sha256}
    validate(m); raw = encoded(m); mh = hashlib.sha256(raw).hexdigest()
    out = Path(a.output).absolute(); assert out == out.resolve()
    assert not os.path.lexists(out)
    assert not out.is_relative_to(source) and not source.is_relative_to(out)
    out.mkdir(parents=True)
    record(out / "started.json", {"status": "PACK_STARTED", "inventory_sha256": a.inventory_sha256})
    started = time.monotonic()
    try:
        archive = out / "intake243_content.zip"
        with zipfile.ZipFile(archive, "x", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
            for name, h in [("MANIFEST.json", None)] + [(obj(h), h) for h in sorted(first)]:
                info = zipfile.ZipInfo(name, STAMP); info.create_system = 3
                info.external_attr = (stat.S_IFREG | 0o644) << 16
                info.compress_type = zipfile.ZIP_DEFLATED; info._compresslevel = 9
                with z.open(info, "w", force_zip64=True) as target:
                    if h is None: target.write(raw)
                    else:
                        with (source / first[h]).open("rb") as stream:
                            stream_check(stream, m["objects"][h], h, target)
        with zipfile.ZipFile(archive) as z:
            assert inspect(z, mh) == m
            for h, n in m["objects"].items():
                with z.open(obj(h)) as stream: stream_check(stream, n, h)
        assert tree(source) == (files, dirs)
        assert stat.S_IMODE(source.stat().st_mode) == inv["input_root_mode"]
        (out / "MANIFEST.json").write_bytes(raw)
        result = {"status": "EXACT_CONTENT_TRANSPORT_PACK_PASS", "archive": archive.name,
                  "archive_sha256": sha(archive), "archive_bytes": archive.stat().st_size,
                  "manifest_sha256": mh, "manifest_bytes": len(raw), "files": len(files),
                  "directories": len(dirs), "unique_objects": len(first),
                  "restored_file_bytes": sum(b["bytes"] for b in files.values()),
                  "unique_content_bytes": sum(m["objects"].values()), "accepted_pairs": 243,
                  "input_pins": m["input_pins"], "producer_sha256": sha(Path(__file__)),
                  "source_unchanged": True, "proof_or_intake_invocations": 0,
                  "seconds": time.monotonic() - started}
        record(out / "receipt.json", result); print(json.dumps(result, sort_keys=True))
    except BaseException as e:
        record(out / "failure.json", {"status": "FAILED_NOT_ACCEPTED", "error": repr(e)}); raise

def restore(a):
    archive = Path(a.archive).resolve()
    assert archive.stat().st_size == a.archive_bytes and sha(archive) == a.archive_sha256
    out = Path(a.output).absolute(); assert out == out.resolve()
    assert not os.path.lexists(out); out.mkdir(parents=True)
    started = time.monotonic()
    try:
        with zipfile.ZipFile(archive) as z:
            m = inspect(z, a.manifest_sha256)
            payload = out / "intake"; payload.mkdir()
            for n in sorted(m["directories"], key=lambda s: (s.count("/"), s)):
                (payload / n).mkdir()
            for n, b in sorted(m["files"].items()):
                p = payload / n
                with z.open(obj(b["sha256"])) as source, p.open("xb") as target:
                    stream_check(source, b["bytes"], b["sha256"], target)
                p.chmod(b["mode"])
            for n in sorted(m["directories"], key=lambda s: (-s.count("/"), s)):
                (payload / n).chmod(m["directories"][n])
            payload.chmod(m["root_mode"])
        assert tree(payload) == (m["files"], m["directories"])
        assert len(json.loads((payload / "modules.json").read_text())) == 243
        result = {"status": "EXACT_CONTENT_TRANSPORT_RESTORE_PASS", "payload": "intake",
                  "archive_sha256": a.archive_sha256, "manifest_sha256": a.manifest_sha256,
                  "files": len(m["files"]), "directories": len(m["directories"]),
                  "input_pins": m["input_pins"], "accepted_pairs": 243,
                  "original_receipts_rewritten": False, "proof_or_intake_invocations": 0,
                  "producer_sha256": sha(Path(__file__)), "seconds": time.monotonic() - started}
        record(out / "RESTORATION_ACTION.json", result); print(json.dumps(result, sort_keys=True))
    except BaseException as e:
        record(out / "RESTORATION_FAILURE.json", {"status": "FAILED_NOT_ACCEPTED", "error": repr(e)}); raise

def main():
    if not __debug__: raise RuntimeError("Python optimization is not allowed")
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    a = sub.add_parser("pack")
    for n in ("input", "inventory", "inventory-sha256", "output"): a.add_argument("--" + n, required=True)
    b = sub.add_parser("restore")
    for n in ("archive", "archive-sha256", "manifest-sha256", "output"): b.add_argument("--" + n, required=True)
    b.add_argument("--archive-bytes", required=True, type=int)
    args = parser.parse_args(); (pack if args.command == "pack" else restore)(args)

if __name__ == "__main__": main()
