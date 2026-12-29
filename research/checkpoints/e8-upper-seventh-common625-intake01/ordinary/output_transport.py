#!/usr/bin/env python3
"""Exact successor intake transport from the frozen243 CAS plus absent content.
No intake, compiler, checker, predicate, graph or archived program is invoked.
"""
from pathlib import Path
import argparse, hashlib, importlib.util, json, os, stat, sys, time, zipfile
sys.dont_write_bytecode = True

SCHEMA = "e8-exact-intake-delta-content-transport-v1"
INVENTORY_SCHEMA = "e8-exact-successor-intake-content-inventory-v1"
BASE = {
    "bytes": 50903004,
    "sha256": "d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3",
    "manifest_sha256": "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2",
}
BASE_HELPER_SHA = "fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8"
INTAKE_STATUS = "EXACT_UPPER_SEVENTH_COMMON627_FIXED_SIBLINGS_RESTORED_NO_PROOF_EXECUTION"
INTAKE_PATH = "research/ci/e8_upper_seventh_common625_intake01_v1/intake_upper_seventh_common625_v1.py"
INTAKE_SHA = "483bc68742f1555d24b2a9cca474e5dde957b99ce64d112466e4c03502eff1c7"
PIN_KEYS = {
    "source_pins.json": "source_plan_sha256",
    "intake_receipt.json": "intake_receipt_sha256",
    "modules.json": "modules_sha256",
}
B = 1048576
STAMP = (1980, 1, 1, 0, 0, 0)

def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(B), b""):
            h.update(block)
    return h.hexdigest()

def digest(value):
    assert isinstance(value, str) and len(value) == 64
    assert all(c in "0123456789abcdef" for c in value)
    return value

def unique(pairs):
    result = {}
    for k, v in pairs:
        assert k not in result, ("Duplicate JSON key", k)
        result[k] = v
    return result

def reject(value):
    raise ValueError("Nonfinite JSON constant: " + value)

def parse(raw):
    return json.loads(raw, object_pairs_hook=unique, parse_constant=reject)

def encoded(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()

def record(path, value):
    with Path(path).open("xb") as stream:
        stream.write(encoded(value))

def regular(path):
    p = Path(path).absolute()
    assert p == p.resolve() and not p.is_symlink()
    assert stat.S_ISREG(p.lstat().st_mode)
    return p

def fresh(path, excluded):
    p = Path(path).absolute()
    assert p == p.resolve() and not os.path.lexists(p)
    for source in excluded:
        assert not p.is_relative_to(source) and not source.is_relative_to(p)
    p.mkdir(parents=True)
    return p

def contract(a):
    c = {
        "pairs": a.accepted_pairs,
        "source_plan_sha256": digest(a.source_plan_sha256),
        "intake_receipt_sha256": digest(a.intake_receipt_sha256),
        "modules_sha256": digest(a.modules_sha256),
    }
    assert type(c["pairs"]) is int and c["pairs"] >= 243
    return c

def original_input(root, c):
    for name, key in PIN_KEYS.items():
        assert sha(regular(root / name)) == c[key]
    source_plan = parse((root / "source_pins.json").read_bytes())
    receipt = parse((root / "intake_receipt.json").read_bytes())
    modules = parse((root / "modules.json").read_bytes())
    assert isinstance(source_plan, dict) and isinstance(modules, dict)
    assert source_plan["intake_path"] == INTAKE_PATH
    assert source_plan["intake_sha256"] == INTAKE_SHA
    assert len(modules) == c["pairs"] == receipt["pairs"]
    assert receipt["status"] == INTAKE_STATUS
    assert receipt["source_plan_sha256"] == c["source_plan_sha256"]
    assert receipt["modules_sha256"] == c["modules_sha256"]
    assert receipt["compilers_invoked"] == receipt["checkers_invoked"] == receipt["graph_queries_invoked"] == 0

def base_context(a):
    if not __debug__: raise RuntimeError("Python optimization is not permitted")
    assert {
        "bytes": a.base_archive_bytes,
        "sha256": a.base_archive_sha256,
        "manifest_sha256": a.base_manifest_sha256,
    } == BASE
    helper = regular(a.base_helper)
    assert a.base_helper_sha256 == BASE_HELPER_SHA and sha(helper) == BASE_HELPER_SHA
    spec = importlib.util.spec_from_file_location("unchanged_intake_content_v2", helper)
    old = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(old)
    archive = regular(a.base_archive)
    assert archive.stat().st_size == BASE["bytes"] and sha(archive) == BASE["sha256"]
    with zipfile.ZipFile(archive) as z:
        m = old.inspect(z, BASE["manifest_sha256"])
    assert m["accepted_pairs"] == 243
    return old, archive, m

def validate(m, base, c, old):
    assert set(m) == {"schema", "base_archive", "accepted_pairs", "root_mode", "files",
        "directories", "objects", "delta_objects", "input_pins", "inventory_sha256"}
    assert m["schema"] == SCHEMA and m["base_archive"] == BASE
    assert type(m["accepted_pairs"]) is int and m["accepted_pairs"] == c["pairs"]
    assert isinstance(m["files"], dict) and m["files"]
    assert isinstance(m["directories"], dict) and isinstance(m["objects"], dict)
    assert isinstance(m["delta_objects"], dict)
    assert type(m["root_mode"]) is int and 0 <= m["root_mode"] <= 0o777
    digest(m["inventory_sha256"])
    for n, mode in m["directories"].items():
        p = old.rel(n); assert n not in m["files"]
        assert type(mode) is int and 0 <= mode <= 0o777
        for parent in p.parents:
            if parent.as_posix() != ".": assert parent.as_posix() in m["directories"]
    used = {}
    for n, b in m["files"].items():
        p = old.rel(n); assert n not in m["directories"]
        assert set(b) == {"bytes", "sha256", "mode"}
        assert type(b["bytes"]) is int and b["bytes"] >= 0
        assert type(b["mode"]) is int and 0 <= b["mode"] <= 0o777
        h = digest(b["sha256"])
        if h in used: assert used[h] == b["bytes"]
        used[h] = b["bytes"]
        for parent in p.parents:
            if parent.as_posix() != ".": assert parent.as_posix() in m["directories"]
    assert used == m["objects"]
    for h, size in used.items():
        if h in base["objects"]: assert size == base["objects"][h]
    assert m["delta_objects"] == {h:s for h,s in used.items() if h not in base["objects"]}
    assert set(m["input_pins"]) == set(PIN_KEYS)
    for n, key in PIN_KEYS.items():
        assert m["input_pins"][n] == m["files"][n] and m["files"][n]["sha256"] == c[key]

def inspect_delta(z, wanted, base, c, old):
    names = z.namelist(); assert len(names) == len(set(names))
    raw = z.read("MANIFEST.json")
    assert hashlib.sha256(raw).hexdigest() == digest(wanted)
    m = parse(raw); validate(m, base, c, old)
    assert set(names) == {"MANIFEST.json"} | {old.obj(h) for h in m["delta_objects"]}
    for info in z.infolist():
        old.rel(info.filename)
        assert not info.is_dir() and not info.flag_bits & 1
        assert stat.S_IFMT(info.external_attr >> 16) == stat.S_IFREG
    for h, size in m["delta_objects"].items():
        assert z.getinfo(old.obj(h)).file_size == size
    return m

def pack(a):
    old, archive, base = base_context(a)
    c = contract(a)
    source = Path(a.input).absolute()
    assert source == source.resolve() and source.is_dir() and not source.is_symlink()
    original_input(source, c)
    files, directories = old.tree(source)
    mode = stat.S_IMODE(source.stat().st_mode)
    inv = {"schema": INVENTORY_SCHEMA, "input_root": str(source),
        "input_root_mode": mode, "accepted_input": c, "files": files,
        "directories": directories, "input_pins": {n:files[n] for n in PIN_KEYS},
        "source_receipt_bytes_preserved": True, "base_archive": BASE}
    invraw = encoded(inv); invhash = hashlib.sha256(invraw).hexdigest()
    first = {}
    for n, b in sorted(files.items()): first.setdefault(b["sha256"], n)
    objects = {h:files[n]["bytes"] for h,n in first.items()}
    m = {"schema": SCHEMA, "base_archive": BASE, "accepted_pairs": c["pairs"],
        "root_mode": mode, "files": files, "directories": directories,
        "objects": objects,
        "delta_objects": {h:s for h,s in objects.items() if h not in base["objects"]},
        "input_pins": inv["input_pins"], "inventory_sha256": invhash}
    validate(m, base, c, old)
    raw = encoded(m); mh = hashlib.sha256(raw).hexdigest()
    out = fresh(a.output, [source, archive, regular(a.base_helper)])
    started = time.monotonic()
    record(out / "PACK_STARTED.json", {"status":"STARTED", "base_archive":BASE,
        "input_contract":c, "inventory_sha256":invhash, "manifest_sha256":mh})
    try:
        (out / "INVENTORY.json").write_bytes(invraw)
        delta = out / "intake_delta_content.zip"
        with zipfile.ZipFile(delta, "x", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
            entries = [("MANIFEST.json",None)] + [(old.obj(h),h) for h in sorted(m["delta_objects"])]
            for name,h in entries:
                info = zipfile.ZipInfo(name, STAMP); info.create_system = 3
                info.external_attr = (stat.S_IFREG | 0o644) << 16
                info.compress_type = zipfile.ZIP_DEFLATED; info._compresslevel = 9
                with z.open(info, "w", force_zip64=True) as target:
                    if h is None: target.write(raw)
                    else:
                        with regular(source / first[h]).open("rb") as stream:
                            old.stream_check(stream, m["delta_objects"][h], h, target)
        with zipfile.ZipFile(delta) as z:
            assert inspect_delta(z, mh, base, c, old) == m
            for h,size in m["delta_objects"].items():
                with z.open(old.obj(h)) as stream: old.stream_check(stream, size, h)
        assert old.tree(source) == (files, directories)
        assert stat.S_IMODE(source.stat().st_mode) == mode
        original_input(source, c)
        assert archive.stat().st_size == BASE["bytes"] and sha(archive) == BASE["sha256"]
        assert sha(regular(a.base_helper)) == BASE_HELPER_SHA
        (out / "MANIFEST.json").write_bytes(raw)

        result = {"status":"EXACT_DELTA_CONTENT_TRANSPORT_PACK_PASS", "base_archive":BASE,
            "delta_archive":delta.name, "delta_archive_bytes":delta.stat().st_size,
            "delta_archive_sha256":sha(delta), "delta_manifest_bytes":len(raw),
            "delta_manifest_sha256":mh, "inventory_sha256":invhash, "accepted_input":c,
            "files":len(files), "directories":len(directories), "unique_objects":len(objects),
            "delta_objects":len(m["delta_objects"]),
            "reused_base_objects":len(objects)-len(m["delta_objects"]),
            "restored_file_bytes":sum(b["bytes"] for b in files.values()),
            "delta_content_bytes":sum(m["delta_objects"].values()),
            "original_source_unchanged":True, "original_receipts_rewritten":False,
            "base_archive_modified":False, "proof_or_intake_invocations":0,
            "producer_sha256":sha(Path(__file__)), "seconds":time.monotonic()-started}
        record(out / "PACK_RECEIPT.json", result)
        print(json.dumps(result, sort_keys=True))
    except BaseException as error:
        record(out / "PACK_FAILURE.json", {"status":"FAILED_NOT_ACCEPTED","error":repr(error)})
        raise

def restore(a):
    old, archive, base = base_context(a)
    c = contract(a)
    delta = regular(a.delta_archive)
    assert type(a.delta_archive_bytes) is int and a.delta_archive_bytes > 0
    assert delta.stat().st_size == a.delta_archive_bytes
    assert sha(delta) == digest(a.delta_archive_sha256)
    with zipfile.ZipFile(delta) as z:
        m = inspect_delta(z, a.delta_manifest_sha256, base, c, old)
    out = fresh(a.output, [archive, delta, regular(a.base_helper)])
    started = time.monotonic()
    record(out / "RESTORATION_STARTED.json", {"status":"STARTED",
        "base_archive":BASE, "delta_archive_sha256":a.delta_archive_sha256,
        "delta_manifest_sha256":a.delta_manifest_sha256, "accepted_input":c})
    try:
        with zipfile.ZipFile(archive) as bz, zipfile.ZipFile(delta) as dz:
            assert old.inspect(bz, BASE["manifest_sha256"]) == base
            assert inspect_delta(dz, a.delta_manifest_sha256, base, c, old) == m
            payload = out / "intake"; payload.mkdir()
            for n in sorted(m["directories"], key=lambda s:(s.count("/"),s)):
                (payload / n).mkdir()
            for n,b in sorted(m["files"].items()):
                h = b["sha256"]
                selected = bz if h in base["objects"] else dz
                assert h in base["objects"] or h in m["delta_objects"]
                p = payload / n
                with selected.open(old.obj(h)) as stream, p.open("xb") as target:
                    old.stream_check(stream, b["bytes"], h, target)
                p.chmod(b["mode"])
            for n in sorted(m["directories"], key=lambda s:(-s.count("/"),s)):
                (payload / n).chmod(m["directories"][n])
            payload.chmod(m["root_mode"])
        assert old.tree(payload) == (m["files"],m["directories"])
        assert stat.S_IMODE(payload.stat().st_mode) == m["root_mode"]
        original_input(payload,c)
        assert archive.stat().st_size == BASE["bytes"] and sha(archive) == BASE["sha256"]
        assert delta.stat().st_size == a.delta_archive_bytes and sha(delta) == a.delta_archive_sha256
        assert sha(regular(a.base_helper)) == BASE_HELPER_SHA

        result = {"status":"EXACT_DELTA_CONTENT_TRANSPORT_RESTORE_PASS",
            "payload":"intake", "base_archive":BASE,
            "delta_archive_bytes":a.delta_archive_bytes,
            "delta_archive_sha256":a.delta_archive_sha256,
            "delta_manifest_sha256":a.delta_manifest_sha256,
            "files":len(m["files"]), "directories":len(m["directories"]),
            "input_pins":m["input_pins"], "accepted_input":c,
            "delta_objects":len(m["delta_objects"]),
            "reused_base_objects":len(m["objects"])-len(m["delta_objects"]),
            "original_receipts_rewritten":False, "original_intake_main_invoked":False,
            "proof_or_intake_invocations":0, "base_archive_modified":False,
            "producer_sha256":sha(Path(__file__)), "seconds":time.monotonic()-started}
        record(out / "RESTORATION_ACTION.json", result)
        print(json.dumps(result, sort_keys=True))
    except BaseException as error:
        record(out / "RESTORATION_FAILURE.json", {"status":"FAILED_NOT_ACCEPTED","error":repr(error)})
        raise

def main():
    if not __debug__: raise RuntimeError("Python optimization is not permitted")
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    commands = [sub.add_parser("pack"), sub.add_parser("restore")]
    for p in commands:
        for name in ("base-archive","base-archive-sha256","base-manifest-sha256",
                     "base-helper","base-helper-sha256","source-plan-sha256",
                     "intake-receipt-sha256","modules-sha256","output"):
            p.add_argument("--"+name, required=True)
        p.add_argument("--base-archive-bytes", required=True, type=int)
        p.add_argument("--accepted-pairs", required=True, type=int)
    commands[0].add_argument("--input", required=True)
    for name in ("delta-archive","delta-archive-sha256","delta-manifest-sha256"):
        commands[1].add_argument("--"+name, required=True)
    commands[1].add_argument("--delta-archive-bytes", required=True, type=int)
    args = parser.parse_args()
    (pack if args.command=="pack" else restore)(args)

if __name__ == "__main__":
    main()
