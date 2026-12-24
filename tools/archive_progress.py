#!/usr/bin/env python3
"""Transport partial Lake progress bound to the original archive contract.
No compiler is invoked and no proof receipt is produced. After restoring, run
the unchanged canonical verifier: cached bytes never replace its acceptance gate.
"""
from __future__ import annotations
import argparse
import datetime
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile

CONTRACT = "f0226331937874c910faa84d6bf48c4f426e94a3"
REPO = "taco-jpg/p196-algorithm"
TOOLS = {
    "verify_archive.py": "194a375611e84d2c74c396a2475b3efab50c917fb889288e530cb9501e7faaa3",
    "verify.py": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
}
MAX_FILES, MAX_BYTES, MAX_FILE = 200000, 32 * 1024**3, 2 * 1024**3
HASH = re.compile(r"[0-9a-f]{64}\Z")
COMMIT = re.compile(r"[0-9a-f]{40}\Z")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def hash_file(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for data in iter(lambda: f.read(1024 * 1024), b""):
            h.update(data)
    return h.hexdigest()


def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def relative(name):
    if not isinstance(name, str) or not name or "\\" in name or "\0" in name:
        raise ValueError("invalid member path")
    p = PurePosixPath(name)
    if p.is_absolute() or ".." in p.parts or p.as_posix() != name or name == ".":
        raise ValueError("unsafe or noncanonical member path")
    return name


def validate_stage(args):
    root = Path(args.contract_root).resolve(strict=True)
    head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=root, check=True,
                          capture_output=True, text=True).stdout.strip()
    if head != CONTRACT:
        raise ValueError("checkout differs from the pinned canonical contract")
    for name, expected in TOOLS.items():
        if hash_file(root / "tools" / name) != expected:
            raise ValueError("pinned canonical tool changed: " + name)
    if not re.fullmatch(r"K[78]C\d{3}", args.package) or not HASH.fullmatch(args.fingerprint):
        raise ValueError("invalid package or fingerprint")
    tools = str(root / "tools")
    previous = sys.modules.pop("lean_source", None)
    sys.path.insert(0, tools)
    try:
        spec = importlib.util.spec_from_file_location("_p196_progress_contract", root / "tools/verify_archive.py")
        runner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(runner)
        work = Path(args.work).resolve(strict=True)
        m = runner.validate_preparation(Path(args.archive).resolve(strict=True), work, [args.package])
    finally:
        sys.path.remove(tools)
        sys.modules.pop("lean_source", None)
        if previous is not None:
            sys.modules["lean_source"] = previous
    if m["input_fingerprint"] != args.fingerprint or m["selected_packages"] != [args.package]:
        raise ValueError("prepared package/fingerprint differs")
    prep = (work / "archive-preparation.json").read_bytes()
    binding = {
        "source_contract_commit": CONTRACT, "archive_sha256": m["archive_sha256"],
        "input_fingerprint": m["input_fingerprint"], "selected_packages": m["selected_packages"],
        "toolchain": m["toolchain"], "preparation_sha256": digest(prep),
        "staged_registry_sha256": hash_file(work / "lean/registry.json"),
        "canonical_runner_sha256": m["archive_runner_sha256"],
    }
    return prep, binding


def validate_provenance(value, args):
    if value.get("schema") != 1:
        raise ValueError("unsupported provenance schema")
    origin, capture = (value[k] for k in ("origin", "capture"))
    for row in (origin, capture):
        if type(row.get("run_id")) is not int or row["run_id"] <= 0 or not COMMIT.fullmatch(row.get("head_sha", "")):
            raise ValueError("invalid provenance run/head")
    if type(capture.get("run_attempt")) is not int or capture["run_attempt"] <= 0 or capture.get("repository") != REPO:
        raise ValueError("invalid capture attempt/repository")
    for ref in (origin.get("cache_ref", ""), capture.get("ref", "")):
        if not ref.startswith("refs/heads/") or "\n" in ref:
            raise ValueError("invalid cache/capture ref")
    prefix = f"archive-v1-{args.package}-{args.fingerprint}-{origin['run_id']}-"
    key = origin.get("cache_key", "")
    if not key.startswith(prefix) or not re.fullmatch(r"\d+(?:-diagnostic)?", key[len(prefix):]):
        raise ValueError("cache key does not bind package/fingerprint/origin run")
    kind = value.get("source_kind", "exact-restored-cache")
    if kind == "exact-restored-cache":
        hit = value["cache_restore"]
        if hit.get("exact_hit") is not True or hit.get("matched_key") != key:
            raise ValueError("only an observed exact cache hit can be promoted")
        relative(hit.get("metadata_observation_path"))
    elif kind == "current-canonical-attempt":
        if any(origin[k] != capture[k] for k in ("run_id", "head_sha")) or origin["cache_ref"] != capture["ref"]:
            raise ValueError("live progress must originate in the current workflow attempt")
        if not getattr(args, "attempt_receipt", None):
            raise ValueError("live progress requires a retained canonical attempt receipt")
        data = Path(args.attempt_receipt).read_bytes()
        receipt = json.loads(data)
        if receipt.get("input_fingerprint") != args.fingerprint or receipt.get("status") not in ("passed", "failed", "incomplete"):
            raise ValueError("canonical attempt receipt belongs to different inputs or has unknown status")
        value = dict(value, canonical_attempt={
            "receipt_sha256": digest(data), "status": receipt["status"],
            "return_code": receipt.get("return_code"),
            "verification_report_sha256": receipt.get("verification_report_sha256"),
            "note": "Producer attempt identity only; this progress bundle does not assert acceptance."})
    else:
        raise ValueError("unknown partial-progress origin")
    for env, field in (("GITHUB_RUN_ID", "run_id"), ("GITHUB_RUN_ATTEMPT", "run_attempt"),
                       ("GITHUB_SHA", "head_sha"), ("GITHUB_REPOSITORY", "repository"),
                       ("GITHUB_REF", "ref")):
        if env in os.environ and str(capture[field]) != os.environ[env]:
            raise ValueError("capture differs from workflow environment: " + env)
    return value


def identity(st):
    return st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns


def inventory(cache):
    if not cache.is_dir() or cache.is_symlink():
        raise ValueError("cache must be an ordinary existing directory")
    entries, total = [], 0
    for base, dirs, files in os.walk(cache, followlinks=False):
        for name in dirs:
            if not stat.S_ISDIR((Path(base) / name).lstat().st_mode):
                raise ValueError("linked or special cache directory")
        for name in files:
            p = Path(base) / name
            s = p.lstat()
            if not stat.S_ISREG(s.st_mode):
                raise ValueError("linked or special cache file")
            rel = relative(p.relative_to(cache).as_posix())
            if s.st_size > MAX_FILE:
                raise ValueError("cache file exceeds transport bound")
            total += s.st_size
            entries.append((rel, s))
            if total > MAX_BYTES or len(entries) > MAX_FILES:
                raise ValueError("cache exceeds transport bound")
    if not entries:
        raise ValueError("empty cache has no progress to preserve")
    return sorted(entries, key=lambda r: r[0])


class HashReader:
    def __init__(self, f):
        self.f, self.h, self.size = f, hashlib.sha256(), 0

    def read(self, size=-1):
        data = self.f.read(size)
        self.h.update(data)
        self.size += len(data)
        return data


def pack(args):
    prep, binding = validate_stage(args)
    provenance = validate_provenance(json.loads(Path(args.provenance_json).read_text()), args)
    attempt_bytes = None
    if provenance.get("source_kind") == "current-canonical-attempt":
        attempt_bytes = Path(args.attempt_receipt).read_bytes()
        if digest(attempt_bytes) != provenance["canonical_attempt"]["receipt_sha256"]:
            raise ValueError("canonical attempt receipt changed")
    cache = Path(args.work).resolve() / "lean/.lake"
    output = Path(args.output).resolve()
    if output.exists() or output.is_symlink() or output.is_relative_to(cache):
        raise ValueError("output exists or is inside cache")
    entries = inventory(cache)
    output.parent.mkdir(parents=True, exist_ok=True)
    temp = Path(tempfile.mkdtemp(prefix="." + output.name + "-", dir=output.parent))
    try:
        payload, rows = temp / "lake-progress.tar.gz", []
        with payload.open("wb") as raw, gzip.GzipFile(fileobj=raw, mode="wb", compresslevel=1, mtime=0) as gz:
            with tarfile.open(fileobj=gz, mode="w|", format=tarfile.PAX_FORMAT) as tar:
                for rel, initial in entries:
                    with os.fdopen(os.open(cache / rel, os.O_RDONLY | os.O_NOFOLLOW), "rb") as f:
                        before = os.fstat(f.fileno())
                        if identity(before) != identity(initial):
                            raise ValueError("cache changed before snapshot")
                        info = tarfile.TarInfo(rel)
                        info.size, info.mode = before.st_size, stat.S_IMODE(before.st_mode) & 0o777
                        info.mtime = before.st_mtime_ns // 10**9
                        info.pax_headers = {"mtime": f"{info.mtime}.{before.st_mtime_ns % 10**9:09d}"}
                        reader = HashReader(f)
                        tar.addfile(info, reader)
                        if reader.size != before.st_size or identity(os.fstat(f.fileno())) != identity(before):
                            raise ValueError("cache changed during snapshot")
                        rows.append({"path": rel, "bytes": reader.size, "sha256": reader.h.hexdigest(),
                                     "mode": info.mode, "mtime_ns": before.st_mtime_ns})
        if [(n, identity(s)) for n, s in inventory(cache)] != [(n, identity(s)) for n, s in entries]:
            raise ValueError("cache file set changed during snapshot")
        if validate_stage(args) != (prep, binding):
            raise ValueError("canonical inputs changed during snapshot")
        (temp / "archive-preparation.json").write_bytes(prep)
        if attempt_bytes is not None:
            if Path(args.attempt_receipt).read_bytes() != attempt_bytes:
                raise ValueError("canonical attempt receipt changed during snapshot")
            (temp / "origin-attempt-receipt.json").write_bytes(attempt_bytes)
        manifest = {
            "schema": 1, "role": "partial-build-progress; not a theorem or verification receipt",
            "created_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "binding": binding, "provenance": provenance,
            "payload": {"path": payload.name, "bytes": payload.stat().st_size, "sha256": hash_file(payload)},
            "cache_files": rows, "uncompressed_bytes": sum(r["bytes"] for r in rows),
            "acceptance": "Run unchanged canonical --resume verification; no acceptance gate is bypassed.",
        }
        (temp / "progress-manifest.json").write_bytes(encode(manifest))
        if output.exists() or output.is_symlink():
            raise ValueError("output appeared during snapshot")
        temp.rename(output)
        return {"status": "partial-progress-preserved", "manifest_sha256": hash_file(output / "progress-manifest.json"),
                "cache_files": len(rows), "uncompressed_bytes": manifest["uncompressed_bytes"],
                "payload_sha256": manifest["payload"]["sha256"], "binding": binding,
                "compiler_invoked": False, "verification_claimed": False}
    finally:
        if temp.exists():
            shutil.rmtree(temp)


def restore(args):
    prep, binding = validate_stage(args)
    bundle = Path(args.bundle).resolve(strict=True)
    manifest_path = bundle / "progress-manifest.json"
    if not HASH.fullmatch(args.expected_manifest_sha256) or hash_file(manifest_path) != args.expected_manifest_sha256:
        raise ValueError("manifest differs from trusted artifact metadata")
    m = json.loads(manifest_path.read_text())
    if m.get("schema") != 1 or m.get("binding") != binding:
        raise ValueError("progress binds different canonical inputs")
    if (bundle / "archive-preparation.json").read_bytes() != prep:
        raise ValueError("preparation differs byte-for-byte")
    provenance = m.get("provenance", {})
    if provenance.get("source_kind") == "current-canonical-attempt":
        expected_receipt = provenance["canonical_attempt"]["receipt_sha256"]
        if hash_file(bundle / "origin-attempt-receipt.json") != expected_receipt:
            raise ValueError("retained producer attempt receipt differs")
    info = m["payload"]
    if info.get("path") != "lake-progress.tar.gz":
        raise ValueError("unexpected payload name")
    payload = bundle / info["path"]
    if payload.stat().st_size != info["bytes"] or hash_file(payload) != info["sha256"]:
        raise ValueError("payload size/digest differs")
    rows = m["cache_files"]
    if not isinstance(rows, list) or not 0 < len(rows) <= MAX_FILES:
        raise ValueError("invalid cache file count")
    expected, total = {}, 0
    for r in rows:
        name = relative(r["path"])
        if name in expected or type(r["bytes"]) is not int or not 0 <= r["bytes"] <= MAX_FILE:
            raise ValueError("duplicate member or invalid size")
        if not HASH.fullmatch(r["sha256"]) or type(r["mode"]) is not int or not 0 <= r["mode"] <= 0o777 or type(r["mtime_ns"]) is not int:
            raise ValueError("invalid member digest/metadata")
        expected[name], total = r, total + r["bytes"]
    if total > MAX_BYTES or total != m["uncompressed_bytes"]:
        raise ValueError("cache size bound or total differs")
    cache = Path(args.work).resolve() / "lean/.lake"
    if cache.exists() or cache.is_symlink():
        raise ValueError("restore requires absent .lake; never merge caches")
    temp = Path(tempfile.mkdtemp(prefix=".lake-restore-", dir=cache.parent))
    try:
        seen = set()
        with tarfile.open(payload, "r|gz") as tar:
            for member in tar:
                name = relative(member.name)
                if member.type not in (tarfile.REGTYPE, tarfile.AREGTYPE) or member.linkname or member.issparse() or name in seen or name not in expected:
                    raise ValueError("unexpected, duplicate, linked or special cache member")
                row = expected[name]
                if member.size != row["bytes"]:
                    raise ValueError("cache member size differs")
                target = temp / name
                target.parent.mkdir(parents=True, exist_ok=True)
                h, size = hashlib.sha256(), 0
                with tar.extractfile(member) as src, target.open("xb") as dst:
                    for data in iter(lambda: src.read(1024 * 1024), b""):
                        size += len(data)
                        if size > row["bytes"]:
                            raise ValueError("member exceeds declared size")
                        h.update(data)
                        dst.write(data)
                if size != row["bytes"] or h.hexdigest() != row["sha256"]:
                    raise ValueError("cache contents differ")
                target.chmod(row["mode"])
                os.utime(target, ns=(row["mtime_ns"], row["mtime_ns"]))
                seen.add(name)
        if seen != expected.keys():
            raise ValueError("payload lacks listed members")
        if validate_stage(args) != (prep, binding):
            raise ValueError("canonical inputs changed during restore")
        if cache.exists() or cache.is_symlink():
            raise ValueError(".lake appeared during restore")
        temp.rename(cache)
        return {"status": "partial-progress-restored", "cache_files": len(seen),
                "uncompressed_bytes": total, "binding": binding,
                "manifest_sha256": args.expected_manifest_sha256,
                "compiler_invoked": False, "verification_claimed": False}
    finally:
        if temp.exists():
            shutil.rmtree(temp)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("pack", "restore"):
        p = commands.add_parser(name)
        for flag in ("contract-root", "archive", "work", "package", "fingerprint"):
            p.add_argument("--" + flag, required=True)
        if name == "pack":
            p.add_argument("--provenance-json", required=True)
            p.add_argument("--output", required=True)
            p.add_argument("--attempt-receipt", help="Exact canonical receipt for progress produced by this workflow attempt.")
        else:
            p.add_argument("--bundle", required=True)
            p.add_argument("--expected-manifest-sha256", required=True,
                           help="From a run/head/name/digest-validated artifact, never bundle self-report.")
    args = parser.parse_args()
    try:
        print(json.dumps(pack(args) if args.command == "pack" else restore(args), indent=2, sort_keys=True))
    except (ValueError, KeyError, OSError, subprocess.SubprocessError, tarfile.TarError) as error:
        print("archive progress rejected: " + str(error), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

