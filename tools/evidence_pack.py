#!/usr/bin/env python3
"""Pack future evidence, check a manifest or verify and restore its bytes."""

import argparse
import base64
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import urllib.request
from contextlib import contextmanager, nullcontext
from http.client import HTTPException
from pathlib import Path, PurePosixPath
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
REPO = "taco-jpg/p196-algorithm"
SCHEMA = "p196-evidence-v1"
CHUNK = 1 << 30
BLOCK = 1 << 20
MAX_RECEIPT = 64 << 10
MAX_MANIFEST = 2 << 20
EMPTY = hashlib.sha256(b"").hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def fields(obj, names):
    require(isinstance(obj, dict) and obj.keys() == set(names.split()),
            f"expected fields {names}")


def unique_object(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON key")
    return obj


def safe_path(name):
    require(isinstance(name, str) and name and not name.startswith("/")
            and not re.search(r"[:\\\x00-\x1f\x7f]", name)
            and all(p.casefold() not in ("", ".", "..", ".git") for p in name.split("/")),
            f"unsafe path {name!r}")
    return name


def git_environment():
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    return dict(env, GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL="",
                GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)


def validate_refs(ref, tag):
    require(isinstance(ref, str) and (ref == "HEAD" or ref.startswith("refs/")),
            "use HEAD or a full Git ref")
    require(isinstance(tag, str) and re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9_.-]{0,127}", tag),
            "invalid release tag")
    for name in (ref, "refs/tags/" + tag):
        if name != "HEAD":
            require(subprocess.run(["git", "check-ref-format", name], env=git_environment()).returncode == 0,
                    f"invalid Git ref {name!r}")


def identity(row):
    size, digest = row["bytes"], row["sha256"]
    require(type(size) is int and size >= 0 and isinstance(digest, str)
            and re.fullmatch(r"[0-9a-f]{64}", digest), "invalid size or SHA-256")
    require((size == 0) == (digest == EMPTY), "inconsistent empty digest")


def validate(manifest):
    fields(manifest, "schema repository source_ref source_commit release_tag command toolchain receipts files")
    require(manifest["schema"] == SCHEMA and manifest["repository"] == REPO,
            "unknown schema or repository")
    validate_refs(manifest["source_ref"], manifest["release_tag"])
    commit = manifest["source_commit"]
    require(isinstance(commit, str) and re.fullmatch(r"[0-9a-f]{40}", commit)
            and int(commit, 16), "expected exact source commit")
    for key in ("command", "toolchain"):
        require(isinstance(manifest[key], str) and manifest[key].strip(), f"missing {key}")
    paths, chunks = set(), {}
    for key in ("receipts", "files"):
        rows = manifest[key]
        require(isinstance(rows, list) and rows, f"expected nonempty {key}")
        for row in rows:
            fields(row, "path bytes sha256 " + ("base64" if key == "receipts" else "chunks"))
            path = PurePosixPath(safe_path(row["path"]).casefold())
            require(path not in paths, f"duplicate path {path}")
            paths.add(path)
            identity(row)
            if key == "receipts":
                require(isinstance(row["base64"], str), "expected base64 receipt")
                data = base64.b64decode(row["base64"], validate=True)
                require(0 < len(data) == row["bytes"] <= MAX_RECEIPT
                        and hashlib.sha256(data).hexdigest() == row["sha256"],
                        f"bad receipt {path}")
                continue
            require(isinstance(row["chunks"], list), "expected chunk list")
            total = 0
            for chunk in row["chunks"]:
                fields(chunk, "bytes sha256")
                identity(chunk)
                size = chunk["bytes"]
                require(0 < size <= CHUNK and chunks.setdefault(chunk["sha256"], size) == size,
                        "inconsistent chunk size")
                total += size
            require(total == row["bytes"], f"wrong chunk total for {path}")
            if len(row["chunks"]) == 1:
                require(row["chunks"][0]["sha256"] == row["sha256"], "single chunk mismatch")
    require(len(chunks) <= 1000, "too many distinct assets for one release")
    require(not any(parent in paths for path in paths for parent in path.parents),
            "file and directory path conflict")


def read_manifest(path):
    with path.open("rb") as stream:
        raw = stream.read(MAX_MANIFEST + 1)
    require(len(raw) <= MAX_MANIFEST, "manifest exceeds 2 MiB")
    manifest = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object)
    validate(manifest)
    return manifest, hashlib.sha256(raw).hexdigest()


@contextmanager
def fresh_directory(destination):
    require(not destination.resolve().is_relative_to(ROOT), "choose a location outside the repository")
    require(not os.path.lexists(destination), f"destination exists: {destination}")
    with tempfile.TemporaryDirectory(dir=destination.parent) as work:
        stage = Path(work) / "stage"
        stage.mkdir(mode=0o700)
        yield stage
        require(not os.path.lexists(destination), f"destination exists: {destination}")
        stage.rename(destination)


def transfer(source, output, size, whole):
    """Stream exactly one chunk and update both digests."""
    digest = hashlib.sha256()
    while size:
        data = source.read(min(BLOCK, size))
        require(data, "truncated input")
        if output is not None:
            output.write(data)
        digest.update(data)
        whole.update(data)
        size -= len(data)
    return digest.hexdigest()


def pack_file(path, name, objects):
    before = path.stat()
    size = remaining = before.st_size
    whole, chunks = hashlib.sha256(), []
    with path.open("rb") as source:
        while remaining:
            n = min(CHUNK, remaining)
            partial = objects / ".partial"
            with partial.open("xb") as out:
                digest = transfer(source, out, n, whole)
            partial.replace(objects / ("sha256-" + digest))
            chunks.append({"sha256": digest, "bytes": n})
            remaining -= n
        require(not source.read(1), f"input grew during packaging: {name}")
    after = path.stat()
    require(before.st_mtime_ns == after.st_mtime_ns and before.st_ino == after.st_ino,
            f"input changed during packaging: {name}")
    return {"path": name, "bytes": size, "sha256": whole.hexdigest(), "chunks": chunks}


def pack(args, directory):
    validate_refs(args.source_ref, args.release_tag)
    commit = subprocess.check_output(
        ["git", "--no-replace-objects", "rev-parse", "--verify", "--end-of-options",
         args.source_ref + "^{commit}"], cwd=ROOT, text=True,
        env=git_environment()).strip()
    root = args.root.resolve()
    objects = directory / "objects"
    objects.mkdir()
    manifest = dict(schema=SCHEMA, repository=REPO, source_ref=args.source_ref,
                    source_commit=commit, release_tag=args.release_tag, command=args.command,
                    toolchain=args.toolchain, receipts=[], files=[])
    empty_markers = set(args.empty_marker)
    names = args.receipt + args.files + args.empty_marker
    require(len(set(names)) == len(names), "duplicate input path")
    for name in sorted(names):
        path = root / safe_path(name)
        require(path.resolve() == path and path.is_file(), f"expected regular file: {name}")
        if name in args.receipt:
            with path.open("rb") as stream:
                data = stream.read(MAX_RECEIPT + 1)
            require(0 < len(data) <= MAX_RECEIPT, "receipt must be 1 to 65536 bytes")
            manifest["receipts"].append(dict(path=name, bytes=len(data),
                                             sha256=hashlib.sha256(data).hexdigest(),
                                             base64=base64.b64encode(data).decode("ascii")))
        else:
            if name in empty_markers:
                require(path.stat().st_size == 0, f"expected zero-byte marker: {name}")
            row = pack_file(path, name, objects)
            if name in empty_markers:
                require(row["bytes"] == 0 and row["sha256"] == EMPTY and row["chunks"] == [],
                        f"marker changed during packaging: {name}")
            manifest["files"].append(row)
    (directory / "manifest.json").write_text(
        json.dumps(manifest, sort_keys=True, indent=2) + "\n", encoding="utf-8")


class AssetRedirects(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        url = urlsplit(newurl)
        require(url.scheme == "https" and url.netloc in {
            "release-assets.githubusercontent.com", "objects.githubusercontent.com",
            "github-releases.githubusercontent.com"}, "unexpected release redirect")
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def github_assets(tag):
    opener = urllib.request.build_opener(AssetRedirects())
    with opener.open(f"https://api.github.com/repos/{REPO}/releases/tags/{tag}", timeout=60) as response:
        release = json.loads(response.read(8 << 20))
    require(isinstance(release, dict) and release.get("tag_name") == tag
            and release.get("draft") is False and release.get("immutable") is True,
            "expected the published immutable release")
    return lambda name: opener.open(f"https://github.com/{REPO}/releases/download/{tag}/{name}",
                                    timeout=60)


def verify(manifest, objects, destination=None):
    if objects is None:
        asset = github_assets(manifest["release_tag"])
    else:
        def asset(name):
            path = objects / name
            require(not path.is_symlink() and path.is_file(), f"missing regular asset {name}")
            return path.open("rb")

    for row in manifest["files"]:
        output = nullcontext()
        if destination is not None:
            path = destination / row["path"]
            path.parent.mkdir(parents=True, exist_ok=True)
            output = path.open("xb")
        whole = hashlib.sha256()
        with output as out:
            for chunk in row["chunks"]:
                name = "sha256-" + chunk["sha256"]
                with asset(name) as source:
                    actual = transfer(source, out, chunk["bytes"], whole)
                    require(not source.read(1) and actual == chunk["sha256"], f"bad asset {name}")
        require(whole.hexdigest() == row["sha256"], f"wrong SHA-256 for {row['path']}")
    if destination is not None:
        for row in manifest["receipts"]:
            path = destination / row["path"]
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as out:
                out.write(base64.b64decode(row["base64"], validate=True))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    create = commands.add_parser("pack", help="create and verify a fresh offline package")
    create.add_argument("destination", type=Path)
    create.add_argument("--root", type=Path, required=True, help="input directory")
    for flag in ("--source-ref", "--release-tag", "--command", "--toolchain"):
        create.add_argument(flag, required=True)
    create.add_argument("--receipt", required=True, action="append", help="small path under root")
    create.add_argument("--empty-marker", action="append", default=[],
                        help="existing zero-byte artifact path under root; repeat as needed")
    create.add_argument("files", nargs="*", help="artifact paths under root (or --empty-marker)")
    for command, help_text in [("check", "check metadata and inline receipts only"),
                               ("verify", "verify every byte without extracting"),
                               ("restore", "verify and restore into a new directory")]:
        sub = commands.add_parser(command, help=help_text)
        sub.add_argument("manifest", type=Path)
        if command == "restore":
            sub.add_argument("destination", type=Path)
        if command != "check":
            source = sub.add_mutually_exclusive_group(required=True)
            source.add_argument("--objects", type=Path, help="offline package objects directory")
            source.add_argument("--github", action="store_true", help=f"read {REPO} release assets")

    argv = list(sys.argv[1:] if argv is None else argv)
    if argv and argv[0] == "pack":
        # The flat pack parser supports payloads before or after its options.
        # argparse cannot use intermixed parsing on the parent subparser tree.
        args = create.parse_intermixed_args(argv[1:])
        args.action = "pack"
    else:
        args = parser.parse_args(argv)
    try:
        if args.action == "pack":
            with fresh_directory(args.destination) as stage:
                pack(args, stage)
                manifest, digest = read_manifest(stage / "manifest.json")
                verify(manifest, stage / "objects")
        else:
            manifest, digest = read_manifest(args.manifest)
            if args.action == "restore":
                with fresh_directory(args.destination) as stage:
                    verify(manifest, args.objects, stage)
            elif args.action == "verify":
                verify(manifest, args.objects)
        print(json.dumps(dict(action=args.action, status="ok", schema=SCHEMA, manifest_sha256=digest,
                              source_commit=manifest["source_commit"], release_tag=manifest["release_tag"],
                              source="github" if getattr(args, "github", False) else "local",
                              receipts=len(manifest["receipts"]), files=len(manifest["files"]),
                              payload_verified=args.action != "check"), sort_keys=True))
    except (OSError, HTTPException, ValueError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
