#!/usr/bin/env python3
"""Output-only export of the same run's already-installed Lean/checker runtime."""
from __future__ import annotations
import argparse, gzip, hashlib, json, os, platform, stat, sys, tarfile
from dataclasses import dataclass
from pathlib import Path

LEAN_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
TOOLCHAIN = "leanprover--lean4---v4.19.0"
TERMINAL = {"PASSED", "FAILED_INDIVIDUAL_RESULTS_PRESERVED",
            "ABORTED_NOT_WHOLE_GATE_ACCEPTED"}

@dataclass(frozen=True)
class Pins:
    lean_sha256: str = LEAN_SHA
    checker_sha256: str = CHECKER_SHA
    checker_commit: str = CHECKER_COMMIT

def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()

def sha_file(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()

def require(condition, message):
    if not condition:
        raise ValueError(message)

def inside(path, root):
    return path == root or root in path.parents

def entries(root, prefix):
    """Traverse only the explicit allowlisted root; never follow links."""
    yield root, prefix, root
    if root.is_dir() and not root.is_symlink():
        for child in sorted(root.iterdir(), key=lambda x: x.name):
            yield from descendants(child, prefix + "/" + child.name, root)

def descendants(path, name, root):
    yield path, name, root
    if path.is_dir() and not path.is_symlink():
        for child in sorted(path.iterdir(), key=lambda x: x.name):
            yield from descendants(child, name + "/" + child.name, root)

class HashReader:
    def __init__(self, stream):
        self.stream, self.digest, self.count = stream, hashlib.sha256(), 0
    def read(self, size=-1):
        block = self.stream.read(size)
        self.digest.update(block)
        self.count += len(block)
        return block

def add_entry(archive, path, name, root):
    before = path.lstat()
    info = tarfile.TarInfo(name)
    info.uid = info.gid = info.mtime = 0
    info.uname = info.gname = ""
    info.mode = stat.S_IMODE(before.st_mode) & 0o777
    row = {"path": name, "mode": info.mode}
    if stat.S_ISLNK(before.st_mode):
        raw = os.readlink(path)
        target = path.resolve(strict=True)
        require(inside(target, root), "Symlink escapes its allowlisted runtime root: " + name)
        # Preserve relative links; normalize only absolute internal links.
        link = os.path.relpath(target, path.parent) if os.path.isabs(raw) else raw
        info.type, info.linkname = tarfile.SYMTYPE, link
        archive.addfile(info)
        row.update(kind="symlink", source_target=raw, archived_target=link)
    elif stat.S_ISDIR(before.st_mode):
        info.type = tarfile.DIRTYPE
        archive.addfile(info)
        row.update(kind="directory")
    elif stat.S_ISREG(before.st_mode):
        flags = os.O_RDONLY | os.O_NOFOLLOW
        with os.fdopen(os.open(path, flags), "rb") as stream:
            first = os.fstat(stream.fileno())
            require((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns) ==
                    (first.st_dev, first.st_ino, first.st_size, first.st_mtime_ns),
                    "File changed before archival: " + name)
            info.size = first.st_size
            reader = HashReader(stream)
            archive.addfile(info, reader)
            final = os.fstat(stream.fileno())
            require(reader.count == first.st_size and
                    (first.st_dev, first.st_ino, first.st_size, first.st_mtime_ns) ==
                    (final.st_dev, final.st_ino, final.st_size, final.st_mtime_ns),
                    "File changed during archival: " + name)
            row.update(kind="file", bytes=reader.count, sha256=reader.digest.hexdigest())
    else:
        raise ValueError("Special file is outside the runtime export scope: " + name)
    return row

def export_runtime(work, lean_root, checker_root, output, proof_artifact_id, run, pins=Pins()):
    work, lean_root, checker_root = [Path(x).resolve()
                                    for x in (work, lean_root, checker_root)]
    output = Path(output).resolve()
    require(not output.exists(), "Output directory must be fresh")
    require(not inside(output, lean_root) and not inside(output, checker_root)
            and not inside(output, work), "Output must be outside input/evidence roots")
    output.mkdir(parents=True)
    receipt = {"schema": "p196-optional-runtime-export/v1",
               "status": "INITIALIZING", "run": run,
               "original_proof_artifact_id": str(proof_artifact_id),
               "proof_execution": False, "builds": 0, "tool_executions": 0,
               "intake_imports": 0, "p196_accepted_object_reads": 0}
    partial = output / "runtime.tar.gz.partial"
    try:
        gate_path, plan_path = work / "new_target_gate/receipt.json", work / "plan.json"
        if not str(proof_artifact_id).isdigit() or int(proof_artifact_id) <= 0 or not gate_path.is_file() or not plan_path.is_file():
            receipt["status"] = "SKIPPED_NO_SAVED_TERMINAL_PROOF_ARTIFACT"
            return receipt
        gate_raw, plan_raw = gate_path.read_bytes(), plan_path.read_bytes()
        gate, plan = json.loads(gate_raw), json.loads(plan_raw)
        if gate.get("status") not in TERMINAL:
            receipt["status"] = "SKIPPED_GATE_NOT_TERMINAL"
            return receipt
        plan_sha = hashlib.sha256(plan_raw).hexdigest()
        require(gate.get("plan_sha256") == plan_sha, "Gate/plan binding mismatch")
        tools = plan["tools"]
        lean, checker = lean_root / "bin/lean", checker_root / ".lake/build/bin/lean4checker"
        require(not lean.is_symlink() and not checker.is_symlink(),
                "Pinned tool executables must be regular files inside their runtime roots")
        require(inside(lean.resolve(strict=True), lean_root) and
                inside(checker.resolve(strict=True), checker_root),
                "Pinned tool executable escapes its runtime root")
        require(Path(tools["lean"]).resolve(strict=True) == lean.resolve(strict=True),
                "Plan Lean path does not name the allowlisted installed toolchain")
        require(Path(tools["checker"]).resolve(strict=True) == checker.resolve(strict=True),
                "Plan checker path does not name the allowlisted existing build")
        require(tools["lean_sha256"] == pins.lean_sha256 and sha_file(lean) == pins.lean_sha256,
                "Installed Lean hash mismatch")
        require(tools["checker_sha256"] == pins.checker_sha256 and
                sha_file(checker) == pins.checker_sha256, "Built checker hash mismatch")
        require((checker_root / ".git/HEAD").read_text().strip() == pins.checker_commit,
                "Checker checkout is not the pinned detached commit")
        require((checker_root / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.19.0",
                "Checker toolchain declaration mismatch")
        roots = [(lean_root, "lean4"), (checker_root / ".lake/build", "checker/.lake/build")]
        leaves = []
        for name in ("lean-toolchain", "lakefile.lean", "lakefile.toml", "lake-manifest.json"):
            item = checker_root / name
            if item.exists() or item.is_symlink():
                leaves.append((item, "checker/" + name, checker_root))
        rows = []
        with (partial.open("wb") as transport,
              gzip.GzipFile(filename="", mode="wb", fileobj=transport, compresslevel=3, mtime=0) as compressed,
              tarfile.open(fileobj=compressed, mode="w|", format=tarfile.PAX_FORMAT) as archive):
            for root, prefix in roots:
                require(root.is_dir() and not root.is_symlink(), "Runtime root must be a directory")
                for item, name, allowed in entries(root, prefix):
                    rows.append(add_entry(archive, item, name, allowed))
            for item, name, allowed in leaves:
                rows.append(add_entry(archive, item, name, allowed))
        final_archive = output / "runtime.tar.gz"
        partial.replace(final_archive)
        manifest = {"schema": "p196-pinned-runtime-file-manifest/v1", "run": run,
                    "source_gate_status": gate["status"],
                    "transport": {"format": "tar+gzip", "gzip_level": 3, "streamed": True},
                    "source_gate_sha256": hashlib.sha256(gate_raw).hexdigest(),
                    "source_plan_sha256": plan_sha, "toolchain": "leanprover/lean4:v4.19.0",
                    "lean_sha256": pins.lean_sha256, "checker_sha256": pins.checker_sha256,
                    "checker_commit": pins.checker_commit, "files": rows,
                    "host": {"system": platform.system(), "machine": platform.machine(),
                             "release": platform.release(), "python": platform.python_version()},
                    "portability": "NOT_YET_VERIFIED_ON_A_DIFFERENT_HOST",
                    "excluded": ["P196 work/object closure", ".git", "credentials", "host environment"],
                    "builds": 0, "proof_calls": 0, "tool_executions": 0}
        manifest_path = output / "files_manifest.json"
        manifest_path.write_bytes(encoded(manifest))
        receipt.update(status="EXPORTED_EXISTING_PINNED_RUNTIME_ONLY",
                       archive_sha256=sha_file(final_archive), archive_bytes=final_archive.stat().st_size,
                       files_manifest_sha256=sha_file(manifest_path), file_count=len(rows))
        return receipt
    except Exception as exc:
        if partial.exists():
            partial.unlink()
        # Any complete archive is retained only if all later bookkeeping succeeded.
        final_archive = output / "runtime.tar.gz"
        if final_archive.exists():
            final_archive.unlink()
        receipt.update(status="FAILED_OUTPUT_VALIDATION", error_class=type(exc).__name__,
                       error=str(exc))
        return receipt
    finally:
        (output / "export_receipt.json").write_bytes(encoded(receipt))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--checker-root", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--proof-artifact-id", required=True)
    args = parser.parse_args()
    run = {name: os.environ.get(name, "") for name in
           ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_REPOSITORY")}
    result = export_runtime(args.work, Path.home()/".elan/toolchains"/TOOLCHAIN,
                            args.checker_root, args.output, args.proof_artifact_id, run)
    print(json.dumps(result, sort_keys=True))
    return 1 if result["status"] == "FAILED_OUTPUT_VALIDATION" else 0

if __name__ == "__main__":
    raise SystemExit(main())
