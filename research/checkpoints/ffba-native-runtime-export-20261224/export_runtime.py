#!/usr/bin/env python3
"""Export only the pinned Lean runtime and official checker, without P196 proofs."""
import argparse
import hashlib
import json
import os
import platform
import re
import stat
import subprocess
import tarfile
import tempfile
from pathlib import Path

LEAN_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
TOOLCHAIN = "leanprover/lean4:v4.19.0"

def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()

def atomic_json(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = (json.dumps(data, indent=2, sort_keys=True) + "\n").encode()
    fd, name = tempfile.mkstemp(prefix=path.name + ".", dir=path.parent)
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(payload)
            f.flush()
            os.fsync(f.fileno())
        os.replace(name, path)
    finally:
        if os.path.exists(name):
            os.unlink(name)

def run_text(args, cwd=None):
    return subprocess.run(args, cwd=cwd, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, check=True).stdout

def inside(path, root):
    try:
        path.relative_to(root)
        return True
    except ValueError:
        return False

def enumerate_root(root, prefix):
    records = []
    for directory, names, files in os.walk(root, followlinks=False):
        names[:] = sorted(n for n in names if n != ".git")
        for name in sorted(names + files):
            path = Path(directory) / name
            relative = path.relative_to(root)
            if ".git" in relative.parts:
                continue
            if "P196" in relative.parts or name.startswith("P196."):
                raise RuntimeError("unexpected P196 path in tool export: " + str(path))
            arc = Path(prefix) / relative
            info = path.lstat()
            if stat.S_ISLNK(info.st_mode):
                resolved = path.resolve(strict=True)
                if not inside(resolved, root):
                    raise RuntimeError("external runtime symlink: " + str(path))
                mapped = Path(prefix) / resolved.relative_to(root)
                records.append({"path": arc.as_posix(), "type": "symlink",
                    "target": os.path.relpath(mapped, arc.parent),
                    "source_target": os.readlink(path), "source": str(path)})
            elif stat.S_ISDIR(info.st_mode):
                records.append({"path": arc.as_posix(), "type": "directory",
                    "mode": stat.S_IMODE(info.st_mode), "source": str(path)})
            elif stat.S_ISREG(info.st_mode):
                records.append({"path": arc.as_posix(), "type": "file",
                    "bytes": info.st_size, "sha256": digest(path),
                    "mode": stat.S_IMODE(info.st_mode), "source": str(path)})
            else:
                raise RuntimeError("unsupported runtime file type: " + str(path))
    return records

def collect_host_libraries(lean, lake, checker, toolchain):
    evidence, libraries = [], set()
    for executable in (lean, lake, checker):
        process = subprocess.run(["ldd", str(executable)], text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = process.stdout
        if "not found" in output:
            raise RuntimeError("unresolved runtime dependency: " + output)
        if process.returncode != 0 and not any(
            x in output for x in ("not a dynamic executable", "statically linked")
        ):
            raise RuntimeError("unexpected ldd result: " + output)
        evidence.append({"executable": str(executable),
            "returncode": process.returncode, "output": output})
        for line in output.splitlines():
            match = re.search(r"(?:=>\s*)?(/[^\s]+)\s+\(", line)
            if match:
                path = Path(match.group(1)).resolve(strict=True)
                if not inside(path, toolchain):
                    if not path.is_file():
                        raise RuntimeError("nonfile host library: " + str(path))
                    libraries.add(path)
    return evidence, sorted(libraries)

def write_bundle(records, destination):
    seen = set()
    with tarfile.open(destination, "w:gz", compresslevel=3,
                      format=tarfile.PAX_FORMAT) as tar:
        for row in sorted(records, key=lambda x: x["path"]):
            if row["path"] in seen:
                raise RuntimeError("duplicate archive member: " + row["path"])
            seen.add(row["path"])
            path = Path(row["source"])
            info = tarfile.TarInfo(row["path"])
            info.uid = info.gid = 0
            info.uname = info.gname = ""
            info.mtime = 0
            if row["type"] == "directory":
                if not path.is_dir() or path.is_symlink():
                    raise RuntimeError("directory changed before capture")
                info.type, info.mode = tarfile.DIRTYPE, row["mode"]
                tar.addfile(info)
            elif row["type"] == "symlink":
                if not path.is_symlink() or os.readlink(path) != row["source_target"]:
                    raise RuntimeError("symlink changed before capture")
                info.type, info.mode = tarfile.SYMTYPE, 0o777
                info.linkname = row["target"]
                tar.addfile(info)
            else:
                if path.is_symlink() or path.stat().st_size != row["bytes"] or digest(path) != row["sha256"]:
                    raise RuntimeError("runtime file changed before capture: " + str(path))
                info.size, info.mode = row["bytes"], row["mode"]
                with path.open("rb") as f:
                    tar.addfile(info, f)
                if digest(path) != row["sha256"]:
                    raise RuntimeError("runtime file changed during capture: " + str(path))

def verify_bundle(path, records):
    wanted = {row["path"]: row for row in records}
    observed = set()
    with tarfile.open(path, "r:gz") as tar:
        for member in tar:
            if member.name in observed or member.name not in wanted:
                raise RuntimeError("unexpected or repeated bundle member")
            observed.add(member.name)
            row = wanted[member.name]
            if row["type"] == "file":
                if not member.isfile() or member.size != row["bytes"]:
                    raise RuntimeError("bundle file type or size mismatch")
                h = hashlib.sha256()
                with tar.extractfile(member) as f:
                    for chunk in iter(lambda: f.read(1024 * 1024), b""):
                        h.update(chunk)
                if h.hexdigest() != row["sha256"]:
                    raise RuntimeError("bundle hash mismatch: " + member.name)
            elif row["type"] == "directory":
                if not member.isdir():
                    raise RuntimeError("bundle directory mismatch")
            elif not member.issym() or member.linkname != row["target"]:
                raise RuntimeError("bundle symlink mismatch")
    if observed != set(wanted):
        raise RuntimeError("incomplete runtime bundle")

def export(args):
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    status = {"status": "INCOMPLETE", "p196_compilations": 0, "p196_replays": 0}
    atomic_json(output / "export_receipt.json", status)
    try:
        checker_root = args.checker_root.resolve(strict=True)
        control = json.loads(args.control.read_text())
        assert control["toolchain"] == TOOLCHAIN
        assert control["lean_sha256"] == LEAN_SHA
        assert control["checker_sha256"] == CHECKER_SHA
        assert control["checker_commit"] == CHECKER_COMMIT
        assert control["p196_compilations"] == control["p196_replays"] == 0
        assert run_text(["git", "rev-parse", "HEAD"], checker_root).strip() == CHECKER_COMMIT
        assert not run_text(["git", "diff", "--name-only", "HEAD"], checker_root).strip()
        lean = Path(run_text([str(Path.home() / ".elan/bin/elan"), "which", "lean"],
                             checker_root).strip()).resolve(strict=True)
        toolchain = lean.parent.parent
        lake = toolchain / "bin/lake"
        checker = checker_root / ".lake/build/bin/lean4checker"
        assert digest(lean) == LEAN_SHA
        assert digest(checker) == CHECKER_SHA
        assert (checker_root / "lean-toolchain").read_text().strip() == TOOLCHAIN
        version = run_text([str(lean), "--version"])
        assert "version 4.19.0" in version
        linked, host_libraries = collect_host_libraries(lean, lake, checker, toolchain)
        records = enumerate_root(toolchain, "runtime/toolchain")
        records += enumerate_root(checker_root, "runtime/checker")
        for path in host_libraries:
            records.append({"path": "runtime/system-libraries/" + path.as_posix().lstrip("/"),
                "type": "file", "bytes": path.stat().st_size, "sha256": digest(path),
                "mode": stat.S_IMODE(path.stat().st_mode), "source": str(path)})

        assert not inside(output, toolchain) and not inside(output, checker_root)
        manifest = {
            "schema": "p196-runtime-export-v1",
            "purpose": "TOOL_RECOVERY_ONLY",
            "toolchain": TOOLCHAIN,
            "checker_commit": CHECKER_COMMIT,
            "lean_path": "runtime/toolchain/bin/lean",
            "checker_path": "runtime/checker/.lake/build/bin/lean4checker",
            "lean_sha256": LEAN_SHA, "checker_sha256": CHECKER_SHA,
            "host": {"system": platform.system(), "machine": platform.machine(),
                     "libc": platform.libc_ver(), "lean_version": version.strip()},
            "control_sha256": digest(args.control),
            "source_checkout": {"commit": CHECKER_COMMIT, "tracked_changes": []},
            "git_metadata_excluded": True,
            "host_libraries_policy": "preserved for provenance; no host-library substitution",
            "dynamic_link_evidence": linked,
            "files": sorted(records, key=lambda x: x["path"]),
            "p196_compilations": 0, "p196_replays": 0,
        }
        atomic_json(output / "runtime_manifest.json", manifest)
        temporary = output / "runtime.tar.gz.partial"
        bundle = output / "runtime.tar.gz"
        assert not temporary.exists() and not bundle.exists()
        write_bundle(records, temporary)
        verify_bundle(temporary, records)
        assert digest(lean) == LEAN_SHA and digest(checker) == CHECKER_SHA
        os.replace(temporary, bundle)
        status.update({
            "status": "PASS_TOOL_EXPORT",
            "manifest_sha256": digest(output / "runtime_manifest.json"),
            "bundle_sha256": digest(bundle), "bundle_bytes": bundle.stat().st_size,
            "file_records": len(records),
            "regular_files": sum(x["type"] == "file" for x in records),
            "uncompressed_regular_bytes": sum(x.get("bytes", 0) for x in records),
            "lean_sha256": LEAN_SHA, "checker_sha256": CHECKER_SHA,
            "checker_commit": CHECKER_COMMIT,
            "toolchain": TOOLCHAIN,
            "proof_acceptance_credit": 0,
        })
        atomic_json(output / "export_receipt.json", status)
        print("BEGIN_RUNTIME_EXPORT_RECEIPT")
        print((output / "export_receipt.json").read_text(), end="")
        print("END_RUNTIME_EXPORT_RECEIPT")
    except BaseException as error:
        status.update({"status": "FAILED_TOOL_EXPORT", "error_type": type(error).__name__,
                       "error": str(error)})
        atomic_json(output / "export_receipt.json", status)
        raise

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--checker-root", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--control", type=Path, required=True)
    export(parser.parse_args())

if __name__ == "__main__":
    main()
