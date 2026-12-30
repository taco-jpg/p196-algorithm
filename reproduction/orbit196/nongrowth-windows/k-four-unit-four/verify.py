#!/usr/bin/env python3
"""Verify the isolated fourteen-module project. No network operations."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import selectors
import signal
import stat
import subprocess
import sys
import time

MANIFEST_PIN = {"bytes":49392,"sha256":"e9ea1c12c90ed459430d763ec986f7ffd7302452d95cc77e3d64a05f0fa2cb49","git_blob":"0de82c27c1d8d8a3ba0a987d657fafebec98ef0d"}
MIB = 1024 * 1024
GIB = 1024 * MIB
STREAM_LIMIT = 4 * MIB
OBJECT_LIMIT = GIB
OBJECT_TOTAL_LIMIT = 2 * GIB
LIBRARY_TOTAL_LIMIT = 4 * GIB
FILE_WALL = 1200
TERM_SECONDS = 10
REAP_SECONDS = 5
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["-j1", "-DautoImplicit=false", "-DwarningAsError=true", "-DElab.async=false"]

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def no_symlink(path):
    path = Path(os.path.abspath(path))
    for part in [path, *path.parents]:
        need(not part.is_symlink(), "Symlink path: " + str(part))
    return path

def file_identity(path, maximum=OBJECT_LIMIT):
    path = no_symlink(path)
    descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC)
    with os.fdopen(descriptor, "rb") as handle:
        before = os.fstat(handle.fileno())
        need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1,
             "Expected a single-link regular file: " + str(path))
        need(0 <= before.st_size <= maximum, "File size bound: " + str(path))
        sha = hashlib.sha256()
        git = hashlib.sha1(b"blob " + str(before.st_size).encode("ascii") + b"\0")
        size = 0
        for block in iter(lambda: handle.read(MIB), b""):
            size += len(block)
            need(size <= maximum, "File grew beyond bound: " + str(path))
            sha.update(block)
            git.update(block)
        after = os.fstat(handle.fileno())
        named = path.lstat()
        key = lambda s: (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_nlink)
        need(key(before) == key(after) == key(named) and
             size == before.st_size, "File changed while hashing: " + str(path))
    return {"bytes": size, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}

def write_json(path, value, maximum=32 * MIB):
    raw = (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()
    need(len(raw) <= maximum, "JSON output bound: " + str(path))
    with path.open("xb") as handle:
        handle.write(raw)
    return file_identity(path, maximum)

def inside(path, root):
    return path == root or root in path.parents

def project_inventory(root, manifest):
    expected = {row["path"]: row["identity"] for row in manifest["files"]}
    need(len(expected) == len(manifest["files"]), "Duplicate project path")
    actual = {}
    directory_count = 0
    for directory, dirs, names in os.walk(root, followlinks=False):
        directory_count += 1
        need(directory_count <= 128, "Project directory-count bound")
        for name in dirs:
            no_symlink(Path(directory) / name)
        for name in names:
            path = no_symlink(Path(directory) / name)
            rel = path.relative_to(root).as_posix()
            need(rel in expected or rel in {"SOURCE-MANIFEST.json", "verify.py"},
                 "Unexpected project file: " + rel)
            actual[rel] = file_identity(path, 8 * MIB)
            need(len(actual) <= 256, "Project file-count bound")
    need(set(actual) == set(expected) | {"SOURCE-MANIFEST.json", "verify.py"},
         "Incomplete project file set")
    for name, pin in expected.items():
        need(actual[name] == pin, "Project identity: " + name)
    need(actual["SOURCE-MANIFEST.json"] == MANIFEST_PIN, "Manifest identity")
    lean_paths = {x for x in actual if x.endswith(".lean")}
    need(lean_paths == {x["path"] for x in manifest["modules"] + manifest["audits"]},
         "Unexpected Lean-source domain")
    return actual

def library_inventory(library):
    need((library / "Init.olean").is_file() and
         (library / "Std.olean").is_file(), "Incomplete Lean standard library")
    need(not (library / "P196").exists() and
         not (library / "P196.olean").exists(), "Project module in toolchain library")
    result = {}
    total = 0
    directory_count = 0
    for directory, dirs, names in os.walk(library, followlinks=False):
        directory_count += 1
        need(directory_count <= 65536, "Runtime directory-count bound")
        need(len(Path(directory).relative_to(library).parts) <= 64, "Runtime directory-depth bound")
        for name in dirs:
            no_symlink(Path(directory) / name)
        for name in names:
            path = no_symlink(Path(directory) / name)
            rel = path.relative_to(library).as_posix()
            need(len(result) < 65536, "Runtime inventory file-count bound")
            pin = file_identity(path)
            total += pin["bytes"]
            need(total <= LIBRARY_TOTAL_LIMIT, "Runtime inventory byte bound")
            result[rel] = pin
    return result

def set_limits(cpu):
    resource.setrlimit(resource.RLIMIT_AS, (8 * GIB, 8 * GIB))
    resource.setrlimit(resource.RLIMIT_STACK, (64 * MIB, 64 * MIB))
    resource.setrlimit(resource.RLIMIT_FSIZE, (OBJECT_LIMIT, OBJECT_LIMIT))
    resource.setrlimit(resource.RLIMIT_CPU, (cpu, cpu + 1))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

def group_exists(pid):
    try:
        os.killpg(pid, 0)
        return True
    except ProcessLookupError:
        return False

def group_signal(pid, sig):
    try:
        os.killpg(pid, sig)
    except ProcessLookupError:
        pass

def run_command(label, argv, cwd, env, output, commands, wall=FILE_WALL, cpu=1200):
    directory = output / "commands" / label
    directory.mkdir()
    record = {"label": label, "argv": argv, "cwd": str(cwd),
              "environment": env, "wall_limit_seconds": wall,
              "cpu_soft_seconds": cpu, "cpu_hard_seconds": cpu + 1,
              "address_space_bytes": 8 * GIB, "stack_bytes": 64 * MIB,
              "stream_limit_each_bytes": STREAM_LIMIT,
              "file_size_limit_bytes": OBJECT_LIMIT,
              "term_seconds": TERM_SECONDS, "reap_seconds": REAP_SECONDS,
              "returncode": None, "timed_out": False, "overflow": False,
              "complete_streams": False, "cleanup_complete": False,
              "exception": None}
    commands.append(record)
    proc = None
    select = selectors.DefaultSelector()
    sinks = {}
    observed = {"stdout": 0, "stderr": 0}
    start = time.monotonic()
    term_at = None
    kill_at = None
    try:
        for name in observed:
            sinks[name] = (directory / (name + ".txt")).open("xb")
        proc = subprocess.Popen(argv, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                start_new_session=True, preexec_fn=lambda: set_limits(cpu),
                                bufsize=0)
        record["pid"] = proc.pid
        for name, pipe in [("stdout", proc.stdout), ("stderr", proc.stderr)]:
            os.set_blocking(pipe.fileno(), False)
            select.register(pipe, selectors.EVENT_READ, name)
        while True:
            for key, _ in select.select(0.05):
                block = os.read(key.fileobj.fileno(), 65536)
                if not block:
                    select.unregister(key.fileobj)
                    key.fileobj.close()
                    continue
                name = key.data
                previous = observed[name]
                observed[name] += len(block)
                room = max(0, STREAM_LIMIT - previous)
                sinks[name].write(block[:room])
                if observed[name] > STREAM_LIMIT:
                    record["overflow"] = True
            now = time.monotonic()
            if now - start >= wall:
                record["timed_out"] = True
            if proc.poll() is not None and not select.get_map():
                break
            if (record["timed_out"] or record["overflow"]) and term_at is None:
                term_at = now
                group_signal(proc.pid, signal.SIGTERM)
            if term_at is not None and now - term_at >= TERM_SECONDS and kill_at is None:
                kill_at = now
                group_signal(proc.pid, signal.SIGKILL)
            if kill_at is not None and now - kill_at >= REAP_SECONDS:
                break
        record["returncode"] = proc.poll()
        record["complete_streams"] = not select.get_map() and not record["overflow"]
    except BaseException as error:
        record["exception"] = type(error).__name__ + ": " + str(error)
    finally:
        if proc is not None:
            if group_exists(proc.pid):
                if term_at is None:
                    term_at = time.monotonic()
                    group_signal(proc.pid, signal.SIGTERM)
                while group_exists(proc.pid) and time.monotonic() < term_at + TERM_SECONDS:
                    proc.poll()
                    time.sleep(0.02)
                if group_exists(proc.pid):
                    if kill_at is None:
                        kill_at = time.monotonic()
                        group_signal(proc.pid, signal.SIGKILL)
                    until = min(term_at + TERM_SECONDS + REAP_SECONDS, kill_at + REAP_SECONDS)
                    while group_exists(proc.pid) and time.monotonic() < until:
                        proc.poll()
                        time.sleep(0.02)
            record["returncode"] = proc.poll()
            record["cleanup_complete"] = record["returncode"] is not None and not group_exists(proc.pid)
        for key in list(select.get_map().values()):
            key.fileobj.close()
        select.close()
        for sink in sinks.values():
            sink.close()
        record["elapsed_seconds"] = time.monotonic() - start
        record["observed_stream_bytes"] = observed
        record["streams"] = {name: file_identity(directory / (name + ".txt"), STREAM_LIMIT)
                             for name in sinks}
        record["passed"] = (record["returncode"] == 0 and record["complete_streams"]
                            and record["cleanup_complete"] and not record["timed_out"]
                            and not record["overflow"] and record["exception"] is None)
        write_json(directory / "receipt.json", record, MIB)
    need(record["passed"], "Native command failed: " + label)
    return directory

def axiom_observations(directory, expected):
    text = (directory / "stdout.txt").read_text(encoding="utf-8", errors="strict")
    groups = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", text, flags=re.S)
    empty = len(re.findall(r"does not depend on any axioms", text))
    need(len(groups) + empty == expected, "Axiom-report count: " + directory.name)
    names = sorted({word.strip() for group in groups for word in group.split(",") if word.strip()})
    need(set(names) <= ALLOWED_AXIOMS, "Unexpected reported axiom: " + repr(names))
    return {"expected_queries": expected, "reported_queries": len(groups) + empty,
            "reported_axioms": names}

def output_inventory(objects, expected):
    result = {}
    total = 0
    for directory, dirs, names in os.walk(objects, followlinks=False):
        for name in dirs:
            no_symlink(Path(directory) / name)
        for name in names:
            path = Path(directory) / name
            rel = path.relative_to(objects).as_posix()
            need(rel in expected, "Unexpected object output: " + rel)
            pin = file_identity(path)
            need(pin["bytes"] > 0, "Empty object: " + rel)
            result[rel] = pin
            total += pin["bytes"]
            need(total <= OBJECT_TOTAL_LIMIT, "Object total-byte bound")
    need(set(result) == set(expected), "Missing object outputs")
    return result

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--checker", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    os.umask(0o077)
    root = no_symlink(Path(__file__).absolute()).parent
    lean = no_symlink(args.lean)
    checker = no_symlink(args.checker)
    need(Path(args.lean).is_absolute() and Path(args.checker).is_absolute() and
         Path(args.output).is_absolute(), "All runtime/output paths must be absolute")
    need(lean.name == "lean" and lean.parent.name == "bin", "Expected toolchain/bin/lean")
    sysroot = lean.parent.parent
    library = sysroot / "lib" / "lean"
    shared = library / "libleanshared.so"
    output = no_symlink(args.output)
    need(not output.exists() and output.parent.is_dir(), "Output must be new")
    need(not inside(output, root) and not inside(root, output) and
         not inside(output, sysroot) and not inside(sysroot, output),
         "Output must be separate from project and toolchain")
    output.mkdir(mode=0o700)
    for name in ["commands", "objects", "tmp"]:
        (output / name).mkdir()
    receipt = {"schema": "p196.k-four-unit-four.verification.v1", "status": "FAILED",
               "manifest": MANIFEST_PIN, "commands": [], "error": None,
               "before": None, "after": None, "source_unchanged": False,
               "runtime_before": None, "runtime_after": None, "runtime_unchanged": False,
               "library_before": None, "library_after": None, "library_unchanged": False,
               "axiom_observations": [], "objects": None,
               "isolated_module_count": 14, "imported_audit_count": 12,
               "active_canonical_verification": False, "global_mathematical_acceptance": False}
    manifest = None
    runtime_before = None
    library_before = None
    produced_objects = {}
    def interrupted(signum, frame):
        raise InterruptedError("Signal " + str(signum))
    def remember_objects(paths):
        for rel in paths:
            need(rel not in produced_objects, "Repeated output path")
            pin = file_identity(output / "objects" / rel)
            need(pin["bytes"] > 0, "Empty native object: " + rel)
            produced_objects[rel] = pin
        need(sum(x["bytes"] for x in produced_objects.values()) <= OBJECT_TOTAL_LIMIT,
             "Object total-byte bound")
    signal.signal(signal.SIGTERM, interrupted)
    try:
        need(file_identity(root / "SOURCE-MANIFEST.json", MIB) == MANIFEST_PIN,
             "Pinned source manifest")
        manifest = json.loads((root / "SOURCE-MANIFEST.json").read_text(encoding="utf-8"))
        need(len(manifest["modules"]) == 14 and len(manifest["audits"]) == 12,
             "Exact project domain")
        before = project_inventory(root, manifest)
        receipt["before"] = write_json(output / "source-before.json", before, MIB)
        runtime_before = {"lean": file_identity(lean), "checker": file_identity(checker),
                          "shared_library": file_identity(shared)}
        need(runtime_before == manifest["runtime"]["binaries"], "Pinned native runtime")
        receipt["runtime_before"] = write_json(output / "runtime-before.json", runtime_before, MIB)
        library_before = library_inventory(library)
        receipt["library_before"] = write_json(output / "library-before.json", library_before)
        env = {"PATH": os.defpath, "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "TZ": "UTC",
               "LEAN_SYSROOT": str(sysroot),
               "LEAN_PATH": str(output / "objects") + os.pathsep + str(library),
               "LD_LIBRARY_PATH": str(library) + os.pathsep + str(sysroot / "lib"),
               "TMPDIR": str(output / "tmp")}
        version = run_command("00-version", [str(lean), "--version"], root, env, output,
                              receipt["commands"], wall=15, cpu=15)
        need((version / "stdout.txt").read_text(encoding="utf-8").strip() ==
             manifest["runtime"]["version"], "Exact Lean version")
        for index, row in enumerate(manifest["modules"]):
            rel = row["module"].replace(".", "/")
            target = output / "objects" / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            paths = [rel + ".olean", rel + ".ilean"]
            need(all(not (output / "objects" / x).exists() for x in paths),
                 "Inherited module object")
            argv = [str(lean), *FLAGS, "-o", str(target) + ".olean",
                    "-i", str(target) + ".ilean", row["path"]]
            command = run_command("compile-" + str(index).zfill(2), argv, root, env,
                                  output, receipt["commands"])
            remember_objects(paths)
            receipt["axiom_observations"].append(
                {"module": row["module"], "phase": "compile",
                 **axiom_observations(command, row["axiom_queries"])})
        for index, row in enumerate(manifest["modules"]):
            run_command("replay-" + str(index).zfill(2), [str(checker), row["module"]],
                        root, env, output, receipt["commands"])
        for index, row in enumerate(manifest["audits"]):
            rel = "audits/" + row["module"].split(".")[-1] + "/ImportedAudit"
            target = output / "objects" / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            paths = [rel + ".olean", rel + ".ilean"]
            need(all(not (output / "objects" / x).exists() for x in paths), "Inherited audit object")
            argv = [str(lean), *FLAGS, "-o", str(target) + ".olean",
                    "-i", str(target) + ".ilean", row["path"]]
            command = run_command("audit-" + str(index).zfill(2), argv, root, env,
                                  output, receipt["commands"])
            remember_objects(paths)
            receipt["axiom_observations"].append(
                {"module": row["module"], "phase": "imported-audit",
                 **axiom_observations(command, row["axiom_queries"])})
        objects = output_inventory(output / "objects", set(produced_objects))
        need(objects == produced_objects, "Native objects changed after creation")
        receipt["objects"] = write_json(output / "objects.json", objects, MIB)
        need(len(receipt["commands"]) == 41 and len(objects) == 52,
             "Exact verification command/object count")
        receipt["status"] = "COMPLETE_ISOLATED_PROJECT_VERIFICATION"
    except BaseException as error:
        receipt["error"] = type(error).__name__ + ": " + str(error)
    finally:
        try:
            if manifest is not None and receipt["before"] is not None:
                after = project_inventory(root, manifest)
                receipt["after"] = write_json(output / "source-after.json", after, MIB)
                receipt["source_unchanged"] = after == before
            if runtime_before is not None:
                runtime_after = {"lean": file_identity(lean), "checker": file_identity(checker),
                                 "shared_library": file_identity(shared)}
                receipt["runtime_after"] = write_json(output / "runtime-after.json", runtime_after, MIB)
                receipt["runtime_unchanged"] = runtime_after == runtime_before
            if library_before is not None:
                library_after = library_inventory(library)
                receipt["library_after"] = write_json(output / "library-after.json", library_after)
                receipt["library_unchanged"] = library_after == library_before
        except BaseException as error:
            receipt["error"] = (receipt["error"] or "") + "; final inventory: " + type(error).__name__ + ": " + str(error)
        if receipt["error"] is not None or not all(receipt[k] for k in
                ["source_unchanged", "runtime_unchanged", "library_unchanged"]):
            receipt["status"] = "FAILED"
        receipt["passed"] = receipt["status"] == "COMPLETE_ISOLATED_PROJECT_VERIFICATION"
        receipt_pin = write_json(output / "receipt.json", receipt, 4 * MIB)
        print(json.dumps({"status": receipt["status"], "receipt": receipt_pin,
                          "commands": len(receipt["commands"]),
                          "active_canonical_verification": False}, sort_keys=True))
    return 0 if receipt["passed"] else 1

if __name__ == "__main__":
    raise SystemExit(main())
