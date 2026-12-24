#!/usr/bin/env python3
"""UNEXECUTED DRAFT: disabled Global3/9 standalone gate; no old build/download."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import shutil
import signal
import stat
import subprocess
import sys
import time

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED_BINDINGS = ("original74Joint16", "original17Head3", "original10Prior2_9", "StrongEntry184")
EXPECTED_COUNTS = (4, 1, 4)
TOOLCHAIN = "leanprover/lean4:v4.19.0"
MEMORY_BYTES, WALL_SECONDS, STACK_BYTES = 8 * 1024**3, 1200, 64 * 1024**2


def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def sha(value):
    if not isinstance(value, str) or re.fullmatch(r"[0-9a-f]{64}", value) is None:
        raise RuntimeError("Missing exact SHA256 binding")
    return value


def rel(value):
    if not isinstance(value, str):
        raise RuntimeError("Expected relative path")
    p = PurePosixPath(value)
    if p.is_absolute() or ".." in p.parts or "\\" in value or str(p) != value:
        raise RuntimeError("Unsafe/noncanonical relative path: " + value)
    return Path(*p.parts)


def module_path(module, suffix):
    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+", module) is None:
        raise RuntimeError("Invalid module identifier")
    return rel(module.replace(".", "/") + suffix)


def regular(path):
    path = Path(path)
    return path.is_file() and not path.is_symlink() and path.resolve(strict=True) == path


def check_file(root, spec):
    path = root / rel(spec["file"])
    if not regular(path) or digest(path) != sha(spec["sha256"]):
        raise RuntimeError("Frozen evidence/input mismatch: " + str(path))
    return path


def project(module):
    return module.startswith(("P196.", "P196Research13."))


def imports(source):
    clean, depth, i = [], 0, 0
    while i < len(source):
        pair = source[i:i+2]
        if depth:
            if pair == "/-":
                depth += 1
                i += 2
            elif pair == "-/":
                depth -= 1
                i += 2
            else:
                if source[i] == "\n":
                    clean.append("\n")
                i += 1
        elif pair == "/-":
            depth = 1
            i += 2
        elif pair == "--":
            end = source.find("\n", i)
            i = len(source) if end == -1 else end
        else:
            clean.append(source[i])
            i += 1
    result = []
    for line in "".join(clean).splitlines():
        line = line.strip()
        if not line or line == "prelude":
            continue
        match = re.match(r"^import\s+(.+)$", line)
        if match is None:
            break
        for name in match.group(1).split():
            if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", name) is None:
                raise RuntimeError("Unsupported header import syntax")
            if not (project(name) or name in ("Init", "Std", "Lean")
                    or name.startswith(("Init.", "Std.", "Lean."))):
                raise RuntimeError("Unbound import namespace: " + name)
            result.append(name)
    return result


def limits():
    os.setsid()
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY_BYTES,) * 2)
    resource.setrlimit(resource.RLIMIT_CPU, (WALL_SECONDS,) * 2)
    resource.setrlimit(resource.RLIMIT_STACK, (STACK_BYTES,) * 2)


def parse_axioms(text, target):
    result = {}
    for name in target["endpoints"]:
        aliases = {name, target["audit_print_names"][name]}
        alternatives = "|".join(re.escape("'" + n + "'") for n in sorted(aliases))
        pattern = r"(?:" + alternatives + r") (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
        hits = list(re.finditer(pattern, text))
        if len(hits) != 1:
            raise RuntimeError("Expected exactly one actual axiom report: " + name)
        axioms = [a.strip() for a in (hits[0].group(1) or "").split(",") if a.strip()]
        if set(axioms) - ALLOWED_AXIOMS:
            raise RuntimeError("Forbidden axioms: " + name + " " + repr(axioms))
        result[name] = axioms
    reports = re.findall(r"'[^']+' (?:depends on axioms: \[[^\]]*\]|does not depend on any axioms)", text)
    if len(reports) != len(target["endpoints"]):
        raise RuntimeError("Unexpected/duplicate audit axiom report")
    return result


EXACT_TARGETS = (
 ("P196.Direct196Nongrowth.OneNineEntryFrontier",
  "8913487d55fcd2401cb4d855011ae1a800116462c7143995086b251fb0a1776e",
  "5ba73d56e6718213d1ee3ab38aa01165decb3741e565595fc3fce83123cc44ab"),
 ("P196.Direct196Nongrowth.ThreeEntryEarlierGrowth",
  "384ead703ae922670a3fc1e93ef5e57e6664ac27a194e1858af8023be87574dc",
  "e4e715314a23be15d21ad0c945f6842294d00c9a4e78c47e9e5218dcbf06519e"),
 ("P196.Direct196Nongrowth.OneNineClockFrontier",
  "bceb4e6adf93834b63288c2a9a9138de7dc8ee2ffb565b358e6e3452c5f61df4",
  "ab57e6603f450e021e4a7f4495720c0c84af15080bf8d10568834c5689dc2f0b"),
)



def preflight(packet, pins):
    if pins.get("schema") != 1 or pins.get("toolchain") != TOOLCHAIN:
        raise RuntimeError("Gate schema/toolchain mismatch")
    if pins.get("context_conflicts") != []:
        raise RuntimeError("Unresolved same-source/different-object import contexts")
    targets = pins["targets"]
    exact = tuple((t["module"], t["source_sha256"], t["audit_sha256"]) for t in targets)
    if exact != EXACT_TARGETS or tuple(len(t["endpoints"]) for t in targets) != EXPECTED_COUNTS:
        raise RuntimeError("Frozen three source/audit pairs changed")
    if len(set(e for t in targets for e in t["endpoints"])) != 9:
        raise RuntimeError("Duplicate endpoint")
    frozen = {}
    needed = {"run_gate.py", "restore_imports.py", pins["closure"]["file"],
              pins["dependency_bindings"]["file"], pins["runtime"]["inventory"]["file"]}
    needed.update(t[k] for t in targets for k in ("source_file", "audit_file"))
    if not needed.issubset(pins["files"]):
        raise RuntimeError("Missing exact input pins")
    for name, expected in pins["files"].items():
        path = check_file(packet, {"file": name, "sha256": expected})
        frozen[str(path)] = expected
    if Path(__file__).resolve() != packet / "run_gate.py":
        raise RuntimeError("Controller is outside frozen packet")
    check_file(packet, pins["closure"])
    check_file(packet, pins["runtime"]["inventory"])
    bindings = json.loads(check_file(packet, pins["dependency_bindings"]).read_text())
    if bindings.get("status") != "original_acceptances_bound":
        raise RuntimeError("Original dependency acceptances remain unbound")
    compatibility = bindings.get("context_compatibility", {})
    if (compatibility.get("status") != "accepted_same_object_context"
            or compatibility.get("unresolved_conflicts") != []
            or not compatibility.get("records")):
        raise RuntimeError("Exact merged-object compatibility evidence remains unbound")
    if set(bindings["groups"]) != set(REQUIRED_BINDINGS):
        raise RuntimeError("Missing required original acceptance/closure group")
    for name, group in bindings["groups"].items():
        if group.get("status") != "accepted" or group.get("scope") != "original_acceptance":
            raise RuntimeError("Original acceptance pending: " + name)
        if not group.get("modules"):
            raise RuntimeError("Unbound original group module set: " + name)
        for key in ("original_receipt", "independent_review"):
            rel(group[key]["file"])
            sha(group[key]["sha256"])
    for target in targets:
        source = check_file(packet, {"file": target["source_file"], "sha256": target["source_sha256"]})
        audit = check_file(packet, {"file": target["audit_file"], "sha256": target["audit_sha256"]})
        frozen[str(source)] = target["source_sha256"]
        frozen[str(audit)] = target["audit_sha256"]
        if imports(source.read_text()) != target["source_imports"]:
            raise RuntimeError("Original source imports changed")
        if imports(audit.read_text()) != target["audit_imports"]:
            raise RuntimeError("Original audit imports changed")
        actual = re.findall(r"(?m)^#print axioms\s+(\S+)\s*$", audit.read_text())
        if actual != [target["audit_print_names"][n] for n in target["endpoints"]]:
            raise RuntimeError("Original audit report order changed")
    return targets, bindings, frozen


def bind_imports(packet, pins, targets, bindings, import_root, evidence, snapshot, frozen):
    intake_path = evidence / "intake.json"
    if not regular(intake_path):
        raise RuntimeError("Missing regular import intake")
    intake = json.loads(intake_path.read_text())
    frozen[str(intake_path)] = digest(intake_path)
    if intake.get("context_conflicts") != []:
        raise RuntimeError("Restored intake has unresolved or undeclared context conflicts")
    if intake.get("status") != "passed":
        raise RuntimeError("Accepted import restoration did not pass")
    rows = intake["modules"]
    count = pins["closure"]["expected_import_count"]
    indexed = {r["module"]: r for r in rows}
    names = [t["module"] for t in targets]
    expected = {module_path(n, ".olean").as_posix() for n in indexed}
    if len(rows) != count or len(indexed) != count or set(snapshot) != expected:
        raise RuntimeError("Exact import intake/snapshot count or key set mismatch")
    if set(indexed) & set(names):
        raise RuntimeError("New target already present in accepted imports")
    graph, plan = {}, {}
    for module, row in indexed.items():
        relative = module_path(module, ".olean").as_posix()
        target = import_root / rel(relative)
        source = evidence / module_path(module, ".lean")
        if str(target) != row["object_path"] or str(source) != row["source_path"]:
            raise RuntimeError("Unexpected literal source/object path: " + module)
        if (not regular(target) or not regular(source)
                or digest(target) != sha(snapshot[relative])
                or snapshot[relative] != sha(row["object_sha256"])
                or digest(source) != sha(row["source_sha256"])):
            raise RuntimeError("Accepted source/object binding mismatch: " + module)
        frozen[str(source)] = row["source_sha256"]
        dependencies = [n for n in imports(source.read_text()) if project(n)]
        if dependencies != [n for n in row["imports"] if project(n)]:
            raise RuntimeError("Restored source/import metadata mismatch: " + module)
        graph[module] = dependencies
        plan[relative] = {"target": str(target), "object_sha256": row["object_sha256"]}
    for spec in bindings["context_compatibility"]["records"]:
        path = check_file(evidence, spec)
        frozen[str(path)] = spec["sha256"]
    for name, group in bindings["groups"].items():
        if not set(group["modules"]).issubset(indexed):
            raise RuntimeError("Original acceptance group not contained in exact imports: " + name)
        for key in ("original_receipt", "independent_review"):
            path = check_file(evidence, group[key])
            frozen[str(path)] = group[key]["sha256"]
    for i, target in enumerate(targets):
        dependencies = [n for n in target["source_imports"] if project(n)]
        graph[target["module"]] = dependencies
        if any(n in names and names.index(n) >= i for n in dependencies):
            raise RuntimeError("New targets are not topologically ordered")
    reached, visiting = set(), set()

    def walk(module):
        if module in reached:
            return
        if module not in graph or module in visiting:
            raise RuntimeError("Missing/cyclic exact source dependency: " + module)
        visiting.add(module)
        for dependency in graph[module]:
            walk(dependency)
        visiting.remove(module)
        reached.add(module)

    for name in names:
        walk(name)
    if reached != set(indexed) | set(names):
        raise RuntimeError("Restored imports are not the exact transitive source closure")
    return plan, graph, intake


def install_links(root, plan):
    if any(root.iterdir()):
        raise RuntimeError("Unified object root must start empty")
    for name, row in sorted(plan.items()):
        path = root / rel(name)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.symlink_to(row["target"])


def check_state(root, plan, objects, files, partial=None):
    allowed = set(plan) | set(objects)
    if partial is not None:
        allowed.add(partial)
    dirs = {p.as_posix() for n in allowed for p in rel(n).parents if p.as_posix() != "."}
    failures, entries = [], list(root.rglob("*"))
    for path in entries:
        name = path.relative_to(root).as_posix()
        if name in plan:
            row = plan[name]
            if (not path.is_symlink() or os.readlink(path) != row["target"]
                    or str(path.resolve(strict=True)) != row["target"]):
                failures.append("link:" + name)
        elif name in objects or name == partial:
            if not regular(path):
                failures.append("new-object-kind:" + name)
        elif name not in dirs or not path.is_dir() or path.is_symlink():
            failures.append("unexpected-entry:" + name)
    for name, row in plan.items():
        link, target = root / rel(name), Path(row["target"])
        if (not link.is_symlink() or not regular(target)
                or digest(target) != row["object_sha256"]):
            failures.append("accepted-object:" + name)
    for name, expected in objects.items():
        path = root / rel(name)
        if not regular(path) or digest(path) != expected:
            failures.append("new-object:" + name)
    for name, expected in files.items():
        path = Path(name)
        if not regular(path) or digest(path) != expected:
            failures.append("frozen-input:" + name)
    link_count = sum(p.is_symlink() for p in entries)
    if link_count != len(plan):
        failures.append("link-count")
    return {"status": "passed" if not failures else "failed",
            "accepted_import_count": len(plan), "actual_link_count": link_count,
            "new_object_hashes": dict(objects), "failures": failures}


def main():
    if len(sys.argv) != 3:
        raise RuntimeError("Usage: run_gate.py PACKET NEW_WORK_DIRECTORY")
    packet = Path(sys.argv[1]).resolve(strict=True)
    pins_path = packet / "gate_pins.json"
    pins = json.loads(pins_path.read_text())
    if pins.get("enabled") is not True:
        print(json.dumps({"status": "disabled", "native_processes_started": 0,
                          "required_bindings": list(REQUIRED_BINDINGS)}), flush=True)
        return 2
    targets, bindings, frozen = preflight(packet, pins)
    frozen[str(pins_path)] = digest(pins_path)
    work = Path(sys.argv[2]).absolute()
    import_root = Path(os.environ["P196_GLOBAL39_IMPORT_ROOT"]).absolute()
    cache_root = Path(os.environ["P196_GLOBAL39_CACHE_ROOT"]).resolve(strict=True)
    if (import_root == work or work in import_root.parents or import_root in work.parents
            or work.resolve() != work or import_root.resolve() != import_root):
        raise RuntimeError("Accepted objects require a separate canonical physical root")
    work.mkdir(parents=True, exist_ok=False)
    source_root, object_root, output = work / "lean", work / "objects", work / "evidence"
    for path in (source_root, object_root, output):
        path.mkdir()
    record = {"status": "running", "source_commit": os.environ.get("GITHUB_SHA"),
              "source_ancestry": pins["source_ancestry"], "pins_sha256": digest(pins_path),
              "targets": [], "stages": [], "native_processes_started": 0,
              "canonical_activation": False}
    plan, objects, runtime_context = None, {}, None

    def save():
        (output / "run.json").write_text(json.dumps(record, indent=2) + "\n")

    def postcheck(partial=None):
        result = check_state(object_root, plan, objects, frozen, partial)
        if runtime_context is not None:
            result["runtime"] = verify_runtime_inventory(*runtime_context)
            if result["runtime"]["status"] != "passed":
                result["status"] = "failed"
        record["latest_postcheck"] = result
        save()
        if result["status"] != "passed":
            raise RuntimeError("Frozen source/object/link/runtime identity changed")
        return result

    save()
    try:
        from restore_imports import restore_accepted_imports
        evidence_root = output / "imports"
        snapshot = restore_accepted_imports(packet, cache_root, import_root, evidence_root)
        plan, graph, intake = bind_imports(
            packet, pins, targets, bindings, import_root, evidence_root, snapshot, frozen)
        record["accepted_import_snapshot"] = snapshot
        record["accepted_import_links"] = plan
        record["accepted_import_count"] = len(snapshot)
        record["intake_sha256"] = digest(evidence_root / "intake.json")
        record["source_graph"] = graph
        install_links(object_root, plan)
        for target in targets:
            source = source_root / module_path(target["module"], ".lean")
            audit = source_root / "Audits" / (target["module"].split(".")[-1] + ".lean")
            source.parent.mkdir(parents=True, exist_ok=True)
            audit.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(packet / rel(target["source_file"]), source)
            shutil.copyfile(packet / rel(target["audit_file"]), audit)
            frozen[str(source)] = target["source_sha256"]
            frozen[str(audit)] = target["audit_sha256"]
        runtime_root = Path(os.environ["P196_GLOBAL39_RUNTIME_ROOT"]).resolve(strict=True)
        sysroot = Path(os.environ["LEAN_SYSROOT"]).resolve(strict=True)
        compiler = sysroot / "bin/lean"
        checker = Path(os.environ["P196_GLOBAL39_CHECKER"]).resolve(strict=True)
        runtime = pins["runtime"]
        if (sysroot != runtime_root / "toolchain"
                or checker != runtime_root / "checker/.lake/build/bin/lean4checker"):
            raise RuntimeError("Lean/checker paths must belong to the full exported runtime")
        if runtime_root == work or runtime_root in work.parents or work in runtime_root.parents:
            raise RuntimeError("Exported runtime must be physically separate")
        for path, expected in (
            (compiler, runtime["compiler_sha256"]),
            (sysroot / "lib/lean/libleanshared.so", runtime["libleanshared_sha256"]),
            (checker, runtime["checker_binary_sha256"]),
        ):
            if not regular(path) or digest(path) != sha(expected):
                raise RuntimeError("Pinned compiler/library/checker mismatch")
            frozen[str(path)] = expected
        runtime_context = prepare_runtime_inventory(packet, runtime, runtime_root, output)
        record["runtime_inventory_before_native"] = verify_runtime_inventory(*runtime_context)
        if record["runtime_inventory_before_native"]["status"] != "passed":
            raise RuntimeError("Full pinned runtime identity failed before any Lean process")
        version = subprocess.check_output([str(compiler), "--version"], text=True,
                                          timeout=30, preexec_fn=limits).strip()
        record["version_probes"] = 1
        if version != runtime["compiler_version"]:
            raise RuntimeError("Pinned Lean4.19 version mismatch")
        env = dict(os.environ, LEAN_PATH=str(object_root), LEAN_NUM_THREADS="1")
        record["lean_path"] = str(object_root)
        record["runtime"] = runtime
        postcheck()

        def stage(target, stage_name, command, new_object=None):
            label = target["module"].split(".")[-1] + "." + stage_name
            log = output / (label + ".log")
            row = {"module": target["module"], "stage": stage_name, "command": command,
                   "cwd": str(source_root), "log": log.name, "status": "running"}
            record["stages"].append(row)
            record["native_launch_attempts"] = record.get("native_launch_attempts", 0) + 1
            save()
            started = time.monotonic()
            try:
                with log.open("wb") as stream:
                    proc = subprocess.Popen(command, cwd=source_root, env=env, stdout=stream,
                                            stderr=subprocess.STDOUT, preexec_fn=limits)
                    record["native_processes_started"] += 1
                    save()
                    try:
                        row["returncode"] = proc.wait(timeout=WALL_SECONDS)
                    except subprocess.TimeoutExpired:
                        os.killpg(proc.pid, signal.SIGKILL)
                        proc.wait()
                        row["returncode"] = 124
                        row["timeout"] = True
            except OSError as exc:
                row["status"], row["returncode"] = "launch_failed", None
                row["launch_error"] = str(exc)
                row["seconds"] = time.monotonic() - started
                row["log_sha256"] = digest(log)
                save()
                postcheck()
                raise
            row["seconds"] = time.monotonic() - started
            row["log_sha256"] = digest(log)
            row["status"] = "passed" if row["returncode"] == 0 else "failed"
            if new_object is not None and row["returncode"] == 0:
                path = object_root / rel(new_object)
                if not regular(path):
                    raise RuntimeError("Compiler succeeded without the required regular object")
                objects[new_object] = digest(path)
            row["postcheck"] = postcheck(new_object if row["returncode"] != 0 else None)
            save()
            print(json.dumps(row), flush=True)
            if row["returncode"] != 0:
                raise RuntimeError("Actual stage failure: " + label)
            return log

        flags = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]
        for target in targets:
            name = target["module"]
            relative = module_path(name, ".olean").as_posix()
            obj = object_root / rel(relative)
            obj.parent.mkdir(parents=True, exist_ok=True)
            if obj.exists() or obj.is_symlink():
                raise RuntimeError("Refusing an existing new target object")
            postcheck()
            stage(target, "compile", [str(compiler), *flags, "-o", str(obj),
                                     module_path(name, ".lean").as_posix()], relative)
            same_hash = objects[relative]
            stage(target, "official_replay", [str(checker), name])
            if digest(obj) != same_hash:
                raise RuntimeError("Same-object replay identity changed")
            audit = "Audits/" + name.split(".")[-1] + ".lean"
            log = stage(target, "imported_audit", [str(compiler), *flags, audit])
            axioms = parse_axioms(log.read_text(), target)
            if digest(obj) != same_hash:
                raise RuntimeError("Same-object imported audit identity changed")
            record["targets"].append({"module": name, "status": "passed",
                                      "source_sha256": target["source_sha256"],
                                      "audit_sha256": target["audit_sha256"],
                                      "object_sha256": same_hash, "endpoint_axioms": axioms})
            save()
        postcheck()
        if len(record["targets"]) != 3 or record["native_processes_started"] != 9:
            raise RuntimeError("Unexpected target/native-stage count")
        record["status"] = "passed"
        record["scope"] = (
            "Exactly three new modules and their nine original imported public-type/axiom audits; "
            "accepted imports reused unchanged without old proof compilation/replay. "
            "Canonical repository integration remains separate."
        )
        save()
        return 0
    except Exception as exc:
        record["status"], record["failure"] = "failed", str(exc)
        if plan is not None:
            try:
                record["failure_postcheck"] = check_state(object_root, plan, objects, frozen)
                if runtime_context is not None:
                    record["failure_runtime_postcheck"] = verify_runtime_inventory(*runtime_context)
            except Exception as extra:
                record["failure_postcheck"] = {"status": "failed", "failure": str(extra)}
        save()
        raise


RUNTIME_PARENT_DIRS = (
    "runtime/checker", "runtime/toolchain", "runtime/system-libraries",
    "runtime/system-libraries/usr", "runtime/system-libraries/usr/lib",
    "runtime/system-libraries/usr/lib/x86_64-linux-gnu",
)
RUNTIME_FIELDS = {
    "file": {"bytes", "mode", "path", "sha256", "source", "type"},
    "directory": {"mode", "path", "source", "type"},
    "symlink": {"path", "source", "source_target", "target", "type"},
}


def runtime_path(root, name):
    parts = rel(name).parts
    if len(parts) < 2 or parts[0] != "runtime":
        raise RuntimeError("Runtime path requires runtime/ prefix")
    return root.joinpath(*parts[1:])


def prepare_runtime_inventory(packet, runtime, runtime_root, output):
    manifest_path = check_file(packet, runtime["inventory"])
    raw = json.loads(manifest_path.read_text())
    if (raw.get("schema") != "p196-runtime-export-v1" or raw["toolchain"] != TOOLCHAIN
            or raw["checker_commit"] != runtime["checker_source_commit"]
            or raw["checker_sha256"] != runtime["checker_binary_sha256"]
            or raw["lean_sha256"] != runtime["compiler_sha256"]):
        raise RuntimeError("Original runtime identity header mismatch")
    if (raw["checker_path"] != "runtime/checker/.lake/build/bin/lean4checker"
            or raw["lean_path"] != "runtime/toolchain/bin/lean"
            or raw["git_metadata_excluded"] is not True
            or raw["host_libraries_policy"] != "preserved for provenance; no host-library substitution"
            or runtime.get("inventory_codec") != "p196-runtime-export-v1-exact-fields"):
        raise RuntimeError("Original runtime representation/policy mismatch")
    expected, counts = {}, {"file": 0, "directory": 0, "symlink": 0}
    for row in raw["files"]:
        kind, name = row["type"], row["path"]
        if kind not in RUNTIME_FIELDS or set(row) != RUNTIME_FIELDS[kind]:
            raise RuntimeError("Undeclared or missing original runtime fields")
        runtime_path(runtime_root, name)
        if name in expected or name in RUNTIME_PARENT_DIRS:
            raise RuntimeError("Duplicate or misclassified runtime record")
        if not isinstance(row["source"], str) or not row["source"].startswith("/"):
            raise RuntimeError("Invalid original source provenance")
        if kind in ("file", "directory") and (type(row["mode"]) is not int or row["mode"] not in (420, 493)):
            raise RuntimeError("Original numeric permission mode changed")
        if kind == "file":
            sha(row["sha256"])
            if type(row["bytes"]) is not int or row["bytes"] < 0:
                raise RuntimeError("Invalid original byte count")
        if kind == "symlink" and not all(isinstance(row[k], str) for k in ("target", "source_target")):
            raise RuntimeError("Invalid literal symlink provenance/target")
        expected[name], counts[kind] = row, counts[kind] + 1
    if counts != {"file": 4672, "directory": 461, "symlink": 12} or len(expected) != 5145:
        raise RuntimeError("Original complete runtime counts mismatch")
    parents = {}
    for name in RUNTIME_PARENT_DIRS:
        path = runtime_path(runtime_root, name)
        info = path.lstat()
        if not stat.S_ISDIR(info.st_mode) or path.is_symlink():
            raise RuntimeError("Hydrator parent is not a normal directory: " + name)
        parents[name] = {"path": name, "type": "directory", "mode": stat.S_IMODE(info.st_mode)}
    return runtime_root, expected, parents, runtime["inventory"], output


def verify_runtime_inventory(root, expected, parents, inventory_pin, output):
    paths = {}
    for current, directories, files in os.walk(root, followlinks=False):
        for name in directories + files:
            path = Path(current) / name
            paths["runtime/" + path.relative_to(root).as_posix()] = path
    allowed = set(expected) | set(parents)
    missing, extra = sorted(allowed - set(paths)), sorted(set(paths) - allowed)
    actual, actual_parents, changed = {}, {}, []
    for name, path in sorted(paths.items()):
        if name not in allowed:
            continue
        info = path.lstat()
        kind = ("file" if stat.S_ISREG(info.st_mode) else
                "directory" if stat.S_ISDIR(info.st_mode) else
                "symlink" if stat.S_ISLNK(info.st_mode) else "unsupported")
        if name in parents:
            row = {"path": name, "type": kind, "mode": stat.S_IMODE(info.st_mode)}
            actual_parents[name] = row
            if row != parents[name]:
                changed.append(name + ":parent-directory")
            continue
        wanted = expected[name]
        if kind != wanted["type"]:
            changed.append(name + ":type")
            continue
        # source/source_target are pinned archival provenance, not relocated paths.
        row = {"path": name, "type": kind, "source": wanted["source"]}
        if kind == "file":
            row.update(bytes=info.st_size, mode=stat.S_IMODE(info.st_mode), sha256=digest(path))
        elif kind == "directory":
            row["mode"] = stat.S_IMODE(info.st_mode)
        elif kind == "symlink":
            row.update(source_target=wanted["source_target"], target=os.readlink(path))
        actual[name] = row
        if row != wanted:
            changed.append(name + ":declared-fields")
    canonical = lambda rows: json.dumps(rows, sort_keys=True, separators=(",", ":")).encode()
    passed = (not missing and not extra and not changed and actual == expected
              and actual_parents == parents and len(paths) == 5151)
    result = {"status": "passed" if passed else "failed",
              "manifest_sha256": inventory_pin["sha256"],
              "declared_records": 5145, "actual_entries": len(paths),
              "declared_regular_files": 4672, "hydrator_parent_directories": actual_parents,
              "expected_records_sha256": hashlib.sha256(canonical(expected)).hexdigest(),
              "actual_records_sha256": hashlib.sha256(canonical(actual)).hexdigest(),
              "missing": missing, "extra": extra, "changed": changed,
              "provenance_fields": "Original source/source_target retained from the exact pinned manifest."}
    if not passed:
        (output / "actual_runtime_inventory.json").write_text(json.dumps(
            {"records": actual, "hydrator_parents": actual_parents}, indent=2) + "\n")
    return result


def bind_compatibility_inputs(import_root, evidence_root, snapshot, expected_modules, frozen_files):
    """Seven restored inputs only; this does not mark their mixed context accepted."""
    intake_path = evidence_root / "intake.json"
    if not regular(intake_path):
        raise RuntimeError("Missing compatibility intake")
    intake = json.loads(intake_path.read_text())
    if intake.get("status") != "inputs_restored":
        raise RuntimeError("Compatibility inputs require their separate restoration status")
    rows = intake["modules"]
    modules = {r["module"] for r in rows}
    if len(rows) != 7 or len(modules) != 7 or modules != set(expected_modules):
        raise RuntimeError("Compatibility helper permits exactly the reviewed seven modules")
    expected_paths = {module_path(n, ".olean").as_posix() for n in modules}
    if set(snapshot) != expected_paths:
        raise RuntimeError("Compatibility snapshot key mismatch")
    frozen_files[str(intake_path)] = digest(intake_path)
    plan, graph = {}, {}
    for row in rows:
        module = row["module"]
        name = module_path(module, ".olean").as_posix()
        obj = import_root / rel(name)
        source = evidence_root / module_path(module, ".lean")
        if str(obj) != row["object_path"] or str(source) != row["source_path"]:
            raise RuntimeError("Compatibility literal path mismatch")
        if (not regular(obj) or not regular(source)
                or digest(obj) != sha(snapshot[name])
                or snapshot[name] != sha(row["object_sha256"])
                or digest(source) != sha(row["source_sha256"])):
            raise RuntimeError("Compatibility source/object identity mismatch")
        frozen_files[str(source)] = row["source_sha256"]
        dependencies = [n for n in imports(source.read_text()) if project(n)]
        if (dependencies != [n for n in row["imports"] if project(n)]
                or not set(dependencies).issubset(modules)):
            raise RuntimeError("Seven-input compatibility closure mismatch")
        graph[module] = dependencies
        plan[name] = {"target": str(obj), "object_sha256": row["object_sha256"]}
    return plan, graph, intake


if __name__ == "__main__":
    sys.exit(main())
