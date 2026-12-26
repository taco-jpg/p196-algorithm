#!/usr/bin/env python3
"""Inactive exact original18 standalone component. No downloader or activation."""
from pathlib import Path, PurePosixPath
import base64
import hashlib
import json
import math
import os
import re
import resource
import signal
import stat
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
SCOPE_GIT = "e167ee7ee31a54fedd25ba7c03b58eb6ca40ed3f"
SCOPE_SHA256 = "72fd3eaab6da42082c63422c19d8267b60b2c1092bdb223719de221c81e08ae4"
FLAGS = ["-j1", "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true"]
MODES = {"REGENERATE_FOUR_EXACT_ESTABLISHED_SOURCES",
         "REUSE_ALL_FOUR_EXACT_HISTORICAL_OBJECTS"}
WORK_NAME = "p196-original18-standalone"
REPOSITORY = "taco-jpg/p196-algorithm"
MAX_OBJECT = 512 * 1024 * 1024


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def safe_relative(value):
    require(isinstance(value, str) and value and "\\" not in value, "Bad relative path")
    p = PurePosixPath(value)
    require(not p.is_absolute() and str(p) == value
            and all(x not in ("", ".", "..") for x in p.parts), "Unsafe relative path")
    return Path(*p.parts)


def root_directory(value):
    require(isinstance(value, str) and Path(value).is_absolute(), "Root must be absolute")
    p = Path(value)
    for q in reversed([p, *p.parents]):
        st = q.lstat()
        require(stat.S_ISDIR(st.st_mode) and not q.is_symlink(), "Root component is not a directory")
    return p.resolve(strict=True)


def regular_path(root, relative):
    p = root / safe_relative(relative)
    cursor = root
    for part in safe_relative(relative).parts[:-1]:
        cursor = cursor / part
        st = cursor.lstat()
        require(stat.S_ISDIR(st.st_mode) and not cursor.is_symlink(), "Input parent is not a directory")
    st = p.lstat()
    require(stat.S_ISREG(st.st_mode) and not p.is_symlink(), "Missing regular file: " + relative)
    return p


def stat_tuple(st):
    return (st.st_dev, st.st_ino, st.st_mode, st.st_size,
            st.st_mtime_ns, st.st_ctime_ns, st.st_nlink)


def file_record(path, maximum=MAX_OBJECT, retain=False):
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and not path.is_symlink(), "Nonregular file")
    require(0 <= before.st_size <= maximum, "File exceeds explicit byte bound")
    sha = hashlib.sha256()
    git = hashlib.sha1(("blob " + str(before.st_size) + "\0").encode("ascii"))
    chunks = [] if retain else None
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
        require(stat_tuple(os.fstat(stream.fileno())) == stat_tuple(before), "File changed before read")
        total = 0
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            total += len(chunk)
            require(total <= maximum, "File grew beyond byte bound")
            sha.update(chunk)
            git.update(chunk)
            if retain:
                chunks.append(chunk)
        after_fd = os.fstat(stream.fileno())
    after = path.lstat()
    require(total == before.st_size and stat_tuple(before) == stat_tuple(after_fd)
            and stat_tuple(after_fd) == stat_tuple(after), "File changed during read")
    record = {"bytes": total, "sha256": sha.hexdigest(), "git_blob": git.hexdigest(),
              "device": after.st_dev, "inode": after.st_ino, "mode": after.st_mode,
              "size": after.st_size, "mtime_ns": after.st_mtime_ns,
              "ctime_ns": after.st_ctime_ns, "links": after.st_nlink}
    return (record, b"".join(chunks)) if retain else record


def byte_identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(("blob " + str(len(raw)) + "\0").encode("ascii") + raw).hexdigest()}


def require_identity(actual, expected, label):
    require(actual["bytes"] == expected["bytes"] and actual["sha256"] == expected["sha256"],
            "Wrong bytes/SHA256: " + label)
    g = expected.get("git_blob", expected.get("computed_git_blob"))
    if g is not None:
        require(actual["git_blob"] == g, "Wrong Git identity: " + label)


def read_pinned(root, relative, expected, maximum, protected):
    path = regular_path(root, relative)
    record, raw = file_record(path, maximum, True)
    require_identity(record, expected, relative)
    protected[str(path)] = record
    return raw


def load_json(raw, label):
    try:
        return json.loads(raw.decode("utf-8", errors="strict"))
    except Exception as error:
        raise RuntimeError("Invalid raw JSON: " + label) from error


def write_new(path, raw, readonly=False):
    path.parent.mkdir(parents=True, exist_ok=True)
    require(not path.exists() and not path.is_symlink(), "Refusing existing output: " + str(path))
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    if readonly:
        path.chmod(0o444)


def write_json(path, value):
    write_new(path, (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8"))


def source_pin(row):
    return {"bytes": row["bytes"], "sha256": row["sha256"], "git_blob": row["git_blob"]}


def load_scope():
    raw = (HERE / "scope.json").read_bytes()
    identity = byte_identity(raw)
    require(identity["git_blob"] == SCOPE_GIT and identity["sha256"] == SCOPE_SHA256,
            "Immutable standalone scope changed")
    scope = load_json(raw, "scope")
    require(scope["schema"] == "p196-original18-six-source-standalone-scope-v1", "Wrong scope")
    require(scope["counts"]["new_targets"] == 6 and scope["counts"]["new_endpoints"] == 8
            and scope["counts"]["new_arguments"] == 110, "Wrong fresh scope")
    require(len(scope["source_nodes"]) == 25 and len(scope["accepted_dependencies"]) == 15
            and len(scope["infrastructure"]) == 4 and len(scope["targets"]) == 6, "Wrong source partition")
    require(sum(len(x["endpoints"]) for x in scope["targets"]) == 8, "Incomplete full endpoint list")
    require(sum(s["explicit_arguments"] for t in scope["targets"] for s in t["full_statements"]) == 110,
            "Full caller arguments changed")
    require(scope["ledger_written"] is False and scope["trace_synthesized"] is False
            and scope["canonical_verifier_invoked"] is False, "Standalone scope changed")
    return scope, raw


def load_binding(scope):
    raw = (HERE / "run-binding.json").read_bytes()
    b = load_json(raw, "Root run binding")
    require(b["schema"] == "p196-original18-standalone-root-binding-v1"
            and b["state"] == "ROOT_BOUND_FOR_STANDALONE_RUN", "Inactive unbound standalone component")
    require(b["supplier_mode"] in MODES, "Unreviewed supplier mode")
    for field in ("source_commit", "base_commit", "root_input_review"):
        require(isinstance(b[field], str) and re.fullmatch("[0-9a-f]{40}", b[field]), "Unbound " + field)
    require(b["attempt"] == 1 and type(b["run_id"]) is int and b["run_id"] > 0
            and type(b["job_id"]) is int and b["job_id"] > 0, "Unbound execution identity")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
            and os.environ.get("GITHUB_SHA") == b["source_commit"]
            and os.environ.get("GITHUB_RUN_ID") == str(b["run_id"])
            and os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Run identity differs")
    origin = b["input_origin"]
    require(isinstance(origin, dict) and origin["kind"] in
            ("ROOT_VERIFIED_CHILD_CARRIER", "ROOT_AUTHORIZED_EXISTING_LOCAL_CUSTODY"),
            "Missing exact local input authority")
    require(isinstance(origin["record_git_blob"], str)
            and re.fullmatch("[0-9a-f]{40}", origin["record_git_blob"]), "Unbound local custody record")
    require(origin.get("artifact_id") != scope["current291"]["forbidden_new_intake_artifact_id"],
            "Original291 is already allocated; reopening it is prohibited")
    if b["supplier_mode"] == "REUSE_ALL_FOUR_EXACT_HISTORICAL_OBJECTS":
        c = b["historical_compatibility_record"]
        require(isinstance(c, dict) and c["status"] == "EXACT_RUNTIME_AND_FOUR_OBJECTS_REVIEWED"
                and c["runtime_manifest_sha256"] == scope["runtime"]["manifest_sha256"]
                and set(c["objects"]) == {x["module"] for x in scope["infrastructure"]},
                "Historical reuse lacks complete exact runtime compatibility")
        for row in scope["infrastructure"]:
            require_identity(c["objects"][row["module"]], row["historical"]["expected_object"],
                             "historical compatibility " + row["module"])
    return b, raw


def validate_current291(scope, raw_by_path, ledger_raw):
    p = scope["current291"]
    a = load_json(raw_by_path[p["acceptance_path"]], "actual291 acceptance")
    c = load_json(raw_by_path[p["canonical_path"]], "actual291 canonical")
    f = load_json(raw_by_path[p["imported_path"]], "actual291 full imports")
    intake = load_json(raw_by_path[p["intake_path"]], "actual291 intake")
    ledger = load_json(ledger_raw, "whole genuine actual291 ledger")
    require(a["source_commit"] == p["source_commit"] and a["base_commit"] == p["base_commit"],
            "Wrong historical source/base")
    require(a["status"] == "TWENTYTWO_FIRST_AND_TWENTYFOUR_FULL_STATEMENTS_ACCEPTED"
            and c["status"] == "passed"
            and f["status"] == "ALL_TWENTYFOUR_FULL_IMPORTED_EXAMPLES_PASSED",
            "Historical acceptance not complete")
    require(all(c["phases"][x]["status"] == "passed"
                for x in ("rules", "build", "kernel_replay", "axioms")), "Historical native phase missing")
    keys = dict(a["retained_accepted_keys"])
    require(not set(keys).intersection(a["accepted_module_keys"]), "Historical key overlap")
    keys.update(a["accepted_module_keys"])
    require(keys == p["all_37_accepted_keys"] and len(keys) == 37, "Wrong actual291 key authority")
    require(a["first_same_object_replays"] == 22 and a["full_imported_examples"] == 24
            and a["explicit_arguments"] == 382 and a["synthetic_ledger_entries"] == 0,
            "Historical scope changed")
    require(p["foundation"] not in ledger and a["foundation_key_present_in_current_ledger"] is False,
            "Genuine Foundation absence lost")
    for module, key in keys.items():
        if module != p["foundation"]:
            require(ledger.get(module) == key, "Genuine ledger lost accepted key: " + module)
    require_identity(byte_identity(ledger_raw), a["current_ledger"], "genuine actual291 ledger")
    require(f["ledger_before"] == f["ledger_after"], "Historical imported ledger changed")
    require(f["all259_product_fingerprints_before"] == f["all259_product_fingerprints_after"]
            == a["all259_product_fingerprints"], "Historical final259 epoch differs")
    for row in scope["accepted_dependencies"]:
        name = row["module"]
        require(row["accepted_key"] == keys[name], "Accepted dependency key mismatch")
        current = a["all259_product_fingerprints"][row["original_member"]]
        require(current["bytes"] == row["object"]["bytes"]
                and current["sha256"] == row["object"]["sha256"], "Wrong accepted dependency bytes")
        path = next(n["canonical_path"] for n in scope["source_nodes"] if n["module"] == name)
        expected = next(n for n in scope["source_nodes"] if n["module"] == name)
        old = intake["protected_sources"]["files"][path]
        require(old["computed_git_blob"] == expected["git_blob"]
                and old["sha256"] == expected["sha256"], "Historical dependency source mismatch")
    return {"status": "EXACT_ACTUAL291_AUTHORITY_REUSED",
            "raw_ledger_identity": byte_identity(ledger_raw), "selected_dependencies": 15,
            "all_historical_accepted_keys": 37, "new_replays": 0, "new_mathematical_credit": 0}


def runtime_inventory(scope, runtime_root, full=True, prior=None):
    rt = scope["runtime"]
    manifest_path = regular_path(runtime_root, rt["manifest_relative_path"])
    manifest_record, raw = file_record(manifest_path, 8 * 1024 * 1024, True)
    require(manifest_record["sha256"] == rt["manifest_sha256"], "Wrong complete runtime manifest")
    mf = load_json(raw, "runtime manifest")
    require(mf["checker_commit"] == rt["checker_commit"]
            and mf["p196_compilations"] == 0 and mf["p196_replays"] == 0,
            "Wrong official runtime provenance")
    seen = set()
    records = {}
    regular = 0
    for item in mf["files"]:
        name = item["path"]
        require(name not in seen and safe_relative(name).parts[0] == "runtime",
                "Duplicate or misplaced runtime member")
        seen.add(name)
        path = runtime_root / safe_relative(name)
        if item["type"] == "file":
            path = regular_path(runtime_root, name)
            if full:
                rec = file_record(path, max(MAX_OBJECT, item["bytes"]))
                require_identity(rec, item, name)
            else:
                require(prior is not None and name in prior, "Missing prior runtime identity")
                rec = prior[name]
                st = path.lstat()
                require((st.st_dev, st.st_ino, st.st_mode, st.st_size,
                         st.st_mtime_ns, st.st_ctime_ns, st.st_nlink) ==
                        (rec["device"], rec["inode"], rec["mode"], rec["size"],
                         rec["mtime_ns"], rec["ctime_ns"], rec["links"]),
                        "Runtime changed during native stages")
            records[name] = rec
            regular += 1
        elif item["type"] == "symlink":
            require(path.is_symlink() and os.readlink(path) == item["target"], "Runtime symlink differs")
            require(path.resolve(strict=True).is_relative_to(runtime_root), "Runtime symlink escapes root")
            records[name] = {"type": "symlink", "target": item["target"]}
        else:
            require(item["type"] == "directory" and path.is_dir() and not path.is_symlink(),
                    "Unexpected runtime member type")
    require(regular == rt["regular_file_count"] == 4672, "Incomplete runtime inventory")
    actual_leaves = set()
    for directory, dirs, names in os.walk(runtime_root / "runtime", followlinks=False):
        for name in [*dirs, *names]:
            path = Path(directory) / name
            if path.is_symlink() or path.is_file():
                actual_leaves.add(path.relative_to(runtime_root).as_posix())
    expected_leaves = {x["path"] for x in mf["files"] if x["type"] in ("file", "symlink")}
    require(actual_leaves == expected_leaves, "Unexpected runtime file or missing runtime leaf")
    for relative, expected in ((rt["lean_relative_path"], rt["lean_sha256"]),
                               (rt["checker_relative_path"], rt["checker_sha256"])):
        require(records[relative]["sha256"] == expected
                and os.access(runtime_root / safe_relative(relative), os.X_OK), "Wrong executable")
    for row in rt["standard_imports"]:
        require(records[row["relative_path"]]["sha256"] == row["sha256"], "Standard object differs")
    return records, raw, manifest_record


def observed_axioms(raw, expected, allowed):
    text = raw.decode("utf-8", errors="strict")
    values = {}
    for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text):
        require(name not in values, "Duplicate printed axiom endpoint")
        values[name] = sorted(x.strip() for x in axioms.split(",") if x.strip())
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        require(name not in values, "Duplicate axiom-free endpoint")
        values[name] = []
    require(set(values) == set(expected), "Incomplete or unexpected printed axioms")
    require(all(set(x) <= set(allowed) for x in values.values()), "Disallowed axiom")
    return values


class StandaloneGate:
    def __init__(self, scope, scope_raw, binding, binding_raw):
        self.scope = scope
        self.binding = binding
        self.mode = binding["supplier_mode"]
        self.limits = scope["limits"]
        self.tmp = root_directory(os.environ["RUNNER_TEMP"])
        self.inputs = root_directory(binding["input_root"])
        self.runtime = root_directory(binding["runtime_root"])
        self.work = self.tmp / WORK_NAME
        require(not self.work.exists() and not self.work.is_symlink(), "Standalone work path already exists")
        require(self.inputs != self.runtime and not self.inputs.is_relative_to(self.work)
                and not self.runtime.is_relative_to(self.work)
                and not self.work.is_relative_to(self.inputs)
                and not self.work.is_relative_to(self.runtime), "Input root overlaps output work")
        self.work.mkdir(mode=0o700)
        self.context = self.work / "context"
        self.evidence = self.work / "evidence"
        self.context.mkdir()
        self.evidence.mkdir()
        write_new(self.evidence / "scope.original.json", scope_raw)
        write_new(self.evidence / "run-binding.original.json", binding_raw)
        self.protected_inputs = {}
        self.context_fixed = {}
        self.objects = {}
        self.infra_ready = {}
        self.accepted = {}
        self.stage_records = []
        self.compiler_records = {}
        self.started = time.monotonic()
        self.cpu_start = resource.getrusage(resource.RUSAGE_CHILDREN)
        self.cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {self.cpu})
        self.runtime_records = None
        self.carrier_record = None
        self.carrier_path = None
        self.status = "PREPARING"
        self.current_stage = None
        self.lean = self.runtime / safe_relative(scope["runtime"]["lean_relative_path"])
        self.checker = self.runtime / safe_relative(scope["runtime"]["checker_relative_path"])
        self.env = {
            "LEAN_PATH": str(self.context),
            "LEAN_SYSROOT": str(self.runtime / "runtime/toolchain"),
            "PATH": str(self.runtime / "runtime/toolchain/bin") + os.pathsep + os.defpath,
            "LC_ALL": "C", "LEAN_NUM_THREADS": "1", "KERNEL_REPLAY_JOBS": "1",
            "KERNEL_REPLAY_BATCH_SIZE": "1", "TMPDIR": str(self.tmp),
        }
        if os.environ.get("RUNNER_TRACKING_ID"):
            self.env["RUNNER_TRACKING_ID"] = os.environ["RUNNER_TRACKING_ID"]

    def remaining(self):
        left = self.limits["overall_wall_seconds"] - (time.monotonic() - self.started)
        require(left > 0, "Standalone overall wall budget exhausted")
        used = resource.getrusage(resource.RUSAGE_CHILDREN)
        cpu_used = used.ru_utime + used.ru_stime - self.cpu_start.ru_utime - self.cpu_start.ru_stime
        cpu_left = self.limits["overall_cpu_seconds"] - cpu_used
        require(cpu_left >= 1, "Standalone measured child CPU budget exhausted")
        return left, cpu_left

    def install(self, relative, raw, readonly=True):
        path = self.context / safe_relative(relative)
        write_new(path, raw, readonly)
        return file_record(path)

    def prepare(self):
        self.remaining()
        raw = {}
        for item in self.scope["exact_input_texts"]:
            body = read_pinned(self.inputs, item["path"], item, self.limits["small_input_bytes"],
                               self.protected_inputs)
            raw[item["path"]] = body
            write_new(self.evidence / "original-inputs" / safe_relative(item["path"]), body)
        p = self.scope["current291"]
        ledger_raw = read_pinned(self.inputs, p["ledger_input"], p["ledger"],
                                 self.limits["small_input_bytes"], self.protected_inputs)
        write_new(self.evidence / "original-inputs" / safe_relative(p["ledger_input"]), ledger_raw)
        self.current291_receipt = validate_current291(self.scope, raw, ledger_raw)
        write_json(self.evidence / "actual291-input-authority.json", self.current291_receipt)
        for node in self.scope["source_nodes"]:
            body = read_pinned(self.inputs, node["input_path"], source_pin(node),
                               self.limits["small_input_bytes"], self.protected_inputs)
            self.context_fixed[node["context_path"]] = self.install(node["context_path"], body)
        for row in [*self.scope["infrastructure"], *self.scope["targets"]]:
            body = read_pinned(self.inputs, row["audit_input"], row["audit"],
                               self.limits["small_input_bytes"], self.protected_inputs)
            body += row.get("audit_print_suffix", "").encode("utf-8")
            require_identity(byte_identity(body), row.get("audit_execution", row["audit"]),
                             row["module"] + " exact imported audit execution")
            self.context_fixed[row["context_audit"]] = self.install(row["context_audit"], body)
        for row in self.scope["accepted_dependencies"]:
            body = read_pinned(self.inputs, row["object_input"], row["object"],
                               row["object"]["bytes"], self.protected_inputs)
            self.objects[row["module"]] = self.install(row["context_object"], body)
        require(len(self.objects) == 15, "Wrong initial accepted-object count")
        if self.mode == "REUSE_ALL_FOUR_EXACT_HISTORICAL_OBJECTS":
            packet = load_json(raw[self.scope["historical"]["packet_path"]], "held historical packet")
            embedded = {x["path"]: x for x in packet["files"]}
            for row in self.scope["infrastructure"]:
                custody = row["historical"]["object_custody"]
                if custody is not None:
                    item = embedded[custody["packet_member"]]
                    require(item["encoding"] == "base64", "Expected explicit binary carrier")
                    body = base64.b64decode(item["content"].replace("\n", ""), validate=True)
                    require_identity(byte_identity(body), row["historical"]["expected_object"],
                                     row["module"] + " inherited object")
                else:
                    expected = row["historical"]["expected_object"]
                    body = read_pinned(self.inputs, row["optional_historical_input"], expected,
                                       expected["bytes"], self.protected_inputs)
                self.objects[row["module"]] = self.install(row["context_object"], body)
        self.runtime_records, runtime_raw, runtime_id = runtime_inventory(self.scope, self.runtime, True)
        write_new(self.evidence / "runtime_manifest.original.json", runtime_raw)
        write_json(self.evidence / "runtime-files.before.json", self.runtime_records)
        origin = self.binding["input_origin"]
        custody = self.binding["whole_current_carrier_custody"]
        if origin["kind"] == "ROOT_VERIFIED_CHILD_CARRIER":
            require(isinstance(custody, dict) and custody["artifact_id"] == origin["artifact_id"]
                    and custody["artifact_id"] != self.scope["current291"]["forbidden_new_intake_artifact_id"],
                    "Missing whole child-carrier custody")
            carrier_root = root_directory(custody["root"])
            self.carrier_path = regular_path(carrier_root, custody["relative_path"])
            require(0 < custody["bytes"] <= 8 * 1024 ** 3, "Unbounded current carrier")
            self.carrier_record = file_record(self.carrier_path, custody["bytes"])
            require_identity(self.carrier_record, custody, "whole authorized child carrier")
        else:
            require(custody is None, "Local-custody mode must not invent a provider carrier")
        self.before_context = self.context_snapshot()
        write_json(self.evidence / "prepared-inputs.json", {
            "schema": "p196-original18-standalone-preparation-v1",
            "status": "EXACT_LOCAL_INPUTS_PREPARED", "mode": self.mode,
            "source_commit": self.binding["source_commit"],
            "current291": self.current291_receipt,
            "protected_input_records": self.protected_inputs,
            "context_records": self.before_context, "runtime_manifest": runtime_id,
            "whole_carrier_record": self.carrier_record,
            "historical_supplier_mode": self.mode, "ledger_written": False,
            "provider_requests_by_component": 0, "new_mathematical_credit_for_suppliers": 0,
        })
        self.status = "PREPARED"

    def protected_unchanged(self, full=False):
        for name, old in self.protected_inputs.items():
            path = Path(name)
            if full:
                require(file_record(path, max(MAX_OBJECT, old["bytes"])) == old,
                        "Protected original input changed: " + name)
            else:
                st = path.lstat()
                require(stat_tuple(st) == (old["device"], old["inode"], old["mode"], old["size"],
                                          old["mtime_ns"], old["ctime_ns"], old["links"]),
                        "Protected input stat changed: " + name)
        if self.carrier_path is not None:
            old = self.carrier_record
            if full:
                require(file_record(self.carrier_path, old["bytes"]) == old, "Whole carrier changed")
            else:
                st = self.carrier_path.lstat()
                require(stat_tuple(st) == (old["device"], old["inode"], old["mode"], old["size"],
                                          old["mtime_ns"], old["ctime_ns"], old["links"]), "Carrier stat changed")
        now, _, _ = runtime_inventory(self.scope, self.runtime, full, self.runtime_records)
        require(now == self.runtime_records, "Runtime inventory or epoch changed")

    def context_snapshot(self, permitted_new=None):
        expected = set(self.context_fixed)
        for module in self.objects:
            expected.add(module.replace(".", "/") + ".olean")
        if permitted_new is not None:
            expected.add(permitted_new.replace(".", "/") + ".olean")
        actual = set()
        for directory, dirs, names in os.walk(self.context, followlinks=False):
            for name in [*dirs, *names]:
                path = Path(directory) / name
                require(not path.is_symlink(), "Context symlink appeared")
                if path.is_file():
                    actual.add(path.relative_to(self.context).as_posix())
        require(actual == expected, "Standalone context has unexpected or missing files")
        records = {p: file_record(regular_path(self.context, p)) for p in sorted(expected)}
        for name, old in self.context_fixed.items():
            require(records[name] == old, "Protected source/audit changed")
        for module, old in self.objects.items():
            require(records[module.replace(".", "/") + ".olean"] == old, "Same object changed")
        require(not any(x.endswith(".trace") or x.endswith(".hash")
                        or "kernel-replay-ok" in x for x in actual), "Synthetic Lake/ledger file appeared")
        return records

    def direct_dependencies(self, row):
        imports = row["imports"] if "imports" in row else row["source"]["imports"]
        result = {}
        for module in imports:
            if module == "Std":
                relative = "runtime/toolchain/lib/lean/Std.olean"
                result[module] = self.runtime_records[relative]
            else:
                require(module in self.objects, "Missing compiled direct import: " + module)
                fresh = next((x for x in self.scope["targets"] if x["module"] == module), None)
                infra = next((x for x in self.scope["infrastructure"] if x["module"] == module), None)
                require(fresh is None or module in self.accepted, "Fresh dependency not fully accepted")
                require(infra is None or module in self.infra_ready, "Infrastructure interface not validated")
                result[module] = self.objects[module]
        return result


    def child_limits(self, cpu_seconds, inherited_signal_mask):
        signal.pthread_sigmask(signal.SIG_SETMASK, inherited_signal_mask)
        os.sched_setaffinity(0, {self.cpu})
        resource.setrlimit(resource.RLIMIT_AS,
                           (self.limits["virtual_memory_bytes"], self.limits["virtual_memory_bytes"]))
        cpu = max(1, min(self.limits["overall_cpu_seconds"], int(cpu_seconds)))
        resource.setrlimit(resource.RLIMIT_CPU, (cpu, cpu))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        resource.setrlimit(resource.RLIMIT_FSIZE,
                           (self.limits["per_output_file_bytes"], self.limits["per_output_file_bytes"]))
        # RLIMIT_STACK remains the inherited default.

    def process(self, name, command, stage_limit):
        wall, cpu = self.remaining()
        timeout = min(wall, stage_limit)
        stage = self.evidence / "stages" / name
        stage.mkdir(parents=True, exist_ok=False)
        out_path, err_path = stage / "stdout.bin", stage / "stderr.bin"
        started = time.monotonic()
        previous = {}
        proc = None
        timed = False
        interrupted = None
        overflow = False
        returncode = None
        failure = None
        cleanup_error = None
        residual_group = False
        self.current_stage = name
        start = {"schema": "p196-original18-owned-stage-start-v1", "status": "STARTED",
                 "name": name, "command": command, "cwd": str(self.context),
                 "environment": self.env, "timeout_seconds": timeout,
                 "overall_remaining_seconds": wall, "cpu_remaining_seconds": cpu,
                 "cpu_affinity": [self.cpu], "virtual_memory_bytes": self.limits["virtual_memory_bytes"],
                 "default_stack_unchanged": True, "source_commit": self.binding["source_commit"],
                 "raw_stdout": "stdout.bin", "raw_stderr": "stderr.bin"}
        write_json(stage / "started.json", start)

        def group_alive():
            if proc is None:
                return False
            try:
                os.killpg(proc.pid, 0)
                return True
            except ProcessLookupError:
                return False

        def kill_group():
            if proc is not None:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass

        def interrupt(signum, frame):
            nonlocal interrupted
            interrupted = signum
            kill_group()
            raise RuntimeError("Owned native group interrupted by signal " + str(signum))

        try:
            previous = {s: signal.getsignal(s) for s in (signal.SIGINT, signal.SIGTERM)}
            for sig in previous:
                signal.signal(sig, interrupt)
            with out_path.open("xb") as stdout, err_path.open("xb") as stderr:
                try:
                    inherited_mask = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGINT, signal.SIGTERM})
                    try:
                        proc = subprocess.Popen(command, cwd=self.context, env=self.env,
                                                stdout=stdout, stderr=stderr, start_new_session=True,
                                                preexec_fn=lambda: self.child_limits(cpu, inherited_mask))
                    finally:
                        # Any pending signal is delivered only after the owned PID is available.
                        signal.pthread_sigmask(signal.SIG_SETMASK, inherited_mask)
                    while proc.poll() is None:
                        left = timeout - (time.monotonic() - started)
                        if left <= 0:
                            timed = True
                            kill_group()
                            break
                        if stdout.tell() > self.limits["per_stream_bytes"] or stderr.tell() > self.limits["per_stream_bytes"]:
                            overflow = True
                            kill_group()
                            break
                        time.sleep(min(0.05, left))
                    if proc.poll() is not None and group_alive():
                        residual_group = True
                finally:
                    # Cleanup is unconditional even if the process leader has already exited.
                    for sig in previous:
                        signal.signal(sig, signal.SIG_IGN)
                    kill_group()
                    deadline = time.monotonic() + self.limits["cleanup_wall_seconds"]
                    if proc is not None:
                        try:
                            proc.wait(timeout=max(0.01, deadline - time.monotonic()))
                            returncode = proc.returncode
                        except subprocess.TimeoutExpired:
                            cleanup_error = "Owned process did not reap within cleanup bound"
                    while group_alive() and time.monotonic() < deadline:
                        kill_group()
                        time.sleep(0.02)
                    if group_alive():
                        cleanup_error = "Owned process group survived cleanup"
                    stdout.flush()
                    stderr.flush()
                    os.fsync(stdout.fileno())
                    os.fsync(stderr.fileno())
        except BaseException as error:
            failure = {"type": type(error).__name__, "message": str(error)}
        finally:
            kill_group()
            for sig, handler in previous.items():
                signal.signal(sig, handler)
        if out_path.exists() and out_path.stat().st_size > self.limits["per_stream_bytes"]:
            overflow = True
        if err_path.exists() and err_path.stat().st_size > self.limits["per_stream_bytes"]:
            overflow = True
        stdout_record = file_record(out_path, self.limits["per_output_file_bytes"]) if out_path.exists() else None
        stderr_record = file_record(err_path, self.limits["per_output_file_bytes"]) if err_path.exists() else None
        complete = not timed and interrupted is None and not overflow and cleanup_error is None
        raw_out = out_path.read_bytes() if complete and out_path.exists() else b""
        raw_err = err_path.read_bytes() if complete and err_path.exists() else b""
        warning = False
        if complete:
            combined = raw_out.decode("utf-8", errors="replace") + "\n" + raw_err.decode("utf-8", errors="replace")
            warning = bool(re.search(r"(?im)\bwarning\s*:|declaration uses ['\"]sorry", combined))
        passed = returncode == 0 and complete and failure is None and not warning and not residual_group
        rec = {**start, "schema": "p196-original18-owned-stage-result-v1",
               "status": "PASS" if passed else "FAILED",
               "returncode": returncode, "timed_out": timed, "interrupted_signal": interrupted,
               "stream_limit_exceeded": overflow, "raw_streams_complete": complete,
               "residual_group_after_leader_exit": residual_group,
               "cleanup_error": cleanup_error, "failure": failure, "warning_seen": warning,
               "stdout": stdout_record, "stderr": stderr_record,
               "elapsed_seconds": time.monotonic() - started,
               "aggregate_wall_seconds": time.monotonic() - self.started}
        write_json(stage / "process-result.json", rec)
        print("ORIGINAL18_PROCESS " + json.dumps({"name": name, "status": rec["status"],
                                                "returncode": returncode,
                                                "stdout": stdout_record, "stderr": stderr_record}), flush=True)
        require(passed, "Native process failed; exact raw/partial streams are retained: " + name)
        return raw_out, raw_err, rec

    def compiler_observation(self, phase):
        self.protected_unchanged()
        command = [str(self.lean), "--version"]
        stdout, stderr, proc = self.process("compiler-" + phase, command,
                                           self.limits["compiler_version_wall_seconds"])
        require(stdout.decode("utf-8", errors="strict").strip() == self.scope["runtime"]["expected_version"],
                "Strict compiler stdout version differs")
        rec = {"schema": "p196-original18-exact-compiler-observation-v1", "status": "EXACT_VERSION_PASSED",
               "phase": phase, "version": self.scope["runtime"]["expected_version"],
               "stderr_used_for_version": False, "command": command, "process": proc,
               "lean_identity": self.runtime_records[self.scope["runtime"]["lean_relative_path"]]}
        write_json(self.evidence / ("compiler-" + phase + ".json"), rec)
        self.compiler_records[phase] = rec

    def stage(self, number, kind, row, classification):
        self.remaining()
        self.protected_unchanged()
        before = self.context_snapshot()
        module = row["module"]
        direct = self.direct_dependencies(row)
        if kind == "compile":
            require(module not in self.objects, "Refusing to compile an existing object")
            command = [str(self.lean), *FLAGS, "--root=" + str(self.context),
                       "-o", row["context_object"], row["context_source"]]
            cap = self.limits["overall_wall_seconds"]
        elif kind == "replay":
            require(classification == "NEW_SOURCE" and module in self.objects,
                    "Only the six new source objects receive new same-object replay")
            command = [str(self.checker), "-v", module]
            cap = self.limits["overall_wall_seconds"]
        else:
            require(kind == "audit" and module in self.objects, "Invalid imported-audit stage")
            command = [str(self.lean), *FLAGS, "--root=" + str(self.context), row["context_audit"]]
            cap = self.limits["per_audit_wall_seconds"]
        name = str(number).zfill(2) + "-" + kind
        write_json(self.evidence / "stage-inputs" / (name + ".json"), {
            "module": module, "classification": classification,
            "context_before": before, "direct_dependency_objects": direct,
            "source": self.context_fixed[row["context_source"]],
            "full_interface_count": len(row["full_statements"]) if kind == "audit" else None,
            "new_mathematical_credit": 0 if classification == "INFRASTRUCTURE" else None})
        stdout = b""
        stderr = b""
        process_receipt = None
        integrity_error = None
        after = None
        axioms = None
        try:
            stdout, stderr, process_receipt = self.process(name, command, cap)
            after = self.context_snapshot(module if kind == "compile" else None)
            require(all(after[p] == before[p] for p in before), "Existing context file changed during native stage")
            if kind == "compile":
                path = self.context / safe_relative(row["context_object"])
                require(after[row["context_object"]]["bytes"] > 0, "Compiler produced an empty object")
                expected_prints = row["source_axiom_endpoints"]
                axioms = observed_axioms(stdout + b"\n" + stderr, expected_prints,
                                         self.scope["allowed_axioms"])
                path.chmod(0o444)
                self.objects[module] = file_record(path)
                after = self.context_snapshot()
            elif kind == "audit":
                expected_prints = [s["endpoint"] for s in row["full_statements"]]
                axioms = observed_axioms(stdout + b"\n" + stderr, expected_prints,
                                         self.scope["allowed_axioms"])
                require(after == before, "Imported audit changed objects or source bytes")
            else:
                require(after == before, "Official replay changed its object or imports")
            self.protected_unchanged()
        except BaseException as error:
            integrity_error = {"type": type(error).__name__, "message": str(error)}
        rec = {"schema": "p196-original18-native-stage-v1",
               "status": "PASS" if integrity_error is None else "FAILED",
               "module": module, "classification": classification, "kind": kind,
               "command": command, "process": process_receipt,
               "context_before": before, "context_after": after,
               "direct_dependency_objects": direct, "observed_axioms": axioms,
               "error": integrity_error,
               "mathematical_endpoint_credit": 0 if classification == "INFRASTRUCTURE" else None,
               "canonical_replay_key": None, "ledger_written": False, "trace_synthesized": False}
        path = self.evidence / "stage-results" / (name + ".json")
        write_json(path, rec)
        self.stage_records.append({"name": name, "module": module, "kind": kind,
                                   "classification": classification, "status": rec["status"],
                                   "record": file_record(path)})
        require(integrity_error is None, "Native stage rejected: " + name)
        return axioms

    def run(self):
        self.prepare()
        self.compiler_observation("before-native")
        number = 0
        for row in self.scope["infrastructure"]:
            source_axioms = None
            if self.mode == "REGENERATE_FOUR_EXACT_ESTABLISHED_SOURCES":
                number += 1
                source_axioms = self.stage(number, "compile", row, "INFRASTRUCTURE")
            number += 1
            full_axioms = self.stage(number, "audit", row, "INFRASTRUCTURE")
            if source_axioms is not None:
                require(all(full_axioms[k] == v for k, v in source_axioms.items()),
                        "Infrastructure source/import axiom observations differ")
            self.infra_ready[row["module"]] = {
                "status": "ESTABLISHED_SOURCE_ARTIFACT_AND_FULL_INTERFACES_VALIDATED"
                          if source_axioms is not None else "EXACT_HISTORICAL_OBJECT_INTERFACES_VALIDATED",
                "source": source_pin(row["source"]), "object": self.objects[row["module"]],
                "historical_expected_object": row["historical"]["expected_object"],
                "object_reuses_historical_bytes":
                    self.objects[row["module"]]["sha256"] == row["historical"]["expected_object"]["sha256"],
                "full_imported_statements": len(row["full_statements"]), "observed_axioms": full_axioms,
                "mode": self.mode, "new_mathematical_endpoint_credit": 0,
                "new_canonical_replay_key": None, "ledger_written": False}
        for row in self.scope["targets"]:
            number += 1
            source_axioms = self.stage(number, "compile", row, "NEW_SOURCE")
            number += 1
            self.stage(number, "replay", row, "NEW_SOURCE")
            number += 1
            imported_axioms = self.stage(number, "audit", row, "NEW_SOURCE")
            require(imported_axioms == source_axioms, "Source and full imported axiom observations differ")
            self.accepted[row["module"]] = {
                "status": "STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED",
                "source": source_pin(row), "object": self.objects[row["module"]],
                "endpoints": row["endpoints"], "full_statements": row["full_statements"],
                "observed_axioms": imported_axioms, "canonical_replay_key": None,
                "ledger_written": False, "trace": None}
        self.compiler_observation("after-native")
        self.protected_unchanged(full=True)
        final_context = self.context_snapshot()
        require(len(self.accepted) == 6 and len(self.infra_ready) == 4 and len(self.objects) == 25,
                "Incomplete final object/interface scope")
        require(len(self.stage_records) == (26 if self.mode == "REGENERATE_FOUR_EXACT_ESTABLISHED_SOURCES" else 22),
                "Unexpected native stage count")
        require(all(x["status"] == "PASS" for x in self.stage_records), "A stage did not pass")
        self.remaining()
        self.status = "SIX_NEW_STANDALONE_MODULES_EIGHT_FULL_ENDPOINTS_ACCEPTED"
        acceptance = {
            "schema": "p196-original18-standalone-scoped-acceptance-v1", "status": self.status,
            "source_commit": self.binding["source_commit"], "base_commit": self.binding["base_commit"],
            "run_id": self.binding["run_id"], "job_id": self.binding["job_id"], "attempt": 1,
            "new_modules": self.accepted, "new_module_count": 6, "new_full_endpoint_count": 8,
            "new_explicit_caller_arguments": 110, "new_same_object_replays": 6,
            "infrastructure_modules": self.infra_ready, "infrastructure_count": 4,
            "infrastructure_source_compilations": 4 if self.mode == "REGENERATE_FOUR_EXACT_ESTABLISHED_SOURCES" else 0,
            "infrastructure_official_replays": 0, "infrastructure_full_interface_statements": 39,
            "infrastructure_mathematical_endpoint_credit": 0, "retained_accepted_objects": 15,
            "retained_accepted_object_recompilations": 0, "retained_accepted_object_replays": 0,
            "final_context_objects": 25, "final_context_records": final_context,
            "stage_records": self.stage_records, "compiler_observations": self.compiler_records,
            "whole_genuine_actual291_ledger": self.scope["current291"]["ledger"],
            "whole_genuine_ledger_unchanged": True, "canonical_ledger_entries_added": 0,
            "canonical_verifier_invoked": False, "provider_requests_by_component": 0,
            "historical_input_keys_unioned_into_ledger": False, "trace_synthesized": False,
            "whole_carrier_preserved": self.carrier_record,
            "mathematical_scope": self.scope["result_scope"],
            "aggregate_wall_seconds": time.monotonic() - self.started}
        write_json(self.evidence / "acceptance.json", acceptance)
        return acceptance

    def close_receipt(self, failure):
        partial = {}
        for row in [*self.scope["infrastructure"], *self.scope["targets"]]:
            path = self.context / safe_relative(row["context_object"])
            if path.exists() and not path.is_symlink() and path.is_file():
                partial[row["module"]] = file_record(path)
        result = {"schema": "p196-original18-standalone-attempt-result-v1",
                  "status": self.status if failure is None else "FAILED_NO_FULL_ACCEPTANCE",
                  "failure": failure, "last_started_stage": self.current_stage,
                  "completed_stage_records": self.stage_records,
                  "accepted_new_modules": sorted(self.accepted),
                  "validated_infrastructure_modules": sorted(self.infra_ready),
                  "present_output_objects": partial,
                  "partial_objects_are_not_acceptance": True,
                  "provider_requests_by_component": 0, "canonical_ledger_written": False,
                  "aggregate_wall_seconds": time.monotonic() - self.started}
        write_json(self.evidence / "attempt-result.json", result)
        print("ORIGINAL18_ATTEMPT " + json.dumps(result), flush=True)


def main():
    require(sys.argv[1:] == ["run-bound"], "Use run-bound only after Root binds the inactive template")
    scope, scope_raw = load_scope()
    binding, binding_raw = load_binding(scope)
    gate = StandaloneGate(scope, scope_raw, binding, binding_raw)
    failure = None
    try:
        gate.run()
    except BaseException as error:
        failure = {"type": type(error).__name__, "message": str(error)}
    finally:
        gate.close_receipt(failure)
    if failure is not None:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
