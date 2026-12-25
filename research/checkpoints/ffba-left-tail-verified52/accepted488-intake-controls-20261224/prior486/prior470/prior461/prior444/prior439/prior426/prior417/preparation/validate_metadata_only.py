#!/usr/bin/env python3
"""Validate exact417 metadata against the preserved original27 archive. No proof or full intake."""
import argparse
import ast
import builtins
import copy
import datetime
import hashlib
import http.client
import importlib.util
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import shlex
import shutil
import signal
import socket
import stat
import subprocess
import sys
import tempfile
import time
import traceback
import urllib.request
import zipfile

sys.dont_write_bytecode = True
ARTIFACT_SHA = "23eb5cb6243161729e3d0948132e9657baa770ecaf88a3bf86c30c589acdd3c4"
ARTIFACT_BYTES = 302139741
CONFIG_SHA = "3168614faf126a6ed7098ac1a409b95b21cf88b40088fdc093018e4355ee80b9"
ADAPTER_SHA = "7f67f5d6b48230fc13f41e01a844c2e9351c4f75f5b7ab6cf15324a5d857e563"
CORE_SHA = "7ed8122b101ee12f2a504d6abf3ce4144f3194ac23ce1d714577052116246172"
BINDINGS_SHA = "788a80a4cb9b3051394bd5a43a8eee7eb526f8521f2062295a2a093fe07b9b5a"
ROOT_EXPECTED_SHA = "3986134339e9831f3ba5071677110d548db63b1be33c8d82c6e401281261aabc"
GATE_SHA = "cb5c1437f3f946fe187eb7176b45469452cfc617bd0a7d3937b3f11477a1f020"
FIELDS = ["module", "source_sha256", "object_sha256", "imports"]

def require(condition, message):
    if not condition:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True)+"\n").encode()

def pin(path, wanted=None, size=None):
    require(Path(path).suffix not in {".olean", ".ilean", ".pyc"}, "Object file read is forbidden")
    raw = Path(path).read_bytes()
    require(wanted is None or sha(raw) == wanted, "SHA256 differs: "+str(path))
    require(size is None or len(raw) == size, "Byte length differs: "+str(path))
    return raw

def snapshot(root):
    result = {}
    for path in sorted(root.rglob("*")):
        require(not path.is_symlink(), "Metadata tree contains a symlink")
        if path.is_file():
            result[path.relative_to(root).as_posix()] = sha(pin(path))
    return result

def json_pin(path, wanted):
    return json.loads(pin(path, wanted))

def exclusive(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)

def safe_member(name):
    p = PurePosixPath(name)
    require(not p.is_absolute() and ".." not in p.parts and "\\" not in name,
            "Unsafe archive member")
    require(p.suffix not in {".olean", ".ilean", ".pyc"} and "__pycache__" not in p.parts,
            "Object member read is forbidden")
    return p

def construct_fixture(archive_path, controls, work, config):
    require(not work.exists(), "Metadata fixture must be fresh")
    work.mkdir(parents=True, exist_ok=False)
    recovered = {}
    with zipfile.ZipFile(archive_path) as archive:
        infos = archive.infolist()
        names = [i.filename for i in infos]
        require(len(names) == len(set(names)) == 5340, "Original ZIP member count differs")
        for info in infos:
            p = PurePosixPath(info.filename)
            require(not p.is_absolute() and ".." not in p.parts and "\\" not in info.filename,
                    "Unsafe original ZIP name")
            require(not info.is_dir() and not stat.S_ISLNK(info.external_attr >> 16),
                    "Original ZIP directory or symlink differs")
        index = {i.filename:i for i in infos}
        def read_member(name, wanted=None, size=None):
            safe_member(name)
            require(name in index, "Original metadata member is absent: "+name)
            raw = archive.read(name)
            require(len(raw) == index[name].file_size, "Central directory size mismatch")
            require(wanted is None or sha(raw) == wanted, "Original metadata SHA differs: "+name)
            require(size is None or len(raw) == size, "Original metadata size differs: "+name)
            recovered[name] = {"bytes":len(raw), "sha256":sha(raw)}
            return raw
        def copy_member(name, relative, wanted=None, size=None):
            safe_member(relative)
            exclusive(work/relative, read_member(name, wanted, size))
        for relative, expected in config["prior394_files"].items():
            raw = read_member("published_intake/"+relative, expected["sha256"], expected["bytes"])
            require(raw == pin(controls/"prior394"/relative, expected["sha256"], expected["bytes"]),
                    "Original published394 control differs from immutable preserved bytes")
        for relative, expected in config["prior_history_members"].items():
            copy_member(relative, relative, expected["sha256"], expected["bytes"])
        history = "prior_completion27/"
        for relative, expected in config["cohort"]["files"].items():
            copy_member(expected["member"], history+relative, expected["sha256"], expected["bytes"])
        plan = json.loads(pin(work/history/"plan.json"))
        gate = json.loads(pin(work/history/"gate_receipt.json", GATE_SHA))
        def original_relative(path):
            prefix = PurePosixPath(plan["work"])
            p = PurePosixPath(path).relative_to(prefix)
            safe_member(p.as_posix())
            return p.as_posix()
        require(len(plan["new_targets"]) == len(gate["targets"]) == 28, "Target metadata count differs")
        for row, record in zip(plan["new_targets"], gate["targets"]):
            require(row["module"] == record["module"], "Original target order differs")
            target = history+"records/"+row["module"].replace(".", "_")+"/"
            source_member = "lean/"+row["target_source_path"]
            source = read_member(source_member, row["source_sha256"], row["source_utf8_bytes"])
            exclusive(work/(target+"source.lean"), source)
            if "builder_receipt" not in record:
                require(record["status"] == "BLOCKED_MISSING_ACCEPTED_IMPORTS",
                        "Unattempted target status differs")
                continue
            receipt_member = original_relative(record["builder_receipt"])
            receipt_raw = read_member(receipt_member, record["builder_receipt_sha256"])
            exclusive(work/(target+"receipt.json"), receipt_raw)
            receipt = json.loads(receipt_raw)
            require(read_member(original_relative(receipt["source_snapshot"]),
                                row["source_sha256"], row["source_utf8_bytes"]) == source,
                    "Original source snapshot differs")
            for step in receipt["steps"]:
                copy_member(original_relative(step["log"]), target+step["name"]+".log", step["log_sha256"])
            if record["status"] == "PASSED":
                audit = record["imported_endpoint_audit"]
                copy_member(original_relative(audit["command"][-1]), target+"imported_audit.lean")
                copy_member(original_relative(audit["log"]), target+"imported_audit.log", audit["log_sha256"])
        require(len(snapshot(work)) == 3456, "Metadata fixture file count differs")
        central = {"schema":"p196-completion27-recovered-central-directory/v1",
            "original_archive_sha256":ARTIFACT_SHA, "individual_object_members_read":0,
            "members":[{"path":i.filename, "bytes":i.file_size,
                        "compressed_bytes":i.compress_size, "crc32":format(i.CRC,"08x")}
                       for i in infos]}
    return recovered, central

def metadata_guard():
    changes, attempts = [], []
    def patch(obj, name, value):
        if hasattr(obj, name):
            changes.append((obj, name, getattr(obj, name)))
            setattr(obj, name, value)
    def blocked(name):
        def stop(*args, **kwargs):
            attempts.append(name)
            raise RuntimeError("Forbidden metadata-preflight call: "+name)
        return stop
    for name in ["Popen","run","call","check_call","check_output","getoutput","getstatusoutput"]:
        patch(subprocess, name, blocked("subprocess."+name))
    for name in ["system","popen","posix_spawn","posix_spawnp","fork","forkpty",
                 "spawnl","spawnle","spawnlp","spawnlpe","spawnv","spawnve","spawnvp","spawnvpe",
                 "execl","execle","execlp","execlpe","execv","execve","execvp","execvpe"]:
        patch(os, name, blocked("os."+name))
    for name in ["socket","create_connection","getaddrinfo"]:
        patch(socket, name, blocked("socket."+name))
    patch(urllib.request, "urlopen", blocked("urllib.request.urlopen"))
    for cls in [http.client.HTTPConnection, http.client.HTTPSConnection]:
        patch(cls, "connect", blocked("http.connect"))
        patch(cls, "request", blocked("http.request"))
    def check_file(file, mode):
        if not isinstance(file, (str, bytes, os.PathLike)):
            return
        text = os.fsdecode(file)
        if Path(text).suffix in {".olean",".ilean",".pyc"} or "__pycache__" in Path(text).parts:
            blocked("object_or_bytecode_file_read")()
        if any(c in str(mode) for c in "wax+"):
            blocked("metadata_validation_file_write")()
    for obj, name in [(builtins,"open"),(io,"open")]:
        original_open = getattr(obj, name)
        def guarded_open(file, mode="r", *args, _original=original_open, **kwargs):
            check_file(file, mode)
            return _original(file, mode, *args, **kwargs)
        patch(obj, name, guarded_open)
    old_os_open = os.open
    def guarded_os_open(file, flags, *args, **kwargs):
        check_file(file, "w" if flags & (os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC|os.O_APPEND) else "r")
        return old_os_open(file, flags, *args, **kwargs)
    patch(os, "open", guarded_os_open)
    for name in ["mkdir","makedirs","remove","unlink","rename","replace","rmdir","removedirs"]:
        patch(os, name, blocked("os."+name))
    for name in ["write_text","write_bytes","touch","mkdir","unlink","rename","replace","rmdir"]:
        patch(Path, name, blocked("Path."+name))
    def close():
        for obj, name, old in reversed(changes):
            setattr(obj, name, old)
    return patch, blocked, attempts, close

def execute(args):
    controls, archive, work, output = (Path(x).resolve() for x in
        [args.controls,args.artifact,args.fixture,args.output])
    require(not output.exists(), "Preflight output already exists")
    require(controls.exists() and controls.is_dir(), "Frozen controls are absent")
    require(work != controls and work not in controls.parents and controls not in work.parents,
            "Fresh metadata fixture overlaps frozen controls")
    require(output != archive and controls not in output.parents and work not in output.parents,
            "Preflight output overlaps inputs")
    report = {"schema":"p196-accepted417-blocked-runtime-metadata-preflight/v1",
        "status":"INCOMPLETE", "execution_context":
            "HOSTED_METADATA_ONLY" if os.environ.get("GITHUB_ACTIONS") == "true" else "LOCAL_METADATA_ONLY",
        "original_evidence":{"run":51725989712,"job":159903643805,"artifact":17825720970,
            "bytes":ARTIFACT_BYTES,"sha256":ARTIFACT_SHA,"gate_sha256":GATE_SHA},
        "artifact_downloads_by_this_program":0, "individual_object_reads":0,
        "accepted_objects_written":0, "proof_calls":0, "compiler_calls":0,
        "checker_calls":0, "numeric_queries":0, "prepare_calls":0, "read_intake_calls":0,
        "accepted_rows_calls":0, "intake_fields_calls":0, "evidence_pins_calls":0,
        "process_or_network_attempts":[], "p196_decided":False}
    started = time.monotonic()
    restore = None
    try:
        require(archive.stat().st_size == ARTIFACT_BYTES, "Original artifact size differs")
        with archive.open("rb") as stream:
            require(hashlib.file_digest(stream,"sha256").hexdigest() == ARTIFACT_SHA,
                    "Original artifact hash differs")
        config = json_pin(controls/"cohort_binding.json",CONFIG_SHA)
        core = json_pin(controls/"accepted417_core.json",CORE_SHA)
        json_pin(controls/"completion27_original_bindings.json",BINDINGS_SHA)
        adapter_source = pin(controls/"intake_reuse417.py",ADAPTER_SHA)
        expected = json_pin(controls/"preservation/root_original_review/accepted417_expected_pairs.json",
                            ROOT_EXPECTED_SHA)
        control_manifest = json.loads(pin(controls/"control_manifest.json"))
        for relative, binding in control_manifest["files"].items():
            pin(controls/relative,binding["sha256"],binding["bytes"])
        require(control_manifest["file_count_excluding_manifest"] == len(control_manifest["files"])
                and control_manifest["frozen_file_count_including_manifest"] == len(control_manifest["files"])+1,
                "Frozen inventory count differs")
        frozen_before = snapshot(controls)
        parsed = 0
        for relative in sorted(control_manifest["files"]):
            if relative.endswith(".py"):
                ast.parse(pin(controls/relative).decode("utf-8"),filename=relative)
                parsed += 1
        ast.parse(adapter_source.decode("utf-8"),filename="intake_reuse417.py")
        recovered, central = construct_fixture(archive,controls,work,config)
        fixture_before = snapshot(work)
        require(len(fixture_before) == 3456, "Actual fixture size differs")
        patch, blocked, attempts, restore = metadata_guard()
        spec = importlib.util.spec_from_file_location("p196_accepted417_metadata_only_review",
                                                     controls/"intake_reuse417.py")
        adapter = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = adapter
        spec.loader.exec_module(adapter)
        guarded_modules = 0
        for module in list(sys.modules.values()):
            source_file = getattr(module,"__file__",None)
            if source_file is None:
                continue
            path = Path(source_file).resolve()
            if path == controls or controls in path.parents:
                guarded_modules += 1
                for name in ["prepare","read_intake","gate_targets","main","check_context"]:
                    if callable(getattr(module,name,None)):
                        patch(module,name,blocked(module.__name__+"."+name))
        report["accepted_rows_calls"] += 1
        rows = adapter.accepted_rows(work)
        report["intake_fields_calls"] += 1
        fields = adapter.intake_fields()
        report["evidence_pins_calls"] += 1
        evidence = adapter.evidence_pins()
        projected = [{k:r[k] for k in FIELDS} for r in rows]
        require(projected == core["pairs"] == expected and len(projected) == 417,
                "Original417 source/object/import tuples differ")
        previous = json.loads(pin(controls/"prior394/accepted394_core.json",
                                  config["core394_sha256"]))["pairs"]
        require(projected[:394] == previous and len(previous) == 394,
                "Prior394 ordering changed")
        require(fields["reused_pair_count"] == 417 and fields["previously_accepted_pair_count"] == 394
                and fields["individual_passes_reused"] == 23
                and fields["individual_endpoint_audits_preserved"] == 48
                and fields["original_failed_targets_preserved"] == 2
                and fields["original_blocked_targets_preserved"] == 3
                and fields["accepted_source_compilations"] == fields["accepted_object_replays"] == 0
                and fields["new_source_compilations"] == fields["new_object_replays"] == 0
                and fields["endpoint_audits_executed"] == 0 and fields["target_cohort"] is None
                and fields["new_mathematical_credit"] is False
                and fields["artifact_id"] == 17825720970 and fields["artifact_sha256"] == ARTIFACT_SHA,
                "Exact417 metadata-only intake interface differs")
        require(len(evidence) == 562, "Evidence pin count differs")
        for relative,wanted in evidence.items():
            pin(controls/relative,wanted)
        require("intake_reuse417.py" in evidence and "intake_reuse394.py" not in evidence,
                "Current adapter evidence filename differs")
        require(attempts == [], "Forbidden calls were attempted")
        require(snapshot(controls) == frozen_before and snapshot(work) == fixture_before,
                "Frozen controls or metadata fixture changed")
        report.update({"status":"PASS_EXACT417_METADATA_ONLY_INTAKE_INTERFACE",
            "accepted_pairs":417,"prior_ordered_pairs_unchanged":394,
            "original_new_pairs_reused":23,"original_endpoint_axiom_audits_preserved":48,
            "failed_preserved":2,"blocked_preserved":3,"root_expected_pairs_equal":True,
            "frozen_file_count":len(frozen_before),"metadata_fixture_files":len(fixture_before),
            "pinned_evidence_files":len(evidence),"python_AST_files_parsed":parsed,
            "guarded_control_modules":guarded_modules,
            "original_archive_metadata_members_read":len(recovered),
            "original_archive_central_directory_members":len(central["members"]),
            "frozen_inputs_unchanged":True,"metadata_fixture_unchanged":True,
            "same_original_static_log_byte_check":"PASS",
            "original_plan_and_accepted_manifest_recovered_verbatim":True,
            "pins":{"intake_adapter_sha256":ADAPTER_SHA,"config_sha256":CONFIG_SHA,
                "cohort_binding_sha256":CONFIG_SHA,"accepted417_core_sha256":CORE_SHA,
                "original_bindings_sha256":BINDINGS_SHA,"root_expected_pairs_sha256":ROOT_EXPECTED_SHA,
                "original_gate_sha256":GATE_SHA},
            "parser_relative_path":fields["parser_relative_path"],
            "actual_intake_fields":fields,"proof_acceptance_origin":"ORIGINAL27_ONLY"})
        restore(); restore = None
        exclusive(output.parent/"recovered_metadata_index.json",encoded(recovered))
        exclusive(output.parent/"original_zip_members.json",encoded(central))
        exclusive(output.parent/"frozen_snapshot.json",encoded(frozen_before))
        exclusive(output.parent/"fixture_snapshot.json",encoded(fixture_before))
    except BaseException as exc:
        report.update({"status":"FAILED_METADATA_PREFLIGHT","error_type":type(exc).__name__,
                       "error":str(exc),"traceback":traceback.format_exc()})
        if "attempts" in locals():
            report["process_or_network_attempts"] = list(attempts)
        raise
    finally:
        if restore is not None:
            restore()
        report["elapsed_seconds"] = time.monotonic()-started
        exclusive(output,encoded(report))
        print(json.dumps(report,sort_keys=True))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls",required=True)
    parser.add_argument("--artifact",required=True)
    parser.add_argument("--fixture",required=True)
    parser.add_argument("--output",required=True)
    execute(parser.parse_args())

if __name__ == "__main__":
    main()
