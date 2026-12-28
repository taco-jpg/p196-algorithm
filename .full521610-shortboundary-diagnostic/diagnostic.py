#!/usr/bin/env python3
"""One fixed diagnostic target; no full-gate, checker or replay acceptance."""
from __future__ import annotations
import argparse
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import signal
import stat
import subprocess
import tempfile
import sys
import time
import urllib.error
import urllib.request

HERE = Path(__file__).resolve().parent
def module(name):
    spec = importlib.util.spec_from_file_location(name, HERE / (name + ".py"))
    value = importlib.util.module_from_spec(spec)
    sys.modules[name] = value
    spec.loader.exec_module(value)
    return value

C = module("cache_reader")
L = module("cache_census")
R = module("run_phase")
POLICY_IMPORT_DEPENDENCY = module("compiler_policy_transition")
P = module("prepare_runtime")
FIXED = json.loads(r'''{"schema":"p196.full521610.shortboundary-diagnostic.target.v1","scope":"ONE_FIXED_TARGET_DIAGNOSTIC_COMPILE_ONLY","repository":"taco-jpg/p196-algorithm","ref":"refs/heads/maintenance/subject-migration-final-b1e-j1-f16-20261226-r1","candidate_commit":"b1e3256cd05f573762fefa5334cecea0c20a0251","candidate_tree":"b1699d43d2900b2fa13f8a2cc5aea71da4fae7a6","module":"P196.Prefixes.Decimal196.Prefix739.SevenColumnReview.ShortBoundary","argv":["lake","build","+P196.Prefixes.Decimal196.Prefix739.SevenColumnReview.ShortBoundary"],"phase":"diagnostic-failed-target-01","phase_timeout_seconds":1230,"source_path":"lean/P196/Prefixes/Decimal196/Prefix739/SevenColumnReview/ShortBoundary.lean","source_identity":{"bytes":8656,"sha256":"ca0af11baab2631ac19eb6c1242f788560d40df81f455fb6e575534fd5f3350e","git_blob":"8cc72f66499153df268e4b554feea2a1ad992ffc"},"cache_target":{"bytes":5788,"sha256":"7ea831f249d147fd137bed3dac51ce056d1874adc5cc183a067eec9edd4a44fa","git_blob":"cb6393731343f587f726d494f6e0c2088981966c"},"cache_key":"p196-final-j1-progress-cfdb04fd46faf58dae9817969962168e790346b629579e178c5d8f112a27b376-52161068173-1","restore_paths":["repository/lean/.lake/build","repository/lean/.lake/kernel-replay-ok.json","repository/lean/.lake/p196-runtime-binding.json","repository/lean/.lake/p196-final-source-cache.json"],"cache_marker":{"bytes":11582873,"sha256":"6dd8541f93e6b6285fa08cb2cdbb87b821b626444c89b9962a93a8bd44934402"},"runtime_binding_identity":{"bytes":986,"sha256":"f77f61514c3c13e75bf61df890513254ebb391c6f046553221f7ff27831849d8","git_blob":"da56d21cf5055d216f4e370a5bfd60b118579c23"},"source_binding":{"bytes":10619398,"git_blob":"cb325866c7745569c4b0fb77c677d68b76205de9","sha256":"cfdb04fd46faf58dae9817969962168e790346b629579e178c5d8f112a27b376"},"compiler_policy":{"checker_argv_prefix":[],"competing_thread_options":"rejected-before-native","compiler_argv_prefix":["-j1"],"policy_id":"lean419-compiler-explicit-j1-v1","runtime_preparer_sha256":"9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087","schema_version":1,"wrapper_template_sha256":"318e6a103bbbd71907e7fd4078fc8c719248b119312f6a020b82d7e4570a4554"},"native_lean":{"bytes":8880,"sha256":"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"},"lean_commit":"6caaee842e9495688c1567e78c0e68dbb96942aa","toolchain":"leanprover/lean4:v4.19.0","preparer":{"bytes":22094,"sha256":"9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087","git_blob":"2e73a5e2d6cdee3783c27d627eae41cb9ade67d7"},"phase_runner":{"bytes":15646,"sha256":"f15a65ac32846a44d4f92473b71b5e45df252990376da00ab9462e08ffebe429","git_blob":"97178672b32b88ac5ccc8b5c1aa600fdd5b7b4a4"},"saved_runtime_receipt":{"bytes":15574,"sha256":"c184a3f2b50d9e8428c63717d958e1a09398473680ff03d1026a3320819aff2a","git_blob":"dfef39d427f23a65db495944cd4d593421b8b89e"},"pinned_diagnostic_analysis":{"bytes":50071,"sha256":"78df8d5c77c2eb99f68d9e1afe84df6a90925a44570d73025526acdd8702b95f","git_blob":"00bc47ab0f5b3418cc1b3b6d7f12d0c52caa3259"},"custody_branch":"maintenance/full521610-shortboundary-diagnostic-data301-f19-f21-r4","assembly_fence":19,"transport_fence":21,"root_agent":301,"actor_id":"128518157","expected_parent":"2993b2191631d1441f06b840ccbdddd5ec7cfbe7","accepted_current_inspector":null,"max_project_commands":1,"max_attempt":1,"no_clean":true,"no_force_rebuild":true,"no_cache_save":true,"official_replays":0,"inherited_replay_credit":0,"full_native_acceptance":false,"runtime_scope":"Byte-exact prepare_runtime.py supplies only compiler_policy() and install_lean_wrapper(). Full prepare(), full-attempt policy preflight, checker setup, bind_replay_cache() and official replay are not invoked. Installed Lean and wrapper identities must be checked before the sole project command.","retained_compiler_native":{"bytes":8880,"mode":"0o755","path":"/home/runner/work/_temp/p196-final-elan/toolchains/leanprover--lean4---v4.19.0/bin/lean.p196-native-v419","sha256":"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"},"retained_compiler_wrapper":{"bytes":2066,"mode":"0o755","path":"/home/runner/work/_temp/p196-final-elan/toolchains/leanprover--lean4---v4.19.0/bin/lean","sha256":"433d77a406ac94efe0b0f69709ab4cdc9b0f3878783947abc45b80cd3b8643c2"},"inspector_controller":"e198e3687e0afad47b595145356e8d732c9b95c6","git_source_read":{"packed_window_bytes":16777216,"packed_limit_bytes":67108864,"per_command_seconds":30,"kill_wait_seconds":5,"combined_complete_stream_bytes":262144,"phase_stream_prefix":"P196_DIAGNOSTIC_GIT_V1 ","cause_of_predecessor_failure":"OBSERVED_R2_STATUS_RC128_THREADED_LSTAT_ERROR; UNDERLYING_OS_CAUSE_UNDETERMINED","preload_index":false}}''')
TARGET_PIN = {"bytes":5251,"sha256":"58d5342058f6c37c09d5b08920a08c77ef68f364ef5e926345ff7efb23cbc422","git_blob":"217fb39b1530dd2f2cc8927e764236f7f3efcdd6"}

SCHEMA = "p196.full521610.shortboundary-diagnostic"
CONTROL_NAME = ".full521610-shortboundary-diagnostic"
OUTPUT_NAME = "p196-full521610-shortboundary-diagnostic"
SMALL_LIMIT = 262144
FILE_LIMIT = 16777216
JSON_LIMIT = 25165824
TEST_COUNT = 12
API_BASE = "https://api.github.com/repos/" + FIXED["repository"]
SOURCE_FILES = {"diagnostic.py", "test_diagnostic.py", "cache_reader.py", "cache_census.py",
                "run_phase.py", "prepare_runtime.py", "compiler_policy_transition.py",
                "diagnostic-target.json", "fixed-cache-target.json"}
PIN_FIELDS = ("source", "input", "authority", "lease", "lease_original",
              "transport_lease", "transport_lease_original")
ALIASES = {"require": C.require, "identity": C.identity, "canonical": C.canonical,
           "now_text": C.now_text, "remaining": C.remaining, "parse_json": C.parse_json,
           "write_new": C.write_new, "append_journal": C.append_journal,
           "NoRedirect": C.NoRedirect}
globals().update(ALIASES)

def valid_pin(value):
    return (type(value) is dict and set(value) == {"bytes", "sha256", "git_blob"}
            and type(value["bytes"]) is int and 0 <= value["bytes"] <= FILE_LIMIT
            and isinstance(value["sha256"], str) and re.fullmatch(r"[0-9a-f]{64}", value["sha256"])
            and isinstance(value["git_blob"], str) and re.fullmatch(r"[0-9a-f]{40}", value["git_blob"]))

def fixed_subject(manifest, source, inspector):
    return {"source_manifest": manifest, "source_approval": source, "target": TARGET_PIN,
            "scope": FIXED["scope"], "repository": FIXED["repository"], "ref": FIXED["ref"],
            "candidate_commit": FIXED["candidate_commit"], "candidate_tree": FIXED["candidate_tree"],
            "cache_key": FIXED["cache_key"], "marker": FIXED["cache_marker"],
            "argv": FIXED["argv"], "phase_timeout_seconds": 1230,
            "accepted_current_inspector": inspector, "custody_branch": FIXED["custody_branch"],
            "expected_parent": FIXED["expected_parent"],
            "official_replays": 0, "full_native_acceptance": False}

def accepted_inspector(value):
    required = {"source_manifest", "controller_commit", "data_commit", "data_tree",
                "root_acceptance", "independent_acceptance", "marker", "census",
                "runtime_binding", "ledger"}
    require(type(value) is dict and set(value) == required, "complete actual inspector bindings required")
    for name in ("controller_commit", "data_commit", "data_tree"):
        require(isinstance(value[name], str) and re.fullmatch(r"[0-9a-f]{40}", value[name]), "actual inspector Git identity")
    require(value["controller_commit"] == FIXED["inspector_controller"],
            "exact accepted inspector remains distinct from the diagnostic predecessor")
    for name in required - {"controller_commit", "data_commit", "data_tree", "ledger"}:
        require(valid_pin(value[name]), "actual inspector identity: " + name)
    require(value["source_manifest"] == INSPECTOR_MANIFEST_PIN, "exact current inspector source")
    require({k: value["marker"][k] for k in ("bytes", "sha256")} == FIXED["cache_marker"],
            "actual current marker identity")
    require(value["runtime_binding"] == FIXED["runtime_binding_identity"], "same runtime binding")
    require(value["ledger"] is None or valid_pin(value["ledger"]), "actual conditional ledger identity")
    return value

def context(env, event, parent):
    require(parent == FIXED["expected_parent"], "exact failed diagnostic predecessor")
    require(env.get("GITHUB_ACTIONS") == "true" and env.get("GITHUB_EVENT_NAME") == "push", "Actions push required")
    require(env.get("GITHUB_REPOSITORY") == FIXED["repository"] and env.get("GITHUB_REF") == FIXED["ref"], "exact same ref")
    require(env.get("GITHUB_RUN_ATTEMPT") == "1" and env.get("GITHUB_ACTOR_ID") == FIXED["actor_id"], "one attempt and actual actor")
    require(re.fullmatch(r"[1-9][0-9]*", env.get("GITHUB_RUN_ID", "")) is not None, "actual run id")
    require(re.fullmatch(r"[0-9a-f]{40}", env.get("GITHUB_SHA", "")) is not None and env["GITHUB_SHA"] != parent, "new controller")
    require(event.get("ref") == FIXED["ref"] and event.get("before") == parent and event.get("after") == env["GITHUB_SHA"],
            "actual fixed diagnostic predecessor transition")
    require(event.get("created") is False and event.get("deleted") is False and event.get("forced") is False,
            "existing-ref nonforce transition")
    return {k: env[k] for k in ("GITHUB_REPOSITORY", "GITHUB_REF", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")}

def approvals(docs, pins, manifest, timestamp):
    source, approved, authority = (docs[n] for n in ("source", "input", "authority"))
    require(source.get("schema") == SCHEMA + ".source-approval.v1"
            and source.get("status") == "APPROVED_SOURCE_ONLY" and source.get("issuer_agent") == 301
            and source.get("actual_complete_source_read") is True
            and source.get("subject") == {"source_manifest": manifest, "scope": FIXED["scope"]}, "genuine current SOURCE")
    inspector = accepted_inspector(approved.get("accepted_current_inspector"))
    subject = fixed_subject(manifest, pins["source"], inspector)
    require(approved.get("schema") == SCHEMA + ".input-approval.v1"
            and approved.get("status") == "APPROVED_EXACT_ONE_TARGET_DIAGNOSTIC_INPUT"
            and approved.get("issuer_agent") == 301 and approved.get("subject") == subject
            and approved.get("safe_to_publish_complete_diagnostic_data") is True, "exact diagnostic INPUT")
    require(authority.get("schema") == SCHEMA + ".authority.v1"
            and authority.get("status") == "AUTHORIZED_SINGLE_DIAGNOSTIC_ATTEMPT"
            and authority.get("issuer_agent") == 301 and authority.get("assembly_fence") == 19
            and authority.get("transport_fence") == 21 and authority.get("subject") == subject
            and authority.get("max_runs") == 1 and authority.get("max_attempt") == 1
            and authority.get("max_project_commands") == 1, "finite diagnostic authority")
    require(authority.get("source_approval") == pins["source"] and authority.get("input_approval") == pins["input"],
            "actual authority approvals")
    issued, expires = C.instant(authority["issued_at"]), C.instant(authority["expires_at"])
    require(0 < expires - issued <= 7200 and issued <= timestamp < expires, "finite current authority time")
    for name, original, fence, schema, task in (
            ("lease", "lease_original", 19, "p196.root.assembly-lease-evidence.v1", "assembly_task"),
            ("transport_lease", "transport_lease_original", 21, "p196.root.transport-lease-evidence.v1", "transport_task")):
        lease = docs[name]
        require(lease.get("schema") == schema and lease.get("agent_id") == 301 and lease.get("fence") == fence
                and lease.get("task") == authority.get(task) and lease.get("original_evidence") == pins[original],
                "genuine current lease " + name)
        require(authority.get(name) == pins[name] and authority.get(original) == pins[original], "authority lease pins")
        require(C.instant(lease["observed_at"]) <= issued < C.instant(lease["expires_at"]), "lease valid when authority issued")
    return inspector, authority

def paths():
    workspace = C.no_symlink_path(Path(os.environ["GITHUB_WORKSPACE"]))
    temp = C.no_symlink_path(Path(os.environ["RUNNER_TEMP"]))
    control, evidence = workspace / CONTROL_NAME, temp / OUTPUT_NAME
    require(control.is_dir() and evidence.is_dir(), "fixed control and evidence directories")
    return control, evidence, workspace / "repository"

def target_binding(control, manifest):
    raw = C.read_file(control / "diagnostic-target.json", SMALL_LIMIT)
    actual = identity(raw)
    require(actual == TARGET_PIN == manifest["files"]["diagnostic-target.json"],
            "fixed diagnostic target bytes, embedded pin and manifest")
    require(parse_json(raw) == FIXED, "fixed target value")
    return actual

def controls(control, evidence):
    mp = parse_json(os.environ["P196_SOURCE_MANIFEST"].encode("ascii"))
    bp = parse_json(os.environ["P196_BINDING"].encode("ascii"))
    mr, br = C.read_file(control / "source-manifest.json", SMALL_LIMIT), C.read_file(control / "binding.json", SMALL_LIMIT)
    C.exact_identity(mr, mp); C.exact_identity(br, bp)
    manifest, binding = parse_json(mr), parse_json(br)
    require(manifest.get("schema") == SCHEMA + ".source-manifest.v1" and set(manifest["files"]) == SOURCE_FILES, "exact diagnostic source set")
    for name, pin in manifest["files"].items():
        C.exact_identity(C.read_file(control / name, SMALL_LIMIT), pin)
    target_binding(control, manifest)
    C.exact_identity(C.read_file(control / "fixed-cache-target.json", SMALL_LIMIT), FIXED["cache_target"])
    require(binding.get("schema") == SCHEMA + ".binding.v1" and binding.get("source_manifest") == mp
            and set(binding) == {"schema", "source_manifest", *PIN_FIELDS}, "exact control binding")
    pins = {n: binding[n] for n in PIN_FIELDS}
    docs = {}
    for name, pin in pins.items():
        require(valid_pin(pin) and pin["bytes"] <= SMALL_LIMIT, "bounded genuine control pin")
        raw = C.read_file(control / (name + ".json"), SMALL_LIMIT)
        C.exact_identity(raw, pin); docs[name] = parse_json(raw)
    inspector, authority = approvals(docs, pins, mp, time.time())
    event = parse_json(C.read_file(Path(os.environ["GITHUB_EVENT_PATH"]), 1048576))
    actual_context = context(os.environ, event, FIXED["expected_parent"])
    return {"schema": SCHEMA + ".controls.v1", "source_manifest": mp, "binding": bp,
            "context": actual_context, "inspector": inspector, "authority": pins["authority"],
            "authority_expires_at": authority["expires_at"], "subject": docs["input"]["subject"],
            "official_replays": 0, "full_native_acceptance": False}

def tests_passed(root):
    body = C.read_file(root / "tests.json", SMALL_LIMIT)
    value = parse_json(body)
    require(value.get("schema") == SCHEMA + ".tests.v1" and value.get("tests_run") == TEST_COUNT
            and value.get("successful") is True and value.get("failures") == 0 and value.get("errors") == 0
            and value.get("skipped") == 0 and value.get("expected_failures") == 0
            and value.get("unexpected_successes") == 0 and value.get("forbidden_attempts") == [],
            "actual diagnostic boundary tests required")
    exit_value = parse_json(C.read_file(root / "test-exit.json", SMALL_LIMIT))
    require(exit_value.get("returncode") == 0 and exit_value.get("syntax_returncode") == 0, "actual syntax/test exits")
    expected = {n: identity(C.read_file(HERE / n, SMALL_LIMIT)) for n in ("diagnostic.py", "test_diagnostic.py")}
    require(value.get("tested_sources") == expected, "exact tested diagnostic source")
    return identity(body)

def git(repo, args):
    require(args in (["rev-parse", "HEAD"], ["rev-parse", "HEAD^{tree}"],
                     ["status", "--porcelain=v1", "--untracked-files=all"]), "fixed read-only Git argv")
    argv = ["git", "-c", "core.packedGitWindowSize=16m", "-c", "core.packedGitLimit=64m",
            "-c", "core.preloadIndex=false", "-C", str(repo), *args]
    prefix = "P196_DIAGNOSTIC_GIT_V1 "
    started = time.monotonic()
    record = {"schema": SCHEMA + ".git-command.v1", "argv": argv, "cwd": os.getcwd(),
              "timeout_seconds": 30, "kill_wait_seconds": 5, "returncode": None,
              "timed_out": False, "error": None, "cleanup_error": None,
              "complete": False, "stdout": None, "stderr": None}
    print(prefix + canonical({"event": "BEGIN", "argv": argv, "timeout_seconds": 30,
                              "combined_stream_limit": SMALL_LIMIT}).decode("ascii").rstrip("\n"), flush=True)
    process = None
    cleanup_started = False
    stdout = b""
    # Existing RLIMIT_FSIZE remains in force; file-backed capture avoids pipe-buffer growth.
    with tempfile.TemporaryFile() as out_file, tempfile.TemporaryFile() as err_file:
        try:
            process = subprocess.Popen(argv, stdout=out_file, stderr=err_file)
            try:
                process.wait(timeout=30)
            except subprocess.TimeoutExpired:
                record["timed_out"] = True
                cleanup_started = True
                process.kill()
                process.wait(timeout=5)
        except BaseException as exc:
            record["error"] = C.receipt_error(exc)
            if process is not None and not cleanup_started:
                try:
                    if process.poll() is None:
                        cleanup_started = True
                        process.kill()
                        process.wait(timeout=5)
                except BaseException as cleanup:
                    record["cleanup_error"] = C.receipt_error(cleanup)
        finally:
            if process is not None:
                record["returncode"] = process.poll()
            available = SMALL_LIMIT
            for name, stream in (("stdout", out_file), ("stderr", err_file)):
                stream.flush()
                size = os.fstat(stream.fileno()).st_size
                stream.seek(0)
                body = stream.read(min(size, available))
                available -= len(body)
                record[name] = {"file_bytes": size, "retained_identity": identity(body),
                                "complete": len(body) == size,
                                "encoding": "base64", "body": base64.b64encode(body).decode("ascii")}
                if name == "stdout":
                    stdout = body
            record["complete"] = (record["returncode"] is not None
                                  and record["stdout"]["complete"] and record["stderr"]["complete"])
            record["elapsed_seconds"] = time.monotonic() - started
            print(prefix + canonical({"event": "RESULT", **record}).decode("ascii").rstrip("\n"), flush=True)
    require(record["error"] is None and record["cleanup_error"] is None, "Git process/capture failed; exact receipt emitted")
    require(record["complete"], "Git output incomplete or exceeds fixed combined bound; exact prefixes emitted")
    require(not record["timed_out"] and record["returncode"] == 0, "fixed Git source check failed; exact streams emitted")
    return stdout

def source_state(repo):
    require(git(repo, ["rev-parse", "HEAD"]).decode().strip() == FIXED["candidate_commit"], "exact candidate commit")
    require(git(repo, ["rev-parse", "HEAD^{tree}"]).decode().strip() == FIXED["candidate_tree"], "exact candidate tree")
    require(not git(repo, ["status", "--porcelain=v1", "--untracked-files=all"]), "unchanged tracked checkout")
    raw = C.read_file(repo / FIXED["source_path"], SMALL_LIMIT)
    C.exact_identity(raw, FIXED["source_identity"])
    return {"commit": FIXED["candidate_commit"], "tree": FIXED["candidate_tree"],
            "target_path": FIXED["source_path"], "target_identity": identity(raw),
            "git_status": "clean", "cache_is_ignored_working_data": True}

def cache_admission(control, root, repo, bound):
    result = {"schema": SCHEMA + ".cache-admission.v1", "status": "FAILED", "error": None,
              "source": None, "retained": None, "inspector": bound["inspector"], "full_native_acceptance": False}
    try:
        require(os.environ.get("P196_CACHE_HIT") == "true" and os.environ.get("P196_MATCHED_KEY") == FIXED["cache_key"],
                "exact cache hit, no fallback")
        result["source"] = source_state(repo)
        expected = parse_json(C.read_file(control / "fixed-cache-target.json", SMALL_LIMIT))
        retained, diagnostics = C.inspect_cache(repo / "lean/.lake", root, expected, L)
        inspector = bound["inspector"]
        require(retained["marker"] == inspector["marker"] and retained["census"] == inspector["census"]
                and retained[L.RUNTIME_BINDING] == inspector["runtime_binding"], "complete accepted inspector equality")
        require(retained.get(L.LEDGER) == inspector["ledger"], "exact conditional original ledger")
        result.update(status="EXACT_ACCEPTED_CACHE_RETAINED", retained=retained, diagnostics=diagnostics)
    except BaseException as exc:
        result["error"] = C.receipt_error(exc)
    finally:
        write_new(root, "cache-admission.json", canonical(result))
    return 0 if result["status"] == "EXACT_ACCEPTED_CACHE_RETAINED" else 1

def prepared_compiler_matches(value):
    require(value.get("compiler_policy") == FIXED["compiler_policy"], "same exact compiler policy")
    require(value.get("wall_seconds") == 1200 and value.get("cpu_seconds") == 1200
            and value.get("virtual_memory_kib") == 8388608 and value.get("stack_kib") == 65536, "unchanged compiler limits")
    require(value["native"] == FIXED["retained_compiler_native"]
            and value["wrapper"] == FIXED["retained_compiler_wrapper"], "exact retained native/wrapper bytes, modes and paths")
    require(P.identity(Path(value["native"]["path"])) == value["native"]
            and P.identity(Path(value["wrapper"]["path"])) == value["wrapper"], "actual compiler bytes unchanged")
    require(Path(value["wrapper"]["path"]).read_bytes() == P.compiler_wrapper_bytes(Path(value["native"]["path"])),
            "byte-exact2e73 compiler wrapper")
    return value

def compiler_setup(root, repo):
    result = {"schema": SCHEMA + ".compiler-setup.v1", "status": "FAILED", "commands": [],
              "compiler": None, "lake": None, "error": None, "checker_prepared": False,
              "official_replays": 0, "full_runtime_acceptance": False}
    def command(argv, maximum=60):
        entry = {"argv": list(map(str, argv)), "cwd": str(repo / "lean"), "started": now_text()}
        result["commands"].append(entry)
        log_path = root / ("compiler-command-%02d.log" % len(result["commands"]))
        entry.update(log=log_path.name, timeout_seconds=maximum, returncode=None, output=None,
                     complete_forwarding=False, stream_offset=sum(x.get("output", {}).get("bytes", 0)
                     for x in result["commands"][:-1] if x.get("output") is not None))
        observed = None
        try:
            with log_path.open("xb") as stream:
                observed = subprocess.run(entry["argv"], cwd=repo / "lean", stdout=stream,
                                          stderr=subprocess.STDOUT, timeout=maximum, check=False)
                stream.flush(); os.fsync(stream.fileno())
            entry["returncode"] = observed.returncode
        except subprocess.TimeoutExpired:
            entry["status"] = "timed-out"
            raise
        finally:
            entry["finished"] = now_text()
            if log_path.is_file():
                body = C.read_file(log_path, FILE_LIMIT)
                entry["output"] = identity(body)
                sys.stdout.buffer.write(body); sys.stdout.buffer.flush()
                entry["complete_forwarding"] = True
        require(observed is not None and observed.returncode == 0, "compiler setup command failed")
        return body
    try:
        cache_record = parse_json(C.read_file(root / "cache-admission.json", SMALL_LIMIT))
        require(cache_record.get("status") == "EXACT_ACCEPTED_CACHE_RETAINED", "cache admission before runtime")
        require(P.compiler_policy() == FIXED["compiler_policy"], "byte-exact runtime preparer policy")
        require(Path(os.environ["ELAN_HOME"]).resolve() == Path(os.environ["RUNNER_TEMP"]).resolve() / "p196-final-elan",
                "fixed job-local toolchain root")
        command(["elan", "toolchain", "install", FIXED["toolchain"]], 600)
        selected = Path(command(["elan", "which", "lean"]).decode().strip())
        home = Path(os.environ["ELAN_HOME"]).resolve()
        require(selected.is_absolute() and not selected.is_symlink()
                and selected.resolve().is_relative_to(home / "toolchains") and selected.name == "lean",
                "actual pinned job-local compiler path")
        executable = selected.resolve()
        native = executable.with_name("lean.p196-native-v419")
        candidate = native if native.exists() else executable
        require({k: P.identity(candidate)[k] for k in ("bytes", "sha256")} == FIXED["native_lean"],
                "native bytes authenticated before invoking compiler")
        compiler = P.install_lean_wrapper(executable)
        prepared_compiler_matches(compiler)
        version = command([str(executable), "--version"])
        githash = command([str(executable), "--githash"])
        require(b"version 4.19.0," in version and githash.decode("ascii").strip() == FIXED["lean_commit"], "official version and commit")
        require(command([str(executable), "--version"]) == version
                and command([str(executable), "--githash"]) == githash, "wrapped identity probes")
        lake = executable.with_name("lake")
        require(lake.is_file() and not lake.is_symlink() and os.access(lake, os.X_OK), "actual same-toolchain Lake")
        with Path(os.environ["GITHUB_PATH"]).open("a") as output:
            output.write(str(executable.parent) + "\n"); output.flush(); os.fsync(output.fileno())
        with Path(os.environ["GITHUB_ENV"]).open("a") as output:
            output.write("ELAN_TOOLCHAIN=" + FIXED["toolchain"] + "\nLEAN_NUM_THREADS=1\n")
            output.flush(); os.fsync(output.fileno())
        result.update(status="EXACT_COMPILER_ONLY_PREPARED", compiler=compiler, lake=P.identity(lake),
                      version=version.decode().strip(), githash=githash.decode().strip())
    except BaseException as exc:
        result["error"] = C.receipt_error(exc)
    finally:
        write_new(root, "compiler-setup.json", canonical(result))
    return 0 if result["status"] == "EXACT_COMPILER_ONLY_PREPARED" else 1

def runtime_admission(root):
    value = parse_json(C.read_file(root / "compiler-setup.json", SMALL_LIMIT))
    require(value.get("status") == "EXACT_COMPILER_ONLY_PREPARED", "actual compiler setup")
    prepared_compiler_matches(value["compiler"])
    require(P.identity(Path(value["lake"]["path"])) == value["lake"]
            and Path(shutil.which("lake") or "").resolve() == Path(value["lake"]["path"]).resolve(), "actual Lake PATH identity")
    require(os.environ.get("LEAN_NUM_THREADS") == "1" and os.environ.get("ELAN_TOOLCHAIN") == FIXED["toolchain"], "exact outer threads/toolchain")
    require(not any(n in os.environ for n in ("LAKE_OVERRIDE_LEAN", "LEAN_SYSROOT", "LEAN", "LEAN_PATH", "LEAN_SRC_PATH",
                                             "PYTHONPATH", "PYTHONHOME", "PYTHONINSPECT", "PYTHONSTARTUP", "LEAN4CHECKER")),
            "no alternate compiler, import or checker selectors")
    return value

def admit_command(root, repo, bound):
    require(C.instant(bound["authority_expires_at"]) - time.time() >= 1260, "authority must cover1230-second diagnostic")
    source = source_state(repo); runtime = runtime_admission(root)
    require(parse_json(C.read_file(root / "cache-admission.json", SMALL_LIMIT)).get("status") == "EXACT_ACCEPTED_CACHE_RETAINED",
            "exact current cache admission")
    for name in (FIXED["phase"] + ".json", FIXED["phase"] + ".log", "diagnostic-admission.json"):
        require(not (root / name).exists(), "one diagnostic command; no retry")
    value = {"schema": SCHEMA + ".command-admission.v1", "status": "ADMITTED_ONE_FIXED_DIAGNOSTIC",
             "source": source, "compiler_setup": identity(C.read_file(root / "compiler-setup.json", SMALL_LIMIT)),
             "argv": FIXED["argv"], "cwd": str(repo / "lean"), "timeout_seconds": 1230,
             "binding": bound["binding"], "official_replays": 0, "full_native_acceptance": False}
    write_new(root, "diagnostic-admission.json", canonical(value))
    return 0

def diagnostic_phase_exact(phase, log, cwd):
    require(phase.get("phase") == FIXED["phase"] and phase.get("argv") == FIXED["argv"]
            and phase.get("argv_exact") is True and phase.get("cwd") == cwd and phase.get("timeout_seconds") == 1230,
            "exact sole diagnostic argv/cwd/budget")
    require(phase.get("status") in ("passed", "failed", "timed-out", "interrupted")
            and type(phase.get("runner_exit_code")) is int, "actual terminal diagnostic exit")
    actual = identity(log)
    require(phase["log"].get("bytes") == actual["bytes"] and phase["log"].get("sha256") == actual["sha256"]
            and phase["log"].get("stream_bytes") == actual["bytes"] and phase["log"].get("stream_sha256") == actual["sha256"]
            and phase["log"].get("file_fsync_succeeded") is True and phase["log"].get("finalization") == "completed",
            "complete raw combined diagnostic stream required")
    return actual

def after(root, repo, bound):
    result = {"schema": SCHEMA + ".result.v1", "status": "INCOMPLETE_DIAGNOSTIC_DATA",
              "diagnostic_exit": None, "phase": None, "log": None, "cache_after": None,
              "source_after": None, "error": None, "official_replays": 0, "full_native_acceptance": False}
    try:
        admission = parse_json(C.read_file(root / "diagnostic-admission.json", SMALL_LIMIT))
        require(admission.get("binding") == bound["binding"] and admission.get("argv") == FIXED["argv"], "actual command admission")
        phase_raw = C.read_file(root / (FIXED["phase"] + ".json"), SMALL_LIMIT)
        phase = parse_json(phase_raw)
        log = C.read_file(root / (FIXED["phase"] + ".log"), FILE_LIMIT)
        result["log"] = diagnostic_phase_exact(phase, log, str(repo / "lean"))
        require(phase.get("source", {}).get("commit") == FIXED["candidate_commit"]
                and phase.get("source", {}).get("tree") == FIXED["candidate_tree"], "actual diagnostic source receipt")
        outer = parse_json(C.read_file(root / "diagnostic-outer-exit.json", SMALL_LIMIT))
        require(outer.get("schema") == SCHEMA + ".command-exit.v1"
                and outer.get("command") == FIXED["phase"]
                and type(outer.get("returncode")) is int
                and outer["returncode"] == phase["runner_exit_code"], "actual outer diagnostic exit equality")
        result["phase"] = identity(phase_raw); result["diagnostic_exit"] = phase["runner_exit_code"]
        result["source_after"] = source_state(repo); runtime_admission(root)
        cache = repo / "lean/.lake"
        before = parse_json(C.read_file(root / "cache-census.json", FILE_LIMIT))
        after_value = L.cache_census(cache)
        for name in (L.RUNTIME_BINDING, L.LEDGER):
            require(before["files"].get(name) == after_value["files"].get(name), "no ledger/runtime metadata mutation")
        marker, _ = L.read_file(cache / L.CACHE_MARKER, L.MAX_BINDING)
        require(marker == bound["inspector"]["marker"], "saved marker bytes unchanged; no cache save")
        raw = (json.dumps(after_value, indent=2, sort_keys=True) + "\n").encode()
        result["cache_after"] = write_new(root, "cache-after.json", raw, FILE_LIMIT)
        result["status"] = "COMPLETE_DIAGNOSTIC_DATA"
    except BaseException as exc:
        result["error"] = C.receipt_error(exc)
    finally:
        write_new(root, "diagnostic-result.json", canonical(result))
    return 0 if result["status"] == "COMPLETE_DIAGNOSTIC_DATA" else 1

INSPECTOR_MANIFEST_PIN = {"bytes":5048,"sha256":"124d66a464ccb38078d951fdddd8ca5aabdc3ec4354665a1cbf5c8672ece4dd4","git_blob":"101287aef8c49e492224c868855ef1181031325e"}

class API:
    def __init__(self, root, token, authorize, opener=None):
        require(bool(token) and "\n" not in token and "\r" not in token, "API credential absent or malformed")
        self.root, self.token, self.authorize = root, token, authorize
        self.opener = opener or urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())
        self.sequence = 0

    def request(self, role, method, suffix, payload=None, cap=SMALL_LIMIT, seconds=15):
        require(re.fullmatch(r"[a-z0-9-]+", role) is not None, "HTTP role")
        require(method in ("GET", "POST"), "HTTP method")
        require(suffix.startswith("/git/") and "?" not in suffix and "#" not in suffix and "://" not in suffix, "Git API only")
        require(not any(x in suffix for x in ("/../", "//", "%")), "unsafe API suffix")
        allowed = (method == "GET" and re.fullmatch(r"/git/(?:blobs|trees|commits)/[0-9a-f]{40}", suffix)) or (
            method == "GET" and suffix == "/git/ref/heads/" + FIXED["custody_branch"]) or (
            method == "POST" and suffix in ("/git/blobs", "/git/trees", "/git/commits", "/git/refs"))
        require(bool(allowed), "unlisted Git API route")
        if method == "POST":
            self.authorize()
        encoded = None if payload is None else canonical(payload)
        require(encoded is None or len(encoded) <= JSON_LIMIT, "request JSON exceeds bound")
        self.sequence += 1
        require(self.sequence <= 48, "HTTP call count exceeds bound")
        prefix = "http-" + str(self.sequence).zfill(2) + "-" + role
        request = urllib.request.Request(API_BASE + suffix, data=encoded, method=method,
            headers={"Authorization": "Bearer " + self.token, "Accept": "application/vnd.github+json",
                     "X-GitHub-Api-Version": "2022-11-28", "Accept-Encoding": "identity",
                     "Content-Type": "application/json", "User-Agent": "p196-exact-carrier261419"})
        event = {"role": role, "method": method, "url": API_BASE + suffix, "started": now_text(),
                 "request_identity": None if encoded is None else identity(encoded), "response_status": None,
                 "response_complete": False, "response_identity": None, "error_type": None}
        response = None
        body = bytearray()
        try:
            try:
                response = self.opener.open(request, timeout=remaining(seconds))
            except urllib.error.HTTPError as exc:
                response = exc
            event["response_status"] = response.status
            require(response.headers.get("Content-Encoding", "identity").lower() == "identity", "encoded HTTP response")
            while True:
                remaining(seconds)
                block = response.read(min(65_536, cap + 1 - len(body)))
                if not block:
                    event["response_complete"] = True
                    break
                body.extend(block)
                require(len(body) <= cap, "HTTP response bound exceeded; retained prefix is incomplete")
            raw = bytes(body)
            require(self.token.encode() not in raw, "credential unexpectedly echoed in response")
            require(response.status == (201 if method == "POST" else 200), "unexpected HTTP status " + str(response.status))
            value = parse_json(raw)
            require(isinstance(value, dict), "HTTP JSON object required")
            return value
        except BaseException as exc:
            event["error_type"] = type(exc).__name__
            raise
        finally:
            if response is not None:
                response.close()
            raw = bytes(body)
            event["response_identity"] = identity(raw)
            event["finished"] = now_text()
            if self.token.encode() in raw:
                event["response_withheld"] = "credential echoed; no body persisted"
            else:
                event["response_file"] = prefix + ".json"
                write_new(self.root, prefix + ".json", raw, cap + 1)
            append_journal(self.root, event, self.token)


SMALL_ROLES = ("source-validation.json", "authorization-preflight.stdout", "authorization-preflight.stderr",
               "authorization-exit.json", "test-exit.json", "tests.json", "tests.stdout", "tests.stderr",
               "syntax.stdout", "syntax.stderr", "cache-admission.json", "cache-guard.json",
               "compiler-setup.json", "compiler-setup-phase.json", "elan-install.json",
               "diagnostic-admission.json", "diagnostic-admit.json", "diagnostic-result.json", "diagnostic-after.json",
               "job-outcomes.json", "cache-diagnostics.json", "diagnostic-outer-exit.json",
               "authorization.stdout", "authorization.stderr",
               "authorize-control-failure.json", "cache-control-failure.json", "setup-control-failure.json",
               "admit-control-failure.json", "after-control-failure.json", "publish-control-failure.json")
LARGE_ROLES = ("cache-marker.json", "cache-census.json", "cache-runtime-binding.json", "cache-ledger.json",
               "cache-after.json", "diagnostic-failed-target-01.json", "diagnostic-failed-target-01.log",
               "compiler-setup-phase.log", "elan-install.log",
               "cache-guard.log", "diagnostic-admit.log", "diagnostic-after.log")

def publication_large_bodies(root):
    return {name: C.read_file(root / name, FILE_LIMIT) for name in LARGE_ROLES if (root / name).exists()}

def publish(control, root, bound):
    token = os.environ.pop("GITHUB_TOKEN", "")
    final = {"schema": SCHEMA + ".publication.v1", "status": "FAILED", "source": bound,
             "created_commit": None, "created_tree": None, "actual_ref_readback": None, "error": None,
             "later_provider_terminal": None, "later_artifact_upload": None, "full_native_acceptance": False}
    try:
        tests_passed(root)
        result_path = root / "diagnostic-result.json"
        result = parse_json(C.read_file(result_path, SMALL_LIMIT)) if result_path.exists() else None
        complete = result is not None and result.get("status") == "COMPLETE_DIAGNOSTIC_DATA"
        bodies = publication_large_bodies(root)
        if complete:
            needed = {"cache-marker.json", "cache-census.json", "cache-runtime-binding.json", "cache-after.json",
                      FIXED["phase"] + ".json", FIXED["phase"] + ".log", "compiler-setup-phase.log", "elan-install.log",
                      "cache-guard.log", "diagnostic-admit.log", "diagnostic-after.log"}
            if bound["inspector"]["ledger"] is not None:
                needed.add("cache-ledger.json")
            require(set(bodies) == needed, "complete diagnostic DATA roles")
            for name, pin in ((FIXED["phase"] + ".log", result["log"]), (FIXED["phase"] + ".json", result["phase"]),
                              ("cache-after.json", result["cache_after"])):
                C.exact_identity(bodies[name], pin)
        capsule = {"schema": SCHEMA + ".capsule.v1", "source": bound, "records": {}, "absent": [],
                   "full_native_acceptance": False}
        for name in SMALL_ROLES:
            path = root / name
            if path.exists() or path.is_symlink():
                raw = C.read_file(path, SMALL_LIMIT)
                require(token.encode() not in raw, "credential in evidence")
                capsule["records"][name] = {"identity": identity(raw), "encoding": "base64",
                                            "complete_body": base64.b64encode(raw).decode("ascii")}
            else:
                capsule["absent"].append(name)
        bodies["diagnostic-capsule.json"] = canonical(capsule)
        require(len(bodies["diagnostic-capsule.json"]) <= FILE_LIMIT, "bounded complete diagnostic capsule")
        request = {"schema": SCHEMA + ".publication-request.v1", "source": bound,
                   "diagnostic_data_complete": complete, "diagnostic_exit": None if result is None else result.get("diagnostic_exit"),
                   "bodies": {n: identity(b) for n, b in bodies.items()}, "custody_branch": FIXED["custody_branch"],
                   "parents": [], "publication": None, "provider_terminal": None, "upload": None,
                   "full_native_acceptance": False}
        bodies["publication-request.json"] = canonical(request)
        write_new(root, "publication-request.json", bodies["publication-request.json"])
        estimated_http_bytes = sum(4 * ((len(body) + 2) // 3) + 4096 for body in bodies.values()) + 48 * 4096
        require(C.output_bytes(root) + estimated_http_bytes + 1048576 <= C.EVIDENCE_LIMIT,
                "complete DATA and response custody must fit unchanged aggregate bound")
        api = API(root, token, lambda: controls(control, root))
        entries = []
        for number, (name, raw) in enumerate(sorted(bodies.items()), 1):
            require(len(raw) <= FILE_LIMIT and token.encode() not in raw, "bounded credential-free DATA")
            pin = identity(raw)
            posted = api.request("body-" + str(number), "POST", "/git/blobs",
                                 {"encoding": "base64", "content": base64.b64encode(raw).decode("ascii")}, seconds=60)
            require(posted.get("sha") == pin["git_blob"], "posted blob identity")
            observed = api.request("body-read-" + str(number), "GET", "/git/blobs/" + pin["git_blob"],
                                   cap=JSON_LIMIT, seconds=60)
            require(C.decode_blob(observed, pin, FILE_LIMIT) == raw, "complete literal Git readback")
            entries.append({"path": name, "mode": "100644", "type": "blob", "sha": pin["git_blob"]})
        tree = C.git_tree_identity(entries)
        posted = api.request("tree", "POST", "/git/trees", {"tree": entries})
        require(posted.get("sha") == tree, "created raw tree")
        observed = api.request("tree-read", "GET", "/git/trees/" + tree)
        require(observed.get("truncated") is False and C.git_tree_identity(observed["tree"]) == tree, "whole raw tree readback")
        normal = lambda rows: sorted(({k: x[k] for k in ("path", "mode", "type", "sha")} for x in rows), key=lambda x: x["path"])
        require(normal(observed["tree"]) == normal(entries), "exact DATA leaves")
        commit = api.request("commit", "POST", "/git/commits",
                             {"message": "Retain one fixed ShortBoundary diagnostic " + os.environ["GITHUB_RUN_ID"] + "/1",
                              "tree": tree, "parents": []})["sha"]
        require(re.fullmatch(r"[0-9a-f]{40}", commit) is not None, "actual custody commit")
        actual = api.request("commit-read", "GET", "/git/commits/" + commit)
        require(actual.get("sha") == commit and actual["tree"]["sha"] == tree and actual.get("parents") == [], "orphan custody")
        ref = "refs/heads/" + FIXED["custody_branch"]
        created = api.request("ref", "POST", "/git/refs", {"ref": ref, "sha": commit})
        require(created.get("ref") == ref and created["object"]["sha"] == commit, "fresh custody ref only")
        observed = api.request("ref-read", "GET", "/git/ref/heads/" + FIXED["custody_branch"])
        require(observed.get("ref") == ref and observed["object"]["sha"] == commit, "actual custody readback")
        final.update(status="DIAGNOSTIC_DATA_CUSTODY_VERIFIED" if complete else "FAILURE_DATA_CUSTODY_VERIFIED",
                     created_commit=commit, created_tree=tree, actual_ref_readback=observed)
    except BaseException as exc:
        final["error"] = C.receipt_error(exc, token)
    finally:
        if C.INTERRUPTED is not None:
            final["status"] = "FAILED"
        final["interruption_signal"] = C.INTERRUPTED
        write_new(root, "publication.json", canonical(final))
        print(json.dumps({"status": final["status"], "commit": final["created_commit"], "tree": final["created_tree"],
                          "full_native_acceptance": False}, sort_keys=True))
    return 0 if final["status"] == "DIAGNOSTIC_DATA_CUSTODY_VERIFIED" else 1

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("command", choices=("authorize", "cache", "setup", "admit", "after", "publish"))
    args = parser.parse_args()
    seconds = 180 if args.command == "publish" else 200 if args.command in ("cache", "after") else 525 if args.command == "setup" else 45
    if args.command == "setup":
        # DATA publication file limits do not apply to runtime installation.
        C.DEADLINE = time.monotonic() + seconds
        for signum in (signal.SIGTERM, signal.SIGINT, signal.SIGALRM):
            signal.signal(signum, C.signal_stop)
        signal.setitimer(signal.ITIMER_REAL, seconds)
    else:
        C.begin_limits(seconds)
    control, root, repo = paths()
    try:
        bound = controls(control, root)
        if args.command == "authorize":
            write_new(root, "source-validation.json", canonical(bound)); return 0
        tests_passed(root)
        if args.command == "cache":
            return cache_admission(control, root, repo, bound)
        if args.command == "setup":
            return compiler_setup(root, repo)
        if args.command == "admit":
            return admit_command(root, repo, bound)
        if args.command == "after":
            return after(root, repo, bound)
        return publish(control, root, bound)
    except BaseException as exc:
        name = args.command + "-control-failure.json"
        write_new(root, name, canonical({"schema": SCHEMA + ".failure.v1", "status": "FAILED",
                                        "error": C.receipt_error(exc), "full_native_acceptance": False}))
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
