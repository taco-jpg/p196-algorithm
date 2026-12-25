#!/usr/bin/env python3
"""Hydrate only the separately authorized c7eef historical source context.

The accepted exact ad086+d22 control remains a preserved predecessor. This
separate source retains its transport and the exact81ef full-object decoder,
validates original30 current-list provenance read-only, and verifies/fetches
only the one c7eef provider-bound root. It runs before canonical applications
at the unchanged19091-path,7665-input source cut. No earlier receipt is widened.
"""
from __future__ import annotations
import argparse
import base64
import hashlib
import importlib.util
import json
import re
import subprocess
import os
from pathlib import Path
import shutil
import signal
import stat
import sys
import time
import types

BASE = Path("/workspace/library-files/.p196-review104")
ROOT = BASE / "final_union"
HERE = Path("/workspace/library-files/.p196-continuation104/continuation_preparation_01/controls")
HISTORY = BASE / "continuation_preparation_01/current_history"
MATERIALIZATION = BASE / "continuation_preparation_01/materialization"
MATERIALIZER_PATH = BASE / "source_artifact_materializer_01/materialize_source_artifact.py"
HISTORY_GUARD_PATH = BASE / "source_materialization_bindings_01/current_history_guard.py"
MATERIALIZER = {"git_blob": "81ef9011b7010ac3558b26ac6e7a9583000f0403", "bytes": 69623,
                "sha256": "759bcd8f64ef8d4a711180c912dd4e627900090470e51fd6eecfd9654a3b6454"}
HISTORY_GUARD = {"git_blob": "60a04a6b64ae86b56b4672af5a1dd8cd4941f060", "bytes": 16892,
                 "sha256": "903e7145067c85c1642e8c7f600f31717a78776c08312375c650f8fd80437616"}
PROVIDER_PAIRS = {"git_blob": "47d408a130de146cc529e83e9684dee66224091c", "bytes": 3663,
                  "sha256": "cbfc6e278c8f0505edb4e2760ee435ea753e3403224b4208a744a9c387124ba6"}
PROVIDER_PACKET = {"git_blob": "4aac55c9c27d36898526949c194c541b44a50f15", "bytes": 223523,
                   "sha256": "851a75ddd1f66458a9c0a6d96481511f7b42efdb2f59d5708248ab3a26586f4d"}
EARLIER_OBSERVED_LIST = {"git_blob": "3ce5a1a17753ee90817dce437eac65531a5b0913", "bytes": 1585,
                         "sha256": "30d6dea66ee4953d97a7080969c8d954907a9e61f7b3407a3d3d322941591826"}
CURRENT_SOURCE_RUN = 51768800602
CURRENT_SOURCE_ATTEMPT = 1
CURRENT_SOURCE_JOB = "final_prepare"
ORIGINAL_HYDRATOR = {"git_blob": "554347d70d8dd336e13efda9d335da0f51499af8", "bytes": 62671,
                     "sha256": "5617c2b153c096ad90db81e8351aed74087f841a32cd27a8e30316142cb668c6"}
SUPPLEMENTAL_C7EEF_PROVIDER = {"git_blob": "29d2e67f0334f8dc68f38362a98b89c8cbf94e5c", "bytes": 543453,
                              "sha256": "58f7e595d7e3c55c3b1947b705d5c1ea8008cd692e4f504458a343d396f683da"}
EXACT_TWO_CONTEXT_PREDECESSOR = {"git_blob": "3a5f1221ae8aba66abb66c3e43488e4f5bf4ae79", "bytes": 68649,
                                 "sha256": "9d8be03cc6317ac2be66f0409baf6d5fb1e0ce0b5c6a8714533cde56442cdf33"}
SUPPLEMENTAL_CONTEXTS = (
    {"commit": "c7eef3eda285ce73899d25a204469d806f02dd2d",
     "tree": "dce2b93b5153aa932e9d7c2cc03a24ab059d7257"},
)
SUPPLEMENTAL_OUTPUT = Path("/workspace/library-files/.p196-continuation104/c7eef_history_hydration_01")
MAX_WORKSPACE_BYTES = 10 * 1024**3
MAX_WORKSPACE_MEMBERS = 200000
MIN_FETCH_FREE_BYTES = 4 * 1024**3 + 256 * 1024**2
MIN_LOCAL_FREE_BYTES = 256 * 1024**2
COMPRESSED_EXPORT_BOUND = 4 * 1024**3
EVIDENCE_RESERVE_BYTES = 64 * 1024**2
EVIDENCE_RESERVE_MEMBERS = 1024
REQUEST_SCHEMA = "p196.c7eef-only-context-hydration.request.v1"
RECEIPT_SCHEMA = "p196.c7eef-only-context-hydration-receipt.v1"

def require(value, message):
    if not value:
        raise ValueError(message)

def identify(raw):
    return {"git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}

def load_verified_module(name, path, expected):
    require(name not in sys.modules and path.is_absolute()
            and path.resolve(strict=True) == path and not path.is_symlink(),
            "Verified module path or name differs")
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
        before = os.fstat(stream.fileno())
        require(stat.S_ISREG(before.st_mode) and stat.S_IMODE(before.st_mode) == 0o644
                and before.st_size == expected["bytes"], "Verified source type/mode/size differs")
        raw = stream.read(expected["bytes"] + 1)
        after = os.fstat(stream.fileno())
    key = lambda item: (item.st_dev, item.st_ino, item.st_mode, item.st_size,
                        item.st_mtime_ns, item.st_ctime_ns)
    require(key(before) == key(after) == key(path.lstat()) and identify(raw) == expected,
            "Verified source identity changed")
    module = types.ModuleType(name)
    module.__file__, module.__package__ = str(path), ""
    module.__spec__ = importlib.util.spec_from_loader(name, loader=None, origin=str(path))
    sys.modules[name] = module
    exec(compile(raw, str(path), "exec", dont_inherit=True), module.__dict__)
    return module, raw

def session_type(M, H):
    need, timestamp, safe_error, json_bytes = M.need, M.timestamp, M.safe_error, M.json_bytes
    MAX_LISTING, MAX_STDERR = M.MAX_LISTING, M.MAX_STDERR
    identity, oid = M.identity, M.oid
    class CurrentHistory(M.Session):
        def __init__(self, output, request_path, request_raw, request, source_path, source_pin):
            self.output = output
            self.request_path, self.request_raw, self.request = request_path, request_raw, request
            self.source_path, self.source_pin = source_path, source_pin
            self.started = time.monotonic()
            self.deadline = self.started + M.TOTAL_SECONDS - M.CLEANUP_SECONDS
            self.active = None
            self.commands, self.phases, self.input_states, self.decoded = [], [], {}, {}
            root_stat, git_stat = ROOT.lstat(), (ROOT / ".git").lstat()
            self.root_inode = (root_stat.st_dev, root_stat.st_ino)
            self.git_inode = (git_stat.st_dev, git_stat.st_ino)
            self.token = os.environ.get("GITHUB_TOKEN", "")
            M.need("\n" not in self.token and "\r" not in self.token, "Invalid authentication environment")
            self.auth = base64.b64encode(("x-access-token:" + self.token).encode()).decode() if self.token else ""
            self.secrets = (self.token, self.auth)
            self.snapshot_prefix = None
            self.before_control = None
            self.before_full_files = None
            self.completed_contexts = False
            self.storage_observations = []
            self.next_storage_scan = 0.0
            self.context_attempts = []
            self.fetch_attempts = []
            output.mkdir(mode=0o700)
            self.output_inode = (output.stat().st_dev, output.stat().st_ino)
            for name in ("commands", "phases", "inputs", "observations", "empty-template", "empty-hooks"):
                (output / name).mkdir(mode=0o700)
            self.git_executable = Path(shutil.which("git") or "")
            M.need(self.git_executable.is_absolute(), "Git executable is unavailable")
            self.git_executable = self.git_executable.resolve(strict=True)
            self.receipt = {
                "schema": RECEIPT_SCHEMA, "executed": True, "status": "started",
                "started_at": M.timestamp(), "target": str(ROOT),
                "source_cut": {"tree": M.TARGET_TREE, "map": M.MAP, "tracked_entries": 19091},
                "request": {"path": str(request_path), **M.identity(request_raw)},
                "hydrator_source": {"path": str(source_path), **source_pin},
                "derivation_source": ORIGINAL_HYDRATOR,
                "exact_two_context_predecessor": EXACT_TWO_CONTEXT_PREDECESSOR,
                "prior_two_context_receipt_replaced_or_widened": False,
                "context_scope": "EXACT_C7EEF_ONLY",
                "supplemental_contexts": list(SUPPLEMENTAL_CONTEXTS),
                "original30_hydrator_invoked": False,
                "original30_hydration_request_or_receipt_written": False,
                "authentic_materializer": MATERIALIZER, "authentic_history_guard": HISTORY_GUARD,
                "provider_pairs": PROVIDER_PAIRS, "provider_packet": PROVIDER_PACKET,
                "maximum_seconds": M.TOTAL_SECONDS, "work_seconds": M.TOTAL_SECONDS - M.CLEANUP_SECONDS,
                "cleanup_seconds": M.CLEANUP_SECONDS,
                "actual_context_count": None, "complete_original_contexts_verified": False,
                "full_source_index_native_guards_unchanged": False,
                "source_only": True, "native_verification": "not-run", "actual_native_runs": 0,
                "source_commits_created": False, "source_payloads_written": 0,
                "canonical_index_writes": 0, "canonical_map_writes": 0,
                "remote_refs_written": False, "main_updated": False,
                "ancestor_commits_required": False, "manual_shallow_boundary_edits": False,
                "old30_ledger_recreated": False, "earlier6688_receipt_recreated": False,
                "coverage_of_later170_or_LIVE_contexts_claimed": False,
            }
            self.save("inputs/request.json", request_raw)
            self.save("inputs/executed-hydrator.py", M.read_file(source_path, source_pin["bytes"], True)[1])
            self.save("observations/started.json", M.json_bytes(self.receipt))

        def save(self, name, raw):
            if self.snapshot_prefix is not None:
                names = {
                    "observations/full-materialized-files.json":
                        "observations/" + self.snapshot_prefix + "-full-current-source.json",
                    "observations/fully-decoded-objects.json":
                        "observations/" + self.snapshot_prefix + "-fully-decoded-objects.json",
                }
                name = names.get(name, name)
            return M.Session.save(self, name, raw)

        def source_guard(self, label):
            M.need(not os.path.lexists(ROOT / ".git/index.lock"), "Concurrent index lock exists")
            result = M.Session.source_guard(self, label)
            M.need(not os.path.lexists(ROOT / ".git/index.lock"), "Concurrent index lock appeared")
            return result

        def control_guard(self, label):
            self.own_root()
            M.need(not os.path.lexists(ROOT / ".git/index.lock"), "Concurrent index lock exists")
            result = {}
            for name in ("HEAD", "index", "config", "packed-refs", "FETCH_HEAD", "ORIG_HEAD", "config.worktree"):
                path = ROOT / ".git" / name
                if not os.path.lexists(path):
                    result[name] = None
                    continue
                pin, raw, state = M.read_file(path, 16 * 1024 * 1024, True)
                result[name] = {"identity": pin, "filesystem_mode": stat.S_IMODE(path.lstat().st_mode),
                                "state": list(state)}
                if name in ("HEAD", "index"):
                    self.save("observations/" + label + "-" + name + ".original", raw)
            refs = self.command(label + "-explicit-refs", "for-each-ref",
                                "--format=%(objectname) %(refname)", limit=4096)
            M.need(refs == b"", "Named refs differ from the genuine isolated source repository")
            result["refs"] = M.identity(refs)
            self.save("observations/" + label + "-git-control-guard.json", M.json_bytes(result))
            return result

        def read_bound(self, name, descriptor, expected_path=None, expected_identity=None, collect=True):
            path = M.absolute(descriptor["path"])
            M.need(not M.overlaps(path, self.output) and not M.overlaps(path, ROOT),
                   "Hydration input overlaps source or evidence output")
            if expected_path is not None:
                M.need(path == expected_path, "Actual input path differs: " + name)
            if expected_identity is not None:
                M.need(M.pin(descriptor) == expected_identity, "Input source pin differs: " + name)
            return self.input(name, descriptor, M.MAX_JSON, collect)

        def storage_guard(self, label, network=False, force=False):
            self.own_root()
            self.own_output()
            reserve = MIN_FETCH_FREE_BYTES if network else MIN_LOCAL_FREE_BYTES
            available = min(shutil.disk_usage(BASE).free, shutil.disk_usage(self.output).free)
            M.need(available >= reserve, "Insufficient free space for bounded context transport/evidence")
            now = time.monotonic()
            if not force and now < self.next_storage_scan:
                return
            total, members, vanished = 0, 0, 0
            for parent, directories, files in os.walk(BASE, followlinks=False):
                self.budget()
                for name in directories + files:
                    path = Path(parent) / name
                    try:
                        item = path.lstat()
                    except FileNotFoundError:
                        M.need(network, "Workspace changed outside an active Git transport")
                        vanished += 1
                        continue
                    members += 1
                    if stat.S_ISREG(item.st_mode):
                        total += item.st_size
                    else:
                        M.need(stat.S_ISDIR(item.st_mode) or stat.S_ISLNK(item.st_mode),
                               "Unsupported workspace filesystem member")
                    M.need(total <= MAX_WORKSPACE_BYTES - EVIDENCE_RESERVE_BYTES
                           and members <= MAX_WORKSPACE_MEMBERS - EVIDENCE_RESERVE_MEMBERS,
                           "Workspace export bound or explicit terminal-evidence reserve would be exceeded")
            self.next_storage_scan = time.monotonic() + 1.0
            record = {"label": label, "at": M.timestamp(), "regular_file_bytes_observed": total,
                      "members_observed": members, "vanished_during_active_transport": vanished,
                      "free_bytes_observed": available, "minimum_free_bytes": reserve,
                      "workspace_maximum_bytes": MAX_WORKSPACE_BYTES,
                      "workspace_maximum_members": MAX_WORKSPACE_MEMBERS,
                      "reserved_terminal_evidence_bytes": EVIDENCE_RESERVE_BYTES,
                      "reserved_terminal_evidence_members": EVIDENCE_RESERVE_MEMBERS,
                      "live_transport_sample": network,
                      "compressed_archive_size_not_predicted": True,
                      "unchanged_exporter_compressed_archive_bound": COMPRESSED_EXPORT_BOUND}
            self.storage_observations.append(record)
            self.save("observations/storage-%03d.json" % len(self.storage_observations), M.json_bytes(record))

        def command(self, label, *argv, seconds=120, limit=MAX_LISTING, network=False, input_bytes=None):
            if not network and input_bytes is None:
                return M.Session.command(self, label, *argv, seconds=seconds, limit=limit, network=False)
            if input_bytes is not None:
                need(not network and argv == ('cat-file', '--batch-check')
                     and type(input_bytes) is bytes and 0 < len(input_bytes) <= 64 * 41
                     and input_bytes.endswith(b'\n'), 'Only bounded local missing-object probes may use stdin')
                keys = input_bytes.decode('ascii').splitlines()
                need(keys == sorted(set(M.oid(key) for key in keys)), 'Missing-object probe keys differ')
            folder, record = self.command_folder(label, list(argv), seconds, network)
            record['process_started'] = False
            out_path, err_path = folder / "stdout.bin", folder / "stderr.bin"
            problem = None
            proc = None
            input_stream = None
            begun = time.monotonic()
            try:
                if network:
                    self.storage_guard(label + '-before', network=True, force=True)
                if input_bytes is not None:
                    stdin_path = folder / 'stdin-requests.txt'
                    record['stdin'] = self.save(str(stdin_path.relative_to(self.output)), input_bytes)
                    input_stream = stdin_path.open('rb')
                with out_path.open("xb") as out, err_path.open("xb") as err:
                    proc = subprocess.Popen([str(self.git_executable), *argv], cwd=ROOT,
                                            env=self.env(network), stdin=input_stream if input_stream is not None else subprocess.DEVNULL,
                                            stdout=out, stderr=err, start_new_session=True)
                    self.active = proc
                    record['process_started'], record['pid'] = True, proc.pid
                    until = min(self.deadline, begun + seconds)
                    while proc.poll() is None:
                        if network:
                            self.storage_guard(label + '-running', network=True)
                        need(time.monotonic() < until, "Command time bound exceeded")
                        need(out_path.stat().st_size <= limit and err_path.stat().st_size <= MAX_STDERR,
                             "Command output bound exceeded")
                        time.sleep(0.05)
                    record["returncode"] = proc.returncode
                    if network:
                        self.storage_guard(label + '-after', network=True, force=True)
                    need(out_path.stat().st_size <= limit and err_path.stat().st_size <= MAX_STDERR,
                         "Command output bound exceeded")
            except BaseException as error:
                problem = error
            finally:
                self.stop_child()
                if input_stream is not None:
                    input_stream.close()
                if proc is not None:
                    record["returncode"] = proc.returncode
                record["finished_at"] = timestamp()
                record["elapsed_seconds"] = time.monotonic() - begun
                if out_path.exists():
                    record["stdout"], raw = self.retain_output(out_path, network)
                else:
                    raw = b""
                if err_path.exists():
                    record["stderr"], _ = self.retain_output(err_path, network)
                if problem is not None:
                    record["failure"] = safe_error(problem, self.secrets)
                self.save(str((folder / "outcome.json").relative_to(self.output)), json_bytes(record))
            if problem is not None:
                raise problem
            need(record["returncode"] == 0, "Git command failed: " + label)
            self.own_root()
            return raw

        def hydrate(self, commit, tree, label, transport):
            raw = self.command(label + "-raw-commit", "cat-file", "commit", commit, limit=1048576)
            need(identity(raw, "commit")["git_blob"] == commit, "Genuine original commit hash differs")
            header, separator, _message = raw.partition(b"\n\n")
            need(separator and header.splitlines()[0] == ("tree " + tree).encode("ascii"),
                 "Original commit root tree differs")
            parents = []
            for line in header.splitlines():
                if line.startswith(b"parent "):
                    parents.append(oid(line[7:].decode("ascii")))
            record = {"commit": commit, "tree": tree, "raw_commit": identity(raw),
                      "original_parent_lines": parents, "parents_rewritten": False,
                      "parent_ancestry_fetched_or_required": False,
                      "explicit_depth": 1 if transport["fetch_performed"] else None,
                      "unfiltered_refetch": transport["refetch_performed"],
                      "transport": transport, "full_tree_closure_asserted_by_this_record": False}
            self.save("observations/" + label + "-original-commit.json", json_bytes(record))
            return record

        def probe_missing_objects(self, item, label, first_command, objects):
            candidates = {item["commit"], item["tree"]}
            observed = set()
            if objects is not None:
                observed.update(sorted(set(objects) - set(self.decoded))[:62])
            for command in self.commands[first_command:]:
                stderr = command.get("stderr")
                if stderr is not None and not stderr.get("redacted", False):
                    raw = M.read_file(self.output / M.relative(stderr["path"]), M.MAX_STDERR, True)[1]
                    observed.update(value.decode("ascii") for value in
                                    re.findall(rb"(?<![0-9a-f])[0-9a-f]{40}(?![0-9a-f])", raw))
                headers = command.get("stdout-headers.txt")
                if headers is not None:
                    raw = M.read_file(self.output / M.relative(headers["path"]), M.MAX_LISTING, True)[1]
                    for line in raw.splitlines():
                        fields = line.split()
                        if len(fields) == 2 and fields[1] == b"missing":
                            observed.add(M.oid(fields[0].decode("ascii")))
                if command["label"] == label + "-tree" and command.get("stdout"):
                    raw = M.read_file(self.output / M.relative(command["stdout"]["path"]),
                                      M.MAX_LISTING, True)[1]
                    for row in raw.split(b"\0"):
                        head, tab, _path = row.partition(b"\t")
                        fields = head.split()
                        if tab and len(fields) == 4 and fields[1] == b"blob" and fields[3] == b"-":
                            observed.add(M.oid(fields[2].decode("ascii")))
            candidates.update(sorted(observed - candidates)[:64 - len(candidates)])
            keys = sorted(candidates)
            raw = self.command(label + "-missing-probe", "cat-file", "--batch-check",
                               seconds=30, limit=64 * 256,
                               input_bytes=("".join(key + "\n" for key in keys)).encode("ascii"))
            lines = raw.splitlines()
            M.need(len(lines) == len(keys), "Local missing-object probe response count differs")
            missing, present = [], []
            for key, line in zip(keys, lines):
                fields = line.split()
                if fields == [key.encode("ascii"), b"missing"]:
                    missing.append(key)
                else:
                    M.need(len(fields) == 3 and fields[0] == key.encode("ascii")
                           and fields[1] in (b"commit", b"tree", b"blob", b"tag")
                           and fields[2].isdigit(), "Malformed local typed object-presence response")
                    present.append({"git_object": key, "type": fields[1].decode("ascii"),
                                    "bytes": int(fields[2])})
            return {"missing_objects_observed": missing, "present_probe_objects": present,
                    "probe_command_index": len(self.commands), "candidate_count": len(keys),
                    "complete_missing_closure_inventory_claimed": False,
                    "network_used_by_probe": False}

        def context_attempt(self, item, label, transport):
            self.budget()
            self.storage_guard(label, network=False)
            first_command = len(self.commands)
            record = {"label": label, "commit": item["commit"], "tree": item["tree"],
                      "transport": transport, "status": "started",
                      "first_command_index": first_command + 1}
            self.context_attempts.append(record)
            objects = None
            try:
                original = self.hydrate(item["commit"], item["tree"], label, transport)
                raw_commit_command = len(self.commands)
                leaves, objects = self.tree(item["tree"], label)
                tree_command = len(self.commands)
                closure = self.decode_objects(label + "-full-objects", objects)
                record.update(status="verified", complete_original_tree_closure=closure,
                              tracked_entries=len(leaves), raw_commit_command_index=raw_commit_command,
                              tree_inventory_command_index=tree_command, original_commit=original)
            except M.MaterializationError as error:
                record.update(status="failed", error=M.safe_error(error, self.secrets))
                message = str(error)
                availability = (message in ("Object is missing or has the wrong type",
                                            "Unexpected blob mode/size")
                                or message == "Git command failed: " + label + "-raw-commit"
                                or message == "Git command failed: " + label + "-tree")
                if not availability:
                    record["repair_eligible"] = False
                    raise
                probe = self.probe_missing_objects(item, label, first_command, objects)
                record["local_presence_probe"] = probe
                record["repair_eligible"] = bool(probe["missing_objects_observed"])
                if not record["repair_eligible"]:
                    raise
            finally:
                record["last_command_index"] = len(self.commands)
            self.save("observations/context-attempt-%03d.json" % len(self.context_attempts),
                      M.json_bytes(record))
            return record

        def fetch_contexts(self, items, refetch):
            M.need(self.history == list(SUPPLEMENTAL_CONTEXTS)
                   and items and len(items) <= 1 and all(item in self.history for item in items),
                   "Fetch roots must be the actual unresolved explicit context subset")
            M.need(len(self.fetch_attempts) < 2 and refetch is (len(self.fetch_attempts) == 1),
                   "Only one negotiated fetch and one bounded repair are permitted")
            for item in items:
                attempts = [row for row in self.context_attempts if row["commit"] == item["commit"]]
                M.need(attempts and attempts[-1]["status"] == "failed"
                       and attempts[-1].get("repair_eligible") is True
                       and attempts[-1]["local_presence_probe"]["missing_objects_observed"],
                       "Fetch requires a retained positive missing-object observation")
            label = "bounded-refetch-repair" if refetch else "negotiated-current-context-fetch"
            M.need(self.source_guard(label + "-source-before") == self.guard_before_history
                   and self.control_guard(label + "-controls-before") == self.before_control,
                   "Source/index/refs boundary changed before object transport")
            self.recheck_inputs()
            argv = ["fetch", "--quiet", "--no-tags", "--no-write-fetch-head", "--depth=1"]
            if refetch:
                argv.append("--refetch")
            argv.extend(["--no-filter", "--recurse-submodules=no", "origin"])
            argv.extend(item["commit"] for item in items)
            record = {"label": label, "explicit_contexts": items, "argv": argv,
                      "normal_object_negotiation": not refetch, "refetch": refetch,
                      "depth": 1, "filter": None, "ancestor_walk_requested": False,
                      "command_index": len(self.commands) + 1, "status": "started"}
            self.fetch_attempts.append(record)
            try:
                self.command(label, *argv, seconds=M.FETCH_SECONDS, limit=1048576, network=True)
                self.git_storage_guards()
                M.need(self.source_guard(label + "-source-after") == self.guard_before_history
                       and self.control_guard(label + "-controls-after") == self.before_control,
                       "Source/index/refs boundary changed during object transport")
                record["status"] = "transport-completed-pending-full-object-verification"
            except BaseException as error:
                record["status"] = "failed"
                record["error"] = M.safe_error(error, self.secrets)
                raise
            finally:
                record["last_command_index"] = len(self.commands)
            self.save("observations/" + label + ".json", M.json_bytes(record))
            return {"fetch_performed": True, "refetch_performed": refetch,
                    "normal_object_negotiation": not refetch,
                    "fetch_command_index": record["command_index"],
                    "fetch_argv": argv, "depth": 1, "unfiltered": True}

        def verify_current_contexts(self):
            accepted, pending = {}, []
            local = {"fetch_performed": False, "refetch_performed": False,
                     "normal_object_negotiation": None, "fetch_command_index": None,
                     "fetch_argv": None, "depth": None, "unfiltered": None}
            for number, item in enumerate(self.history, 1):
                row = self.context_attempt(item, "local-context-%02d" % number, local)
                if row["status"] == "verified":
                    accepted[item["commit"]] = row
                else:
                    pending.append(item)
            if pending:
                negotiated = self.fetch_contexts(pending, False)
                retry = []
                for number, item in enumerate(pending, 1):
                    row = self.context_attempt(item, "negotiated-context-%02d" % number, negotiated)
                    if row["status"] == "verified":
                        accepted[item["commit"]] = row
                    else:
                        retry.append(item)
                if retry:
                    repair = self.fetch_contexts(retry, True)
                    for number, item in enumerate(retry, 1):
                        row = self.context_attempt(item, "repaired-context-%02d" % number, repair)
                        M.need(row["status"] == "verified",
                               "Exact original context remains incomplete after the single bounded repair")
                        accepted[item["commit"]] = row
            M.need(set(accepted) == {item["commit"] for item in self.history},
                   "The exact current context universe is not fully verified")
            return [accepted[item["commit"]] for item in self.history]

        def validate_inputs(self):
            q = self.request
            M.need(type(q) is dict and set(q) == {
                "schema", "repository", "hydrator_source", "materializer_source",
                "history_guard_source", "provider_pairs", "provider_packet",
                "current_history_receipt", "history_root_request", "materialization_receipt",
                "supplemental_c7eef_provider"},
                "Hydration request field universe differs")
            M.same_type_equal(q["schema"], REQUEST_SCHEMA, "request schema")
            M.same_type_equal(q["repository"], M.REPOSITORY, "repository")
            M.need(M.absolute(q["hydrator_source"]["path"]) == self.source_path
                   and M.pin(q["hydrator_source"]) == self.source_pin,
                   "Executing hydration source differs from the root-pinned request")
            self.read_bound("materializer_source", q["materializer_source"], MATERIALIZER_PATH,
                            MATERIALIZER, False)
            self.read_bound("history_guard_source", q["history_guard_source"], HISTORY_GUARD_PATH,
                            HISTORY_GUARD, False)
            _, pairs_raw = self.read_bound("provider_pairs", q["provider_pairs"],
                                           HERE / "authentic/provider-context-pairs.json", PROVIDER_PAIRS)
            _, provider_raw = self.read_bound("provider_packet", q["provider_packet"],
                                              HERE / "authentic/provider-observations.json", PROVIDER_PACKET)
            pairs, provider = M.decode_json(pairs_raw), M.decode_json(provider_raw)
            M.need(type(pairs) is list and len(pairs) == 30, "Exact initial provider context count differs")
            commits = []
            for item in pairs:
                M.need(type(item) is dict and set(item) == {"commit", "tree"},
                       "Explicit original commit/tree pair required")
                commits.append(M.oid(item["commit"]))
                M.oid(item["tree"])
            M.need(commits == sorted(set(commits)), "Provider commit set is duplicate or unordered")
            M.need(provider["schema"] == "p196.actual-current-history-provider-tree-bindings.v1"
                   and provider["status"] == "PASS_PROVIDER_COMMIT_TREE_BINDINGS_ONLY"
                   and provider["repository"] == M.REPOSITORY
                   and M.pin(provider["context_pairs"]) == PROVIDER_PAIRS
                   and provider["context_pairs"]["utf8_text"].encode("utf-8") == pairs_raw
                   and provider["context_pairs"]["rows"] == pairs,
                   "Original provider carrier differs")
            observations = provider["provider_observations"]
            M.need(type(observations) is list and len(observations) == len(pairs),
                   "Provider observation count differs")
            observed = {}
            for observation in observations:
                commit = M.oid(observation["requested_commit"])
                M.need(commit not in observed and observation["response"]["sha"] == commit,
                       "Provider original commit observation differs")
                observed[commit] = M.oid(observation["response"]["tree"]["sha"])
            M.need(observed == {item["commit"]: item["tree"] for item in pairs},
                   "Provider original tree table differs")
            original_list = provider["original_input_files"][0]
            M.need(M.pin(original_list["identity"]) == EARLIER_OBSERVED_LIST
                   and M.identity(original_list["utf8_text"].encode("utf-8")) == EARLIER_OBSERVED_LIST,
                   "Retained earlier observation body differs")
            M.need(M.decode_json(original_list["utf8_text"].encode("utf-8"))["commits"] == commits,
                   "Provider table is not bound to its retained observed list")
            self.history = pairs
            self.save("inputs/provider-context-pairs.original.json", pairs_raw)
            self.save("inputs/provider-observations.original.json", provider_raw)
            self.receipt["retained_provider_observation"] = {
                "packet": PROVIDER_PACKET, "pairs": PROVIDER_PAIRS,
                "earlier_observed_list": EARLIER_OBSERVED_LIST,
                "original_source_run": provider["source_run"],
                "provider_commit_tree_bindings_only": True,
                "original_source_run_relabelled_as_current": False,
                "individual_provider_GETs_repeated": False,
            }

            _, materialized_raw = self.read_bound(
                "materialization_receipt", q["materialization_receipt"],
                MATERIALIZATION / "materialization-receipt.json")
            materialized = M.decode_json(materialized_raw)
            for key, value in {
                "schema": "p196.genuine-source-artifact-materialization-receipt.v1",
                "executed": True, "status": "passed", "source_tree": M.TARGET_TREE,
                "source_spec_git_blob": M.SPEC["git_blob"], "map_git_blob": M.MAP["git_blob"],
                "tracked_entries": 19091, "native_inputs": 7665, "actual_native_runs": 0,
                "old_raw_index_restored": False, "actual_remote_ref_writes": 0,
            }.items():
                M.same_type_equal(materialized[key], value, "actual materialization." + key)
            M.need(M.pin(materialized["materializer_source"]) == MATERIALIZER
                   and materialized["materializer_source"]["path"] == str(MATERIALIZER_PATH),
                   "Actual materializer source differs")
            self.expected_guard = materialized["final_source_guards"]
            M.need(set(self.expected_guard) == {"head", "index", "stage_stream", "map"}
                   and self.expected_guard["map"] == M.MAP, "Actual materializer guards differ")
            self.receipt["actual_materialization_receipt"] = q["materialization_receipt"]
            self.save("inputs/materialization-receipt.original.json", materialized_raw)
            full_record = materialized["full_materialized_files"]
            full_descriptor = {"path": str(MATERIALIZATION / M.relative(full_record["path"])),
                               **M.pin(full_record)}
            _, full_raw = self.read_bound("full_materialized_files", full_descriptor)
            full = M.decode_json(full_raw)
            M.need(full["schema"] == "p196.materialized-target-files.v1"
                   and full["tree"] == M.TARGET_TREE and full["native_inputs_checked"] == 7665
                   and full["source_filters_executed"] is False and type(full["files"]) is list,
                   "Actual complete source inventory differs")
            self.expected_source_files = {}
            for row in full["files"]:
                path = M.relative(row["path"])
                M.need(path not in self.expected_source_files
                       and row["mode"] in ("100644", "100755", "120000"),
                       "Source inventory path/mode differs")
                self.expected_source_files[path] = {"mode": row["mode"], **M.pin(row)}
            M.need(len(self.expected_source_files) == 19091,
                   "Actual complete source inventory count differs")
            self.expected_full_source_pin = M.identity(full_raw)
            native_descriptor = materialized["extracted_input_pins"]["native_inventory"]
            _, native_raw = self.read_bound("native_inventory", native_descriptor,
                                             expected_identity=M.INVENTORY)
            native_rows = M.decode_json(native_raw)["repository_inputs"]
            M.need(type(native_rows) is list and len(native_rows) == 7665,
                   "Original native inventory count differs")
            self.native = {}
            for row in native_rows:
                path = M.relative(row["path"])
                M.need(path not in self.native and row["type"] == "blob"
                       and row["mode"] in ("100644", "100755"), "Native input tuple differs")
                self.native[path] = {"mode": row["mode"], "type": "blob", **M.pin(row)}
                M.need(self.expected_source_files.get(path) ==
                       {"mode": row["mode"], **M.pin(row)}, "Native/source inventory binding differs")
            M.need("lean/README.md" not in self.native, "Frozen native exclusion differs")
            self.receipt["actual_native_inventory"] = native_descriptor
            retained170 = [row for row in materialized["history_sources"]["explicit_sources"]
                           if row["original_commit"]["commit"] == M.SOURCE170["commit"]]
            M.need(len(retained170) == 1 and materialized["history_sources"]["original170_hydrated"] is True
                   and retained170[0]["original_commit"]["tree"] == M.SOURCE170["tree"]
                   and retained170[0]["complete_original_tree_closure"]["all_expanded_bodies_hashed"] is True
                   and retained170[0]["complete_original_tree_closure"]["history_walk"] is False,
                   "Existing genuine12dc materializer closure evidence differs")
            self.receipt["retained_prior_source170_closure"] = {
                "materialization_receipt": q["materialization_receipt"],
                "record": retained170[0], "refetched_by_this_control": False,
                "scope": "Existing exact81ef evidence; no claim that the initial30 list includes later contexts",
            }

            _, history_root_raw = self.read_bound(
                "history_root_request", q["history_root_request"],
                BASE / "continuation_preparation_01/caller_requests/history.request.json")
            history_root = M.decode_json(history_root_raw)
            M.need(type(history_root) is dict and set(history_root) == {
                "schema", "binder_source", "materializer_source", "phase_runner",
                "collector_launcher", "materialization_receipt"}
                and history_root["schema"] == "p196.distinct-current-history-list.request.v1",
                "Actual60a root request differs")
            M.need(history_root["materialization_receipt"] == q["materialization_receipt"]
                   and history_root["materializer_source"] == q["materializer_source"],
                   "Actual history/materialization source bindings differ")
            for role, expected_path, expected in (
                ("binder_source", BASE / "source_materialization_bindings_01/bind_source_materialization.py", H.BINDER),
                ("phase_runner", BASE / "continuation_preparation_01/controls/run_phase.py", H.PHASE),
                ("collector_launcher", BASE / "source_materialization_bindings_01/verified_current_history_cli.py",
                 H.LAUNCHER),
            ):
                self.read_bound("history_" + role, history_root[role], expected_path, expected, False)
            _, history_raw = self.read_bound(
                "current_history_receipt", q["current_history_receipt"], HISTORY / "receipt.json")
            history = M.decode_json(history_raw)
            for key, value in {
                "schema": "p196.distinct-current-history-list-receipt.v1", "status": "listed",
                "executed": True, "collector": H.COLLECTOR, "physical_helper": H.PHYSICAL,
                "phase_runner": H.PHASE, "collector_launcher": H.LAUNCHER,
                "source_inputs_unchanged": True, "canonical_writes": 0, "native_runs": 0,
                "history_fetches": 0, "ref_writes": 0, "old_history_receipt_recreated": False,
            }.items():
                M.same_type_equal(history[key], value, "actual history receipt." + key)
            M.need(history["materialization_receipt"] == q["materialization_receipt"],
                   "Current list used a different materialization receipt")
            _, hydration_raw = self.read_bound(
                "actual_current_hydration_request", history["hydration_request"],
                HISTORY / "current-hydration-request.json")
            hydration = M.decode_json(hydration_raw)
            for key, value in {
                "schema": "p196.distinct-current-history-hydration-request.v1",
                "status": "AWAITING_GENUINE_COMMIT_TREE_BINDINGS", "source_tree": M.TARGET_TREE,
                "map": M.MAP, "source_guards": self.expected_guard,
                "old30_ledger_recreated": False, "history_fetched": False,
                "historical_tree_closure_verified": False, "native_verification": "not-run",
            }.items():
                M.same_type_equal(hydration[key], value, "actual hydration request." + key)
            M.need(hydration["required_commits"] == commits
                   and hydration["context_pairs"] == [{"commit": commit, "tree": None} for commit in commits]
                   and history["required_commit_count"] == len(commits),
                   "Actual current commit set differs from the exact provider pairs")
            M.need(hydration["current_list"] == history["maintained_current_ledger"],
                   "Actual maintained list descriptor differs")
            _, current_raw = self.read_bound(
                "actual_current_list", hydration["current_list"], HISTORY / "current-required-commits.json")
            current = M.decode_json(current_raw)
            M.need(type(current) is dict and set(current) == {
                "schema_version", "status", "commits", "fetched", "native_verification", "main_updated"}
                and type(current["schema_version"]) is int and current["schema_version"] == 1
                and current["status"] == "listed" and current["commits"] == commits
                and current["fetched"] == [] and current["native_verification"] == "not-run"
                and current["main_updated"] is False,
                "Actual current list is not the unchanged source-bound list-only result")
            _, before_raw = self.read_bound(
                "actual_history_input_guards", hydration["current_input_guard"], HISTORY / "before.json")
            before = M.decode_json(before_raw)
            M.need(before["schema"] == "p196.distinct-current-history-input-guards.v1"
                   and before["status"] == "prepared" and before["source_tree"] == M.TARGET_TREE
                   and before["root_request"] == M.identity(history_root_raw)
                   and before["materialization_receipt"] == q["materialization_receipt"]
                   and before["source_guards"] == self.expected_guard
                   and before["phase_runner"] == history_root["phase_runner"]
                   and before["collector_launcher"] == history_root["collector_launcher"]
                   and before["canonical_writes"] == 0 and before["old_history_receipt_recreated"] is False,
                   "Actual history input-guard provenance differs")
            M.need(set(before["input_guards"]) == set(before["inventory"]),
                   "Actual dependency inventory and guard universes differ")
            for path, row in before["inventory"].items():
                name = M.relative(path)
                M.need(self.expected_source_files.get(name) == {"mode": row["mode"], **M.pin(row)}
                       and before["input_guards"][name]["identity"] == M.pin(row)
                       and before["input_guards"][name]["mode"] == row["mode"],
                       "Bound current-history dependency differs from the exact source snapshot")
            _, collector_request_raw = self.read_bound(
                "actual_collector_request", before["collector_request"], HISTORY / "collector-request.json")
            collector_request = M.decode_json(collector_request_raw)
            M.need(type(collector_request) is dict
                   and set(collector_request) == {"schema", "collector", "physical", "receipt"}
                   and collector_request["schema"] == "p196.verified-current-history-cli.v1"
                   and collector_request["receipt"] == str(HISTORY / "current-required-commits.json"),
                   "Actual verified collector request differs")
            for role, name, expected in (("collector", "checkpoint_history.py", H.COLLECTOR),
                                          ("physical", "physical_migration.py", H.PHYSICAL)):
                self.read_bound("retained_" + role, collector_request[role],
                                HISTORY / "verified_sources" / name, expected, False)
                M.need(M.read_file(ROOT / "tools" / name, expected["bytes"])[0] == expected,
                       "Canonical current-history helper changed")
            _, phase_raw = self.read_bound(
                "actual_current_phase", history["phase"], HISTORY / "phases/current-history-list-only.json")
            phase = M.decode_json(phase_raw)
            expected_argv = ["/usr/bin/python3", "-I", "-B", history_root["collector_launcher"]["path"],
                             "--request", before["collector_request"]["path"],
                             "--request-sha256", before["collector_request"]["sha256"]]
            M.need(before["argv"] == expected_argv and before["cwd"] == str(ROOT)
                   and before["phase_name"] == "current-history-list-only"
                   and before["timeout_seconds"] == 300
                   and before["phase_receipt"] == str(HISTORY / "phases/current-history-list-only.json"),
                   "Retained exact history invocation differs")
            for key, value in {
                "schema_version": 1, "phase": "current-history-list-only", "status": "passed",
                "returncode": 0, "runner_exit_code": 0, "interruption_signal": None,
                "argv_exact": True, "argv": expected_argv, "cwd": str(ROOT),
            }.items():
                M.same_type_equal(phase[key], value, "actual current phase." + key)
            M.need(phase["timeout_seconds"] == 300, "Current list phase time bound differs")
            run = phase["run"]
            for key, value in {
                "GITHUB_REPOSITORY": M.REPOSITORY, "GITHUB_EVENT_NAME": "push",
                "GITHUB_JOB": CURRENT_SOURCE_JOB, "GITHUB_RUN_ID": str(CURRENT_SOURCE_RUN),
                "GITHUB_RUN_ATTEMPT": str(CURRENT_SOURCE_ATTEMPT),
            }.items():
                M.same_type_equal(run[key], value, "actual current source run." + key)
            M.oid(run["GITHUB_SHA"])
            log_path = HISTORY / "phases" / M.relative(phase["log"]["path"])
            M.need(log_path == HISTORY / "phases/current-history-list-only.log"
                   and phase["log"]["finalization"] == "completed"
                   and phase["log"]["stdout_forwarded_completely"] is True,
                   "Actual current-history raw log is incomplete")
            log_pin, log_raw, _ = M.read_file(log_path, M.MAX_JSON, True)
            M.need(log_pin["bytes"] == phase["log"]["bytes"]
                   and log_pin["sha256"] == phase["log"]["sha256"]
                   and M.decode_json(log_raw) == current,
                   "Actual phase log and maintained current list disagree")
            self.read_bound("actual_current_phase_log", {"path": str(log_path), **log_pin})
            self.receipt["actual_current_history"] = {
                "root_request": q["history_root_request"],
                "receipt": q["current_history_receipt"],
                "hydration_request": history["hydration_request"],
                "list": history["maintained_current_ledger"],
                "input_guards": hydration["current_input_guard"], "phase": history["phase"],
                "phase_log": {"path": str(log_path), **log_pin},
                "run": run, "exact_provider_commit_set_equal": True,
                "retained_history_receipts_modified": False,
                "old73bb_run_accepted_as_current": False,
            }
            for name, raw in (
                ("history-root-request.original.json", history_root_raw),
                ("current-history-receipt.original.json", history_raw),
                ("current-hydration-request.original.json", hydration_raw),
                ("current-required-commits.original.json", current_raw),
                ("current-history-input-guards.original.json", before_raw),
                ("current-history-phase.original.json", phase_raw),
            ):
                self.save("inputs/" + name, raw)
            self.phase("actual-current-inputs-bound", {"contexts": len(commits),
                                                      "source_run": CURRENT_SOURCE_RUN,
                                                      "source_tree": M.TARGET_TREE})

        def validate_supplemental_contexts(self):
            initial_pairs = self.history
            M.need(len(initial_pairs) == 30
                   and not {row["commit"] for row in initial_pairs}.intersection(
                       row["commit"] for row in SUPPLEMENTAL_CONTEXTS),
                   "Supplement must remain disjoint from the original30 provider pairs")
            _, c7eef_raw = self.read_bound(
                "supplemental_c7eef_provider", self.request["supplemental_c7eef_provider"],
                HERE / "authentic/supplemental-c7eef-provider.json", SUPPLEMENTAL_C7EEF_PROVIDER)
            packet = M.decode_json(c7eef_raw)
            M.need(packet["schema"] == "p196.current-main-countflux-delta.complete-provider-metadata.v1"
                   and packet["status"] == "COMPLETE_PROVIDER_METADATA_AND_THREE_SOURCE_BODIES_REVIEWED_INTEGRATION_PENDING"
                   and packet["repository"] == M.REPOSITORY
                   and packet["current"]["commit"] == SUPPLEMENTAL_CONTEXTS[0]["commit"]
                   and packet["current"]["tree"] == SUPPLEMENTAL_CONTEXTS[0]["tree"]
                   and packet["base"] == {
                       "commit": "d22a0fe5bef2dc1c7397be8b1346136dd5da956a",
                       "tree": "721168ba32ebdb1fd7b1ecfab1bfeb1f0f737d73"},
                   "Original c7eef provider carrier differs")
            observed = M.decode_json(packet["current"]["complete_original_commit_provider_utf8"].encode("utf-8"))
            wanted = SUPPLEMENTAL_CONTEXTS[0]
            M.need(type(observed) is dict
                   and M.oid(observed["sha"]) == wanted["commit"]
                   and M.oid(observed["tree"]["sha"]) == wanted["tree"]
                   and observed["url"] == "https://api.github.com/repos/" + M.REPOSITORY
                       + "/git/commits/" + wanted["commit"]
                   and observed["tree"]["url"] == "https://api.github.com/repos/" + M.REPOSITORY
                       + "/git/trees/" + wanted["tree"]
                   and [row["sha"] for row in observed["parents"]]
                       == ["484f9f9f3d350f005eb62a2e79c282fb7c2bcbc0"],
                   "Supplemental fixed-repository commit/tree/parent observation differs")
            roots = [row for row in packet["current_original_provider_responses"] if row["path"] == "/"]
            M.need(len(roots) == 1 and roots[0]["recursive"] is False,
                   "Exact original root-tree provider observation is missing")
            root_raw = roots[0]["complete_original_provider_utf8"].encode("utf-8")
            M.need(M.identity(root_raw) == M.pin(roots[0]["identity"]),
                   "Original root-tree provider body identity differs")
            root = M.decode_json(root_raw)
            M.need(root["sha"] == wanted["tree"] and root["truncated"] is False,
                   "Original c7eef root-tree provider binding differs")
            self.save("inputs/supplemental-c7eef-provider.original.json", c7eef_raw)
            self.receipt["initial30_provenance_read_only"] = {
                "provider_pairs": PROVIDER_PAIRS, "provider_packet": PROVIDER_PACKET,
                "validated_context_count": len(initial_pairs),
                "current_history_receipt": self.request["current_history_receipt"],
                "history_root_request": self.request["history_root_request"],
                "collector_or_initial30_hydrator_invoked": False,
                "initial30_closure_verification_reexecuted": False,
                "initial30_hydration_receipt_claimed_or_recreated": False,
            }
            self.history = [dict(row) for row in SUPPLEMENTAL_CONTEXTS]
            self.receipt["supplemental_provider_observations"] = {
                "c7eef": self.request["supplemental_c7eef_provider"],
                "exact_context_pairs": self.history,
                "provider_observation_only_until_local_raw_objects_verified": True,
                "individual_provider_GETs_repeated": False,
                "current_main_or_branch_freshness_claimed": False,
                "parent_ancestry_or_native_acceptance_claimed": False,
                "prior_ad086_d22_source_or_receipt_modified": False,
            }
            self.phase("c7eef-only-context-inputs-bound",
                       {"contexts": len(self.history), "source_tree": M.TARGET_TREE,
                        "original30_inputs_validated_read_only": True})

        def run(self):
            self.validate_inputs()
            self.validate_supplemental_contexts()
            self.git_storage_guards()
            self.storage_guard("initial-source", force=True)
            self.before_control = self.control_guard("before")
            self.leaves, source_objects = self.tree(M.TARGET_TREE, "initial-source-snapshot", expected_count=19091)
            M.need(set(self.leaves) == set(self.expected_source_files),
                   "Actual snapshot path universe differs from its retained source inventory")
            for path, row in self.leaves.items():
                expected = self.expected_source_files[path]
                M.need(row["mode"] == expected["mode"] and row["git_blob"] == expected["git_blob"]
                       and row["bytes"] == expected["bytes"],
                       "Actual snapshot tuple differs from its retained source inventory")
            self.decode_objects("initial-source-full-bodies", source_objects)
            for path, expected in self.expected_source_files.items():
                decoded = self.decoded[expected["git_blob"]]
                M.need(decoded["type"] == "blob" and decoded["bytes"] == expected["bytes"]
                       and decoded["sha256"] == expected["sha256"],
                       "Actual complete snapshot object differs from retained source evidence")
            self.guard_before_history = self.source_guard("before-hydration")
            M.need(self.guard_before_history == self.expected_guard,
                   "Current source/index no longer matches the genuine current-history request")
            self.snapshot_prefix = "before"
            M.Session.verify_worktree(self)
            self.before_full_files = self.receipt["full_materialized_files"]
            M.need(M.pin(self.before_full_files) == self.expected_full_source_pin,
                   "Actual full current source/native table differs from materialization")
            self.receipt["full_source_before"] = self.before_full_files
            self.receipt["decoded_objects_before"] = self.receipt["fully_decoded_objects"]
            M.need(self.control_guard("before-contexts") == self.before_control,
                   "Source Git controls changed before exact context verification")
            self.recheck_inputs()
            self.phase("current-source-and-native-inputs-bound",
                       {"tracked_entries": 19091, "native_inputs": 7665, "index_unchanged": True})

            contexts = self.verify_current_contexts()
            M.need([{"commit": row["commit"], "tree": row["tree"]} for row in contexts] == self.history,
                   "Completed original context table differs")
            self.receipt["supplemental_context_hydration"] = {
                "explicit_sources": contexts, "exact_requested_provider_pairs": self.history,
                "all_raw_commits_and_complete_typed_tree_closures_verified": True,
                "parent_ancestry_requested": False, "local_reuse_requires_complete_closure": True,
                "maximum_network_fetch_invocations": 2,
                "maximum_refetch_repair_invocations": 1,
                "source_cut_89f8_only": True, "context_scope": "EXACT_C7EEF_ONLY",
                "original30_context_hydration_reexecuted": False,
            }
            self.snapshot_prefix = "after"
            M.Session.verify_worktree(self)
            after_full = self.receipt["full_materialized_files"]
            M.need(M.pin(after_full) == M.pin(self.before_full_files),
                   "Full tracked source or native input bodies changed during hydration")
            after_control = self.control_guard("after")
            M.need(after_control == self.before_control,
                   "Actual HEAD/index/config/refs guards changed during hydration")
            self.recheck_inputs()
            self.storage_guard("final-source", force=True)
            self.receipt["full_source_after"] = after_full
            self.receipt["decoded_objects_after"] = self.receipt["fully_decoded_objects"]
            self.receipt["source_guards_before"] = self.guard_before_history
            self.receipt["source_guards_after"] = self.receipt["final_source_guards"]
            self.receipt["git_control_guards_before"] = self.before_control
            self.receipt["git_control_guards_after"] = after_control
            self.receipt["native_input_paths_checked_before_and_after"] = 7665
            self.receipt["full_tracked_source_paths_checked_before_and_after"] = 19091
            self.receipt["actual_context_count"] = len(self.history)
            self.receipt["complete_original_contexts_verified"] = True
            self.receipt["full_source_index_native_guards_unchanged"] = True
            self.receipt["normal_object_store_hydration_only"] = {
                "exact_commit_roots": self.history, "manual_shallow_edits": False,
                "git_managed_depth_one_metadata_may_change": True,
                "no_native_or_collector_execution": True, "existing_receipts_unchanged": True,
                "source_cut_89f8_only": True, "context_scope": "EXACT_C7EEF_ONLY",
                "unrequested_contexts_verified": False,
                "additional_contexts_require_separate_authorization_and_provider_bindings": True,
                "pruning_repacking_or_deleting_unique_objects": False,
            }
            shallow = ROOT / ".git/shallow"
            self.receipt["observed_git_managed_shallow_metadata"] = (
                M.read_file(shallow, 65536)[0] if os.path.lexists(shallow) else None)
            self.budget()
            self.phase("c7eef-only-context-complete",
                       {"contexts": len(self.history), "tracked_entries": 19091, "native_inputs": 7665})
            self.completed_contexts = True

        def finish(self, error=None):
            signal.setitimer(signal.ITIMER_REAL, 0)
            def hard_stop(_signum, _frame):
                if self.active is not None and self.active.poll() is None:
                    try:
                        os.killpg(self.active.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                os.write(2, b"P196_C7EEF_ONLY_CONTEXT_HYDRATION_HARD_DEADLINE\n")
                os._exit(124)
            signal.signal(signal.SIGALRM, hard_stop)
            signal.setitimer(signal.ITIMER_REAL, max(0.001, self.started + M.TOTAL_SECONDS - time.monotonic()))
            try:
                self.stop_child()
            except BaseException as cleanup:
                self.receipt["cleanup_error"] = M.safe_error(cleanup, self.secrets)
                if error is None:
                    error = cleanup
            if error is None and not self.completed_contexts:
                error = M.MaterializationError("Complete current-context/source guards were not established")
            if error is not None:
                self.receipt["error"] = M.safe_error(error, self.secrets)
                self.receipt["genuine_object_store_left_in_place"] = True
                self.receipt["network_transport_attempted"] = bool(self.fetch_attempts)
                self.receipt["rollback_source_index_refs_attempted"] = False
                if self.before_control is not None:
                    try:
                        failure_control = self.control_guard("failure")
                        self.receipt["failure_git_control_guards"] = failure_control
                        self.receipt["failure_git_control_guards_equal"] = failure_control == self.before_control
                    except BaseException as failure_guard:
                        self.receipt["failure_git_control_guard_error"] = M.safe_error(failure_guard, self.secrets)
            self.receipt["context_attempts"] = self.context_attempts
            self.receipt["fetch_attempts"] = self.fetch_attempts
            self.receipt["storage_observations"] = self.storage_observations
            launched = [row for row in self.fetch_attempts
                        if row["command_index"] <= len(self.commands)
                        and self.commands[row["command_index"] - 1].get("process_started") is True]
            self.receipt["network_fetch_attempts"] = len(self.fetch_attempts)
            self.receipt["actual_network_fetch_invocations"] = len(launched)
            self.receipt["actual_refetch_repair_invocations"] = sum(row["refetch"] for row in launched)
            self.receipt["compressed_export_limit_not_accepted_here"] = COMPRESSED_EXPORT_BOUND
            self.receipt.update(status="passed" if error is None else "failed",
                                finished_at=M.timestamp(),
                                elapsed_seconds=time.monotonic() - self.started,
                                actual_native_runs=0, actual_remote_ref_writes=0,
                                actual_source_commits_created=0)
            try:
                self.receipt["command_ledger"] = self.save("command-ledger.json", M.json_bytes(self.commands))
                self.receipt["phase_ledger"] = self.save("phase-ledger.json", M.json_bytes(self.phases))
                raw = M.json_bytes(self.receipt)
                M.need(len(raw) <= 1048576, "Hydration receipt exceeds its explicit bound")
                record = self.save("c7eef-only-context-hydration-receipt.json", raw)
                print(json.dumps({"status": self.receipt["status"], "receipt": record,
                                  "source_only": True, "native_verification": "not-run"}), flush=True)
            except BaseException as custody_error:
                os.write(2, (M.safe_error(custody_error, self.secrets) + "\n").encode("utf-8"))
                self.receipt["status"] = "failed"
            signal.setitimer(signal.ITIMER_REAL, 0)
            return 0 if self.receipt["status"] == "passed" else 1

    return CurrentHistory

def main():
    require(sys.flags.optimize == 0 and sys.dont_write_bytecode and sys.flags.isolated
            and os.environ.get("PYTHONOPTIMIZE") == "0",
            "Use explicit PYTHONOPTIMIZE=0 and python3 -I -B")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--request", required=True)
    parser.add_argument("--request-sha256", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    M, _materializer_raw = load_verified_module("_p196_current_history_materializer", MATERIALIZER_PATH, MATERIALIZER)
    H, _history_guard_raw = load_verified_module("_p196_current_history_guard_source", HISTORY_GUARD_PATH, HISTORY_GUARD)
    require(M.ROOT == ROOT and H.ROOT == ROOT and H.OUT == HISTORY,
            "Authentic fixed source roots differ")
    request_path = M.absolute(args.request)
    request_pin, request_raw, _request_state = M.read_file(request_path, M.MAX_REQUEST, True)
    M.need(request_pin["sha256"] == M.sha256(args.request_sha256), "Root-pinned request digest differs")
    request = M.decode_json(request_raw)
    M.need(type(request) is dict and "hydrator_source" in request, "Hydrator source descriptor is required")
    source_path = M.absolute(str(Path(__file__).absolute()))
    M.need(source_path == HERE / "hydrate_c7eef_context.py", "Fixed hydration source location differs")
    source_pin, _source_raw, _source_state = M.read_file(source_path, M.MAX_JSON, True)
    M.need(set(request["hydrator_source"]) == {"path", "git_blob", "bytes", "sha256"}
           and M.absolute(request["hydrator_source"]["path"]) == source_path
           and M.pin(request["hydrator_source"]) == source_pin, "Exact executing source binding differs")
    output = M.absolute(args.output)
    M.need(output == SUPPLEMENTAL_OUTPUT, "Fixed distinct supplemental evidence output required")
    M.real_ancestry(ROOT)
    M.real_ancestry(ROOT / ".git")
    M.need(ROOT.is_dir() and (ROOT / ".git").is_dir(), "Existing genuine standalone source repository required")
    M.absent(output)
    M.need(not M.overlaps(output, ROOT) and not M.overlaps(output, HERE),
           "Fresh hydration evidence overlaps source or controls")
    for path in (request_path, source_path, MATERIALIZER_PATH, HISTORY_GUARD_PATH):
        M.need(not M.overlaps(path, output) and not M.overlaps(path, ROOT),
               "Bound input overlaps source or evidence output")
    Session = session_type(M, H)
    session = Session(output, request_path, request_raw, request, source_path, source_pin)
    for signum in (signal.SIGALRM, signal.SIGTERM, signal.SIGINT):
        signal.signal(signum, M.interrupted)
    signal.setitimer(signal.ITIMER_REAL, max(0.001, session.deadline - time.monotonic()))
    error = None
    try:
        session.run()
    except BaseException as failure:
        error = failure
    return session.finish(error)

if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as failure:
        message = type(failure).__name__ + ": " + str(failure)
        token = os.environ.get("GITHUB_TOKEN", "")
        if token:
            message = message.replace(token, "[REDACTED]")
        os.write(2, (message[:4096] + "\n").encode("utf-8"))
        raise SystemExit(1)
