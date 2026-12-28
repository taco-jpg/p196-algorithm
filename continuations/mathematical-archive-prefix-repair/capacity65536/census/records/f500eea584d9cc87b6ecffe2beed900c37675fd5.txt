#!/usr/bin/env python3
"""Twelve owned synthetic boundary fixtures; no compiler, cache, HTTP or Git process."""
from __future__ import annotations
import base64
import copy
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import signal
import sys
import tempfile
import time
import unittest
from unittest import mock

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("census_fixture_subject", HERE / "census.py")
C = importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)


def prohibit_execution(event, args):
    if event in ("subprocess.Popen", "os.system", "os.exec", "os.posix_spawn",
                 "socket.connect", "socket.bind", "socket.getaddrinfo"):
        raise AssertionError("synthetic fixture attempted external execution: " + event)


sys.addaudithook(prohibit_execution)
DUMMY = C.identity(b"owned synthetic fixture only")
HEAD = "a" * 40
TREE = "b" * 40
CANDIDATE = {"commit": "c" * 40, "tree": "d" * 40}
STAMP = 2_000_000_000


def stamp(value):
    return C.dt.datetime.fromtimestamp(value, C.dt.timezone.utc).isoformat().replace("+00:00", "Z")


def approval_fixture():
    pins = {name: C.identity(("owned fixture " + name).encode()) for name in C.BINDING_KEYS}
    manifest = C.identity(b"owned manifest fixture")
    subject = C.fixed_subject(manifest, pins["source"], CANDIDATE)
    docs = {
        "source": {"schema": C.SCHEMA + ".source-approval.v1", "status": "APPROVED_SOURCE_ONLY",
                   "issuer_agent": 301, "actual_complete_source_read": True,
                   "subject": {"source_manifest": manifest, "scope": C.SCOPE}},
        "input": {"schema": C.SCHEMA + ".input-approval.v1", "status": "APPROVED_EXACT_FINAL_CANDIDATE_CENSUS",
                  "issuer_agent": 301, "subject": subject, "candidate": CANDIDATE,
                  "safe_to_publish_complete_source_inventory": True, "measured_counts": None,
                  "native_acceptance": False, "github_actor_id": C.FIXED["github_actor_id"],
                  "candidate_adoption_evidence": DUMMY},
        "authority": {"schema": C.SCHEMA + ".authority.v1",
                      "status": "AUTHORIZED_SINGLE_CENSUS_AND_DATA_PUBLICATION",
                      "issuer_agent": 301, "subject": subject, "source_approval": pins["source"],
                      "input_approval": pins["input"], "max_runs": 1, "max_attempt": 1,
                      "max_census_commands": 2, "max_git_http_calls": 48,
                      "allow_git_data_publication": True, "canonical_mutation": False,
                      "native_acceptance": False, "original_endpoint_requests": 0, "cache_actions": 0,
                      "finite_grant_is_separate_from_renewable_leases": True,
                      "issued_at": stamp(STAMP - 10), "expires_at": stamp(STAMP + 1800)}}
    for kind in ("assembly", "transport"):
        docs[kind + "_original"] = {"qualification": "owned synthetic original receipt"}
        docs[kind + "_lease"] = {
            "schema": "p196.root." + kind + "-lease-evidence.v1", "agent_id": 301,
            "fence": C.FIXED[kind + "_fence"], "task": C.FIXED[kind + "_task"],
            "original_evidence": pins[kind + "_original"],
            "observed_at": stamp(STAMP - 20), "expires_at": stamp(STAMP + 20)}
        for key, value in (("task", C.FIXED[kind + "_task"]), ("fence", C.FIXED[kind + "_fence"]),
                           ("lease", pins[kind + "_lease"]), ("original", pins[kind + "_original"])):
            docs["authority"][kind + "_" + key] = value
    return docs, pins, manifest


def context_fixture():
    env = {"GITHUB_ACTIONS": "true", "GITHUB_EVENT_NAME": "push",
           "GITHUB_REPOSITORY": C.FIXED["repository"], "GITHUB_REPOSITORY_ID": C.FIXED["repository_id"],
           "GITHUB_REF": C.FIXED["controller_ref"], "GITHUB_ACTOR_ID": C.FIXED["github_actor_id"],
           "GITHUB_RUN_ATTEMPT": "1", "GITHUB_RUN_ID": "123", "GITHUB_SHA": HEAD}
    event = {"ref": C.FIXED["controller_ref"], "after": HEAD, "before": C.FIXED["expected_controller_parent"],
             "created": False, "deleted": False, "forced": False}
    return env, event


class CensusTests(unittest.TestCase):
    def setUp(self):
        self.old_deadline, self.old_signal = C.DEADLINE, C.INTERRUPTED
        C.DEADLINE, C.INTERRUPTED = time.monotonic() + 60, None

    def tearDown(self):
        C.DEADLINE, C.INTERRUPTED = self.old_deadline, self.old_signal

    def test_01_actual_target_manifest_and_twelve_files(self):
        target = (HERE / "census-target.json").read_bytes()
        manifest = C.parse_json((HERE / "source-manifest.json").read_bytes())
        self.assertEqual(C.identity(target), C.TARGET_PIN)
        self.assertEqual(manifest["files"]["census-target.json"], C.TARGET_PIN)
        self.assertEqual(C.parse_json(target), C.FIXED)
        self.assertEqual(set(manifest["files"]), C.SOURCE_FILES)
        self.assertEqual(len(C.FIXED["accepted_controls"]), 12)
        for path, pin in manifest["files"].items():
            self.assertEqual(C.identity((HERE / path).read_bytes()), pin, path)
        for path, pin in C.FIXED["accepted_controls"].items():
            self.assertEqual(manifest["files"][path], pin)
        self.assertEqual(C.identity((HERE / "snapshot_adapter.py").read_bytes()), C.FIXED["snapshot_adapter"])
        with self.assertRaises(C.Stop):
            C.exact_identity(target + b"\n", C.TARGET_PIN)
        self.assertEqual(C.FIXED["compiler_invocations"], 0)
        self.assertEqual(C.FIXED["cache_actions"], 0)
        self.assertIsNone(C.FIXED["candidate"])
        self.assertIsNone(C.FIXED["measured_counts"])

    def test_02_strict_json_and_identity(self):
        self.assertEqual(C.parse_json(b'{"x":1}'), {"x": 1})
        for raw in (b'{"x":1,"x":2}', b'{"x":NaN}', b'{"x":Infinity}', b'{"x":-Infinity}'):
            with self.assertRaises((C.Stop, ValueError)):
                C.parse_json(raw)
        self.assertEqual(C.validate_pin(DUMMY), DUMMY)
        for key, value in (("bytes", True), ("bytes", -1), ("git_blob", "z" * 40),
                           ("sha256", "0" * 63)):
            bad = dict(DUMMY, **{key: value})
            with self.assertRaises(C.Stop):
                C.validate_pin(bad)
        with self.assertRaises(C.Stop):
            C.validate_pin(dict(DUMMY, extra="unlisted"))

    def test_03_stable_regular_files_and_flat_output(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            file = root / "body"
            file.write_bytes(b"exact")
            self.assertEqual(C.read_file(file, 5), b"exact")
            with self.assertRaises(C.Stop):
                C.read_file(file, 4)
            link = root / "link"
            link.symlink_to(file)
            with self.assertRaises(C.Stop):
                C.read_file(link, 10)
            with self.assertRaises(C.Stop):
                C.output_bytes(root)
            link.unlink()
            self.assertEqual(C.output_bytes(root), 5)
            nested = root / "nested"
            nested.mkdir()
            with self.assertRaises(C.Stop):
                C.output_bytes(root)
            nested.rmdir()
            with mock.patch.object(Path, "iterdir", side_effect=PermissionError("owned enumeration failure")):
                with self.assertRaises(PermissionError):
                    C.output_bytes(root)
            original = C.os.fstat
            calls = 0
            def changed_stat(fd):
                nonlocal calls
                calls += 1
                value = original(fd)
                if calls == 2:
                    file.write_bytes(b"changed")
                return value
            with mock.patch.object(C.os, "fstat", side_effect=changed_stat):
                with self.assertRaises(C.Stop):
                    C.read_file(file, 8)

    def test_04_first_push_context(self):
        env, event = context_fixture()
        self.assertEqual(C.validate_context(env, event)["GITHUB_SHA"], HEAD)
        for key, value in (("GITHUB_RUN_ATTEMPT", "2"), ("GITHUB_EVENT_NAME", "workflow_dispatch"),
                           ("GITHUB_ACTOR_ID", "0"), ("GITHUB_REF", "refs/heads/main")):
            with self.subTest(key=key), self.assertRaises(C.Stop):
                C.validate_context(dict(env, **{key: value}), event)
        for key, value in (("before", "e" * 40), ("before", "0" * 40),
                           ("after", "f" * 40), ("ref", "refs/heads/main"),
                           ("created", True), ("created", None), ("created", 0),
                           ("forced", True), ("deleted", True)):
            with self.subTest(key=key), self.assertRaises(C.Stop):
                C.validate_context(env, dict(event, **{key: value}))

    def test_05_genuine_subject_and_separate_current_leases(self):
        docs, pins, manifest = approval_fixture()
        self.assertEqual(C.validate_approvals(docs, pins, manifest, STAMP, 1500)["candidate"], CANDIDATE)
        for field, value in (("max_runs", 2), ("max_attempt", 2), ("max_census_commands", 3),
                             ("max_git_http_calls", 49), ("native_acceptance", True),
                             ("canonical_mutation", True), ("original_endpoint_requests", 1),
                             ("cache_actions", 1), ("assembly_fence", 19), ("transport_fence", 21),
                             ("assembly_fence", 20), ("transport_fence", 22),
                             ("assembly_fence", 21), ("transport_fence", 23),
                             ("assembly_fence", 22), ("transport_fence", 24),
                             ("assembly_fence", 24), ("transport_fence", 26)):
            bad = copy.deepcopy(docs)
            bad["authority"][field] = value
            with self.subTest(field=field), self.assertRaises(C.Stop):
                C.validate_approvals(bad, pins, manifest, STAMP)
        for kind, stale in (("assembly", 20), ("transport", 22),
                            ("assembly", 21), ("transport", 23),
                            ("assembly", 22), ("transport", 24),
                            ("assembly", 24), ("transport", 26)):
            bad = copy.deepcopy(docs)
            bad["authority"][kind + "_fence"] = stale
            bad[kind + "_lease"]["fence"] = stale
            with self.subTest(matched_stale_lease=kind), self.assertRaises(C.Stop):
                C.validate_approvals(bad, pins, manifest, STAMP)
        for key, field, value in (("input", "candidate", None),
                                   ("input", "measured_counts", {"old": 7250}),
                                   ("source", "issuer_agent", 302),
                                   ("assembly_lease", "original_evidence", DUMMY)):
            bad = copy.deepcopy(docs); bad[key][field] = value
            with self.subTest(key=key, field=field), self.assertRaises(C.Stop):
                C.validate_approvals(bad, pins, manifest, STAMP)
        with self.assertRaises(C.Stop):
            C.validate_approvals(docs, pins, manifest, STAMP + 1800)
        with self.assertRaises(C.Stop):
            C.validate_approvals(docs, pins, manifest, STAMP, 1801)
        # Grant remains separately finite after the short task lease expires.
        self.assertEqual(C.validate_approvals(docs, pins, manifest, STAMP + 60)["candidate"], CANDIDATE)

    def test_06_exact_controller_parent_leaf_domain_and_render(self):
        manifest = C.parse_json((HERE / "source-manifest.json").read_bytes())
        pins = {k: C.identity(k.encode()) for k in C.BINDING_KEYS}
        with tempfile.TemporaryDirectory() as name:
            root = Path(name); control = root / C.CONTROL_NAME
            control.mkdir(); (root / ".github/workflows").mkdir(parents=True)
            (control / "source-manifest.json").write_bytes(C.canonical(manifest))
            (control / "binding.json").write_bytes(b"{}\n")
            template = (HERE / "workflow.yml.in").read_bytes()
            (control / "workflow.yml.in").write_bytes(template)
            env = {"GITHUB_SHA": HEAD, "P196_CENSUS_MANIFEST_PIN": json.dumps(DUMMY),
                   "P196_CENSUS_BINDING_PIN": json.dumps(DUMMY)}
            rendered = template.decode().replace("@@MANIFEST_PIN@@", env["P196_CENSUS_MANIFEST_PIN"])
            rendered = rendered.replace("@@BINDING_PIN@@", env["P196_CENSUS_BINDING_PIN"])
            (root / C.WORKFLOW_PATH).write_bytes(rendered.encode())
            expected = {C.CONTROL_NAME + "/" + p: pin["git_blob"] for p, pin in manifest["files"].items()}
            for p in ("source-manifest.json", "binding.json"):
                expected[C.CONTROL_NAME + "/" + p] = C.identity((control / p).read_bytes())["git_blob"]
            expected.update({C.CONTROL_NAME + "/" + C.CONTROL_FILENAMES[k]: p["git_blob"] for k, p in pins.items()})
            expected[C.WORKFLOW_PATH] = C.identity(rendered.encode())["git_blob"]
            state = {"parent": C.FIXED["expected_controller_parent"], "dirty": b"", "drop": False}
            def git_read(directory, *argv):
                self.assertEqual(directory, root)
                if argv == ("rev-parse", "--show-toplevel"): return (str(root) + "\n").encode()
                if argv == ("rev-list", "--parents", "-n", "1", "HEAD"): return (HEAD + " " + state["parent"] + "\n").encode()
                if argv == ("rev-parse", "--verify", "HEAD^{tree}"): return (TREE + "\n").encode()
                if argv == ("status", "--porcelain=v1", "--untracked-files=all"): return state["dirty"]
                self.assertEqual(argv, ("ls-tree", "-r", "-z", "--full-tree", "HEAD"))
                rows = sorted(expected.items())[1:] if state["drop"] else sorted(expected.items())
                return b"".join(("100644 blob " + blob + "\t" + path).encode() + b"\0" for path, blob in rows)
            with mock.patch.dict(os.environ, env), mock.patch.object(C, "git_read", side_effect=git_read):
                self.assertEqual(C.validate_controller(control, manifest["files"], pins)["tree"], TREE)
                for field, value in (("parent", "f" * 40), ("dirty", b"?? injected.py\n"), ("drop", True)):
                    old = state[field]; state[field] = value
                    with self.assertRaises(C.Stop):
                        C.validate_controller(control, manifest["files"], pins)
                    state[field] = old
                (root / C.WORKFLOW_PATH).write_bytes(rendered.encode() + b"\n")
                with self.assertRaises(C.Stop):
                    C.validate_controller(control, manifest["files"], pins)


    def test_07_scalar_parts_binary_streams_and_privacy(self):
        for raw in (b"", b"abcdefghij", "a\u00e9\u4e2d\U0001f642z" * 3):
            raw = raw.encode() if isinstance(raw, str) else raw
            pieces = C.split_utf8(raw, 8)
            self.assertEqual(b"".join(p["raw"] for p in pieces), raw)
            offset = 0
            for piece in pieces:
                self.assertEqual(piece["offset_bytes"], offset)
                self.assertLessEqual(len(piece["raw"]), 8)
                piece["raw"].decode("utf-8")
                offset += len(piece["raw"])
        with self.assertRaises(UnicodeDecodeError):
            C.split_utf8(b"\xff")
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            (root / "final-binding.json").write_bytes(b'{"exact":true}\n')
            (root / "seal.stdout").write_bytes(b"\x00\xffcomplete binary\n")
            capsule = C.canonical({"owned": "synthetic"})
            bodies, manifest = C.custody_parts(root, {}, False, None, capsule, "inert-fixture-token")
            for obj in manifest["objects"]:
                encoded = b"".join(bodies[p["path"]] for p in obj["parts"])
                self.assertEqual(C.identity(encoded), obj["transport_identity"])
                raw = base64.b64decode(encoded, validate=True) if obj["transport_encoding"] == "base64" else encoded
                self.assertEqual(C.identity(raw), obj["original_identity"])
            self.assertIsNone(manifest["measured_counts"])
            self.assertFalse(manifest["census_admission"])
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            (root / "tests.stderr").write_bytes(b"token-is-this-owned-string")
            with self.assertRaises(C.Stop):
                C.capture_capsule(root, {}, "token-is-this-owned-string")
            (root / "tests.stderr").write_bytes(b"nonsecret")
            with mock.patch.object(C, "SMALL_ROLES", ("tests.stderr",)):
                raw = C.capture_capsule(root, {}, "different-owned-token")
            self.assertEqual(base64.b64decode(C.parse_json(raw)["records"]["tests.stderr"]["complete_body"]),
                             b"nonsecret")

    def test_08_actual_capture_loop_with_owned_pipe_fixtures(self):
        class FakeProcess:
            def __init__(self, body, timeout=False):
                self.pid = 987654321
                self.returncode = None if timeout else 0
                self.stdout = self.pipe(body)
                self.stderr = self.pipe(b"owned stderr")
            @staticmethod
            def pipe(body):
                read_fd, write_fd = os.pipe()
                os.write(write_fd, body); os.close(write_fd)
                return os.fdopen(read_fd, "rb", buffering=0)
            def poll(self): return self.returncode
            def wait(self, timeout=None):
                if self.returncode is None: raise C.subprocess.TimeoutExpired("owned fixture", timeout)
                return self.returncode
            def kill(self, pid, signum):
                if self.returncode is not None: raise ProcessLookupError()
                self.returncode = -9
        cases = (("success", b"complete", False, 0, "PASSED"),
                 ("failure", b"full failed stdout", False, 7, "FAILED"),
                 ("timeout", b"prefix before timeout", True, None, "INCOMPLETE_COMMAND_STREAM"),
                 ("overflow", b"x" * 100, False, 0, "INCOMPLETE_COMMAND_STREAM"))
        for label, body, timeout, code, status in cases:
            with self.subTest(label=label), tempfile.TemporaryDirectory() as name:
                root = Path(name)
                process = FakeProcess(body, timeout)
                if not timeout: process.returncode = code
                cap = 32 if label == "overflow" else 1024
                with mock.patch.object(C.subprocess, "Popen", return_value=process) as launch, \
                     mock.patch.object(C.os, "killpg", side_effect=process.kill), \
                     mock.patch.object(C, "STREAM_LIMIT", cap):
                    record = C.capture_command(root, "seal", ["owned", "no-execution"], root,
                                               {"PATH": "/owned/fixture"}, 0.02 if timeout else 1)
                self.assertEqual(launch.call_count, 1)
                self.assertEqual(record["status"], status)
                self.assertEqual(record["stdout"]["identity"], C.identity((root / "seal.stdout").read_bytes()))
                self.assertEqual(record["stderr"]["identity"], C.identity((root / "seal.stderr").read_bytes()))
                self.assertEqual(record["complete_streams"], label in ("success", "failure"))
                if timeout: self.assertTrue(record["timed_out"]); self.assertEqual(record["runner_exit_code"], 124)
                if label == "overflow": self.assertTrue(record["overflow"]); self.assertEqual(record["stdout"]["identity"]["bytes"], 32)
                self.assertEqual(C.parse_json((root / "seal.json").read_bytes()), record)
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            with mock.patch.object(C.subprocess, "Popen", side_effect=FileNotFoundError("owned missing process")):
                record = C.capture_command(root, "seal", ["owned"], root, {}, 1)
            self.assertEqual(record["status"], "FAILED_TO_START")
            self.assertEqual(record["runner_exit_code"], 127)
            self.assertFalse(record["complete_streams"])

    def test_09_accepted_entrypoint_exception_observer_only(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name); control = root / "controls"; candidate = root / "candidate"
            evidence = root / "evidence"
            (control / "accepted").mkdir(parents=True); candidate.mkdir(); evidence.mkdir()
            failure = C.subprocess.CalledProcessError(128, ["git", "status"],
                                                       output=b"full stdout\n", stderr=b"\xfffull stderr\n")
            with mock.patch.object(C.runpy, "run_path", side_effect=failure) as run, \
                 mock.patch.object(sys, "argv", []), mock.patch.object(sys, "path", list(sys.path)):
                self.assertEqual(C.accepted_entry(control, candidate, evidence, "seal", HEAD, TREE), 1)
            self.assertEqual(run.call_args.args[0], str(control / "accepted/final_full_gate.py"))
            error = C.parse_json((evidence / "seal-exception.json").read_bytes())
            self.assertEqual(error["failed_returncode"], 128)
            self.assertEqual(base64.b64decode(error["git_stdout"]["complete_body"]), failure.stdout)
            self.assertEqual(base64.b64decode(error["git_stderr"]["complete_body"]), failure.stderr)
            self.assertEqual(error["native_verification"], "not-run")
            with mock.patch.object(C.runpy, "run_path", return_value={}) as run, \
                 mock.patch.object(sys, "argv", []), mock.patch.object(sys, "path", list(sys.path)):
                self.assertEqual(C.accepted_entry(control, candidate, evidence, "snapshot", HEAD, TREE), 0)
            self.assertEqual(run.call_args.args[0], str(control / "snapshot_adapter.py"))
            with self.assertRaises(C.Stop):
                C.accepted_entry(control, candidate, evidence, "runtime", HEAD, TREE)
            for label, failure in (
                    ("timeout", C.subprocess.TimeoutExpired(["git", "status"], 120,
                                                            output=b"observed timeout prefix", stderr=b"partial")),
                    ("overflow", C.subprocess.CalledProcessError(128, ["git", "status"],
                                                                 output=b"z" * 33, stderr=b"failed"))):
                extra_evidence = root / label
                extra_evidence.mkdir()
                with mock.patch.object(C.runpy, "run_path", side_effect=failure), \
                     mock.patch.object(C, "STREAM_LIMIT", 16), \
                     mock.patch.object(sys, "argv", []), mock.patch.object(sys, "path", list(sys.path)):
                    self.assertEqual(C.accepted_entry(control, candidate, extra_evidence, "seal", HEAD, TREE), 1)
                detail = C.parse_json((extra_evidence / "seal-exception.json").read_bytes())
                self.assertEqual(detail["git_stdout"]["observed_identity"], C.identity(failure.stdout))
                self.assertEqual(base64.b64decode(detail["git_stdout"]["complete_body"]), failure.stdout[:16])
                self.assertTrue(detail["git_stdout"]["explicit_prefix"])
                self.assertFalse(detail["git_stdout"]["complete"])

    def test_10_seven_counts_all_maps_and_retained_r3(self):
        sys.path.insert(0, str(HERE / "accepted"))
        import final_full_gate as G
        tracked = {path: {"mode": pin["mode"], "blob": pin["git_blob"], "bytes": pin["bytes"], "sha256": pin["sha256"]}
                   for path, pin in C.FIXED["retained_r3_files"].items()}
        for path in G.NATIVE_SIDE_INPUTS:
            pin = C.FIXED["canonical_verifier"] if path == "tools/verify.py" else DUMMY
            tracked[path] = {"mode": "100644", "blob": pin["git_blob"], "bytes": pin["bytes"], "sha256": pin["sha256"]}
        inputs = {path: row["blob"] for path, row in tracked.items() if path.startswith("lean/")}
        modules = {module: tracked["lean/" + module.replace(".", "/") + ".lean"]["sha256"]
                   for module in C.FIXED["retained_r3_dependencies"]}
        registry = {"projects": {key: {"endpoints": ["one", "two", "three"]}
                                 for key in ("owned-A", "owned-B", "owned-C")}}
        snapshot = {"input_git_blob_sha1": inputs, "source_modules_sha256": modules,
                    "toolchain": G.TOOLCHAIN, "registry": registry,
                    "origins": {key: "owned synthetic row" for key in registry["projects"]}}
        native = {path: tracked[path] for path in set(inputs) | set(G.NATIVE_SIDE_INPUTS)}
        counts = {"tracked_files": len(tracked), "native_inputs": len(native), "mathematical_inputs": len(inputs),
                  "registry_fragments": sum(path.startswith("lean/registry.d/") and path.endswith(".json") for path in inputs),
                  "active_modules": len(modules), "registered_projects": 3, "registered_endpoints": 9}
        state = {"tracked_inventory": tracked, "native_inputs": native, "mathematical_inputs": inputs,
                 "source_modules_sha256": modules, "toolchain": G.TOOLCHAIN, "counts": counts,
                 "tracked_fingerprint_sha256": G.fingerprint(tracked),
                 "native_fingerprint_sha256": G.fingerprint(native),
                 "mathematical_fingerprint_sha256": G.fingerprint(inputs),
                 "registry_sha256": G.sha(json.dumps(registry, sort_keys=True).encode())}
        binding = {"schema_version": 1, "main_updated": False, "candidate_commit": HEAD,
                   "candidate_tree": TREE, "source": state}
        selected = {"candidate": {"commit": HEAD, "tree": TREE}}
        result = C.join_source_outputs(HERE, Path("/owned-fixture"), selected,
                                       C.canonical(binding), C.canonical(snapshot))
        self.assertEqual(result["counts"], counts)
        self.assertEqual(len(result["retained_r3"]["file_tuples"]), 14)
        self.assertTrue(result["retained_r3"]["source_identity_equal"])
        self.assertIsNone(result["retained_r3"]["runtime_equality"])
        self.assertEqual(result["retained_r3"]["new_replay_credit"], 0)
        bad = copy.deepcopy(snapshot); bad["origins"].pop("owned-A")
        with self.assertRaises(C.Stop):
            C.join_source_outputs(HERE, Path("/owned-fixture"), selected, C.canonical(binding), C.canonical(bad))
        bad = copy.deepcopy(binding)
        audit = next(path for path in tracked if path.startswith("reproduction/"))
        bad["source"]["tracked_inventory"][audit]["sha256"] = "f" * 64
        bad["source"]["tracked_fingerprint_sha256"] = G.fingerprint(bad["source"]["tracked_inventory"])
        with self.assertRaises(C.Stop):
            C.join_source_outputs(HERE, Path("/owned-fixture"), selected, C.canonical(bad), C.canonical(snapshot))
        for key in counts:
            bad = copy.deepcopy(binding); bad["source"]["counts"][key] += 1
            with self.subTest(count=key), self.assertRaises((C.Stop, ValueError)):
                C.join_source_outputs(HERE, Path("/owned-fixture"), selected, C.canonical(bad), C.canonical(snapshot))


    def test_11_fixed_git_api_routes_and_whole_readback(self):
        class Response:
            def __init__(self, raw, status=201):
                self.status, self.headers, self.body = status, {}, io.BytesIO(raw)
            def read(self, size): return self.body.read(size)
            def close(self): self.body.close()
        class Opener:
            def __init__(self): self.calls = []
            def open(self, request, timeout):
                self.calls.append((request.full_url, request.method))
                return Response(C.canonical({"sha": DUMMY["git_blob"]}))
        with tempfile.TemporaryDirectory() as name:
            root = Path(name); opener = Opener(); approvals = []
            api = C.API(root, "owned-token", lambda: approvals.append(True), opener=opener)
            value = api.request("fixture", "POST", "/git/blobs", {"encoding": "base64", "content": ""})
            self.assertEqual(value["sha"], DUMMY["git_blob"])
            self.assertEqual(approvals, [True])
            self.assertEqual(len(opener.calls), 1)
            for method, suffix in (("GET", "/actions/jobs/123/logs"), ("GET", "/git/blobs/" + "a" * 40 + "?x=1"),
                                   ("POST", "/git/refs/heads/main"), ("PATCH", "/git/refs/heads/main"),
                                   ("DELETE", "/git/refs/heads/main"), ("GET", "/git/ref/heads/main")):
                with self.subTest(method=method, suffix=suffix), self.assertRaises(C.Stop):
                    api.request("forbidden", method, suffix)
            self.assertEqual(len(opener.calls), 1)
            api.sequence = 48
            with self.assertRaises(C.Stop):
                api.request("too-many", "GET", "/git/blobs/" + "a" * 40)
            decoded = {"encoding": "base64", "sha": DUMMY["git_blob"], "size": DUMMY["bytes"],
                       "content": base64.b64encode(b"owned synthetic fixture only").decode()}
            self.assertEqual(C.decode_blob(decoded, DUMMY, 100), b"owned synthetic fixture only")
            with self.assertRaises(C.Stop):
                C.decode_blob(dict(decoded, truncated=True), DUMMY, 100)
            with self.assertRaises(C.Stop):
                C.decode_blob(dict(decoded, content="AAAA"), DUMMY, 100)
            self.assertNotIn(b"owned-token", b"".join(p.read_bytes() for p in root.iterdir()))

    def test_12_saved_git_whole_manifest_and_failure_boundary(self):
        class FakeAPI:
            def __init__(self, root, token, authorize):
                self.root, self.token, self.authorize = root, token, authorize
                self.blobs, self.tree, self.commit, self.ref, self.calls = {}, None, None, None, []
            def request(self, role, method, suffix, payload=None, **kwargs):
                self.calls.append((method, suffix))
                if method == "POST": self.authorize()
                if method == "POST" and suffix == "/git/blobs":
                    raw = base64.b64decode(payload["content"], validate=True); pin = C.identity(raw)
                    self.blobs[pin["git_blob"]] = raw
                    return {"sha": pin["git_blob"]}
                if method == "GET" and suffix.startswith("/git/blobs/"):
                    sha = suffix.rsplit("/", 1)[1]; raw = self.blobs[sha]
                    return {"sha": sha, "size": len(raw), "encoding": "base64",
                            "content": base64.b64encode(raw).decode()}
                if method == "POST" and suffix == "/git/trees":
                    self.tree = {"sha": C.git_tree_identity(payload["tree"]),
                                 "truncated": False, "tree": payload["tree"]}
                    return self.tree
                if method == "GET" and suffix.startswith("/git/trees/"): return self.tree
                if method == "POST" and suffix == "/git/commits":
                    self.assert_orphan = payload["parents"] == []
                    self.commit = {"sha": "f" * 40, "tree": {"sha": payload["tree"]}, "parents": []}
                    return self.commit
                if method == "GET" and suffix.startswith("/git/commits/"): return self.commit
                if method == "POST" and suffix == "/git/refs":
                    if self.ref is not None: raise C.Stop("owned fixture ref already exists")
                    self.ref = {"ref": payload["ref"], "object": {"sha": payload["sha"]}}
                    return self.ref
                if method == "GET" and suffix == "/git/ref/heads/" + C.FIXED["custody_branch"]: return self.ref
                raise AssertionError("unlisted fixture route")
        for passed in (True, False):
            with self.subTest(passed=passed), tempfile.TemporaryDirectory() as name:
                base = Path(name); control = base / "control"; evidence = base / "evidence"
                control.mkdir(); evidence.mkdir()
                env, event = context_fixture()
                context = C.validate_context(env, event)
                source = {"manifest": DUMMY, "binding": DUMMY, "target": C.TARGET_PIN,
                          "candidate": CANDIDATE, "context": context,
                          "controller": {"commit": HEAD, "tree": TREE}}
                for role in ("authorization-exit.json", "syntax-exit.json", "test-exit.json"):
                    (evidence / role).write_bytes(C.canonical({"exit_code": 0}))
                (evidence / "tests.json").write_bytes(C.canonical(
                    {"tests_run": 12, "errors": 0, "failures": 0, "skipped": 0, "exit_code": 0}))
                data = {"final-binding.json": b'{"owned":"binding"}\n',
                        "final-source-snapshot.json": b'{"owned":"snapshot"}\n'}
                commands = {}
                for command in ("seal", "snapshot"):
                    record = {"status": "PASSED", "returncode": 0, "runner_exit_code": 0,
                              "complete_streams": True, "timed_out": False, "overflow": False,
                              "error": None, "interruption_signal": None}
                    for role in ("stdout", "stderr"):
                        raw = (command + " " + role + "\n").encode()
                        data[command + "." + role] = raw
                        record[role] = {"identity": C.identity(raw), "complete": True, "explicit_prefix": False}
                    commands[command] = record
                    (evidence / (command + ".json")).write_bytes(C.canonical(record))
                for role, raw in data.items(): (evidence / role).write_bytes(raw)
                result = {"status": "COMPLETE_FINAL_SOURCE_CENSUS_NO_NATIVE_ACCEPTANCE", "source": source,
                          "native_acceptance": False, "official_replay_credit": 0, "commands": commands,
                          "binding": C.identity(data["final-binding.json"]),
                          "snapshot": C.identity(data["final-source-snapshot.json"]),
                          "joined_source": {"counts": {"owned_fixture": 1}}}
                (evidence / "census.json").write_bytes(C.canonical(result))
                phase_log = b"owned complete phase log\n"; phase_pin = C.identity(phase_log)
                (evidence / "census-phase.log").write_bytes(phase_log)
                phase = {"schema_version": 1, "phase": "census-phase", "status": "passed",
                         "returncode": 0 if passed else 1, "runner_exit_code": 0,
                         "interruption_signal": None, "argv_exact": True,
                         "argv": C.phase_command(control, "measure"),
                         "timeout_seconds": C.FIXED["bounds"]["measurement_seconds"],
                         "cwd": str(control.parent), "source": {"commit": HEAD, "tree": TREE},
                         "run": context, "log": {"finalization": "completed", "file_fsync_succeeded": True,
                         "bytes": phase_pin["bytes"], "sha256": phase_pin["sha256"],
                         "stream_bytes": phase_pin["bytes"], "stream_sha256": phase_pin["sha256"]}}
                (evidence / "census-phase.json").write_bytes(C.canonical(phase))
                instances = []
                def factory(*args):
                    instance = FakeAPI(*args); instances.append(instance); return instance
                with mock.patch.dict(os.environ, {"GITHUB_TOKEN": "owned-test-token", "GITHUB_RUN_ID": "123"}), \
                     mock.patch.object(C, "API", side_effect=factory), \
                     mock.patch.object(C, "controls", return_value=source):
                    exit_code = C.publish(control, evidence, source)
                receipt = C.parse_json((evidence / "publication.json").read_bytes())
                self.assertEqual(exit_code, 0 if passed else 1)
                self.assertEqual(receipt["status"], "COMPLETE_SOURCE_CENSUS_CUSTODY_VERIFIED" if passed
                                 else "FAILURE_CUSTODY_REF_VERIFIED")
                api = instances[0]
                self.assertTrue(api.assert_orphan)
                self.assertEqual(sum(method == "POST" and suffix == "/git/refs" for method, suffix in api.calls), 1)
                self.assertLessEqual(len(api.calls), 48)
                by_path = {row["path"]: api.blobs[row["sha"]] for row in api.tree["tree"]}
                manifest = C.parse_json(by_path["whole-part-manifest.json"])
                self.assertEqual(manifest["census_admission"], passed)
                self.assertFalse(manifest["native_acceptance"])
                self.assertEqual(manifest["official_replay_credit"], 0)
                for obj in manifest["objects"]:
                    encoded = b"".join(by_path[p["path"]] for p in obj["parts"])
                    self.assertEqual(C.identity(encoded), obj["transport_identity"])
                    raw = base64.b64decode(encoded, validate=True) if obj["transport_encoding"] == "base64" else encoded
                    self.assertEqual(C.identity(raw), obj["original_identity"])
                    if obj["logical_name"] in data: self.assertEqual(raw, data[obj["logical_name"]])
                self.assertIsNone(receipt["workflow_terminal"])
                self.assertIsNone(receipt["final_artifact_upload"])
                self.assertTrue(receipt["publisher_own_tail_not_in_capsule"])


def main():
    C.resource.setrlimit(C.resource.RLIMIT_AS, (C.MEMORY_LIMIT, C.MEMORY_LIMIT))
    C.resource.setrlimit(C.resource.RLIMIT_CPU, (45, 45))
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(CensusTests)
    assert suite.countTestCases() == 12
    result = unittest.TextTestRunner(stream=sys.stderr, verbosity=2).run(suite)
    code = 0 if result.wasSuccessful() and result.testsRun == 12 and not result.skipped else 1
    receipt = {"schema": C.SCHEMA + ".synthetic-tests.v1", "tests_run": result.testsRun,
               "failures": len(result.failures), "errors": len(result.errors),
               "skipped": len(result.skipped), "exit_code": code,
               "qualification": "Owned temporary unit fixtures only; no network, Git, compiler, cache or candidate census execution.",
               "native_acceptance": False, "actual_final_candidate": None}
    destination = Path(os.environ["RUNNER_TEMP"]) / "p196-final-source-census"
    C.write_new(destination, "tests.json", C.canonical(receipt))
    return code


if __name__ == "__main__":
    raise SystemExit(main())
