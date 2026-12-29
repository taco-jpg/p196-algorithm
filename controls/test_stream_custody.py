#!/usr/bin/env python3
"""Owned streaming-custody fixtures; no provider, Git, process or native operations."""
import argparse
import ast
import contextlib
import copy
import hashlib
import io
import json
import os
import resource
from pathlib import Path
import stat
import struct
import sys
import tempfile
import types
import unittest
from unittest import mock
import warnings
import zipfile
import zlib

PINS = json.loads("{\"engine\":{\"bytes\":16955,\"sha256\":\"792545bd0ca214d4b60ed8e30f1ffbd89368e21df686a43726d4e7acb77a1308\",\"git_blob\":\"deded200f89e5fe88030a9b1252ba5b448652604\"},\"collector\":{\"bytes\":87243,\"sha256\":\"d250fe6b9b28fa4508fd905f198c8be1aa12cd890c135157f79c8c21b81bbe9b\",\"git_blob\":\"c3d1c166c4edf92da48e5e0b5565b253a5f101e6\"}}")
FORBIDDEN = []

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def load_file(path, expected, name):
    path = Path(path).absolute()
    st = path.lstat()
    need(stat.S_ISREG(st.st_mode) and st.st_nlink == 1 and not path.is_symlink()
         and st.st_size <= 2 * 1024**2, "Bounded owned source file")
    raw = path.read_bytes()
    need(pin(raw) == expected, "Exact reviewed source bytes")
    module = types.ModuleType(name)
    module.__file__ = str(path)
    exec(compile(raw, str(path), "exec"), module.__dict__)
    return module, raw

def forbidden(event, arguments):
    if event.startswith(("socket.", "subprocess.")) or event in {
            "os.system", "os.exec", "os.posix_spawn", "os.spawn", "os.fork", "os.forkpty"}:
        FORBIDDEN.append(event)
        raise RuntimeError("Synthetic fixture forbids process and network")

resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))
resource.setrlimit(resource.RLIMIT_STACK, (64*1024**2, 64*1024**2))
resource.setrlimit(resource.RLIMIT_CPU, (45, 50))
resource.setrlimit(resource.RLIMIT_FSIZE, (1024**2, 1024**2))

need(sys.flags.isolated == 1 and sys.dont_write_bytecode and not sys.flags.optimize,
     "Use python3 -I -B")
parser = argparse.ArgumentParser()
parser.add_argument("--collector", required=True)
parser.add_argument("--engine", required=True)
args = parser.parse_args()
E, ENGINE_RAW = load_file(args.engine, PINS["engine"], "owned_stream_engine")
C, COLLECTOR_RAW = load_file(args.collector, PINS["collector"], "owned_stream_collector")
C.STREAM = E
sys.addaudithook(forbidden)

def zip_bytes(rows):
    target = io.BytesIO()
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", UserWarning)
        with zipfile.ZipFile(target, "w") as archive:
            for name, data, method, mode in rows:
                info = zipfile.ZipInfo(name)
                info.create_system = 3
                info.external_attr = mode << 16
                archive.writestr(info, data, compress_type=method)
    return target.getvalue()

def single(name="a.txt", data=b"hello", method=8, descriptor=None,
           local64=False, end64=False, compressed=None):
    name = name.encode("utf-8")
    codec = zlib.compressobj(wbits=-15)
    payload = compressed if compressed is not None else (
        codec.compress(data) + codec.flush() if method == 8 else data)
    crc = zlib.crc32(data) & 0xffffffff
    flags = 0x800 | (8 if descriptor else 0)
    size = len(data)
    cs = len(payload)
    extra = struct.pack("<HHQQ", 1, 16, 0 if descriptor else size,
                        0 if descriptor else cs) if local64 else b""
    local = struct.pack("<4s5H3I2H", b"PK\x03\x04", 45 if local64 else 20,
        flags, method, 0, 33, 0 if descriptor else crc,
        0xffffffff if local64 else (0 if descriptor else cs),
        0xffffffff if local64 else (0 if descriptor else size), len(name), len(extra))
    tail = b""
    if descriptor:
        tail = (b"PK\x07\x08" if descriptor.startswith("signed") else b"")
        tail += struct.pack("<IQQ" if descriptor.endswith("64") else "<III", crc, cs, size)
    local += name + extra + payload + tail
    central = struct.pack("<4s6H3I5H2I", b"PK\x01\x02", 45, 45 if local64 else 20,
        flags, method, 0, 33, crc, cs, size, len(name), 0, 0, 0, 0,
        (stat.S_IFREG | 0o644) << 16, 0) + name
    ending = b""
    if end64:
        where = len(local) + len(central)
        ending = struct.pack("<4sQ2H2I4Q", b"PK\x06\x06", 44, 45, 45, 0, 0, 1, 1,
                             len(central), len(local))
        ending += struct.pack("<4sIQI", b"PK\x06\x07", 0, where, 1)
    ending += struct.pack("<4s4H2IH", b"PK\x05\x06", 0, 0,
                          0xffff if end64 else 1, 0xffff if end64 else 1,
                          0xffffffff if end64 else len(central),
                          0xffffffff if end64 else len(local), 0)
    return local + central + ending

def request(artifact_id=18156531471):
    target = C.TARGETS[str(artifact_id)]
    artifact = {k: target[k] for k in ("id", "name", "bytes", "sha256", "created_at")}
    opaque = {"schema": "p196.native-original-zip.same-access-backup-authorization.v1",
        "enabled": True, "repository": C.REPOSITORY, "original_run_id": 52548706410,
        "original_attempt": 1, "original_artifact_id": artifact_id,
        "original_artifact_bytes": target["bytes"], "original_artifact_sha256": target["sha256"],
        "destination_artifact": "p196-opaque-original-52548706410-" + str(artifact_id),
        "access_classification": "SAME_PUBLIC_REPOSITORY_SIGNED_IN_READ_ACCESS",
        "member_validation_status": "UNVALIDATED_ORIGINAL_ARCHIVE",
        "git_export_authorized": False, "native_acceptance_authorized": False,
        "original_expires_at": target["expires_at"], "retention_days": 1,
        "root_authorization_reference": "SYNTHETIC_ONLY_NO_AUTHORITY"}
    value = {"evidence_kind": "isolated14-" + target["kind"],
        "source_candidate": C.PROJECT_COMMIT, "source_tree": C.PROJECT_TREE,
        "run_id": 52548706410, "attempt": 1, "job_id": 162585059402, "job_name": "isolated",
        "controller": C.PRODUCER_COMMIT,
        "head_branch": "maintenance/subject-migration-isolated-k-four-unit-four301",
        "run_conclusion": "success", "job_conclusion": "success",
        "expected_steps": copy.deepcopy(C.EXPECTED_PRODUCER_STEPS), "artifact": artifact,
        "prior_evidence": [{"role": "owned-fixture-only", **pin(b"owned")}],
        "opaque_original_backup": opaque}
    limits = {"archive_bytes": target["bytes"], "expanded_bytes": 3*1024**3,
        "member_bytes": 1024**3, "entries": 25600, "maximum_regular_members": 1024,
        "regular_members": None, "central_bytes": 16*1024**2, "local_metadata_bytes": 16*1024**2,
        "review_file_bytes": 32*1024**2, "review_text_bytes": 128*1024**2,
        "git_file_bytes": 2*1024**2, "git_total_bytes": 192*1024**2, "git_files": 2048,
        "work_seconds": 1800, "total_seconds": 2100, "job_seconds": 4500,
        "address_space_bytes": 1024**3, "stack_bytes": 64*1024**2,
        "CPU_soft_seconds": 1800, "CPU_hard_seconds": 1801}
    return {"input": value, "limits": limits}

def guard(label, **values):
    nodes = [n for n in ast.walk(ast.parse(COLLECTOR_RAW.decode()))
             if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)
             and n.func.id == "require" and len(n.args) == 2
             and isinstance(n.args[1], ast.Constant) and n.args[1].value == label]
    need(len(nodes) == 1, "Unique exact source guard")
    return eval(compile(ast.Expression(nodes[0].args[0]), "<owned-guard>", "eval"), C.__dict__, values)

class StreamCustodyTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        self.tick = lambda: None

    def tearDown(self):
        self.temporary.cleanup()

    def scan(self, raw, callbacks=False):
        path = self.root / ("archive-%d.zip" % len(list(self.root.iterdir())))
        path.write_bytes(raw)
        bodies = {}
        def begin(index, row):
            bodies[index] = bytearray()
            return bodies[index].extend
        result = E.scan_archive(path, pin(raw), self.tick, begin if callbacks else None)
        return result, bodies

    def reject(self, raw):
        with self.assertRaises((E.Rejected, zipfile.BadZipFile, UnicodeError, NotImplementedError, zlib.error)):
            self.scan(raw)

    def test_01_whole_stored_deflate_utf8_and_empty(self):
        rows = [("d/", b"", 0, stat.S_IFDIR | 0o755),
                ("d/\u00e9.txt", b"hello\n", 0, stat.S_IFREG | 0o644),
                ("d/b.txt", b"z" * 200000, 8, stat.S_IFREG | 0o644),
                ("empty.txt", b"", 8, stat.S_IFREG | 0o644)]
        result, bodies = self.scan(zip_bytes(rows), True)
        self.assertEqual(result["regular_members"], 3)
        self.assertEqual(result["entries"], 4)
        for i, row in enumerate(rows):
            self.assertEqual(bytes(bodies[i]), row[1])
            self.assertEqual(result["members"][i]["identity"], pin(row[1]))

    def test_02_local_zip64_and_all_descriptor_widths(self):
        for local64 in (False, True):
            for descriptor in (None, "signed32", "unsigned32", "signed64", "unsigned64"):
                with self.subTest(local64=local64, descriptor=descriptor):
                    result, _ = self.scan(single(local64=local64, descriptor=descriptor))
                    self.assertEqual(result["members"][0]["identity"], pin(b"hello"))
                    if descriptor and descriptor.startswith("signed"):
                        import base64
                        self.assertTrue(base64.b64decode(result["members"][0]["local"]["descriptor_base64"]).startswith(b"PK\x07\x08"))

    def test_03_complete_zip64_end_and_reject_multidisk(self):
        raw = single(end64=True)
        result, _ = self.scan(raw)
        self.assertIsNotNone(result["envelope"]["zip64"])
        bad = bytearray(raw)
        struct.pack_into("<I", bad, len(raw) - 22 - 20 + 4, 1)
        self.reject(bytes(bad))

    def test_04_bounded_reads_and_true_size_errors(self):
        class Bounded(io.BytesIO):
            def read(self, n=-1):
                self_outer.assertGreater(n, 0)
                self_outer.assertLessEqual(n, E.CHUNK)
                return super().read(n)
        self_outer = self
        raw = b"x" * (3*E.CHUNK+1)
        self.assertEqual(E.digest_stream(Bounded(raw), len(raw), self.tick)[0], pin(raw))
        with self.assertRaises(E.Rejected):
            E.digest_stream(Bounded(raw), len(raw)-1, self.tick)
        with self.assertRaises(E.Rejected):
            E.digest_stream(Bounded(raw), len(raw)+1, self.tick)

    def test_05_central_preflight_bounds_before_parser(self):
        raw = bytearray(single())
        struct.pack_into("<H", raw, len(raw)-22+8, 25601)
        struct.pack_into("<H", raw, len(raw)-22+10, 25601)
        with mock.patch.object(E.zipfile, "ZipFile", side_effect=AssertionError("must reject first")):
            with self.assertRaises(E.Rejected):
                self.scan(bytes(raw))
        raw = bytearray(single())
        struct.pack_into("<I", raw, len(raw)-22+12, E.MAX_CENTRAL+1)
        self.reject(bytes(raw))

    def test_06_duplicate_and_file_parent_collision(self):
        for names in (("a", "a"), ("a", "a/b"), ("d/", "d")):
            self.reject(zip_bytes([(n, b"" if n.endswith("/") else b"x", 0,
                (stat.S_IFDIR if n.endswith("/") else stat.S_IFREG) | 0o644) for n in names]))

    def test_07_path_closure_absolute_dot_empty_and_depth(self):
        for name in ("/a", "../a", "a/../b", "a//b", "a/./b", "C:a", "a\\b",
                     "a\nb", "/".join(["d"]*24+["a"])):
            self.reject(single(name=name, method=0))

    def test_08_types_encryption_and_methods(self):
        for mode in (stat.S_IFLNK | 0o777, stat.S_IFIFO | 0o600, stat.S_IFSOCK | 0o600):
            self.reject(zip_bytes([("a", b"x", 0, mode)]))
        raw = bytearray(single())
        pos = raw.index(b"PK\x01\x02")
        struct.pack_into("<H", raw, 6, 0x801)
        struct.pack_into("<H", raw, pos+8, 0x801)
        self.reject(bytes(raw))
        self.reject(single(method=12, compressed=b"x"))

    def test_09_crc_and_uncompressed_extent_are_exact(self):
        raw = bytearray(single(method=0))
        raw[35] ^= 1
        self.reject(bytes(raw))
        raw = bytearray(single())
        pos = raw.index(b"PK\x01\x02")
        struct.pack_into("<I", raw, 22, 6)
        struct.pack_into("<I", raw, pos+24, 6)
        self.reject(bytes(raw))

    def test_10_deflate_trailer_and_truncation_rejected(self):
        encoder = zlib.compressobj(wbits=-15)
        compressed = encoder.compress(b"hello") + encoder.flush()
        self.reject(single(compressed=compressed+b"hidden"))
        self.reject(single(compressed=compressed[:-1]))

    def test_11_local_central_name_flag_and_size_join(self):
        raw = bytearray(single())
        raw[30] = ord("b")
        self.reject(bytes(raw))
        raw = bytearray(single())
        struct.pack_into("<H", raw, 6, 0)
        self.reject(bytes(raw))
        raw = bytearray(single(method=0))
        struct.pack_into("<I", raw, 18, 4)
        self.reject(bytes(raw))

    def test_12_overlap_gap_and_leading_bytes_rejected(self):
        raw = bytearray(single())
        pos = raw.index(b"PK\x01\x02")
        struct.pack_into("<I", raw, pos+42, 1)
        self.reject(bytes(raw))
        self.reject(b"prefix"+single())
        raw = bytearray(single(descriptor="signed32"))
        pos = raw.index(b"PK\x07\x08")
        raw[pos] = 0
        self.reject(bytes(raw))

    def test_13_descriptor_crc_and_size_are_not_advisory(self):
        for descriptor in ("signed32", "unsigned32", "signed64", "unsigned64"):
            raw = bytearray(single(descriptor=descriptor))
            pos = raw.index(b"PK\x01\x02")
            raw[pos-1] ^= 1
            self.reject(bytes(raw))

    def test_14_single_link_symlink_and_whole_change_guards(self):
        path = self.root/"file"
        path.write_bytes(b"abc")
        link = self.root/"hard"
        os.link(path, link)
        with self.assertRaises(E.Rejected):
            E.hash_file(path, 3, self.tick)
        link.unlink()
        symbolic = self.root/"symbolic"
        symbolic.symlink_to(path)
        with self.assertRaises(E.Rejected):
            E.hash_file(symbolic, 3, self.tick)
        raw = single()
        path.write_bytes(raw)
        with self.assertRaises(E.Rejected):
            E.scan_archive(path, pin(b"other"), self.tick)
        with E.FrozenFile(path, len(raw)) as opened:
            path.write_bytes(raw+b"x")
            with self.assertRaises(E.Rejected):
                opened.check()
            # Restore exactly; changed timestamps still reject context exit.
            opened.check = lambda: None

    def test_15_exclusive_copy_whole_identity_and_failure_retention(self):
        source = self.root/"source"
        source.write_bytes(b"abc")
        destination = self.root/"copy"
        E.copy_exact(source, destination, pin(b"abc"), self.tick)
        self.assertEqual(destination.read_bytes(), b"abc")
        with self.assertRaises(FileExistsError):
            E.copy_exact(source, destination, pin(b"abc"), self.tick)
        wrong = self.root/"wrong"
        with self.assertRaises(E.Rejected):
            E.copy_exact(source, wrong, pin(b"xyz"), self.tick)
        self.assertTrue(wrong.exists())

    def test_16_actual_1024_1025_and_member_capacity_boundaries(self):
        for count in (1024, 1025):
            raw = zip_bytes([("f%04d" % i, b"", 0, stat.S_IFREG | 0o644) for i in range(count)])
            if count == 1024:
                self.assertEqual(self.scan(raw)[0]["regular_members"], count)
            else:
                self.reject(raw)
        with zipfile.ZipFile(io.BytesIO(zip_bytes([
                ("a", b"", 0, stat.S_IFREG | 0o644)]))) as archive:
            info = archive.getinfo("a")
        info.file_size = E.MAX_MEMBER
        info.compress_size = 1
        info.compress_type = 8
        E.member_metadata(info)
        info.file_size += 1
        with self.assertRaises(E.Rejected):
            E.member_metadata(info)

    def test_17_two_exact_targets_and_no_third_selector(self):
        with mock.patch.object(C.time, "time", return_value=1798550000):
            for ident in (18155058712, 18156531471):
                current = request(ident)
                C.bind_input(current)
                self.assertEqual(C.ARTIFACT_ID, ident)
                self.assertFalse(C.INITIAL_TRANSFER_CONTEXT["other_artifact_budget_shared"])
                for field in ("bytes", "id", "sha256"):
                    bad = copy.deepcopy(current)
                    bad["input"]["artifact"][field] = ("0"*64 if field == "sha256"
                                                       else bad["input"]["artifact"][field]+1)
                    with self.assertRaises(C.Stop):
                        C.bind_input(bad)

    def test_18_kind_steps_prior_roles_and_caps_cannot_drift(self):
        with mock.patch.object(C.time, "time", return_value=1798550000):
            for change in ("kind", "step", "prior", "limit", "opaque"):
                current = request()
                if change == "kind":
                    current["input"]["evidence_kind"] = "native-full"
                elif change == "step":
                    current["input"]["expected_steps"][0]["conclusion"] = "failure"
                elif change == "prior":
                    current["input"]["prior_evidence"][0]["role"] = "UppercaseRoot"
                elif change == "limit":
                    current["limits"]["expanded_bytes"] += 1
                else:
                    current["input"]["opaque_original_backup"] = None
                with self.assertRaises(C.Stop):
                    C.bind_input(current)

    def test_19_one_request_counters_claim_and_no_retry(self):
        collector = object.__new__(C.Collector)
        collector.claim = None
        collector.original_zip_gets = collector.delivery_gets = 0
        with self.assertRaises(C.Stop):
            collector.download_original()
        collector.claim = "owned"
        collector.check_sources = lambda: None
        collector.checkpoint = lambda *a: None
        calls = []
        def fail(url, authenticated):
            calls.append((url, authenticated))
            raise OSError("owned no network")
        collector.open_once = fail
        with self.assertRaises(OSError):
            collector.download_original()
        self.assertEqual(collector.original_zip_gets, 1)
        self.assertEqual(collector.delivery_gets, 0)
        with self.assertRaises(C.Stop):
            collector.download_original()
        self.assertEqual(len(calls), 1)

    def test_20_genuine_grant_windows_and_expiry_bound(self):
        value = {"authorization": {"issued_at": "2026-12-29T00:00:00Z",
                                  "expires_at": "2026-12-29T02:00:00Z"}}
        issued = C.grant_time(value["authorization"]["issued_at"])
        with mock.patch.object(C.time, "time", return_value=issued+1):
            C.check_grant(value, 4500)
            with self.assertRaises(C.Stop):
                C.check_grant(value, 7200)
        with mock.patch.object(C.time, "time", return_value=issued+7201):
            with self.assertRaises(C.Stop):
                C.check_grant(value)
        with mock.patch.object(C.time, "time", return_value=1798550000):
            current = request()
            current["input"]["opaque_original_backup"]["original_expires_at"] = "2026-12-30T00:00:00Z"
            with self.assertRaises(C.Stop):
                C.bind_input(current)

    def test_21_exact_authorization_and_binary_publication_guards(self):
        with mock.patch.object(C.time, "time", return_value=1798550000):
            C.bind_input(request())
        authorization = {"authorizer_task": "/root",
            "action": "COLLECT_SINGLE_ISOLATED14_ZIP_STREAMING_DATA_ONLY",
            "original_zip_prior_acquisitions": 0, "maximum_original_zip_acquisitions": 1,
            "initial_transfer": C.INITIAL_TRANSFER_CONTEXT, "current_executor": C.CURRENT_EXECUTOR,
            "current_fence": C.CURRENT_FENCE, "reference": "SYNTHETIC_NO_AUTHORITY"}
        self.assertTrue(guard("ROOT_AUTHORIZATION", authorization=authorization))
        for key, value in (("current_fence", C.CURRENT_FENCE - 1), ("maximum_original_zip_acquisitions", 2),
                           ("action", "COLLECT_SINGLE_ORIGINAL_ZIP_DATA_ONLY")):
            bad = {**authorization, key: value}
            self.assertFalse(guard("ROOT_AUTHORIZATION", authorization=bad))
        self.assertFalse(guard("ORIGINAL_BINARY_GIT_EXPORT_FORBIDDEN", path="retained/original.zip"))
        self.assertFalse(guard("ORIGINAL_BINARY_GIT_EXPORT_FORBIDDEN", path="retained/objects/a"))
        self.assertTrue(guard("ORIGINAL_BINARY_GIT_EXPORT_FORBIDDEN", path="retained/review-text/part.bin"))

    def test_22_all52_binary_and_original_archive_custody_joins(self):
        collector = object.__new__(C.Collector)
        fixture = pin(b"owned-object")
        pins = {p: fixture for p in C.OBJECT_PATHS}
        pins["runtime/default-lean4checker"] = C.CHECKER_IDENTITY
        archive = {"bytes": 343842845, "sha256": "a"*64, "git_blob": "b"*40}
        pins["runtime/lean-4.19.0-linux.tar.zst"] = archive
        pins["custody.json"] = pin(b"synthetic-custody")
        objects = {p.removeprefix("project/objects/"): v for p, v in pins.items()
                   if p.startswith("project/objects/")}
        commands = []
        for label in C.COMMAND_LABELS:
            streams = {"stdout": pin((label+" out").encode()), "stderr": pin(b"")}
            record = {"label": label, "streams": streams}
            commands.append(record)
            directory = "project/commands/"+label+"/"
            pins[directory+"receipt.json"] = pin(C.encode(record))
            for name, value in streams.items():
                pins[directory+name+".txt"] = value
        project = {"commands": commands, "axiom_observations": [
            {"module": module, "phase": phase} for module, phase in C.AXIOM_OBSERVATION_DOMAIN]}
        for field, name in (("before", "source-before.json"), ("after", "source-after.json"),
                           ("runtime_before", "runtime-before.json"), ("runtime_after", "runtime-after.json"),
                           ("library_before", "library-before.json"), ("library_after", "library-after.json"),
                           ("objects", "objects.json")):
            value = pin(C.encode(objects)) if field == "objects" else pin(name.encode())
            pins["project/"+name] = value
            project[field] = value
        pins["project/receipt.json"] = pin(C.encode(project))
        pins["runtime/official-library.json"] = pin(b"owned library")
        pins["runtime/archive-members.json"] = pin(b"owned archive catalog")
        ordinary = {p: v for p, v in pins.items() if p != "custody.json"}
        bodies = {"custody.json": {"files": ordinary, "count": len(ordinary),
                    "bytes": sum(v["bytes"] for v in ordinary.values()),
                    "custody_file_is_self_excluded": True},
                  "project/objects.json": objects, "project/receipt.json": project,
                  "runtime/asset-acquisition.json": {"acquisition": {"identity": archive},
                                                     "fresh_observed_archive": archive},
                  "runtime/runtime-ready.json": {"official_asset": archive,
                      "library_identity": pins["runtime/official-library.json"],
                      "archive_catalog": pins["runtime/archive-members.json"]}}
        joined = collector.join_output_inventory("complete", pins, bodies)
        self.assertEqual(joined["complete_native_object_identities"], 52)
        self.assertEqual(joined["complete_command_rows"], 41)
        self.assertEqual(joined["complete_axiom_observation_rows"], 26)
        self.assertFalse(joined["native_acceptance_claimed"])
        for variant in ("object", "command", "stream", "axiom"):
            bad = copy.deepcopy(bodies)
            if variant == "object":
                bad["project/objects.json"].pop(next(iter(objects)))
            elif variant == "command":
                bad["project/receipt.json"]["commands"].pop()
            elif variant == "stream":
                bad["project/receipt.json"]["commands"][0]["streams"]["stdout"] = pin(b"wrong")
            else:
                bad["project/receipt.json"]["axiom_observations"].pop()
            with self.assertRaises(C.Stop):
                collector.join_output_inventory("complete", pins, bad)

    def test_23_bootstrap_exact_distinct_original_join(self):
        collector = object.__new__(C.Collector)
        pins = {p: pin(p.encode()) for p in ("stdout.txt", "stderr.txt", "exit-code.txt",
                                            "publication-admission.json")}
        ordinary = {p: v for p, v in pins.items() if p != "publication-admission.json"}
        body = {"publication-admission.json": {"bootstrap": {"files": ordinary, "count": 3,
                        "bytes": sum(v["bytes"] for v in ordinary.values())}}}
        joined = collector.join_output_inventory("bootstrap", pins, body)
        self.assertIsNone(joined["cross_artifact_evidence_inventory_match"])
        pins.pop("stderr.txt")
        with self.assertRaises(C.Stop):
            collector.join_output_inventory("bootstrap", pins, body)

    def test_24_whole_part_coverage_privacy_and_resource_profile(self):
        raw = b"a"*1001
        with mock.patch.object(C, "MAX_GIT_FILE", 64):
            result = C.split_retained(self.root, "parts", raw)
        combined = b"".join((self.root / p["path"]).read_bytes() for p in result["parts"])
        self.assertEqual(combined, raw)
        self.assertEqual(result["identity"], pin(raw))
        with self.assertRaises(C.Stop):
            C.no_secrets(b"prefix github_pat_" + b"A"*40, "")
        observed = []
        with mock.patch.object(C.resource, "setrlimit", side_effect=lambda a, b: observed.append((a, b))):
            C.resource_limits()
        self.assertEqual(observed, [
            (C.resource.RLIMIT_AS, (1024**3, 1024**3)),
            (C.resource.RLIMIT_STACK, (64*1024**2, 64*1024**2)),
            (C.resource.RLIMIT_CPU, (1800, 1801)),
            (C.resource.RLIMIT_FSIZE, (545747612, 545747612))])

    def test_25_actual_stream_export_and_fail_closed_text_bound(self):
        originals = {"stdout.txt": b"owned preflight\n", "stderr.txt": b"", "exit-code.txt": b"0\n"}
        listing = {"files": {k: pin(v) for k, v in originals.items()},
                   "count": 3, "bytes": sum(len(v) for v in originals.values())}
        originals["publication-admission.json"] = C.encode({"bootstrap": listing})
        raw = zip_bytes([(k, v, 8, stat.S_IFREG | 0o600) for k, v in originals.items()])
        capability = {"owned_fixture": True}
        def make_collector():
            root = Path(tempfile.mkdtemp(dir=self.root))
            output, retained = root/"work", root/"retained"
            output.mkdir()
            retained.mkdir()
            opaque = root/C.OPAQUE_BACKUP_DIRECTORY
            opaque.mkdir()
            (opaque/"original.zip").write_bytes(raw)
            receipt = C.encode({"capability": capability})
            (opaque/"custody.json").write_bytes(receipt)
            c = object.__new__(C.Collector)
            c.output, c.retained, c.token = output, retained, ""
            c.remaining = lambda *a: 1000
            c.zip_identity = pin(raw)
            c.opaque_original_backup = {"staging_receipt": pin(receipt)}
            c.completed_member_descriptors = []
            c.review_text_bytes = 0
            c.capture_passed = False
            c.inventory_descriptor = None
            return c, opaque/"original.zip"
        with mock.patch.multiple(C, ARTIFACT_ID=18156531471, ZIP_BYTES=len(raw), OPAQUE_BACKUP=capability):
            collector, original = make_collector()
            collector.scan_and_retain(original)
            self.assertTrue(collector.capture_passed)
            for row in collector.completed_member_descriptors:
                complete = b"".join((collector.retained/p["path"]).read_bytes() for p in row["parts"])
                self.assertEqual(complete, originals[row["path"]])
            self.assertEqual(pin(original.read_bytes()), pin(raw))
            failed, original = make_collector()
            with mock.patch.object(C, "MAX_REVIEW_FILE", 1):
                with self.assertRaises(C.Stop):
                    failed.scan_and_retain(original)
            self.assertFalse(failed.capture_passed)
            self.assertEqual(pin(original.read_bytes()), pin(raw))

    def test_26_real_HTTP_scope_no_token_on_delivery_and_no_retry(self):
        with mock.patch.object(C.time, "time", return_value=1798550000):
            C.bind_input(request())
            collector = object.__new__(C.Collector)
            collector.remaining = lambda *a: 100
            collector.token = "SYNTHETIC_TOKEN_ONLY"
            collector.request = {"authorization": {"issued_at": "2026-12-29T00:00:00Z",
                                                   "expires_at": "2026-12-30T00:00:00Z"}}
            seen = []
            class Opener:
                def open(self, req, timeout):
                    seen.append(req)
                    return object()
            collector.opener = Opener()
            collector.open_once("https://owned.blob.core.windows.net/a?" + "sig" + "=owned", False)
            self.assertIsNone(seen[-1].get_header("Authorization"))
            collector.open_once(C.ZIP_ENDPOINT, True)
            self.assertEqual(seen[-1].get_header("Authorization"), "Bearer SYNTHETIC_TOKEN_ONLY")
            before = len(seen)
            for url in ("http://owned.blob.core.windows.net/a",
                        "https://owned.blob.core.windows.net.evil.example/a",
                        "https://user@owned.blob.core.windows.net/a",
                        "https://owned.blob.core.windows.net/a#fragment"):
                with self.assertRaises(C.Stop):
                    collector.open_once(url, False)
            self.assertEqual(len(seen), before)
            with self.assertRaises(C.Stop):
                collector.open_once(C.API_ROOT+"/actions/runs/1/logs", True)


    def test_27_backup_excludes_private_original_and_keeps_complete_metadata(self):
        workspace, runner = self.root/"workspace", self.root/"runner"
        workspace.mkdir()
        runner.mkdir()
        for relative in C.CONTROL_PATHS:
            destination = workspace/relative
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(b"owned control")
        (workspace/C.REQUEST).write_bytes(C.encode(request()))
        retained = workspace/"retained"
        retained.mkdir()
        (retained/"complete.txt").write_bytes(b"whole text")
        source = runner/"p196-original-evidence-custody"
        source.mkdir()
        (source/"original-18156531471.zip.prefix").write_bytes(b"github_pat_"+b"A"*40)
        (source/"capture-result.json").write_bytes(b'{"status":"owned"}\n')
        (source/"private-review-text").mkdir()
        (source/"private-review-text"/"partial.body").write_bytes(b"unaccepted")
        with mock.patch.dict(os.environ, {"GITHUB_WORKSPACE": str(workspace),
                "RUNNER_TEMP": str(runner), "GITHUB_TOKEN": ""}), \
             mock.patch.object(C, "load_stream_engine", return_value=E), \
             mock.patch.object(C.time, "time", return_value=1798550000), \
             contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(C.backup_only(), 0)
        directory = runner/"p196-isolated14-custody-metadata-backup"
        with zipfile.ZipFile(directory/"metadata.zip") as archive:
            names = set(archive.namelist())
            self.assertIn("retained/complete.txt", names)
            self.assertIn("execution/capture-result.json", names)
            self.assertFalse(any("prefix" in n or "private-review-text" in n for n in names))
            self.assertEqual(archive.read("retained/complete.txt"), b"whole text")


def main():
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(StreamCustodyTests)
    need(suite.countTestCases() == 27, "Exact owned fixture count")
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    passed = result.wasSuccessful() and result.testsRun == 27 and not result.skipped and not FORBIDDEN
    print(json.dumps({"schema": "p196.isolated14-streaming.synthetic-results.v1",
        "passed": passed, "tests_run": result.testsRun, "errors": len(result.errors),
        "failures": len(result.failures), "skips": len(result.skipped),
        "forbidden_attempts": FORBIDDEN, "provider_requests": 0, "Git_calls": 0,
        "native_calls": 0, "production_authority": False}, sort_keys=True))
    return 0 if passed else 1

if __name__ == "__main__":
    sys.exit(main())
