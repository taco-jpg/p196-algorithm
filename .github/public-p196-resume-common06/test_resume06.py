#!/usr/bin/env python3
"""Forty bounded source, real-filesystem, archive and refusal cases; no native credit."""
from pathlib import Path
import argparse
import ast
import copy
import hashlib
import importlib.util
import io
import json
import os
import tempfile
import unittest
import zipfile
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
BOOTSTRAP_PIN = {"bytes": 2337, "git_blob": "5118665314bed07464103e1103c5a34a0ea2d4ac", "sha256": "86bb5a0e8e5cb112e68ffcbff6711975b444097e411b449a19ba893becff9e91"}
raw = (HERE / "resume06_bootstrap.py").read_bytes()
identity = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}
if identity != BOOTSTRAP_PIN or (HERE / "resume06_bootstrap.py").is_symlink():
    raise ValueError("Exact whole current fixture bootstrap")
spec = importlib.util.spec_from_file_location("resume06_fixture_bootstrap", HERE / "resume06_bootstrap.py")
B = importlib.util.module_from_spec(spec)
spec.loader.exec_module(B)
C, K, S = B.C, B.K, B.S
MANIFEST = C.strict((HERE / "controls.json").read_bytes())
R = B.local_module("resume06_core.py", MANIFEST["files"]["resume06_core.py"])
N = B.local_module("resume06_native.py", MANIFEST["files"]["resume06_native.py"])
L = B.local_module("resume06_delivery.py", MANIFEST["files"]["resume06_delivery.py"])
T = R.T
CONFIG = C.strict((HERE / "configuration.json").read_bytes())
FILES = C.strict((HERE / "current-inventory.json").read_bytes())
SELECTION = C.strict((HERE / "prefix-selection.json").read_bytes())
OLD_CONFIG = C.strict((B.ANTECEDENT / "configuration.json").read_bytes())
OLD_FILES = C.strict((B.ANTECEDENT / "current-inventory.json").read_bytes())
ORIGINAL_FILES = C.strict((B.B.CLEAN / "current-inventory.json").read_bytes())
ORIGINAL_CONFIG = C.strict((B.B.CLEAN / "configuration.json").read_bytes())
ORIGINAL_ROOT = C.strict((B.B.CLEAN / "Root-INPUT.json").read_bytes())
ORIGINAL_SELECTION = C.strict((B.ANTECEDENT / "retained-selection.json").read_bytes())
QUERIES = C.strict((B.B.CLEAN / "queries.json").read_bytes())
ORIGINAL = C.strict((B.B.CLEAN.parent / "public-p196-shared/public_input.json").read_bytes())
SCHEDULE = C.strict((HERE / "planning-schedule.json").read_bytes())


def source_check(config=None, files=None, queries=None, selection=None):
    return R.source_selection(CONFIG if config is None else config, FILES if files is None else files,
        SELECTION if selection is None else selection, OLD_CONFIG, OLD_FILES, QUERIES if queries is None else queries,
        ORIGINAL_FILES, ORIGINAL_CONFIG, ORIGINAL_ROOT, ORIGINAL_SELECTION, ORIGINAL)


def provider():
    return {"GITHUB_REPOSITORY": "taco-jpg/p196-algorithm", "GITHUB_SHA": "a" * 40,
        "GITHUB_RUN_ID": "100", "GITHUB_RUN_ATTEMPT": "1", "GITHUB_REF": "refs/heads/" + CONFIG["branch"],
        "GITHUB_WORKFLOW": R.WORKFLOW, "GITHUB_EVENT_NAME": "push", "GITHUB_JOB": "common06"}


def grant():
    a = SELECTION["original"]["artifact"]
    return {"retained_carrier_grant": {"artifact_id": a["id"], "bytes": a["bytes"], "sha256": a["sha256"],
        "previous_connector_failure": SELECTION["previous_connector_failure"], "prior_connector_requests": 1,
        "prior_connector_bytes": 0, "max_new_Actions_archive_requests": 1, "max_new_signed_requests": 1,
        "max_new_original_four_requests": 0, "max_new_common04_common05_requests": 0,
        "max_original_LOG_requests": 0, "automatic_retries": 0}}


def needs(index):
    jobs = ["retained", *[S.job(i) for i in S.predecessors(index) if i >= 6]]
    return {j: {"result": "success", "outputs": {"artifact_id": str(1000 + i), "artifact_digest": "%064x" % (i + 1)}}
            for i, j in enumerate(jobs)}


def extraction_fixture(root, kind="product", change=None, corrupt=False, trailing=False):
    root = Path(root)
    if kind == "product":
        payload = {"lib/lean/P196.F.olean": b"synthetic opaque object", "lib/lean/P196.F.trace": b"synthetic trace"}
        evidence = {"execution.json": C.encoded({"synthetic": True, "native_acceptance": False})}
        manifest = {"schema": "p196.public-full.same-run-shared-products.v1",
            "files": {n: {"mode": "100644", "identity": C.pin(b)} for n, b in payload.items()},
            "resume_proof": {"evidence": {n: C.pin(b) for n, b in evidence.items()}}}
        members = {**{"payload/" + n: b for n, b in payload.items()}, **{"evidence/" + n: b for n, b in evidence.items()}}
    else:
        members = {"acquisition/closed.json": C.encoded({"synthetic": True}), "evidence/opaque.bin": b"unaccepted fixture"}
        manifest = {"schema": "p196.resume7768.same-run-retained-bridge.v1", "files": {n: C.pin(b) for n, b in members.items()}}
    manifest_raw = C.encoded(manifest)
    members = {"manifest.json": manifest_raw, **members}
    if change:
        change(members)
    path = root / "fixture.zip"
    with zipfile.ZipFile(path, "w", compression=zipfile.ZIP_STORED) as archive:
        for name, body in sorted(members.items()):
            info = zipfile.ZipInfo(name, date_time=(2020, 1, 1, 0, 0, 0))
            info.external_attr = 0o100644 << 16
            info.compress_type = zipfile.ZIP_STORED
            archive.writestr(info, body)
    if corrupt:
        with zipfile.ZipFile(path) as archive:
            info = next(i for i in archive.infolist() if i.filename.startswith("payload/"))
        raw = bytearray(path.read_bytes())
        raw[info.header_offset + 30 + len(info.filename.encode()) + len(info.extra)] ^= 1
        path.write_bytes(raw)
    if trailing:
        with path.open("ab") as stream:
            stream.write(b"unaccounted suffix")
    return path, root / "quarantine", C.file_pin(path), C.pin(manifest_raw), kind, copy.deepcopy(SELECTION["bounds"])


def put(path, value):
    path = Path(path)
    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    path.write_bytes(C.encoded(value))
    return C.file_pin(path)


def install_fixture(root):
    directories, expected, modules, objects = {}, {}, ["P196.F0", "P196.F1"], {}
    for i, module in enumerate(modules):
        folder = Path(root) / ("product%d" % i)
        rows = {}
        for suffix in (".olean", ".trace"):
            name = "lib/lean/" + module.replace(".", "/") + suffix
            target = folder / "payload" / name
            target.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
            target.write_bytes(("synthetic " + module + suffix).encode())
            rows[name] = {"mode": "100644", "identity": C.file_pin(target)}
        put(folder / "manifest.json", {"files": rows})
        directories[i] = folder
        expected.update(rows)
        objects.update(K.payload_objects(folder / "payload", [module], "leanprover/lean4:v4.19.0"))
    return directories, expected, modules, objects


class Response(io.BytesIO):
    def __init__(self, body, code=200, headers=None):
        super().__init__(body)
        self.code, self.headers = code, headers or {}
    def __enter__(self):
        return self
    def __exit__(self, *args):
        self.close()


def fixture_call_order(case, mode, tamper=False, preinitialized=False):
    """Run real main/fixtures/mode dispatch with explicit non-native boundaries.

    Synthetic child reports prevent recursive fixture execution. Their actual
    production report validators, source hashes and control observations run.
    Git preflight and native preparation are bounded sentinels, never successes.
    """
    NativeRuntime = N.Runtime
    class NativeBoundary(Exception):
        pass
    with tempfile.TemporaryDirectory() as temporary:
        root = Path(temporary)
        package, workspace, evidence = root / "package", root / "work", root / "evidence"
        for directory in (package, workspace, evidence):
            directory.mkdir(mode=0o700)
        for name in MANIFEST["files"]:
            target = package / name
            target.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
            N.shutil.copyfile(HERE / name, target)
        root_path = package / "Root-INPUT.json"
        root_path.write_bytes(C.encoded({"explicitly_synthetic_fixture": True}))
        runtime = NativeRuntime.__new__(NativeRuntime)
        runtime.workspace, runtime.evidence = workspace, evidence
        runtime.runtime = {} if preinitialized else None
        runtime.resume_manifest = copy.deepcopy(MANIFEST)
        runtime.resume_manifest_pin = C.file_pin(HERE / "controls.json")
        runtime.resume_before = copy.deepcopy(MANIFEST["files"])
        runtime.old_resume_manifest = C.strict((B.ANTECEDENT / "controls.json").read_bytes())
        runtime.retained_selection = copy.deepcopy(SELECTION)
        runtime.Root_pin = C.file_pin(root_path)
        runtime.provider = {"GITHUB_JOB": S.job(6) if mode == "compile" else mode}
        events, failures = [], []
        schemas = {
            "owned-cases": ("p196.public-full.owned-fixtures.v1", 25),
            "shared-owned-cases": ("p196.public-full.shared-owned-fixtures.v1", 40),
            "clean-owned-cases": ("p196.clean7768.owned-cases.v1", 40),
            "resume-owned-cases": ("p196.resume7768.owned-cases.v1", 40),
            "resume06-owned-cases": ("p196.resume06.owned-cases.v1", 40),
        }
        def command(argv, cwd, timeout, name):
            case.assertEqual(argv[:3], [N.sys.executable, "-I", "-B"])
            case.assertEqual(timeout, 120 if name == "owned-cases" else 180)
            events.append(name)
            if name in schemas:
                schema, count = schemas[name]
                row = {"schema": schema, "status": "PASSED", "ran": count, "expected": count,
                    "methods": ["explicit_synthetic_%02d" % i for i in range(count)],
                    "errors": [], "failures": [], "skipped": []}
                case.assertEqual(argv[-2], "--out")
                put(Path(argv[-1]), row)
            elif name == "carrier-original28-cases":
                old = HERE / "closed-products/antecedent-tests"
                row = {"schema": "p196.tail624.offline-recovery-refusal-cases.v1", "status": "PASS",
                    "cases": 28, "executed": 28, "failures": 0, "errors": 0, "skipped": 0,
                    "methods": ["explicit_synthetic_%02d" % i for i in range(28)],
                    "original_endpoint_requests": 0, "archive_extraction": False,
                    "reader": C.file_pin(old / "recover_archive.py"),
                    "tests": C.file_pin(old / "test_recovery.py"), "manifest": C.file_pin(old / "MANIFEST.json")}
                put(Path(cwd) / "CASES.json", row)
            else:
                case.assertEqual(name, "carrier-current16-cases")
                old = HERE / "closed-products"
                row = {"schema": "p196.common06.closed-prefix-reader-cases.v1", "status": "PASS",
                    "executed": 16, "expected": 16, "failures": 0, "errors": 0, "skipped": 0,
                    "methods": ["explicit_synthetic_%02d" % i for i in range(16)],
                    "reader": C.file_pin(old / "restore_products.py"),
                    "literal_reader": C.file_pin(old / "literal_recovery.py"),
                    "manifest": C.file_pin(old / "MANIFEST.json")}
                put(Path(cwd) / "CASES.json", row)
                if tamper:
                    root_path.write_bytes(C.encoded({"explicitly_synthetic_fixture": "tampered"}))
            return {"explicitly_synthetic_child_report": True}, Path(cwd)
        expected_fixtures = list(schemas) + ["carrier-original28-cases", "carrier-current16-cases"]
        def preflight():
            case.assertEqual(events, expected_fixtures)
            case.assertIsNone(runtime.runtime)
            case.assertTrue((evidence / "resume-controls-after-fixtures.json").is_file())
            events.append("preflight-boundary")
        def prepare(with_checker):
            case.assertEqual(events, expected_fixtures + ["preflight-boundary"])
            case.assertIsNone(runtime.runtime)
            case.assertIs(with_checker, mode == "verify")
            events.append("native-prepare-boundary")
            raise NativeBoundary("Explicit stop before native setup, restore or acquisition")
        def finish(error):
            failures.append(error)
            events.append("finish")
            return 0 if isinstance(error, NativeBoundary) else 1
        def constructor(args):
            runtime.args = args
            return runtime
        runtime.command, runtime.preflight, runtime.prepare, runtime.finish = command, preflight, prepare, finish
        argv = ["resume06_native.py", "--mode", mode, "--resume-common06-prefix"]
        for name, value in (("repo", root / "repo"), ("evidence", evidence),
            ("manifest-sha256", "a" * 64), ("root-sha256", "b" * 64),
            ("products", root / "products"), ("artifact-map", root / "artifact-map.json")):
            argv += ["--" + name, str(value)]
        if mode == "compile":
            argv += ["--partition", "6"]
        with patch.object(N, "PACKAGE", package), patch.object(N, "Runtime", constructor), \
             patch.object(N.sys, "argv", argv), patch.object(N.signal, "signal"), \
             patch.object(N.signal, "alarm"), patch.object(N.C, "limits", return_value=lambda: None), \
             patch.object(N.R.T, "acquire_one", side_effect=AssertionError("No original endpoint in call-order fixture")) as acquisition:
            result = N.main()
            acquisition.assert_not_called()
        case.assertEqual(len(failures), 1)
        if tamper or preinitialized:
            case.assertEqual(result, 1)
            case.assertIsInstance(failures[0], ValueError)
            case.assertEqual(events, expected_fixtures + ["finish"])
            case.assertFalse((evidence / "resume-controls-after-fixtures.json").exists())
        else:
            case.assertEqual(result, 0)
            case.assertIsInstance(failures[0], NativeBoundary)
            case.assertEqual(events, expected_fixtures + ["preflight-boundary", "native-prepare-boundary", "finish"])
        case.assertFalse((root / "repo/lean/.lake").exists())
        case.assertFalse((workspace / "retained-bridge").exists())


class Cases(unittest.TestCase):
    def test01_exact_two_source_inverse(self):
        result = source_check()
        self.assertEqual(len(result["modules"]), 7768)
        self.assertEqual((result["retained_compilations"], result["fresh_compilations"]), (1307, 6461))

    def test02_unrelated_source_change_refused(self):
        files = copy.deepcopy(FILES)
        name = next(n for n in files if n.startswith("lean/P196/") and n not in [c["path"] for c in CONFIG["source_changes"]])
        files[name]["identity"]["sha256"] = "0" * 64
        with self.assertRaises(ValueError): source_check(files=files)

    def test03_missing_repair_refused(self):
        files = copy.deepcopy(FILES)
        name = CONFIG["source_changes"][0]["path"]
        files[name] = OLD_FILES[name]
        with self.assertRaises(ValueError): source_check(files=files)

    def test04_process_limit_change_refused(self):
        config = copy.deepcopy(CONFIG)
        config["resource_policy"]["address_space_bytes"] *= 2
        with self.assertRaises(ValueError): source_check(config=config)

    def test05_wrong_source_parent_refused(self):
        config = copy.deepcopy(CONFIG)
        config["sole_source_parent"] = "0" * 40
        with self.assertRaises(ValueError): source_check(config=config)

    def test06_public_query_source_change_refused(self):
        queries = copy.deepcopy(QUERIES)
        queries[0]["source"]["sha256"] = "0" * 64
        with self.assertRaises(ValueError): source_check(queries=queries)

    def test07_retained_count_change_refused(self):
        config = copy.deepcopy(CONFIG)
        config["retained_compilations"] = 1308
        with self.assertRaises(ValueError): source_check(config=config)

    def test08_no_source_grant(self):
        config = copy.deepcopy(CONFIG)
        config["Root_grant"] = {"synthetic": True}
        with self.assertRaises(ValueError): source_check(config=config)

    def test09_disclosed_failed_connector_exact(self):
        value = T.failure_record(HERE / "previous-connector-failure.json", SELECTION)
        self.assertEqual((value["original_requests"], value["original_archive_bytes_received"]), (1, 0))

    def test10_no_second_new_actions_attempt(self):
        value = grant()
        T.archive_grant(value, SELECTION)
        value["retained_carrier_grant"]["max_new_Actions_archive_requests"] = 2
        with self.assertRaises(ValueError): T.archive_grant(value, SELECTION)

    def test11_no_closed_product_request(self):
        value = grant()
        value["retained_carrier_grant"]["max_new_common04_common05_requests"] = 1
        with self.assertRaises(ValueError): T.archive_grant(value, SELECTION)

    def test12_no_original_four_request(self):
        value = grant()
        value["retained_carrier_grant"]["max_new_original_four_requests"] = 1
        with self.assertRaises(ValueError): T.archive_grant(value, SELECTION)

    def test13_common06_only_new_bridge(self):
        value = L.select(6, needs(6), provider())
        self.assertEqual(value["parts"], [])
        self.assertEqual(value["bridge"]["artifact_name"], "p196-common06-prefix-100-1")
        self.assertEqual(R.current_delivery(C.encoded(value), SCHEDULE, 6, provider()), value)

    def test14_final_exact_thirty_products(self):
        value = L.select(S.BATCHES, needs(S.BATCHES), provider())
        self.assertEqual([r["partition"] for r in value["parts"]], list(range(6, 36)))
        self.assertEqual(R.current_delivery(C.encoded(value), SCHEDULE, 36, provider()), value)

    def test15_tail_requires_all_common_not_other_tails(self):
        value = L.select(34, needs(34), provider())
        self.assertEqual([r["partition"] for r in value["parts"]], list(range(6, 32)))

    def test16_duplicate_artifacts_refused(self):
        value = L.select(8, needs(8), provider())
        value["parts"][0]["artifact_id"] = value["bridge"]["artifact_id"]
        with self.assertRaises(ValueError): R.current_delivery(C.encoded(value), SCHEDULE, 8, provider())

    def test17_foreign_provider_refused(self):
        value = L.select(6, needs(6), provider())
        value["head"] = "b" * 40
        with self.assertRaises(ValueError): R.current_delivery(C.encoded(value), SCHEDULE, 6, provider())

    def test18_missing_bridge_refused(self):
        value = needs(6)
        del value["retained"]
        with self.assertRaises(ValueError): L.select(6, value, provider())

    def test19_failed_prerequisite_refused(self):
        value = needs(7)
        value["common06"]["result"] = "failure"
        with self.assertRaises(ValueError): L.select(7, value, provider())

    def test20_all_metadata_precede_one_archive(self):
        trace = []
        class Fake:
            def __init__(self, directory, selection, token): self.directory = Path(directory)
            def metadata(self, role): trace.append(("metadata", role))
            def archive(self): trace.append(("archive", 18471248930)); return self.directory / "synthetic"
        with tempfile.TemporaryDirectory() as temp, patch.object(T.T, "Acquisition", Fake), \
             patch.object(T, "extract_selected", return_value={"synthetic": True}), \
             patch.object(T, "validate_closed", return_value={"synthetic": True}):
            root = Path(temp)
            (root / "products").mkdir()
            T.acquire_one(root / "acquisition", root / "products", SELECTION, grant(), "synthetic-unselected-token")
        self.assertEqual(trace, [("metadata", "run"), ("metadata", "job"), ("metadata", "artifact"), ("archive", 18471248930)])

    def test21_metadata_failure_leaves_original_unrequested(self):
        trace = []
        class Fake:
            def __init__(self, directory, selection, token): pass
            def metadata(self, role):
                trace.append(role)
                if role == "artifact": raise ValueError("synthetic metadata refusal")
            def archive(self): trace.append("archive")
        with tempfile.TemporaryDirectory() as temp, patch.object(T.T, "Acquisition", Fake):
            root = Path(temp)
            (root / "products").mkdir()
            with self.assertRaises(ValueError):
                T.acquire_one(root / "acquisition", root / "products", SELECTION, grant(), "synthetic-unselected-token")
        self.assertEqual(trace, ["run", "job", "artifact"])

    def test22_complete_bridge_zip_real_crc_and_eof(self):
        with tempfile.TemporaryDirectory() as temp:
            args = extraction_fixture(temp, "bridge")
            result = T.extract_selected(*args)
            self.assertEqual(result["totals"]["regular_files"], 3)
            self.assertTrue(result["all_members_read_to_EOF"])
            put(Path(temp) / "MEMBERS.json", result)
            T.validate_census(args[0], args[1], Path(temp) / "MEMBERS.json", args[2], args[3], args[4], args[5])

    def test23_complete_product_zip_real_crc_and_eof(self):
        with tempfile.TemporaryDirectory() as temp:
            args = extraction_fixture(temp)
            result = T.extract_selected(*args)
            self.assertEqual(result["totals"]["regular_files"], 4)
            put(Path(temp) / "MEMBERS.json", result)
            T.validate_census(args[0], args[1], Path(temp) / "MEMBERS.json", args[2], args[3], args[4], args[5])

    def test24_extra_member_refused_before_destination(self):
        with tempfile.TemporaryDirectory() as temp:
            args = extraction_fixture(temp, change=lambda rows: rows.update({"extra": b"x"}))
            with self.assertRaises(ValueError): T.extract_selected(*args)
            self.assertFalse(args[1].exists())

    def test25_missing_member_refused_before_destination(self):
        with tempfile.TemporaryDirectory() as temp:
            args = extraction_fixture(temp, change=lambda rows: rows.pop("evidence/execution.json"))
            with self.assertRaises(ValueError): T.extract_selected(*args)
            self.assertFalse(args[1].exists())

    def test26_parent_escape_refused_before_destination(self):
        with tempfile.TemporaryDirectory() as temp:
            args = extraction_fixture(temp, change=lambda rows: rows.update({"../escape": b"x"}))
            with self.assertRaises(ValueError): T.extract_selected(*args)
            self.assertFalse(args[1].exists())

    def test27_bad_crc_never_returns_census(self):
        with tempfile.TemporaryDirectory() as temp:
            args = extraction_fixture(temp, corrupt=True)
            with self.assertRaises(zipfile.BadZipFile): T.extract_selected(*args)

    def test28_trailing_zip_bytes_refused_before_destination(self):
        with tempfile.TemporaryDirectory() as temp:
            args = extraction_fixture(temp, trailing=True)
            with self.assertRaises(ValueError): T.extract_selected(*args)
            self.assertFalse(args[1].exists())

    def test29_declared_total_bound_before_destination(self):
        with tempfile.TemporaryDirectory() as temp:
            args = list(extraction_fixture(temp))
            args[5]["max_total_bytes"] = 1
            with self.assertRaises(ValueError): T.extract_selected(*args)
            self.assertFalse(args[1].exists())

    def test30_wrong_outer_archive_refused_before_open(self):
        with tempfile.TemporaryDirectory() as temp:
            args = list(extraction_fixture(temp))
            args[2]["sha256"] = "0" * 64
            with self.assertRaises(ValueError): T.extract_selected(*args)
            self.assertFalse(args[1].exists())

    def test31_wrong_manifest_refused_before_destination(self):
        with tempfile.TemporaryDirectory() as temp:
            args = list(extraction_fixture(temp))
            args[3]["sha256"] = "0" * 64
            with self.assertRaises(ValueError): T.extract_selected(*args)
            self.assertFalse(args[1].exists())

    def test32_changed_extracted_member_refused(self):
        with tempfile.TemporaryDirectory() as temp:
            args = extraction_fixture(temp)
            result = T.extract_selected(*args)
            put(Path(temp) / "MEMBERS.json", result)
            (args[1] / "evidence/execution.json").write_bytes(b"changed")
            with self.assertRaises(ValueError):
                T.validate_census(args[0], args[1], Path(temp) / "MEMBERS.json", args[2], args[3], args[4], args[5])

    def test33_extracted_symlink_refused(self):
        with tempfile.TemporaryDirectory() as temp:
            args = extraction_fixture(temp)
            result = T.extract_selected(*args)
            put(Path(temp) / "MEMBERS.json", result)
            p = args[1] / "evidence/execution.json"
            outside = Path(temp) / "outside"
            outside.write_bytes(p.read_bytes())
            p.unlink()
            p.symlink_to(outside)
            with self.assertRaises(ValueError):
                T.validate_census(args[0], args[1], Path(temp) / "MEMBERS.json", args[2], args[3], args[4], args[5])

    def test34_literal_restorer_real_opaque_object_family(self):
        with tempfile.TemporaryDirectory() as temp:
            dirs, rows, modules, objects = install_fixture(temp)
            target = Path(temp) / "build"
            R.install_payloads(target, dirs, rows, modules, objects, CONFIG["object_bounds"], ORIGINAL["toolchain"])
            self.assertEqual(K.payload_objects(target, modules, ORIGINAL["toolchain"]), objects)

    def test35_late_input_failure_leaves_build_absent(self):
        with tempfile.TemporaryDirectory() as temp:
            dirs, rows, modules, objects = install_fixture(temp)
            last = next(p for p in (dirs[1] / "payload").rglob("*.trace"))
            last.write_bytes(b"changed")
            target = Path(temp) / "build"
            with self.assertRaises(ValueError): R.install_payloads(target, dirs, rows, modules, objects, CONFIG["object_bounds"], ORIGINAL["toolchain"])
            self.assertFalse(target.exists())

    def test36_barrier_refusal_precedes_restoration(self):
        with tempfile.TemporaryDirectory() as temp, patch.object(R, "validate_prefix", side_effect=ValueError("synthetic final journal refusal")), \
             patch.object(R, "install_payloads") as install:
            target = Path(temp) / "build"
            with self.assertRaises(ValueError):
                R.restore(Path(temp) / "products", target, SCHEDULE, 6, {}, {}, {}, provider(), CONFIG["object_bounds"],
                    Path(temp) / "evidence", {}, {}, {}, {}, {}, FILES, OLD_FILES, ORIGINAL_FILES, QUERIES,
                    ORIGINAL["toolchain"], SELECTION)
            install.assert_not_called()
            self.assertFalse(target.exists())

    def test37_both_repairs_outside_exact_retained_domain(self):
        prefix = set().union(*(set(S.part(SCHEDULE, i)["targets"]) for i in range(6)))
        self.assertEqual(len(prefix), 1307)
        current, old = S.module_pins(FILES), S.module_pins(OLD_FILES)
        self.assertTrue(all(current[m] == old[m] for m in prefix))
        for change in CONFIG["source_changes"]:
            self.assertEqual(SCHEDULE["module_owners"][change["module"]], 6)
            self.assertNotIn(change["module"], prefix)
        rows = [r for r in QUERIES if SCHEDULE["module_owners"][r["module"]] < 6]
        self.assertEqual((len(rows), sum(len(r["public_declarations"]) for r in rows)), (5, 13))

    def test38_signed_transfer_keeps_separate_counter_and_no_retry(self):
        raw = b"unselected synthetic carrier"
        selection = T.profile(SELECTION)
        selection["original"]["artifact"].update(bytes=len(raw), sha256=C.pin(raw)["sha256"])
        requests = []
        def opener(request, timeout):
            requests.append(request)
            if request.full_url.startswith(T.D.API):
                return Response(b"", 302, {"Location": "https://fixture.blob.core.windows.net/blob?sig=synthetic"})
            return Response(raw, 200, {"Content-Length": str(len(raw))})
        with tempfile.TemporaryDirectory() as temp:
            acquisition = T.T.Acquisition(Path(temp), selection, "synthetic-token", opener=opener)
            acquisition.state["metadata"] = {k: {"status": "COMPLETE_VALIDATED"} for k in ("run", "job", "artifact")}
            self.assertEqual(acquisition.archive().read_bytes(), raw)
            self.assertEqual((acquisition.state["original_archive_requests"], acquisition.state["signed_requests"]), (1, 1))
            self.assertIsNotNone(requests[0].get_header("Authorization"))
            self.assertIsNone(requests[1].get_header("Authorization"))
            with self.assertRaises(ValueError): acquisition.archive()
            self.assertEqual(len(requests), 2)

    def test39_complete_original_validator_and_parent_requirement(self):
        self.assertIs(R.install_payloads, B.R.install_payloads)
        self.assertIs(R.validate_complete_phases, B.R.validate_complete_phases)
        source = (HERE / "resume06_core.py").read_text()
        self.assertIn("R.validate_prefix(products, schedule, 6,", source)
        body = (HERE / "resume06_native.py").read_text()
        self.assertIn('[self.Root["ci_parent"], self.Root["source"]["commit"]]', body)
        raw = b"tree " + b"a" * 40 + b"\nparent " + b"b" * 40 + b"\nparent " + b"c" * 40 + b"\nauthor synthetic\n\nfixture\n"
        self.assertEqual(K.commit_parents(raw), ["b" * 40, "c" * 40])
        for mode in ("retained", "compile", "verify"):
            with self.subTest(actual_main_mode=mode):
                fixture_call_order(self, mode)
        fixture_call_order(self, "retained", tamper=True)
        fixture_call_order(self, "retained", preinitialized=True)

    def test40_full_verifier_and_five_audits_remain_literal(self):
        def method(path, name):
            raw = path.read_text()
            c = next(n for n in ast.parse(raw).body if isinstance(n, ast.ClassDef) and n.name == "Runtime")
            n = next(n for n in c.body if isinstance(n, ast.FunctionDef) and n.name == name)
            return ast.get_source_segment(raw, n)
        before = method(B.ANTECEDENT / "resume_native.py", "verify")
        after = method(HERE / "resume06_native.py", "verify")
        expected = before.replace("from871 validated and6897 fresh compilations", "from1307 validated and6461 fresh compilations")
        expected = expected.replace("retained_compilations=871,fresh_compilations=6897", "retained_compilations=1307,fresh_compilations=6461")
        self.assertEqual(after, expected)
        self.assertIs(N.D.Runtime.prepare, B.N.D.Runtime.prepare)
        self.assertEqual(len(ORIGINAL["audits"]), 5)
        self.assertEqual(CONFIG["resource_policy"], OLD_CONFIG["resource_policy"])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", required=True)
    args = parser.parse_args()
    selected = ["resume06_bootstrap.py", "resume06_transport.py", "resume06_core.py", "resume06_native.py", "resume06_delivery.py", "test_resume06.py"]
    before = {name: C.file_pin(HERE / name, 16777216) for name in selected}
    for name, identity in before.items(): R.same(identity, MANIFEST["files"][name], "Every actually executed current case source")
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Cases)
    count = suite.countTestCases()
    if count != 40: raise ValueError("Exactly40 separate current cases, no filter")
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    after = {name: C.file_pin(HERE / name, 16777216) for name in selected}
    R.same(before, after, "Whole current case sources unchanged")
    report = {"schema": "p196.resume06.owned-cases.v1", "status": "PASSED" if result.wasSuccessful() else "FAILED",
        "ran": result.testsRun, "expected": count, "methods": sorted(n for n in dir(Cases) if n.startswith("test")),
        "errors": [str(x) for x in result.errors], "failures": [str(x) for x in result.failures], "skipped": [str(x) for x in result.skipped],
        "sources_before": before, "sources_after": after, "original_endpoint_requests": 0, "Lean_execution": False,
        "scope": "Unselected synthetic control/transport models and actual bounded local file/ZIP checks; no retained-object or native admission."}
    C.atomic(Path(args.out), report, initial=True)
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
