#!/usr/bin/env python3
"""Source-only negative fixtures for the exact FullHighTrap restoration adapter.

These tests are authored, not executed in the preparation packet. They perform
no network access and invoke no Lean/compiler/checker. Small synthetic archives
exercise private parser functions only; the public prepare/validate functions
always retain the exact reviewed configuration hash. No original tar or object
bytes are included. The original text-only evidence is separately pinned.
"""
import base64
import copy
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import sys
import tarfile
import tempfile
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location(
    "full_high_original_adapter_under_test", HERE / "full_high_original.py")
ADAPTER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ADAPTER)
CFG = json.loads((HERE / "full_high_original.json").read_text())
TEXT_FIXTURE = json.loads((HERE / "original_text_fixtures.json").read_text())
TEXTS = {name: value.encode("utf-8") for name, value in TEXT_FIXTURE["files"].items()}


def inputs(cfg):
    rows = {}
    for name, pin in cfg["dependencies"].items():
        rows[name] = {"source_sha256": pin["source_sha256"],
                      "object_sha256": pin["object_sha256"],
                      "new_compilation": False, "new_replay": False}
    for index in range(314 - len(rows)):
        rows["Fixture.Unrelated" + str(index)] = {
            "source_sha256": "a" * 64, "object_sha256": "b" * 64,
            "new_compilation": False, "new_replay": False}
    return rows


def runtime(cfg):
    return {"status": "passed",
            "compiler_sha256": cfg["runtime"]["compiler"]["files"]["bin/lean"],
            "checker_sha256": cfg["runtime"]["checker"]["executable_sha256"]}


def api_records(cfg):
    o = cfg["original"]
    return {
        "artifact": {"id": o["artifact_id"], "name": o["artifact_name"],
                     "size_in_bytes": o["artifact_bytes"],
                     "digest": "sha256:" + o["artifact_sha256"], "expired": False,
                     "workflow_run": {"id": o["run_id"],
                                      "head_sha": o["source_commit"],
                                      "head_branch": o["branch"]}},
        "run": {"id": o["run_id"], "head_sha": o["source_commit"],
                "run_attempt": o["attempt"], "status": "completed",
                "conclusion": "success", "head_branch": o["branch"],
                "repository": {"full_name": cfg["repository"]}},
        "job": {"id": o["job_id"], "run_id": o["run_id"],
                "status": "completed", "conclusion": "success"},
    }


class UtilityStub:
    """Only isolates adapter semantic checks; does not certify the real utility."""
    @staticmethod
    def imports(raw):
        return re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$",
                          raw.decode("utf-8"), re.M)

    @staticmethod
    def audit_axioms(text, endpoints):
        found = {}
        for name, body in re.findall(
                r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
            if name in endpoints:
                if name in found:
                    raise AssertionError("duplicate endpoint")
                found[name] = [part.strip() for part in body.split(",") if part.strip()]
        if set(found) != set(endpoints):
            raise AssertionError("missing endpoint")
        return found


def replace_unit_record(data, cfg, name, value):
    """Rebind only isolated-unit pins to reach inner guards.

    Production prepare/validate reject every such changed configuration before
    I/O. This helper never changes ADAPTER.CFG_CANONICAL_SHA256 or public checks.
    """
    data[name] = ADAPTER.dump(value)
    cfg["inventory"][name] = {"bytes": len(data[name]), "sha256": ADAPTER.sha(data[name])}
    accepted = copy.deepcopy(cfg["acceptance"])
    if name == "acceptance-AZeroFullHighTrap.json":
        accepted = value
    elif name == "selected-dependency-intake.json":
        accepted["original_dependency_intake_sha256"] = cfg["inventory"][name]["sha256"]
    elif name in accepted["actual_stage_receipts"]:
        accepted["actual_stage_receipts"][name] = dict(cfg["inventory"][name])
    if name != "acceptance-AZeroFullHighTrap.json":
        data["acceptance-AZeroFullHighTrap.json"] = ADAPTER.dump(accepted)
        cfg["inventory"]["acceptance-AZeroFullHighTrap.json"] = {
            "bytes": len(data["acceptance-AZeroFullHighTrap.json"]),
            "sha256": ADAPTER.sha(data["acceptance-AZeroFullHighTrap.json"])}
    cfg["acceptance"] = accepted


class FullHighOriginalFixtures(unittest.TestCase):
    def rejected(self, call, *args):
        with self.assertRaises((ValueError, KeyError, TypeError, UnicodeError,
                                AssertionError, FileNotFoundError, tarfile.TarError)):
            call(*args)

    def test_original_text_fixture_pins(self):
        self.assertEqual(len(TEXTS), 13)
        self.assertFalse(any(name.endswith(".olean") for name in TEXTS))
        for name, raw in TEXTS.items():
            self.assertEqual(len(raw), CFG["inventory"][name]["bytes"])
            self.assertEqual(ADAPTER.sha(raw), CFG["inventory"][name]["sha256"])

    def test_exact_config_positive_and_mutations(self):
        ADAPTER.check_config(CFG)
        mutations = [
            ("original_actions", 4),
            ("verification_scope", "CANONICAL_ACCEPTANCE"),
            ("original_full_type_assertions", 2),
            ("regular_members", 122),
            ("total_member_bytes", CFG["total_member_bytes"] + 1),
            ("api_json_max_bytes", CFG["api_json_max_bytes"] * 2),
        ]
        for key, value in mutations:
            with self.subTest(key=key):
                cfg = copy.deepcopy(CFG); cfg[key] = value
                self.rejected(ADAPTER.check_config, cfg)
        for key in CFG["preserved_nulls"]:
            with self.subTest(null=key):
                cfg = copy.deepcopy(CFG); cfg["preserved_nulls"][key] = "invented"
                self.rejected(ADAPTER.check_config, cfg)
        cfg = copy.deepcopy(CFG); cfg["blob"]["git_blob"] = "0" * 40
        self.rejected(ADAPTER.check_config, cfg)

    def test_public_bad_cfg_fails_before_any_io(self):
        class ForbiddenReader:
            def get(self, url):
                raise AssertionError("network must never be reached")
        cfg = copy.deepcopy(CFG); cfg["original_actions"] = 4
        with self.assertRaisesRegex(ValueError, "exact reviewed"):
            ADAPTER.prepare(None, None, cfg, None, None, ForbiddenReader(), None)
        with self.assertRaisesRegex(ValueError, "exact reviewed"):
            ADAPTER.validate(None, None, cfg, None, None, None)

    def test_strict_json(self):
        self.assertEqual(ADAPTER.parse_json(b'{"a":1}', 7), {"a": 1})
        for raw, limit in [(b'{"a":1,"a":2}', 100), (b'{"n":NaN}', 100),
                           (b'{"n":Infinity}', 100), (b"{}", 1),
                           (b"\xff", 100)]:
            with self.subTest(raw=raw):
                self.rejected(ADAPTER.parse_json, raw, limit)

    def test_runtime_and_dependency_drift(self):
        rt, old = runtime(CFG), inputs(CFG)
        ADAPTER.check_runtime(rt, CFG)
        self.assertEqual(len(ADAPTER.current_dependencies(old, CFG)), 7)
        for key, value in [("status", "failed"), ("compiler_sha256", "0" * 64),
                           ("checker_sha256", "0" * 64)]:
            bad = dict(rt); bad[key] = value
            self.rejected(ADAPTER.check_runtime, bad, CFG)
        first = next(iter(CFG["dependencies"]))
        for key, value in [("source_sha256", "0" * 64), ("object_sha256", "0" * 64),
                           ("new_compilation", True), ("new_replay", True)]:
            with self.subTest(dependency_field=key):
                bad = copy.deepcopy(old); bad[first][key] = value
                self.rejected(ADAPTER.current_dependencies, bad, CFG)
        bad = copy.deepcopy(old); bad.pop(first)
        self.rejected(ADAPTER.current_dependencies, bad, CFG)
        bad = copy.deepcopy(old); bad.pop("Fixture.Unrelated0"); bad[ADAPTER.MODULE] = old[first]
        self.rejected(ADAPTER.current_dependencies, bad, CFG)

    def test_api_origin_mutations(self):
        good = api_records(CFG)
        ADAPTER.check_api(good, CFG)
        cases = [
            ("artifact", "id", 1), ("artifact", "name", "substitute"),
            ("artifact", "size_in_bytes", 1), ("artifact", "digest", "sha256:" + "0" * 64),
            ("artifact", "expired", True), ("run", "id", 1),
            ("run", "head_sha", "0" * 40), ("run", "run_attempt", 2),
            ("run", "status", "in_progress"), ("run", "conclusion", "failure"),
            ("run", "head_branch", "other"), ("job", "id", 1),
            ("job", "run_id", 1), ("job", "status", "in_progress"),
            ("job", "conclusion", "failure"),
        ]
        for kind, key, value in cases:
            with self.subTest(kind=kind, key=key):
                bad = copy.deepcopy(good); bad[kind][key] = value
                self.rejected(ADAPTER.check_api, bad, CFG)
        for key, value in [("id", 1), ("head_sha", "0" * 40), ("head_branch", "other")]:
            bad = copy.deepcopy(good); bad["artifact"]["workflow_run"][key] = value
            self.rejected(ADAPTER.check_api, bad, CFG)
        bad = copy.deepcopy(good); bad["run"]["repository"]["full_name"] = "other/repo"
        self.rejected(ADAPTER.check_api, bad, CFG)

    def test_synthetic_normal_git_blob_protocol(self):
        # Tiny non-original bytes, private parser only; no public config override.
        raw = b"unit-test-only\n"
        identity = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()
        encoded = base64.b64encode(raw).decode("ascii")
        cfg = copy.deepcopy(CFG)
        cfg["blob"] = {"url": ADAPTER.API + "/git/blobs/" + identity,
                       "git_blob": identity, "bytes": len(raw), "sha256": ADAPTER.sha(raw),
                       "base64_chars": len(encoded), "wrapped_base64_max_chars": len(encoded) + 2,
                       "json_max_bytes": 4096}
        record = {"url": cfg["blob"]["url"], "sha": identity, "size": len(raw),
                  "encoding": "base64", "content": encoded}
        got, binding = ADAPTER.decode_git_blob(ADAPTER.dump(record), cfg)
        self.assertEqual(got, raw)
        ADAPTER.check_blob_binding(binding, cfg)
        for key, value in [("url", "https://unrelated.invalid/archive"),
                           ("sha", "0" * 40), ("size", len(raw) + 1),
                           ("encoding", "none"), ("content", "!" * len(encoded)),
                           ("content", encoded[:-1])]:
            with self.subTest(blob_field=key):
                bad = dict(record); bad[key] = value
                self.rejected(ADAPTER.decode_git_blob, ADAPTER.dump(bad), cfg)
        wrong_bytes = dict(record)
        wrong_bytes["content"] = base64.b64encode(b"x" * len(raw)).decode("ascii")
        self.rejected(ADAPTER.decode_git_blob, ADAPTER.dump(wrong_bytes), cfg)
        for key, value in [("normal_get_requests", 2), ("fallback_requests", 1),
                           ("archive_sha256", "0" * 64), ("archive_bytes", len(raw) + 1),
                           ("response_bytes", 4097)]:
            bad = dict(binding); bad[key] = value
            self.rejected(ADAPTER.check_blob_binding, bad, cfg)
        self.rejected(ADAPTER.check_config, cfg)

    def test_tar_member_guards(self):
        member = CFG["selected_source_member"]
        good = tarfile.TarInfo(member); good.size = CFG["inventory"][member]["bytes"]
        self.assertEqual(ADAPTER.member_pin(good, CFG, set()), CFG["inventory"][member])
        for name in ["../escape", "/absolute", "x/../escape", "./x", "x//y",
                     "x\\y", "x/./y", "x/", "x:" + "y", "", "x" * 1025]:
            with self.subTest(path=name):
                self.rejected(ADAPTER.checked_name, name)
        self.rejected(ADAPTER.member_pin, good, CFG, {member})
        self.rejected(ADAPTER.member_pin, good, CFG, {"unit" + str(i) for i in range(121)})
        for kind in [tarfile.SYMTYPE, tarfile.LNKTYPE, tarfile.DIRTYPE,
                     tarfile.FIFOTYPE, tarfile.CHRTYPE, tarfile.BLKTYPE]:
            bad = copy.copy(good); bad.type = kind
            self.rejected(ADAPTER.member_pin, bad, CFG, set())
        bad = copy.copy(good); bad.linkname = "other"
        self.rejected(ADAPTER.member_pin, bad, CFG, set())
        bad = copy.copy(good); bad.sparse = [(0, 1)]
        self.rejected(ADAPTER.member_pin, bad, CFG, set())
        bad = copy.copy(good); bad.pax_headers = {"GNU.sparse.size": str(good.size)}
        self.rejected(ADAPTER.member_pin, bad, CFG, set())
        bad = copy.copy(good); bad.size += 1
        self.rejected(ADAPTER.member_pin, bad, CFG, set())
        bad = tarfile.TarInfo("unselected-new-object.olean"); bad.size = 0
        self.rejected(ADAPTER.member_pin, bad, CFG, set())

    def synthetic_archive(self, path, change=None):
        # Small parser-only fixture; never the authentic tar or a theorem object.
        data = b"synthetic evidence\n"
        inventory = {"fixture.txt": {"bytes": len(data), "sha256": ADAPTER.sha(data)}}
        inv_raw = ADAPTER.dump(inventory)
        members = [("fixture.txt", data), ("SHA256SUMS.json", inv_raw)]
        if change == "missing":
            members = members[:1]
        elif change == "duplicate":
            members.append(members[0])
        elif change == "extra":
            members.append(("extra.txt", b"x"))
        elif change == "bad-content":
            members[0] = ("fixture.txt", b"x" * len(data))
        elif change == "traversal":
            members[0] = ("../fixture.txt", data)
        with tarfile.open(path, "w:gz") as handle:
            for name, raw in members:
                info = tarfile.TarInfo(name); info.size = len(raw)
                handle.addfile(info, io.BytesIO(raw))
        archive = Path(path).read_bytes()
        cfg = copy.deepcopy(CFG)
        cfg["blob"]["bytes"] = len(archive)
        cfg["blob"]["sha256"] = ADAPTER.sha(archive)
        cfg["inventory"] = inventory
        cfg["inventory_pin"] = {"bytes": len(inv_raw), "sha256": ADAPTER.sha(inv_raw)}
        cfg["selected_members"] = ["fixture.txt"]
        cfg["regular_members"] = 2; cfg["inventory_entries"] = 1
        cfg["total_member_bytes"] = len(data) + len(inv_raw)
        return cfg, {"fixture.txt": data, "SHA256SUMS.json": inv_raw}

    def test_archive_streaming_and_exact_inventory(self):
        with tempfile.TemporaryDirectory() as directory:
            archive = Path(directory) / "tiny.tar.gz"
            cfg, expected = self.synthetic_archive(archive)
            self.assertEqual(ADAPTER.read_archive(archive, cfg), expected)
            for change in ["missing", "duplicate", "extra", "bad-content", "traversal"]:
                with self.subTest(archive_mutation=change):
                    cfg, _ = self.synthetic_archive(archive, change)
                    self.rejected(ADAPTER.read_archive, archive, cfg)
            cfg, _ = self.synthetic_archive(archive)
            cfg["total_member_bytes"] += 1
            self.rejected(ADAPTER.read_archive, archive, cfg)
            cfg, _ = self.synthetic_archive(archive)
            cfg["blob"]["sha256"] = "0" * 64
            self.rejected(ADAPTER.read_archive, archive, cfg)

    def test_stage_rejects_extra_object_and_symlink(self):
        with tempfile.TemporaryDirectory() as directory:
            stage = Path(directory) / "full_high_original"; stage.mkdir()
            for name in ADAPTER.expected_stage_files(CFG):
                target = stage / name
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(b"")
            ADAPTER.check_stage_tree(stage, CFG)
            extra = stage / "unexpected.olean"; extra.write_bytes(b"not an object")
            self.rejected(ADAPTER.check_stage_tree, stage, CFG)
            extra.unlink()
            link = stage / "link"; link.symlink_to(Path(directory))
            self.rejected(ADAPTER.check_stage_tree, stage, CFG)
            link.unlink()
            missing = stage / ADAPTER.ARCHIVE_NAME; missing.unlink()
            self.rejected(ADAPTER.check_stage_tree, stage, CFG)

    def test_exclusive_contained_writes(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory); stage = base / "stage"; stage.mkdir()
            ADAPTER.write_new(stage, "selected/example.txt", b"exact")
            self.assertEqual((stage / "selected/example.txt").read_bytes(), b"exact")
            with self.assertRaises(FileExistsError):
                ADAPTER.write_new(stage, "selected/example.txt", b"changed")
            outside = base / "outside"; outside.mkdir()
            (stage / "linked").symlink_to(outside, target_is_directory=True)
            self.rejected(ADAPTER.write_new, stage, "linked/new.txt", b"escape")
            self.assertFalse((outside / "new.txt").exists())
            self.rejected(ADAPTER.write_new, stage, "../new.txt", b"escape")

    def test_original_semantics_positive(self):
        original_inputs = inputs(CFG)
        before = copy.deepcopy(original_inputs)
        matched = ADAPTER.check_semantics(
            TEXTS, runtime(CFG), original_inputs, CFG, UtilityStub())
        self.assertEqual(set(matched), set(CFG["dependencies"]))
        self.assertEqual(original_inputs, before)

    def test_original_record_byte_changes_rejected(self):
        for name in TEXTS:
            if not name.endswith(".json"):
                continue
            with self.subTest(original_record=name):
                bad = dict(TEXTS); bad[name] += b"\n"
                self.rejected(ADAPTER.original_record, bad, name, CFG)

    def test_genuine_target_only_nulls_and_no_replay(self):
        name = "acceptance-AZeroFullHighTrap.json"
        changes = [
            ("verification_scope", "CANONICAL_ACCEPTANCE"),
            ("canonical_accepted_module_key", "invented"),
            ("target_lake_trace", "invented"),
            ("same_object_preserved", False),
            ("accepted_dependency_rebuilds", 1),
            ("accepted_dependency_replays", 1),
            ("status", "failed"),
            ("run_id", "1"),
            ("attempt", "2"),
            ("source_commit", "0" * 40),
        ]
        for key, value in changes:
            with self.subTest(acceptance_field=key):
                cfg, data = copy.deepcopy(CFG), dict(TEXTS)
                record = json.loads(data[name]); record[key] = value
                replace_unit_record(data, cfg, name, record)
                self.rejected(ADAPTER.check_semantics, data, runtime(CFG),
                              inputs(CFG), cfg, UtilityStub())
                self.rejected(ADAPTER.check_config, cfg)

    def test_original_actions_and_limits_rejected_if_changed(self):
        changes = [
            ("status", "failed"), ("returncode", 1),
            ("command", ["different-command"]), ("cwd", "/different"),
            ("lean_path", "/different"), ("wall_seconds_limit", 1201),
            ("address_space_bytes", 8589934593), ("stack_bytes", 67108865),
            ("cpu_affinity", [1]), ("elapsed_seconds", 1201),
            ("log_sha256", "0" * 64), ("log_bytes", 9999),
        ]
        for stage in CFG["stages"]:
            name = stage["receipt"]
            for key, value in changes:
                with self.subTest(action=stage["kind"], field=key):
                    cfg, data = copy.deepcopy(CFG), dict(TEXTS)
                    record = json.loads(data[name]); record[key] = value
                    replace_unit_record(data, cfg, name, record)
                    self.rejected(ADAPTER.check_semantics, data, runtime(CFG),
                                  inputs(CFG), cfg, UtilityStub())
        cfg, data = copy.deepcopy(CFG), dict(TEXTS)
        cfg["stages"].append(copy.deepcopy(cfg["stages"][0]))
        self.rejected(ADAPTER.check_semantics, data, runtime(CFG),
                      inputs(CFG), cfg, UtilityStub())
        for stage in CFG["stages"]:
            data = dict(TEXTS); data[stage["log"]] += b"unrecorded output"
            self.rejected(ADAPTER.check_semantics, data, runtime(CFG),
                          inputs(CFG), CFG, UtilityStub())

    def test_original_dependency_intake_and_postcheck_mutations(self):
        name = "selected-dependency-intake.json"
        base = json.loads(TEXTS[name])
        changes = [
            ("status", "not-accepted"), ("toolchain_imports", ["Other"]),
            ("requested_roots", []), ("selected_modules", []),
            ("accepted_dependency_rebuilds", 1), ("accepted_dependency_replays", 1),
            ("replay_ledger_written", True),
        ]
        for key, value in changes:
            cfg, data = copy.deepcopy(CFG), dict(TEXTS)
            record = copy.deepcopy(base); record[key] = value
            replace_unit_record(data, cfg, name, record)
            self.rejected(ADAPTER.check_semantics, data, runtime(CFG),
                          inputs(CFG), cfg, UtilityStub())
        first = next(iter(CFG["dependencies"]))
        for field in ["source_recompiled", "object_replayed"]:
            cfg, data = copy.deepcopy(CFG), dict(TEXTS)
            record = copy.deepcopy(base); record["module_bindings"][first][field] = True
            replace_unit_record(data, cfg, name, record)
            self.rejected(ADAPTER.check_semantics, data, runtime(CFG),
                          inputs(CFG), cfg, UtilityStub())
        for kind in ["source", "object"]:
            cfg, data = copy.deepcopy(CFG), dict(TEXTS)
            record = copy.deepcopy(base)
            record["module_bindings"][first][kind]["sha256"] = "0" * 64
            replace_unit_record(data, cfg, name, record)
            self.rejected(ADAPTER.check_semantics, data, runtime(CFG),
                          inputs(CFG), cfg, UtilityStub())
        cfg, data = copy.deepcopy(CFG), dict(TEXTS)
        record = copy.deepcopy(base); record["module_bindings"]["Unexpected.Module"] = {}
        replace_unit_record(data, cfg, name, record)
        self.rejected(ADAPTER.check_semantics, data, runtime(CFG),
                      inputs(CFG), cfg, UtilityStub())
        cfg, data = copy.deepcopy(CFG), dict(TEXTS)
        record = json.loads(data["import-postcheck.json"])
        record["canonical_active_tree_changed"] = True
        replace_unit_record(data, cfg, "import-postcheck.json", record)
        self.rejected(ADAPTER.check_semantics, data, runtime(CFG),
                      inputs(CFG), cfg, UtilityStub())

    def test_original_runtime_axioms_and_provider_row(self):
        for name in ["runtime-identity.json", "official-checker-identity.json"]:
            cfg, data = copy.deepcopy(CFG), dict(TEXTS)
            record = json.loads(data[name]); record["unexpected_identity"] = "different"
            replace_unit_record(data, cfg, name, record)
            self.rejected(ADAPTER.check_semantics, data, runtime(CFG),
                          inputs(CFG), cfg, UtilityStub())
        class BadAxioms(UtilityStub):
            @staticmethod
            def audit_axioms(text, endpoints):
                return {name: ["sorryAx"] for name in endpoints}
        self.rejected(ADAPTER.check_semantics, TEXTS, runtime(CFG),
                      inputs(CFG), CFG, BadAxioms())
        for key in ["trace", "replay_key", "report_id"]:
            cfg = copy.deepcopy(CFG); cfg["original_provider_row"][key] = "invented"
            self.rejected(ADAPTER.check_semantics, TEXTS, runtime(CFG),
                          inputs(CFG), cfg, UtilityStub())
        cfg = copy.deepcopy(CFG)
        cfg["original_provider_row"]["acceptance_kind"] = "CANONICAL_ACCEPTANCE"
        self.rejected(ADAPTER.check_semantics, TEXTS, runtime(CFG),
                      inputs(CFG), cfg, UtilityStub())

    def test_binding_and_selected_stage_scope(self):
        binding = ADAPTER.native_binding(CFG)
        self.assertEqual(binding["source"], "sources/P196/Direct196Overflow/AZeroFullHighTrap.lean")
        self.assertEqual(binding["object"], "lib/P196/Direct196Overflow/AZeroFullHighTrap.olean")
        self.assertEqual(binding["acceptance_source"], "original_FullHighTrap_TARGET_ONLY_contract")
        self.assertEqual(binding["verification_scope"], "TARGET_ONLY")
        self.assertEqual(binding["original_actions"], 3)
        self.assertEqual(binding["original_full_type_assertions"], 1)
        self.assertIs(binding["new_compilation"], False)
        self.assertIs(binding["new_replay"], False)
        for key in CFG["preserved_nulls"]:
            self.assertIsNone(binding[key])
        self.assertEqual(binding["original_provider_row"], CFG["original_provider_row"])
        binding["original_provider_row"]["module"] = "test-only-mutation"
        self.assertEqual(CFG["original_provider_row"]["module"], ADAPTER.MODULE)
        selected = ADAPTER.expected_stage_files(CFG)
        self.assertEqual(len(selected), 22)
        self.assertFalse(any(name.startswith("payload/") for name in selected))
        self.assertFalse(any("AZeroGrowingLargeColumnFit" in name for name in selected))
        self.assertEqual(sum(name.endswith(".olean") for name in selected), 2)


if __name__ == "__main__":
    unittest.main()
