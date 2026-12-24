"""Check retained checkpoint metadata and payload identity without proof execution."""
from copy import deepcopy
import hashlib
import io
import json
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch
import zipfile

import audit_checkpoints as extra


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def encoded(value):
    return json.dumps(value, sort_keys=True).encode()


class ExtraCheckpointTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(dir="/dev/shm" if Path("/dev/shm").is_dir() else None)
        self.addCleanup(self.temp.cleanup)
        self.root, self.rows = Path(self.temp.name), []

    def packet(self, key):
        name = next(name for name in extra._SX_HANDLERS if key in name)
        return extra._SXPacket(self.root, name, self.rows, {})

    def write(self, packet, relative, raw):
        path = self.root / packet.prefix / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        return {"sha256": sha(raw), "bytes": len(raw)}

    def checked(self):
        packet, files, modules = self.packet("checked-five"), {}, []
        for i in range(5):
            source = f"P196/M{i}.lean.txt"
            pin = files[source] = self.write(packet, source, f"retained {i}".encode())
            evidence = []
            for stage in ("compile", "replay", "audit"):
                path = f"verification/m{i}-{stage}.json"
                files[path] = self.write(packet, path, encoded({"status": "HISTORICAL_PENDING"}))
                evidence.append({"path": path, "sha256": files[path]["sha256"]})
            modules.append({"module": f"P196.M{i}", "source": source, "original_compilation_source": source[:-4],
                "source_sha256": pin["sha256"], "source_bytes": pin["bytes"], "object_sha256": "a" * 64, "object_bytes": 10,
                "endpoint_axioms": {f"m{i}.e{j}": ["propext"] for j in range(3 if i == 4 else 4)}, "evidence": evidence,
                "status": "COMPILED_OFFICIAL_SAME_OBJECT_KERNEL_REPLAY_AND_IMPORTED_ENDPOINT_AUDIT_PASSED"})
        draft = "P196/Draft.lean.txt"
        files[draft] = self.write(packet, draft, b"draft remains pending")
        return packet, {"schema_version": 1, "status": "FIVE_CHECKED_MODULES_DEPENDENCY_BINDINGS_RESOLVED",
            "base_commit": "b" * 40, "files": files, "modules": modules, "checked_module_count": 5,
            "checked_public_endpoint_count": 19, "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "drafts": [{"module": "P196.Draft", "source": draft, "source_sha256": files[draft]["sha256"],
                        "included_in_checked_count": False}],
            "historical_actual_status": {"receipt": modules[0]["evidence"][0]["path"],
                                        "unchanged_receipt_sha256": modules[0]["evidence"][0]["sha256"]}}

    def recovery(self):
        packet, records = self.packet("lastgrowth-dependency"), []
        for i in range(7):
            prefix = "verification/lastgrowth-dependency-recovery/"
            source = prefix + f"sources/P196/M{i}.lean"
            pin = self.write(packet, source + ".txt", f"retained dependency {i}".encode())
            phases = []
            for label, code in (("compile", 0), ("replay", 0), ("failed-replay", 1)):
                path = prefix + f"m{i}-{label}.log"
                log = self.write(packet, path, f"historical exit {code}".encode())
                phases.append({"log": path, "log_sha256": log["sha256"], "exit_code": code,
                               "object_sha256_before": "a" * 64, "object_sha256_after": "a" * 64})
            records.append({"module": f"P196.M{i}", "source": source, "source_sha256": pin["sha256"],
                "source_matches_base": True, "object_sha256": "a" * 64, "object_bytes": 9,
                "status": "RECONSTRUCTED_ACCEPTED_SOURCE_COMPILED_AND_REPLAYED",
                "compile": phases[0], "replay": phases[1], "replay_attempts": [phases[2]]})
        return packet, {"base_commit": "b" * 40, "records": records,
                        "order": [r["module"] for r in records], "requested_roots": ["P196.M0"]}

    def factorization(self):
        packet, source, obj = self.packet("factorization/manifest"), b"frozen source", b"frozen object"
        endpoints = {f"P196.endpoint{i}": ["propext"] for i in range(3)}
        audit = "\n".join("#print axioms " + name for name in endpoints).encode()
        self.write(packet, "factorization/NineFactorizationImportedAudit.lean.txt", audit)
        value = {"status": "STRICT_COMPILE_SAME_OBJECT_OFFICIAL_REPLAY_IMPORTED_AUDIT_PASSED",
            "source_sha256": sha(source), "object_sha256": sha(obj), "audit_source_sha256": sha(audit),
            "endpoints": endpoints, "dependencies": {"Base": {"source": "a" * 64, "object": "b" * 64}},
            "failed_attempts": ["factorization/failed.json"]}
        self.write(packet, value["failed_attempts"][0], encoded({"exit_code": 1}))
        for stage in ("strict", "replay", "imported_audit"):
            log, snapshot = f"factorization/{stage}.log", f"factorization/{stage}-source.lean.txt"
            self.write(packet, snapshot, source)
            self.write(packet, log, "\n".join(f"'{name}' depends on axioms: [propext]" for name in endpoints).encode())
            value[stage] = {"exit_code": 0, "source_sha256": sha(source), "source_snapshot": snapshot,
                "object_before": None if stage == "strict" else sha(obj), "object_after": sha(obj), "same_object": True, "log": log}
            self.write(packet, log[:-4] + ".json", encoded(value[stage]))
        buffer = io.BytesIO()
        with zipfile.ZipFile(buffer, "w") as zipped:
            zipped.writestr("retained/Module.olean", obj)
        value["object_archive"] = dict(self.write(packet, "factorization/verified-object.zip", buffer.getvalue()),
                                       path="factorization/verified-object.zip")
        return packet, value

    def candidate(self):
        packet, modules = self.packet("frozen-activation"), {}
        for i in range(8):
            module, relative = f"P196.Actual196NongrowthAdjacency.M{i}", f"sources/M{i}.lean.txt"
            pin = self.write(packet, relative, f"retained candidate {i}".encode())
            modules[module] = {"source_path": "lean/" + module.replace(".", "/") + ".lean",
                "snapshot": packet.prefix + "/" + relative, "source_sha256": pin["sha256"], "object_sha256": "a" * 64}
        endpoints = [f"candidate.e{i}" for i in range(37)]
        project = {"modules": list(modules), "roots": list(modules)[:4], "endpoints": endpoints,
                   "endpoint_modules": {name: list(modules)[i % 8] for i, name in enumerate(endpoints)}}
        raw = encoded({"Actual196NongrowthAdjacency": project})
        self.write(packet, "integration/Actual196NongrowthAdjacency.json", raw)
        return packet, {"status": "FROZEN_STANDALONE_ACCEPTED_SOURCE_REGISTRY_CANDIDATE",
            "canonical_changed_source_gate": "pending", "source_checkpoint_commit": "b" * 40,
            "registry_target": "lean/registry.d/Actual196NongrowthAdjacency.json", "registry_sha256": sha(raw),
            "modules": modules, "module_count": 8, "endpoint_count": 37, "pending_outside_candidate": ["Other replay"]}

    def test_checkpoint_root_anchor_preserves_original_pending_receipt(self):
        packet, value = self.checked()
        extra._sx_checked_five(packet, value)
        source = value["modules"][0]["source"]
        path = self.root / packet.prefix / source
        original = path.read_bytes()
        path.unlink()
        self.write(packet, "verification/" + source, original)
        with self.assertRaises(ValueError):
            extra._sx_checked_five(packet, value)

    def test_recovery_keeps_failed_attempt_and_requires_retained_source(self):
        packet, value = self.recovery()
        extra._sx_dependency_recovery(packet, value)
        self.assertEqual(value["records"][0]["replay_attempts"][0]["exit_code"], 1)
        (self.root / packet.prefix / (value["records"][0]["source"] + ".txt")).unlink()
        with self.assertRaises(ValueError):
            extra._sx_dependency_recovery(packet, value)

    def test_recovery_rejects_changed_final_object_and_incomplete_order(self):
        packet, value = self.recovery()
        value["records"][0]["replay"]["object_sha256_after"] = "c" * 64
        with self.assertRaises(ValueError):
            extra._sx_dependency_recovery(packet, value)
        packet, value = self.recovery()
        value["records"].pop()
        value["order"].pop()
        with self.assertRaises(ValueError):
            extra._sx_dependency_recovery(packet, value)

    def test_factorization_binds_companion_receipt(self):
        packet, value = self.factorization()
        extra._sx_factorization(packet, value)
        self.write(packet, "factorization/replay.json", encoded({"exit_code": 0}))
        with self.assertRaises(ValueError):
            extra._sx_factorization(packet, value)

    def test_factorization_rejects_repacked_wrong_object(self):
        packet, value = self.factorization()
        buffer = io.BytesIO()
        with zipfile.ZipFile(buffer, "w") as archive:
            archive.writestr("retained/Module.olean", b"different object")
        value["object_archive"].update(self.write(packet, value["object_archive"]["path"], buffer.getvalue()))
        with self.assertRaises(ValueError):
            extra._sx_factorization(packet, value)

    def test_candidate_uses_frozen_registry_without_activating_source(self):
        packet, value = self.candidate()
        original = deepcopy(value)
        extra._sx_frozen_candidate(packet, value)
        self.assertEqual(value, original)
        self.assertFalse((self.root / "lean").exists())
        self.write(packet, "sources/M0.lean.txt", b"modified")
        with self.assertRaises(ValueError):
            extra._sx_frozen_candidate(packet, value)

    def test_archive_rejects_duplicate_member_before_payload_resolution(self):
        packet = self.packet("serotine23")
        value = {"schema": "p196-local-rup-checkpoint-v1", "status": "PARTIAL_CHECKPOINT", "selection": [19720, 19847]}
        raw = encoded(value)
        self.write(packet, "MANIFEST.json", raw)
        buffer = io.BytesIO()
        with tarfile.open(fileobj=buffer, mode="w:gz") as archive:
            for _ in range(2):
                info = tarfile.TarInfo("MANIFEST.json")
                info.size = len(raw)
                archive.addfile(info, io.BytesIO(raw))
        self.write(packet, "checkpoint.tar.gz", buffer.getvalue())
        with self.assertRaisesRegex(ValueError, "duplicate"):
            extra._sx_native_rup_archive(packet, value)

    def test_dispatch_pins_bytes_and_reports_malformed_nested_rows(self):
        packet, value = self.candidate()
        relative = packet.name[len(packet.prefix) + 1:]
        raw = encoded(value)
        self.write(packet, relative, raw)
        blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        with patch.dict(extra._SX_MANIFEST_BLOBS, {packet.name: blob}):
            report = extra.inspect_serotine_extra(packet.name, value, {}, self.rows, root=self.root)
            self.assertEqual(report["status"], "inspected-archive-metadata")
            self.assertFalse(report["canonical_acceptance_claimed"])
            self.assertEqual(report["path"], packet.name)
            self.write(packet, relative, raw + b"\n")
            report = extra.inspect_serotine_extra(packet.name, value, {}, self.rows, root=self.root)
            self.assertEqual(report["status"], "needs-schema-review")
        value["modules"][next(iter(value["modules"]))] = None
        raw = encoded(value)
        self.write(packet, relative, raw)
        blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        with patch.dict(extra._SX_MANIFEST_BLOBS, {packet.name: blob}):
            report = extra.inspect_serotine_extra(packet.name, value, {}, self.rows, root=self.root)
            self.assertEqual(report["status"], "needs-schema-review")


if __name__ == "__main__":
    unittest.main()
