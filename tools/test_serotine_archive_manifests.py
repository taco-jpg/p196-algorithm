"""Focused insertion tests for the immutable Serotine archive adapters."""
import base64
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import audit_checkpoints


class SerotineArchiveSchemaTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="p196-serotine-audit-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        subprocess.run(["git", "init", "-q", str(self.root)], check=True)
        self.neutral = "research/checkpoints/serotine10-000-adjacent-20261224"
        self.finite = "research/checkpoints/serotine5-stationary-core/finite"
        self.directional = "research/checkpoints/serotine5-stationary-core/directional"
        self.consumer = "research/checkpoints/serotine5-stationary-core/finite-consumer"
        self.pins = {}
        for key, value in (("ROOT", self.root), ("DATA", self.root / "docs/audit"),
                           ("SEROTINE_ARCHIVE_MANIFEST_BLOBS", self.pins)):
            p = patch.object(audit_checkpoints, key, value)
            p.start()
            self.addCleanup(p.stop)
        self.neutral_fixture()
        self.finite_fixture()
        self.consumer_fixture()

    @staticmethod
    def digest(raw):
        return hashlib.sha256(raw).hexdigest()

    @staticmethod
    def blob(raw):
        return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

    def put(self, path, raw):
        full = self.root / path
        full.parent.mkdir(parents=True, exist_ok=True)
        full.write_bytes(raw)
        return {"blob": self.blob(raw), "characters": len(raw.decode()), "exact_readback": True}

    def put_json(self, path, value):
        return self.put(path, (json.dumps(value, indent=2) + "\n").encode())

    def pin(self, path, value):
        row = self.put_json(path, value)
        self.pins[path] = row["blob"]

    def neutral_fixture(self):
        f = self.neutral
        modules = {}
        audit_source = b"-- frozen audit source\n"
        self.put(f + "/NineImportedAudit.lean.txt", audit_source)
        inventory = []
        receipts = {"NineRuns": ("nine-runs-build-04.json", "nine-runs-official-replay-02.json"),
                    "NineRunProfiles": ("nine-run-profiles-build-01.json", "nine-run-profiles-official-replay.json")}
        for label, (build, replay) in receipts.items():
            source = ("-- archived " + label + "\n").encode()
            self.put(f + "/sources/" + label + ".lean.txt", source)
            source_hash, object_hash = self.digest(source), self.digest((label + " opaque object").encode())
            endpoint = "P196.Fixture." + label
            modules[label] = {"source_path": "lean/P196/Actual196NongrowthAdjacency/" + label + ".lean",
                              "source_sha256": source_hash, "object_sha256": object_hash,
                              "endpoints": [endpoint], "build_receipt": build, "official_replay_receipt": replay}
            inventory.append({"name": endpoint, "axioms": []})
            for filename, extra in ((build, {"object_sha256": object_hash}),
                                     (replay, {"object_sha256_before": object_hash, "object_sha256_after": object_hash})):
                log = filename.removesuffix(".json") + ".log"
                self.put_json(f + "/" + filename, {"source_sha256": source_hash, "exit_code": 0,
                              "log": "/original/workspace/" + log, **extra})
                self.put(f + "/" + log, b"")
        self.put_json(f + "/nine-imported-audit.json", {
            "inventory_count": 2, "inventories": inventory,
            "sources": {k: v["source_sha256"] for k, v in modules.items()},
            "objects": {k: v["object_sha256"] for k, v in modules.items()},
            "audit_source_sha256": self.digest(audit_source)})
        self.put(f + "/nine-imported-audit.log", b"")
        failed = ["nine-runs-build-01.json", "nine-runs-build-02.json", "nine-runs-build-03.json", "nine-runs-official-replay.json"]
        for filename in failed:
            self.put_json(f + "/" + filename, {"exit_code": 1})
            self.put(f + "/" + filename.replace(".json", ".log"), b"original failure\n")
        self.put_json(f + "/neutral_run_flanks.json", {})
        self.pin(f + "/neutral_run_manifest.json", {"modules": modules,
                 "imported_audit": "nine-imported-audit.json", "failed_attempts_preserved": failed,
                 "computed_data": "neutral_run_flanks.json"})

    def archive_payload(self, directory, source_name, audit_name, prefix, receipt_name, encoded_name, metadata_name):
        source = ("-- frozen é " + source_name + "\n").encode()
        object_bytes = (source_name + " opaque retained object").encode()
        packed = gzip.compress(object_bytes, mtime=0)
        payloads = {source_name: source, audit_name: b"-- original audit\n",
                    encoded_name: base64.b64encode(packed) + b"\n"}
        stages = []
        for stage in ("compile", "replay", "audit"):
            outputs = {"stdout": b"original output\n" if stage != "replay" else b"", "stderr": b""}
            stages.append({"name": stage, "command": ["original-command"], "exit_code": 0,
                           **{key: {"bytes": len(raw), "sha256": self.digest(raw)} for key, raw in outputs.items()}})
            for stream, raw in outputs.items():
                payloads[prefix + stage + "." + stream + ".log"] = raw
        receipt = {"source": {"bytes": len(source), "sha256": self.digest(source)},
                   "object": {"bytes": len(object_bytes), "sha256": self.digest(object_bytes)}, "stages": stages}
        payloads[receipt_name] = (json.dumps(receipt) + "\n").encode()
        payloads[metadata_name] = (json.dumps({"encoding": "base64 of gzip(mtime=0)",
            "object_bytes": len(object_bytes), "object_sha256": self.digest(object_bytes),
            "gzip_bytes": len(packed), "gzip_sha256": self.digest(packed)}) + "\n").encode()
        rows = {}
        for original, raw in payloads.items():
            retained = original + ".txt" if original.endswith(".lean") else original
            if directory == self.finite and original == "DeletionRankFinite.olean.gz.b64":
                retained = "reconstructed-object.olean.gz.b64"
            rows[original] = self.put(directory + "/" + retained, raw)
        return rows, receipt

    def finite_fixture(self):
        restoration, receipt = self.archive_payload(self.finite, "P196/DeletionRankFinite.lean", "Audit.lean", "",
            "reconstruction-receipt.json", "DeletionRankFinite.olean.gz.b64", "object-encoding.json")
        source = restoration.pop("P196/DeletionRankFinite.lean")
        restoration["reconstruct.py"] = self.put(self.finite + "/reconstruct.py", b"# original restoration program\n")
        observation = self.put_json(self.finite + "/original-observations.json", {"historical": True})
        directional, _ = self.archive_payload(self.directional, "P196/DeletionRankFiniteDirectional.lean", "AuditDirectional.lean",
            "directional-", "directional-receipt.json", "DeletionRankFiniteDirectional.olean.gz.b64", "directional-object-encoding.json")
        self.pin(self.finite + "/publication-manifest.json", {
            "schema": "p196-finite-rank-publication-manifest-1", "repository": "taco-jpg/p196-algorithm",
            "original_source_blob": source["blob"], "original_observation_blob": observation["blob"],
            "restoration_files": restoration, "new_directional_files": directional})

    def consumer_fixture(self):
        rows, receipt = self.archive_payload(self.consumer, "P196/FiniteRankCertificateFinite.lean", "AuditFiniteConsumer.lean",
            "consumer-", "consumer-receipt.json", "FiniteRankCertificateFinite.olean.gz.b64", "consumer-object-encoding.json")
        imports = [{"module": module, "source_sha256": "a" * 64, "object_sha256": "b" * 64,
                    "reused_without_build_or_replay": True} for module in
                   ("P196.FiniteRankCertificate", "P196.DeletionRankFiniteDirectional")]
        imports[1]["publication_manifest_blob"] = self.pins[self.finite + "/publication-manifest.json"]
        self.pin(self.consumer + "/publication-manifest.json", {
            "schema": "p196-finite-rank-consumer-publication-1", "files": rows,
            "source_sha256": receipt["source"]["sha256"], "object_sha256": receipt["object"]["sha256"], "imports": imports})

    def test_supported_archives_check_bytes_without_acceptance_claims(self):
        result = audit_checkpoints.run()
        self.assertEqual(result["failure_count"], 0)
        self.assertEqual(len(result["manifests"]), 3)
        self.assertTrue(all(row["compiler_acceptance_claimed"] is False for row in result["manifests"]))
        self.assertFalse(list(self.root.rglob("*.lean")))

    def test_missing_declared_empty_log_fails(self):
        (self.root / self.finite / "compile.stderr.log").unlink()
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_old_active_lean_path_does_not_replace_required_text_snapshot(self):
        path = self.root / self.consumer / "AuditFiniteConsumer.lean.txt"
        path.rename(path.with_suffix(""))
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_changed_retained_sources_fail(self):
        for relative in (self.neutral + "/sources/NineRuns.lean.txt", self.consumer + "/P196/FiniteRankCertificateFinite.lean.txt"):
            with self.subTest(path=relative):
                path = self.root / relative
                original = path.read_bytes()
                try:
                    path.write_bytes(original + b"changed\n")
                    self.assertGreater(audit_checkpoints.run()["failure_count"], 0)
                finally:
                    path.write_bytes(original)

    def test_generic_compatibility_map_cannot_bypass_original_manifest_identity(self):
        path = self.root / self.finite / "publication-manifest.json"
        value = json.loads(path.read_text())
        value["files"] = {}
        path.write_text(json.dumps(value))
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_utf8_characters_are_checked_separately_from_bytes(self):
        path = self.finite + "/publication-manifest.json"
        value = json.loads((self.root / path).read_text())
        value["new_directional_files"]["P196/DeletionRankFiniteDirectional.lean"]["characters"] += 1
        self.pin(path, value)
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_endpoint_correspondence_tampering_fails(self):
        path = self.root / self.neutral / "nine-imported-audit.json"
        value = json.loads(path.read_text())
        value["inventories"][0]["name"] = "P196.Unlisted.endpoint"
        path.write_text(json.dumps(value))
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_encoded_object_correspondence_tampering_fails(self):
        path = self.root / self.consumer / "FiniteRankCertificateFinite.olean.gz.b64"
        path.write_bytes(base64.b64encode(gzip.compress(b"different object", mtime=0)) + b"\n")
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)
