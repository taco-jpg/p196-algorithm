"""Exercise checkpoint source-identity validation without running research."""

import hashlib
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
import zipfile
from unittest.mock import patch

import audit_checkpoints


class NamedSourceManifestTests(unittest.TestCase):
    def test_isolated_archive_manifest_uses_pinned_members_and_dependency(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            current = root / "reports/research/W20ScalarT240PhaseMass"
            current.mkdir(parents=True)
            historical = root / "research/checkpoints/4363-w20-t240/receipts"
            historical.mkdir(parents=True)
            members = {"PhaseMass.lean": b"-- original fixture\n", "PhaseMass.olean": b"fixture object",
                       "phase-mass-verification.json": b'{"status":"fixture"}\n',
                       "phase-mass-export.json": b"[[1]]\n", "phase-mass-compile.log": b"fixture compile\n",
                       "phase-mass-official_replay.log": b"", "verify_phase_mass.py": b"# fixture\n"}
            dependency = io.BytesIO()
            with zipfile.ZipFile(dependency, "w") as archive:
                archive.writestr("dependency.txt", b"fixture dependency")
            dependency_bytes = dependency.getvalue()
            (historical / "mass-verified-closure.zip").write_bytes(dependency_bytes)
            manifest = {key: hashlib.sha256(value).hexdigest() for key, value in members.items()}
            manifest["base_closure_archive_sha256"] = hashlib.sha256(dependency_bytes).hexdigest()
            original_manifest = json.dumps(manifest).encode()
            with zipfile.ZipFile(historical / "phase-mass-verified.zip", "w") as archive:
                for key, value in members.items():
                    archive.writestr(key, value)
                archive.writestr("phase-mass-manifest.json", original_manifest)
            subprocess.run(["git", "add", "research"], cwd=root, check=True)
            subprocess.run(["git", "-c", "user.name=Checkpoint fixture", "-c", "user.email=fixture@example.invalid",
                            "commit", "-qm", "Retain isolated archive fixture"], cwd=root, check=True)
            commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root).decode().strip()
            (current / "source-review.json").write_text(json.dumps({"original_commit": commit}))
            (current / "isolated-manifest.json").write_bytes(original_manifest)
            for old, new in {"PhaseMass.lean": "OriginalPhaseMass.lean.txt",
                             "phase-mass-verification.json": "isolated-verification.json",
                             "phase-mass-export.json": "phase-mass-export.json"}.items():
                (current / new).write_bytes(members[old])
            with patch.object(audit_checkpoints, "ROOT", root), patch.object(audit_checkpoints, "DATA", root / "docs/audit"):
                valid = audit_checkpoints.run()
                self.assertEqual(valid["failure_count"], 0)
                self.assertEqual(valid["status_counts"]["verified-historical-archive"], 8)
                self.assertEqual(valid["file_record_count"], 12)
                manifest["PhaseMass.olean"] = "0" * 64
                (current / "isolated-manifest.json").write_text(json.dumps(manifest))
                tampered = audit_checkpoints.run()
                self.assertEqual(tampered["failure_count"], 2)
                (current / "isolated-manifest.json").write_bytes(original_manifest)
                (current / "source-review.json").write_text(json.dumps({"original_commit": "0" * 40}))
                missing = audit_checkpoints.run()
                self.assertEqual(missing["failure_count"], 9)

    def test_joint_certificate_and_historical_draft_schemas(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q", str(root)], check=True)

            def retained(path, data):
                target = root / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
                return hashlib.sha256(data).hexdigest()

            def manifest(path, value):
                retained(path, json.dumps(value).encode())

            certificate_path = "lean/P196/W20ScalarT240/Row239JointCertificate.lean"
            certificate_digest = retained(certificate_path, b"-- retained certificate\n")
            input_digest = retained("reports/research/W20Joint44/input-row239.json", b'{"cells": []}\n')
            manifest("reports/research/W20Joint44/source_manifest.json", {
                "source_files": {certificate_path: {"bytes": 24, "sha256": certificate_digest}}})
            manifest("reports/research/W20Joint44/precompile-manifest.json", {
                "source": "/historical/P196/W20ScalarT240/Row239JointCertificate.lean",
                "source_sha256": certificate_digest, "input_sha256": input_digest})
            core = retained("research/checkpoints/494839-w20-reset-reuse/Core.lean.txt", b"-- core\n")
            phase = retained("research/checkpoints/494839-w20-reset-reuse/PhaseCharge.lean.txt", b"-- reuse\n")
            old = retained("research/checkpoints/494839-w20-charge/PhaseCharge.lean.txt", b"-- original\n")
            manifest("research/checkpoints/494839-w20-reset-reuse/manifest.json", {
                "P196/EvenPeriodAffineReset/Core.lean": core,
                "P196/W20ScalarT240/PhaseCharge.lean": phase,
                "PhaseCharge.original.lean": old, "status": "historically uncompiled",
                "preserved": {"statements": True}})
            support = retained("research/checkpoints/494839-w20-support/ChargeSupport.lean.txt", b"-- support\n")
            paths = retained("research/checkpoints/494839-w20-support/Paths.lean.txt", b"-- paths\n")
            retained("lean/P196/W20ScalarT240/PhaseCharge.lean", b"-- current registered source\n")
            manifest("research/checkpoints/494839-w20-support/manifest.json", {
                "source_sha256": support, "paths_source_sha256": paths,
                "phase_charge_source": "lean/P196/W20ScalarT240/PhaseCharge.lean",
                "status": "source_draft_compilation_pending"})

            with patch.object(audit_checkpoints, "ROOT", root), patch.object(audit_checkpoints, "DATA", root / "docs/audit"):
                valid = audit_checkpoints.run()
                self.assertEqual(valid["failure_count"], 0)
                self.assertEqual(valid["manifest_count"], 4)
                self.assertEqual(valid["file_record_count"], 9)
                retained("reports/research/W20Joint44/input-row239.json", b'{"cells": [1]}\n')
                changed = audit_checkpoints.run()
                self.assertEqual(changed["failure_count"], 1)
                self.assertEqual(next(r for r in changed["records"] if r["role"] == "frozen-input")["status"], "digest-mismatch")
                (root / "research/checkpoints/494839-w20-charge/PhaseCharge.lean.txt").unlink()
                missing = audit_checkpoints.run()
                self.assertEqual(missing["failure_count"], 2)

    def test_changed_source_preserves_exact_verified_git_snapshot(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            source = root / "lean/P196/Example.lean"
            source.parent.mkdir(parents=True)
            original = b"theorem example : True := True.intro\n"
            source.write_bytes(original)
            subprocess.run(["git", "add", "lean/P196/Example.lean"], cwd=root, check=True)
            subprocess.run(["git", "-c", "user.name=Checkpoint fixture", "-c", "user.email=fixture@example.invalid",
                            "commit", "-qm", "Retain source snapshot"], cwd=root, check=True)
            commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root).decode().strip()
            manifest = root / "reports/research/Example/source_manifest.json"
            manifest.parent.mkdir(parents=True)
            record = {"verified_source_commit": commit, "sources": {"Example": {
                "path": "lean/P196/Example.lean", "bytes": len(original),
                "sha256": hashlib.sha256(original).hexdigest()}}}
            manifest.write_text(json.dumps(record))
            source.write_bytes(original + b"-- Later helper alias documentation.\n")
            with patch.object(audit_checkpoints, "ROOT", root), patch.object(audit_checkpoints, "DATA", root / "docs/audit"):
                checked = audit_checkpoints.run()
                self.assertEqual(checked["failure_count"], 0)
                row = checked["records"][0]
                self.assertEqual(row["status"], "verified-historical-git")
                self.assertEqual(row["snapshot_sha256"], hashlib.sha256(original).hexdigest())
                self.assertNotEqual(row["actual_sha256"], row["snapshot_sha256"])
                record["verified_source_commit"] = "0" * 40
                manifest.write_text(json.dumps(record))
                unavailable = audit_checkpoints.run()
                self.assertEqual(unavailable["failure_count"], 1)
                self.assertEqual(unavailable["records"][0]["status"], "digest-mismatch")

    def test_named_sources_bind_path_bytes_and_digest(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            source = root / "lean/P196/Example.lean"
            source.parent.mkdir(parents=True)
            source.write_bytes(b"theorem example : True := True.intro\n")
            manifest = root / "reports/research/Example/source_manifest.json"
            manifest.parent.mkdir(parents=True)
            manifest.write_text(json.dumps({"sources": {"Example": {
                "path": "lean/P196/Example.lean",
                "bytes": source.stat().st_size,
                "sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
            }}}))
            with patch.object(audit_checkpoints, "ROOT", root), patch.object(audit_checkpoints, "DATA", root / "docs/audit"):
                valid = audit_checkpoints.run()
                self.assertEqual(valid["failure_count"], 0)
                self.assertEqual(valid["file_record_count"], 1)
                self.assertEqual(valid["records"][0]["status"], "verified")
                source.write_bytes(b"changed source\n")
                changed = audit_checkpoints.run()
                self.assertEqual(changed["failure_count"], 1)
                self.assertEqual(changed["records"][0]["status"], "digest-mismatch")
                source.unlink()
                missing = audit_checkpoints.run()
                self.assertEqual(missing["failure_count"], 1)
                self.assertEqual(missing["records"][0]["status"], "missing")


if __name__ == "__main__":
    unittest.main()
