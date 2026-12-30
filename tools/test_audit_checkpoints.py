"""Exercise checkpoint source-identity validation without running research."""

import base64
import gzip
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tempfile
import tarfile
import unittest
import zipfile
from unittest.mock import patch

import audit_checkpoints


class NamedSourceManifestTests(unittest.TestCase):
    def test_additive_file_map_does_not_replace_named_packet_contract(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            source = root / "lean/P196/Example.lean"
            source.parent.mkdir(parents=True)
            raw = b"-- retained identity fixture\n"
            source.write_bytes(raw)
            manifest = root / "reports/research/Example/source_manifest.json"
            manifest.parent.mkdir(parents=True)
            mapping = {"lean/P196/Example.lean": {
                "sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw)}}
            with patch.object(audit_checkpoints, "ROOT", root), patch.object(audit_checkpoints, "DATA", root / "docs/audit"):
                manifest.write_text(json.dumps({"files": mapping}))
                self.assertEqual(audit_checkpoints.run()["failure_count"], 0)
                for schema in sorted(audit_checkpoints.STRICT_PACKET_SCHEMAS):
                    with self.subTest(schema=schema):
                        manifest.write_text(json.dumps({"schema": schema, "files": mapping}))
                        result = audit_checkpoints.run()
                        self.assertGreater(result["failure_count"], 0)
                        self.assertTrue(any(row["role"] == "additive-compatibility-map"
                                            for row in result["records"]))
                        manifest.write_text(json.dumps({"schema": schema, "files": {}}))
                        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_query_manifests_preserve_failed_and_current_source_boundaries(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            prefix = "reports/research/Actual196TwentyOneQueryAssignments/"
            def put(path, data):
                p = root / path
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_bytes(data)
                return {"source_sha256": hashlib.sha256(data).hexdigest(),
                        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}
            def write(name, data):
                put(prefix + name, json.dumps(data).encode())
            project = "Actual196TwentyOneQueryAssignments"
            parent = "P196.FoldedDFAMonitor.TwentyOneStateLowerBound."
            entries = []
            for module, endpoint in [(parent + "QueryDistinctness", "distinct"), (parent + "QueryAssignments", "assign")]:
                path = "lean/" + module.replace(".", "/") + ".lean"
                entries.append({"module": module, "path": path, "endpoints": [endpoint],
                                **put(path, (module + " current\n").encode())})
            old = json.loads(json.dumps(entries))
            old[1].update(put(prefix + "source_history/QueryAssignments_a538_oom.lean.txt", b"-- failed old proof\n"))
            before = put(prefix + "source_history/QueryAssignments_before_namespace_fix.lean.txt", b"-- before namespace repair\n")
            dependency = {"module": "P196.Dependency", **put("lean/P196/Dependency.lean", b"-- pinned\n")}
            pins = {dependency["module"]: dependency["source_sha256"]}
            endpoints = {e["endpoints"][0]: e["module"] for e in entries}
            registry_path = "lean/registry.d/" + project + ".json"
            reg = put(registry_path, json.dumps({project: {"modules": [e["module"] for e in entries],
                      "endpoints": list(endpoints), "endpoint_modules": endpoints}}).encode())
            repair = {"failed_run": 123, "before_sha256": old[1]["source_sha256"],
                      "after_sha256": entries[1]["source_sha256"], "statement_change": False}
            publication = {"schema": "p196-labelled21-query-assignments-publication-v1", "project": project,
                           "source_count": 2, "audited_endpoint_count": 2, "modules": entries,
                           "canonical_dependencies": [dependency], "registry_path": registry_path,
                           "registry_sha256": reg["source_sha256"], "proof_repair": repair}
            intake = {"schema": "p196-labelled21-query-source-manifest-v1", "modules": entries,
                      "direct_dependency_source_pin": pins, "proof_repair": repair}
            old_publication = {k: v for k, v in publication.items() if k != "proof_repair"}
            old_publication["modules"] = old
            old_intake = {k: v for k, v in intake.items() if k != "proof_repair"}
            old_intake["modules"] = old
            failure = {"run_id": 123, "failure_module": entries[1]["module"], "full_gate": "FAIL", "main_published": False}
            write("publication_manifest.json", publication)
            write("source_manifest.json", intake)
            write("source_history/attempt_0001_publication_manifest.json", old_publication)
            write("source_history/attempt_0001_source_manifest.json", old_intake)
            write("source_history/attempt_0001_failure.json", failure)
            write("source_recovery.json", {"sources": [{"module": e["module"], "sha256": e["source_sha256"],
                  "git_blob": e["git_blob"]} for e in old], "namespace_repair": {
                  "old_sha256": before["source_sha256"], "new_sha256": old[1]["source_sha256"]}})
            gate = {"status": "passed", "source_commit": "0" * 40,
                    "phases": {p: {"status": "passed"} for p in ("rules", "build", "kernel_replay", "axioms")},
                    "source_modules_sha256": {e["module"]: e["source_sha256"] for e in entries + [dependency]},
                    "endpoint_audits": {project: {"requested": list(endpoints),
                        "observed_axioms": {e: [] for e in endpoints}}}}
            write("verification.json", gate)
            with patch.object(audit_checkpoints, "ROOT", root), patch.object(audit_checkpoints, "DATA", root / "docs/audit"):
                result = audit_checkpoints.run()
                self.assertEqual(result["failure_count"], 0)
                self.assertEqual(result["manifest_count"], 4)
                self.assertEqual(sum(r["role"] == "retained-failed-source" for r in result["records"]), 2)
                for filename, packet in [
                        ("publication_manifest.json", publication), ("source_manifest.json", intake),
                        ("source_history/attempt_0001_publication_manifest.json", old_publication),
                        ("source_history/attempt_0001_source_manifest.json", old_intake)]:
                    packet["files"] = {entries[0]["path"]: {
                        "sha256": entries[0]["source_sha256"],
                        "bytes": (root / entries[0]["path"]).stat().st_size}}
                    write(filename, packet)
                wrapped = audit_checkpoints.run()
                self.assertEqual(wrapped["failure_count"], 0)
                self.assertEqual(sum(row["role"] == "additive-compatibility-map"
                                     for row in wrapped["records"]), 4)
                failure["full_gate"] = "PASS"
                write("source_history/attempt_0001_failure.json", failure)
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)
                failure["full_gate"] = "FAIL"
                write("source_history/attempt_0001_failure.json", failure)
                put(prefix + "source_history/QueryAssignments_a538_oom.lean.txt", b"-- altered historical proof\n")
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)
                put(prefix + "source_history/QueryAssignments_a538_oom.lean.txt", b"-- failed old proof\n")
                gate["endpoint_audits"][project]["observed_axioms"].pop("assign")
                write("verification.json", gate)
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_positive_sample_packet_keeps_current_and_failed_source_identities_distinct(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            folder = root / "reports/research/Actual196PositiveSampleProvenance"
            folder.mkdir(parents=True)
            def put(path, data):
                target = root / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
                return {"source_sha256": hashlib.sha256(data).hexdigest(),
                        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
                        "bytes": len(data)}
            def document(path, value):
                put(path, json.dumps(value).encode())
            name = "P196.FoldedDFAMonitor.ActualPositiveSamples.Soundness"
            dep = "P196.Dependency"
            source_path = "lean/" + name.replace(".", "/") + ".lean"
            current = put(source_path, b"-- current corrected source\n")
            original = put("reports/research/Actual196PositiveSampleProvenance/attempts/run51569160592/Soundness.original.txt",
                           b"-- preserved failed source\n")
            dependency = put("lean/P196/Dependency.lean", b"-- exact dependency\n")
            generator = put("reports/research/Actual196PositiveSampleProvenance/recovery/build_checkpoint_sources.py",
                            b"# retained original generator\n")
            endpoint = "actual_acceptance"
            project = "Actual196PositiveSampleProvenance"
            registry_path = "lean/registry.d/" + project + ".json"
            registry = put(registry_path, json.dumps({project: {
                "modules": [name], "endpoints": [endpoint], "endpoint_modules": {endpoint: name}}}).encode())
            entry = {"module": name, "path": source_path, **current,
                     "imports": [dep], "printed_endpoints": [endpoint]}
            pin = {"module": dep, "path": "lean/P196/Dependency.lean", **dependency, "verified_at_commit": "1" * 40}
            publication = {
                "schema": "p196-canonical-positive-sample-provenance-publication-v1",
                "project": project, "source_count": 1, "audited_endpoint_count": 1,
                "canonical_dependency_count": 1, "canonical_base": "1" * 40,
                "modules": [entry], "canonical_dependencies": [pin], "registry_path": registry_path,
                "registry_sha256": registry["source_sha256"], "registry_git_blob": registry["git_blob"],
                "recovery": {"original_generator_sha256": generator["source_sha256"]},
                "proof_repairs": [{"module": name, "before_sha256": original["source_sha256"],
                                  "before_git_blob": original["git_blob"], "after_sha256": current["source_sha256"],
                                  "after_git_blob": current["git_blob"], "public_statements_unchanged": True,
                                  "imports_unchanged": True, "literal_data_unchanged": True,
                                  "endpoint_names_unchanged": True}]}
            recovery = {"schema": "p196-positive-five-offline-recovery-v1",
                        "status": "EXACT_SOURCE_BYTES_RECOVERED_PENDING_CANONICAL_VERIFICATION",
                        "canonical_base": "1" * 40, "recovered_sources": [{"module": name, **original}],
                        "original_generator": {"sha256": generator["source_sha256"], "bytes": generator["bytes"]}}
            gate = {"status": "passed", "source_commit": "2" * 40,
                    "requested_build_modules": [name], "phases": {
                        p: {"status": "passed"} for p in ("rules", "build", "kernel_replay", "axioms")},
                    "source_modules_sha256": {name: current["source_sha256"], dep: dependency["source_sha256"]},
                    "endpoint_audits": {project: {"requested": [endpoint], "observed_axioms": {endpoint: []}}}}
            prefix = "reports/research/Actual196PositiveSampleProvenance/"
            document(prefix + "publication_manifest.json", publication)
            document(prefix + "recovery/source_recovery.json", recovery)
            document(prefix + "verification.json", gate)
            with patch.object(audit_checkpoints, "ROOT", root), patch.object(audit_checkpoints, "DATA", root / "docs/audit"):
                accepted = audit_checkpoints.run()
                self.assertEqual(accepted["failure_count"], 0)
                self.assertEqual(accepted["file_record_count"], 5)
                self.assertTrue(any(r["role"] == "retained-pre-repair-source" for r in accepted["records"]))
                publication["files"] = {source_path: {
                    "sha256": current["source_sha256"], "bytes": current["bytes"]}}
                document(prefix + "publication_manifest.json", publication)
                wrapped = audit_checkpoints.run()
                self.assertEqual(wrapped["failure_count"], 0)
                self.assertEqual(wrapped["file_record_count"], 6)
                publication["files"][source_path]["sha256"] = "0" * 64
                document(prefix + "publication_manifest.json", publication)
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)
                publication["files"][source_path]["sha256"] = current["source_sha256"]
                document(prefix + "publication_manifest.json", publication)
                gate["phases"]["kernel_replay"]["status"] = "failed"
                document(prefix + "verification.json", gate)
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)
                gate["phases"]["kernel_replay"]["status"] = "passed"
                gate["endpoint_audits"][project]["observed_axioms"] = {}
                document(prefix + "verification.json", gate)
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)
                gate["endpoint_audits"][project]["observed_axioms"] = {endpoint: []}
                document(prefix + "verification.json", gate)
                publication["canonical_dependencies"][0]["source_sha256"] = "0" * 64
                document(prefix + "publication_manifest.json", publication)
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)
                publication["canonical_dependencies"][0]["source_sha256"] = dependency["source_sha256"]
                document(prefix + "publication_manifest.json", publication)
                put(prefix + "attempts/run51569160592/Soundness.original.txt", b"-- altered history\n")
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_universal_state_packets_require_exact_gate_and_dependency_identity(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            folder = root / "reports/research/Actual196UniversalStateConstraint"
            folder.mkdir(parents=True)
            source = root / "lean/P196/Universal.lean"
            source.parent.mkdir(parents=True)
            source.write_bytes(b"-- universal constraint fixture\n")
            dependency = root / "lean/P196/Minimum.lean"
            dependency.write_bytes(b"-- pinned minimum-state fixture\n")
            registry = root / "lean/registry.d/Actual196UniversalStateConstraint.json"
            registry.parent.mkdir()
            registry.write_text("{}\n")
            def digest(path):
                return hashlib.sha256(path.read_bytes()).hexdigest()
            raw = source.read_bytes()
            blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
            intake = {"schema": "p196-universal-state-canonical-intake-v1",
                      "status": "PENDING_CANONICAL_GATE", "source_count": 1, "endpoint_count": 1,
                      "sources": [{"path": "lean/P196/Universal.lean", "sha256": digest(source),
                                   "imports": ["P196.Minimum"]}],
                      "direct_dependency_source_pin": {"P196.Minimum": digest(dependency)},
                      "registry_path": "lean/registry.d/Actual196UniversalStateConstraint.json"}
            publication = {"schema": "p196-universal-state-constraint-publication-v1",
                           "project": "Actual196UniversalStateConstraint", "source_count": 1,
                           "audited_endpoint_count": 1, "modules": [{"module": "P196.Universal",
                           "source_sha256": digest(source), "git_blob": blob, "endpoints": ["constraint"]}]}
            gate = {"status": "passed", "source_commit": "0" * 40,
                    "source_modules_sha256": {"P196.Universal": digest(source), "P196.Minimum": digest(dependency)},
                    "endpoint_audits": {"Actual196UniversalStateConstraint": {"observed_axioms": {"constraint": []}}}}
            (folder / "source_manifest.json").write_text(json.dumps(intake))
            published = folder / "publication_manifest.json"
            published.write_text(json.dumps(publication))
            gate_path = folder / "verification.json"
            gate_path.write_text(json.dumps(gate))
            with patch.object(audit_checkpoints, "ROOT", root), patch.object(audit_checkpoints, "DATA", root / "docs/audit"):
                valid = audit_checkpoints.run()
                self.assertEqual(valid["failure_count"], 0)
                self.assertEqual(valid["manifest_count"], 2)
                self.assertEqual(valid["file_record_count"], 6)
                dependency.write_bytes(b"-- changed dependency\n")
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)
                dependency.write_bytes(b"-- pinned minimum-state fixture\n")
                gate["endpoint_audits"]["Actual196UniversalStateConstraint"]["observed_axioms"] = {}
                gate_path.write_text(json.dumps(gate))
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)
                gate["endpoint_audits"]["Actual196UniversalStateConstraint"]["observed_axioms"] = {"constraint": []}
                gate_path.write_text(json.dumps(gate))
                publication["modules"][0]["source_sha256"] = "0" * 64
                published.write_text(json.dumps(publication))
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_compact21_keeps_pre_repair_negatives_and_canonical_gate_distinct(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            packet = root / "reports/research/Actual196TwentyOneStateLowerBound"
            packet.mkdir(parents=True)
            module = "P196.FoldedDFAMonitor.TwentyOneStateLowerBound.Negatives"
            path = "lean/" + module.replace(".", "/") + ".lean"
            source = root / path
            source.parent.mkdir(parents=True)
            original = b"-- recovered pre-repair negative proof\n"
            source.write_bytes(original)
            dependency = root / "lean/P196/Base.lean"
            dependency.write_bytes(b"-- existing canonical source\n")
            certificate = packet / "certificate.json"
            certificate.write_bytes(b'{"scope":"frozen fixture"}\n')
            generator = root / "reproduction/seed-196-twenty-one-state-certificate-recovery/generate_negative_sources.py"
            generator.parent.mkdir(parents=True)
            generator.write_bytes(b"# retained generator fixture\n")
            subprocess.run(["git", "add", "."], cwd=root, check=True)
            subprocess.run(["git", "-c", "user.name=Checkpoint fixture", "-c", "user.email=fixture@example.invalid",
                            "commit", "-qm", "Retain pre-repair negative proof"], cwd=root, check=True)
            original_commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root).decode().strip()

            def identity(target):
                raw = target.read_bytes()
                return hashlib.sha256(raw).hexdigest(), hashlib.sha1(
                    b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

            old_digest, _ = identity(source)
            source.write_bytes(b"-- repaired canonical proof\n")
            digest, blob = identity(source)
            dep_digest, dep_blob = identity(dependency)
            cert_digest, _ = identity(certificate)
            gen_digest, _ = identity(generator)
            row = {"module": module, "path": path, "source_sha256": digest, "git_blob": blob,
                   "endpoints": ["result"], "recovered_source_sha256": old_digest}
            pins = {"existing_certificate_closure": [{"module": "P196.Base",
                    "path": "lean/P196/Base.lean", "source_sha256": dep_digest, "git_blob": dep_blob}]}
            pins_path = packet / "canonical_dependency_pins.json"
            pins_path.write_text(json.dumps(pins))
            intake = {"schema": "p196-compact21-recovered-sources-v1", "module_count": 1,
                      "endpoint_count": 1, "sources": [row], "certificate_sha256": cert_digest}
            manifest = packet / "source_manifest.json"
            manifest.write_text(json.dumps(intake))
            publication = {"schema": "p196-source-publication-manifest-v1",
                           "project": "Actual196TwentyOneStateLowerBound", "source_count": 1,
                           "audited_endpoint_count": 1, "modules": [row],
                           "source_manifest_sha256": hashlib.sha256(manifest.read_bytes()).hexdigest(),
                           "existing_dependency_pins_sha256": hashlib.sha256(pins_path.read_bytes()).hexdigest()}
            (packet / "publication_manifest.json").write_text(json.dumps(publication))
            negative = {"schema": "p196-compact21-negative-sources-v1", "status": "UNCOMPILED",
                        "sources": [{"path": "research/" + path, "sha256": old_digest, "bytes": len(original)}],
                        "endpoint_modules": {module: ["result"]}, "certificate_sha256": cert_digest,
                        "generator_sha256": gen_digest}
            negative_path = packet / "negative_sources_manifest.json"
            negative_path.write_text(json.dumps(negative))
            gate = {"status": "passed", "source_commit": "0" * 40,
                    "source_modules_sha256": {module: digest},
                    "endpoint_audits": {"Actual196TwentyOneStateLowerBound": {"observed_axioms": {"result": []}}}}
            gate_path = packet / "verification.json"
            gate_path.write_text(json.dumps(gate))
            with patch.object(audit_checkpoints, "ROOT", root), patch.object(audit_checkpoints, "DATA", root / "docs/audit"), \
                 patch.object(audit_checkpoints, "COMPACT21_RECOVERY_SOURCE", original_commit):
                valid = audit_checkpoints.run()
                self.assertEqual(valid["failure_count"], 0)
                self.assertEqual(valid["manifest_count"], 3)
                self.assertEqual(valid["file_record_count"], 9)
                self.assertEqual(valid["status_counts"]["verified-historical-git"], 1)
                gate["status"] = "failed"
                gate_path.write_text(json.dumps(gate))
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)
                gate["status"] = "passed"
                gate_path.write_text(json.dumps(gate))
                negative["sources"][0]["sha256"] = "0" * 64
                negative_path.write_text(json.dumps(negative))
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_native_packet_binds_sources_endpoints_and_dependency_pins(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            packet = root / "reports/research/Actual196NativeSamples"
            packet.mkdir(parents=True)
            source = root / "lean/P196/Native.lean"
            source.parent.mkdir(parents=True)
            source.write_bytes(b"-- repaired native-sample source\n")
            dependency = root / "lean/P196/Base.lean"
            dependency.write_bytes(b"-- unchanged canonical dependency\n")

            def identity(path):
                raw = path.read_bytes()
                return hashlib.sha256(raw).hexdigest(), hashlib.sha1(
                    b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

            digest, blob = identity(source)
            dep_digest, dep_blob = identity(dependency)
            row = {"module": "P196.Native", "path": "lean/P196/Native.lean",
                   "source_sha256": digest, "git_blob": blob,
                   "source_bytes": source.stat().st_size, "endpoints": ["native_result"]}
            pins = {"schema": "p196-native-samples-existing-canonical-dependencies-v1",
                    "direct_imports": ["P196.Base"], "known_verified_source_commit": "0" * 40,
                    "existing_certificate_closure": [{"module": "P196.Base",
                        "path": "lean/P196/Base.lean", "source_sha256": dep_digest, "git_blob": dep_blob}]}
            pins_path = packet / "canonical_dependency_pins.json"
            pins_path.write_text(json.dumps(pins))
            intake = {"schema": "p196-native-samples-canonical-source-manifest-v1",
                      "status": "FROZEN_PENDING_FULL_CANONICAL_GATE",
                      "module_count": 1, "endpoint_count": 1, "sources": [row],
                      "endpoint_modules": {"native_result": "P196.Native"}}
            manifest = packet / "source_manifest.json"
            manifest.write_text(json.dumps(intake))
            publication = {"schema": "p196-source-publication-manifest-v1",
                           "project": "Actual196NativeSamples", "source_count": 1,
                           "audited_endpoint_count": 1, "modules": [row],
                           "source_manifest_sha256": hashlib.sha256(manifest.read_bytes()).hexdigest(),
                           "existing_dependency_pins_sha256": hashlib.sha256(pins_path.read_bytes()).hexdigest()}
            published = packet / "publication_manifest.json"
            published.write_text(json.dumps(publication))
            gate = {"status": "passed", "source_commit": "0" * 40,
                    "source_modules_sha256": {"P196.Native": digest},
                    "endpoint_audits": {"Actual196NativeSamples": {"observed_axioms": {"native_result": []}}}}
            gate_path = packet / "verification.json"
            gate_path.write_text(json.dumps(gate))
            with patch.object(audit_checkpoints, "ROOT", root), patch.object(audit_checkpoints, "DATA", root / "docs/audit"):
                valid = audit_checkpoints.run()
                self.assertEqual(valid["failure_count"], 0)
                self.assertEqual(valid["manifest_count"], 2)
                self.assertEqual(valid["file_record_count"], 5)
                # The recorded pre-gate status remains history; passing scope
                # derives from the exact current canonical receipt and pins.
                dependency.write_bytes(b"-- altered dependency\n")
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)
                dependency.write_bytes(b"-- unchanged canonical dependency\n")
                publication["existing_dependency_pins_sha256"] = "0" * 64
                published.write_text(json.dumps(publication))
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)
                publication["existing_dependency_pins_sha256"] = hashlib.sha256(pins_path.read_bytes()).hexdigest()
                published.write_text(json.dumps(publication))
                gate["endpoint_audits"]["Actual196NativeSamples"]["observed_axioms"] = {}
                gate_path.write_text(json.dumps(gate))
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)
                gate["endpoint_audits"]["Actual196NativeSamples"]["observed_axioms"] = {"native_result": []}
                gate_path.write_text(json.dumps(gate))
                source.write_bytes(b"-- unrelated replacement with updated manifests\n")
                row["source_sha256"], row["git_blob"] = identity(source)
                row["source_bytes"] = source.stat().st_size
                manifest.write_text(json.dumps(intake))
                publication["source_manifest_sha256"] = hashlib.sha256(manifest.read_bytes()).hexdigest()
                published.write_text(json.dumps(publication))
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_boolean_packet_binds_repaired_sources_to_exact_gate_and_dependencies(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            packet = root / "reports/research/Boolean"
            packet.mkdir(parents=True)
            source = root / "lean/P196/Example.lean"
            source.parent.mkdir(parents=True)
            source.write_bytes(b"-- current repaired source\n")
            dependency = root / "lean/P196/Base.lean"
            dependency.write_bytes(b"-- canonical dependency\n")
            def identity(path):
                raw = path.read_bytes()
                return hashlib.sha256(raw).hexdigest(), hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
            digest, blob = identity(source)
            dep_digest, dep_blob = identity(dependency)
            row = {"module": "P196.Example", "path": "lean/P196/Example.lean",
                   "source_sha256": digest, "git_blob": blob, "source_bytes": source.stat().st_size,
                   "proof_bytes_changed": True, "endpoints": ["result"]}
            dependencies = [{"canonical_path": "lean/P196/Base.lean", "canonical_source_sha256": dep_digest,
                             "canonical_git_blob": dep_blob, "canonical_ref": "0" * 40}]
            intake = {"schema": "p196-canonical-boolean-certificate-intake-v1", "module_count": 1,
                      "endpoint_count": 1, "sources": [row], "endpoint_modules": {"result": "P196.Example"},
                      "canonical_dependencies": dependencies}
            manifest = packet / "source_manifest.json"
            manifest.write_text(json.dumps(intake))
            publication = {"schema": "p196-canonical-boolean-certificate-publication-v1", "source_count": 1,
                           "audited_endpoint_count": 1, "modules": [row],
                           "source_manifest_sha256": hashlib.sha256(manifest.read_bytes()).hexdigest()}
            published = packet / "publication_manifest.json"
            published.write_text(json.dumps(publication))
            gate = {"status": "passed", "source_commit": "0" * 40,
                    "source_modules_sha256": {"P196.Example": digest},
                    "endpoint_audits": {"Boolean": {"observed_axioms": {"result": []}}}}
            (packet / "verification.json").write_text(json.dumps(gate))
            (packet / "canonical_dependency_equivalence.json").write_text(json.dumps({"dependencies": dependencies}))
            with patch.object(audit_checkpoints, "ROOT", root), patch.object(audit_checkpoints, "DATA", root / "docs/audit"):
                self.assertEqual(audit_checkpoints.run()["failure_count"], 0)
                # Updating both manifests cannot turn an unrelated source into
                # one covered by the retained canonical verification receipt.
                source.write_bytes(b"-- different source, manifests updated\n")
                row["source_sha256"], row["git_blob"] = identity(source)
                row["source_bytes"] = source.stat().st_size
                manifest.write_text(json.dumps(intake))
                publication["source_manifest_sha256"] = hashlib.sha256(manifest.read_bytes()).hexdigest()
                published.write_text(json.dumps(publication))
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)
                gate["source_modules_sha256"]["P196.Example"] = row["source_sha256"]
                gate["endpoint_audits"]["Boolean"]["observed_axioms"] = {}
                (packet / "verification.json").write_text(json.dumps(gate))
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_generic_intake_keeps_original_receipts_and_import_port_distinct(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            packet = root / "reports/research/Generic"
            packet.mkdir(parents=True)
            original = b"import P196.Local\n-- retained proof body\n"
            current = original.replace(b"P196.Local", b"P196.Canonical")
            source = root / "lean/P196/Example.lean"
            source.parent.mkdir(parents=True)
            source.write_bytes(current)
            receipt = {"module":"P196.Example","source_sha256":hashlib.sha256(original).hexdigest(),
                       "compiled_olean_sha256":"7" * 64}
            saved = packet / "local.json"
            saved.write_text(json.dumps(receipt))
            row = {"module":"P196.Example","path":"lean/P196/Example.lean",
                   "staged_source_sha256":hashlib.sha256(current).hexdigest(),
                   "original_verified_source_sha256":hashlib.sha256(original).hexdigest(),
                   "original_verified_object_sha256":"7" * 64,"source_changed":True,"proof_bytes_changed":False,
                   "staged_receipt":"reports/research/Generic/local.json","local_receipt":"historical/receipt.json",
                   "local_receipt_sha256":hashlib.sha256(saved.read_bytes()).hexdigest(),"audited_endpoints":{"result":[]}}
            intake = {"schema":"p196-canonical-generic20-intake-v1","module_count":1,"endpoint_count":1,
                      "sources":[row],"endpoint_modules":{"result":"P196.Example"},
                      "only_source_delta":{"module":"P196.Example","old_import":"import P196.Local",
                                           "new_import":"import P196.Canonical"}}
            manifest = packet / "source_manifest.json"
            manifest.write_text(json.dumps(intake))
            (packet / "verification.json").write_text(json.dumps({"source_commit":"0" * 40,
                "endpoint_audits":{"Generic":{"observed_axioms":{"result":[]}}}}))
            publication = {"schema":"p196-generic20-canonical-publication-v1","source_count":1,
                           "audited_endpoint_count":1,"original_staging_manifest_sha256":hashlib.sha256(manifest.read_bytes()).hexdigest(),
                           "modules":[{"module":"P196.Example","path":"lean/P196/Example.lean",
                                       "source_sha256":hashlib.sha256(current).hexdigest(),
                                       "git_blob":hashlib.sha1(b"blob " + str(len(current)).encode() + b"\0" + current).hexdigest()}]}
            (packet / "publication_manifest.json").write_text(json.dumps(publication))
            with patch.object(audit_checkpoints, "ROOT", root), patch.object(audit_checkpoints, "DATA", root / "docs/audit"):
                valid = audit_checkpoints.run()
                self.assertEqual(valid["failure_count"], 0)
                self.assertEqual(valid["status_counts"]["verified-import-port"], 1)
                self.assertEqual(valid["status_counts"]["verified-historical-map"], 1)
                changed = current + b"-- unrecorded body change\n"
                source.write_bytes(changed)
                row["staged_source_sha256"] = hashlib.sha256(changed).hexdigest()
                manifest.write_text(json.dumps(intake))
                invalid = audit_checkpoints.run()
                identity = next(r for r in invalid["records"] if r["role"] == "original-import-identity")
                self.assertEqual(identity["status"], "digest-mismatch")
                self.assertGreater(invalid["failure_count"], 0)

    def test_uppercase_paired_manifest_preserves_frozen_source_and_old_readme(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            checkpoint = root / "research/checkpoints/494839-w20-paired-ends"
            checkpoint.mkdir(parents=True)
            samples = {"INDEPENDENT_SOURCE_REVIEW.json": b'{"scope":"source only"}\n',
                       "P196/W20ScalarT240/PairedEndSupport.lean": b"-- frozen source\n",
                       "README.md": b"Original pending checkpoint.\n",
                       "cost_from_existing_tables.json": b'{"cost":2}\n'}
            rows = []
            for name, raw in samples.items():
                retained = checkpoint / (name + ".txt" if name.endswith(".lean") else name)
                retained.parent.mkdir(parents=True, exist_ok=True)
                retained.write_bytes(raw)
                rows.append({"path":name,"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()})
            source = root / "lean/P196/W20ScalarT240/PairedEndSupport.lean"
            source.parent.mkdir(parents=True)
            source.write_bytes(samples["P196/W20ScalarT240/PairedEndSupport.lean"])
            subprocess.run(["git", "add", "."], cwd=root, check=True)
            subprocess.run(["git", "-c", "user.name=Checkpoint fixture", "-c", "user.email=fixture@example.invalid",
                            "commit", "-qm", "Retain paired checkpoint fixture"], cwd=root, check=True)
            commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root).decode().strip()
            (checkpoint / "MANIFEST.json").write_text(json.dumps({"files":rows,"status":"historically pending"}))
            canonical = root / "reports/research/W20PairedEndSupport/source_manifest.json"
            canonical.parent.mkdir(parents=True)
            canonical.write_text(json.dumps({"source_commit":commit,"source_files":{
                "lean/P196/W20ScalarT240/PairedEndSupport.lean":{
                    "sha256":hashlib.sha256(source.read_bytes()).hexdigest(),"bytes":source.stat().st_size}}}))
            (checkpoint / "README.md").write_bytes(b"Current status banner.\n" + samples["README.md"])
            with patch.object(audit_checkpoints, "ROOT", root), patch.object(audit_checkpoints, "DATA", root / "docs/audit"):
                checked = audit_checkpoints.run()
                self.assertEqual(checked["manifest_count"], 2)
                self.assertEqual(checked["file_record_count"], 5)
                self.assertEqual(checked["failure_count"], 0)
                self.assertEqual(checked["status_counts"]["verified-historical-map"], 1)
                self.assertEqual(checked["status_counts"]["verified-historical-git"], 1)
                (checkpoint / "P196/W20ScalarT240/PairedEndSupport.lean.txt").write_bytes(b"changed snapshot\n")
                self.assertEqual(audit_checkpoints.run()["failure_count"], 1)

    def test_intake_git_blobs_and_receipt_endpoint_scope(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            source = root / "lean/P196/Example.lean"
            source.parent.mkdir(parents=True)
            original = b"theorem example : True := True.intro\n"
            source.write_bytes(original)
            subprocess.run(["git", "add", "lean"], cwd=root, check=True)
            subprocess.run(["git", "-c", "user.name=Checkpoint fixture", "-c", "user.email=fixture@example.invalid",
                            "commit", "-qm", "Retain intake fixture"], cwd=root, check=True)
            commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root).decode().strip()
            blob = hashlib.sha1(b"blob " + str(len(original)).encode() + b"\0" + original).hexdigest()
            packet = root / "reports/research/Example/source_manifest.json"
            packet.parent.mkdir(parents=True)
            value = {"schema": "p196-publication16-packet-v1", "source_count": 1,
                     "audited_endpoint_count": 1, "canonical_gate_report": "verification.json",
                     "groups": {"fixture": {"modules": 1, "endpoints": 1}},
                     "modules": [{"module": "P196.Example", "endpoints": ["example"], "git_blob": blob}]}
            gate = {"source_commit": commit, "source_modules_sha256": {
                "P196.Example": hashlib.sha256(original).hexdigest()},
                "endpoint_audits": {"fixture": {"observed_axioms": {"example": []}}}}
            receipt = packet.with_name("verification.json")
            receipt.write_text(json.dumps(gate))
            packet.write_text(json.dumps(value))
            with patch.object(audit_checkpoints, "ROOT", root), patch.object(audit_checkpoints, "DATA", root / "docs/audit"):
                checked = audit_checkpoints.run()
                self.assertEqual(checked["failure_count"], 0)
                self.assertEqual(checked["records"][0]["actual_git_blob_sha1"], blob)
                value["modules"][0]["git_blob"] = "0" * 40
                packet.write_text(json.dumps(value))
                self.assertEqual(audit_checkpoints.run()["failure_count"], 1)
                value["modules"][0]["git_blob"] = blob
                packet.write_text(json.dumps(value))
                source.write_bytes(original + b"-- later helper\n")
                historical = audit_checkpoints.run()
                self.assertEqual(historical["failure_count"], 0)
                self.assertEqual(historical["records"][0]["status"], "verified-historical-git")
                self.assertEqual(historical["records"][0]["snapshot_git_blob_sha1"], blob)
                source.write_bytes(original)
                gate["endpoint_audits"]["fixture"]["observed_axioms"] = {}
                receipt.write_text(json.dumps(gate))
                self.assertEqual(audit_checkpoints.run()["failure_count"], 1)
                gate["endpoint_audits"]["fixture"]["observed_axioms"] = {"example": []}
                receipt.write_text(json.dumps(gate))
                value["source_count"] = 2
                packet.write_text(json.dumps(value))
                self.assertEqual(audit_checkpoints.run()["failure_count"], 1)
                value["source_count"] = 1
                packet.write_text(json.dumps(value))
                receipt.unlink()
                self.assertEqual(audit_checkpoints.run()["failure_count"], 1)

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



class RetainedTransportSchemaTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        subprocess.run(["git", "init", "-q", str(self.root)], check=True)
        self.root_patch = patch.object(audit_checkpoints, "ROOT", self.root)
        self.data_patch = patch.object(audit_checkpoints, "DATA", self.root / "docs/audit")
        self.root_patch.start()
        self.data_patch.start()
        self.addCleanup(self.temporary.cleanup)
        self.addCleanup(self.root_patch.stop)
        self.addCleanup(self.data_patch.stop)

    def put(self, path, value):
        target = self.root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        raw = value if isinstance(value, bytes) else (json.dumps(value, sort_keys=True) + "\n").encode()
        target.write_bytes(raw)
        return {"sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw),
                "git_blob_sha1": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

    def historical(self):
        name = "docs/audit/history/prior_lean_input_manifest.json"
        identities = {"lean/P196/Old.lean": "1" * 40}
        value = {"schema": 1, "input_git_blob_sha1": identities, "input_count": 1,
                 "inputs_fingerprint_sha256": hashlib.sha256(json.dumps(
                     identities, sort_keys=True, separators=(",", ":")).encode()).hexdigest(),
                 "verified_ci_commit": "a" * 40, "baseline_commit": "b" * 40,
                 "baseline_lean_git_tree": "c" * 40, "verified_ci_run": 17}
        receipt = {"schema": 1, "audited_commit": "a" * 40,
                   "organization_baseline_commit": "b" * 40, "ci": {"run_id": 17},
                   "identity": {"lean_tree_at_organization_baseline": "c" * 40},
                   "counts": {"active_lean_modules": 1}}
        self.put(name, value)
        self.put("docs/audit/history/prior_lean_ci_verification.json", receipt)
        return name, value

    def test_historical_map_does_not_claim_current_identity(self):
        self.historical()
        self.put("lean/P196/Old.lean", b"-- deliberately different current source\n")
        result = audit_checkpoints.run()
        self.assertEqual(result["failure_count"], 0)
        self.assertEqual(result["manifests"][0]["status"], "parsed-historical")

    def test_historical_map_rejects_changed_fingerprint(self):
        name, value = self.historical()
        value["inputs_fingerprint_sha256"] = "0" * 64
        self.put(name, value)
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_historical_map_rejects_unsafe_path_even_with_matching_fingerprint(self):
        name, value = self.historical()
        value["input_git_blob_sha1"] = {"lean/../Old.lean": "1" * 40}
        value["inputs_fingerprint_sha256"] = hashlib.sha256(json.dumps(
            value["input_git_blob_sha1"], sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        self.put(name, value)
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_historical_map_rejects_mismatched_original_receipt(self):
        name, value = self.historical()
        value["verified_ci_commit"] = "d" * 40
        self.put(name, value)
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def transport(self, path=".github/workflows/retained.yml"):
        row = {"path": path, **self.put(path, b'{"status":"prior"}\n' if path.endswith(".json") else b"name: retained\n")}
        name = "docs/audit/transport_manifest.json"
        value = {"schema": 1, "entries": [row]}
        self.put(name, value)
        return name, value

    def test_transport_checks_repository_root_workflow_bytes_and_both_hashes(self):
        name, value = self.transport()
        self.assertEqual(audit_checkpoints.run()["failure_count"], 0)
        value["entries"][0]["git_blob_sha1"] = "0" * 40
        self.put(name, value)
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_transport_rejects_duplicate_or_missing_entry(self):
        name, value = self.transport()
        value["entries"].append(dict(value["entries"][0]))
        self.put(name, value)
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)
        value["entries"].pop()
        self.put(name, value)
        (self.root / value["entries"][0]["path"]).unlink()
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_transport_rejects_unsafe_path(self):
        name, value = self.transport()
        value["entries"][0]["path"] = "../outside"
        self.put(name, value)
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_only_guarded_archive_status_can_use_exact_historical_copy(self):
        target = "docs/audit/archive_parallel_continuation.json"
        name, value = self.transport(target)
        original = (self.root / target).read_bytes()
        self.put("docs/audit/history/archive_parallel_continuation_9.json", original)
        self.put(target, b'{"newer": true}\n')
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)
        value.update(mode="additive-evidence-and-guarded-status-update",
                     status_update_guard={"path": target})
        self.put(name, value)
        result = audit_checkpoints.run()
        self.assertEqual(result["failure_count"], 0)
        self.assertEqual(result["records"][0]["status"], "verified-historical-map")
        self.put("docs/audit/history/archive_parallel_continuation_9.json", b"changed\n")
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def progress(self, failed=True):
        folder = "docs/audit/collected/example/canonical/"
        prep = {"archive_sha256": "a" * 64, "archive_runner_sha256": "b" * 64,
                "input_fingerprint": "c" * 64, "selected_packages": ["K7C004"],
                "toolchain": "leanprover/lean4:v4.19.0",
                "staged_configuration_sha256": {"lean/registry.json": "d" * 64}}
        prep_hash = self.put(folder + "archive-preparation.json", prep)["sha256"]
        binding = {"archive_sha256": prep["archive_sha256"],
                   "canonical_runner_sha256": prep["archive_runner_sha256"],
                   "input_fingerprint": prep["input_fingerprint"],
                   "selected_packages": prep["selected_packages"], "toolchain": prep["toolchain"],
                   "staged_registry_sha256": "d" * 64, "preparation_sha256": prep_hash,
                   "source_contract_commit": "f0226331937874c910faa84d6bf48c4f426e94a3"}
        receipt = {"archive_sha256": "a" * 64, "input_fingerprint": "c" * 64,
                   "selected_packages": ["K7C004"], "status": "failed" if failed else "passed",
                   "return_code": 1 if failed else 0, "verification_report_sha256": "e" * 64}
        receipt_hash = self.put(folder + "receipt.json", receipt)["sha256"]
        data = {"schema": 1, "role": "partial-build-progress; not a theorem or verification receipt",
                "binding": binding,
                "cache_files": [{"path": "build/Example.olean", "sha256": "1" * 64,
                                 "bytes": 5, "mode": 420, "mtime_ns": 123}],
                "uncompressed_bytes": 5,
                "payload": {"path": "lake-progress.tar.gz", "sha256": "2" * 64, "bytes": 42},
                "provenance": {"source_kind": "current-canonical-attempt",
                    "progress_bundle_claims_acceptance": False,
                    "canonical_attempt": {"receipt_sha256": receipt_hash,
                        "status": receipt["status"], "return_code": receipt["return_code"],
                        "verification_report_sha256": receipt["verification_report_sha256"]},
                    "origin": {"run_id": 123, "head_sha": "3" * 40, "cache_ref": "refs/heads/example",
                        "cache_key": "archive-v1-K7C004-" + "c" * 64 + "-123-1-diagnostic"},
                    "capture": {"run_id": 123, "run_attempt": 1, "head_sha": "3" * 40,
                        "repository": "taco-jpg/p196-algorithm", "ref": "refs/heads/example"}}}
        self.write_progress(folder, data)
        return folder, data

    def write_progress(self, folder, data):
        digest = self.put(folder + "progress-manifest.json", data)["sha256"]
        summary = {"binding": data["binding"], "manifest_sha256": digest,
                   "cache_files": len(data["cache_files"]), "uncompressed_bytes": data["uncompressed_bytes"],
                   "payload_sha256": data["payload"]["sha256"],
                   "compiler_invoked": False, "verification_claimed": False,
                   "status": "partial-progress-preserved"}
        self.put(folder + "progress-preservation.json",
                 {"verification_claimed": False, "transport_result": summary})
        self.put(str(Path(folder).parent / "validation.json"),
                 {"progress_transport": summary, "transports": {"progress": {
                     "id": 99, "sha256": "9" * 64,
                     "source_run": data["provenance"]["capture"]["run_id"],
                     "source_head": data["provenance"]["capture"]["head_sha"]}}})

    def test_failed_attempt_progress_is_metadata_only_and_never_acceptance(self):
        self.progress(failed=True)
        result = audit_checkpoints.run()
        self.assertEqual(result["failure_count"], 0)
        entry = result["manifests"][0]
        self.assertEqual(entry["status"], "inspected-progress-metadata")
        self.assertFalse(entry["payload_bytes_checked"])
        self.assertFalse(entry["verification_claimed"])
        self.assertFalse(entry["cache_file_payloads_rehashed"])

    def test_progress_rejects_preparation_or_origin_receipt_change(self):
        folder, data = self.progress()
        self.put(folder + "archive-preparation.json", {"changed": True})
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_progress_rejects_duplicate_cache_paths_despite_updated_transport(self):
        folder, data = self.progress()
        data["cache_files"].append(dict(data["cache_files"][0]))
        data["uncompressed_bytes"] *= 2
        self.write_progress(folder, data)
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_progress_rejects_incorrect_total_bytes(self):
        folder, data = self.progress()
        data["uncompressed_bytes"] += 1
        self.write_progress(folder, data)
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_progress_rejects_unsafe_cache_path(self):
        folder, data = self.progress()
        data["cache_files"][0]["path"] = "../escape"
        self.write_progress(folder, data)
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_progress_rejects_optimistic_verification_claim(self):
        folder, data = self.progress()
        data["provenance"]["progress_bundle_claims_acceptance"] = True
        self.write_progress(folder, data)
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_progress_rejects_another_source_contract_even_if_transport_matches(self):
        folder, data = self.progress()
        data["binding"]["source_contract_commit"] = "f" * 40
        self.write_progress(folder, data)
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_progress_rejects_changed_original_attempt(self):
        folder, data = self.progress()
        path = self.root / folder / "receipt.json"
        receipt = json.loads(path.read_text())
        receipt["return_code"] = 0
        self.put(folder + "receipt.json", receipt)
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_progress_rejects_absent_external_payload_reference(self):
        folder, data = self.progress()
        (self.root / Path(folder).parent / "validation.json").unlink()
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_progress_checks_present_payload_bytes(self):
        folder, data = self.progress()
        self.put(folder + "lake-progress.tar.gz", b"wrong payload")
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def positive(self):
        group = "Actual196PositiveSampleProvenance"
        folder = "reports/research/" + group + "/"
        def row(module, raw):
            path = "lean/" + module.replace(".", "/") + ".lean"
            identity = self.put(path, raw)
            return {"module": module, "path": path, "source_sha256": identity["sha256"],
                    "git_blob": identity["git_blob_sha1"], "bytes": identity["bytes"]}
        module = row("P196.Positive", b"-- positive sample fixture\n")
        module.update(printed_endpoints=["P196.positive"], imports=["P196.Base"])
        dependency = row("P196.Base", b"-- dependency fixture\n")
        dependency["verified_at_commit"] = "4" * 40
        registry_path = "lean/registry.d/" + group + ".json"
        registry = {group: {"modules": ["P196.Positive"], "endpoints": ["P196.positive"],
                           "endpoint_modules": {"P196.positive": "P196.Positive"}}}
        identity = self.put(registry_path, registry)
        value = {"schema": "p196-canonical-positive-sample-provenance-publication-v1",
                 "project": group, "source_count": 1, "audited_endpoint_count": 1,
                 "canonical_dependency_count": 1, "modules": [module],
                 "canonical_dependencies": [dependency], "registry_path": registry_path,
                 "registry_sha256": identity["sha256"], "registry_git_blob": identity["git_blob_sha1"],
                 "canonical_base": "4" * 40, "proof_repairs": []}
        gate = {"status": "passed", "source_commit": "4" * 40,
                "phases": {p: {"status": "passed"} for p in ("rules", "build", "kernel_replay", "axioms")},
                "requested_build_modules": ["P196.Positive"],
                "source_modules_sha256": {r["module"]: r["source_sha256"] for r in [module, dependency]},
                "endpoint_audits": {group: {"requested": ["P196.positive"],
                                            "observed_axioms": {"P196.positive": []}}}}
        generator = self.put(folder + "recovery/build_checkpoint_sources.py", b"# retained fixture generator\n")
        recovery = {"schema": "p196-positive-five-offline-recovery-v1", "canonical_base": "4" * 40,
                    "recovered_sources": [dict(module)],
                    "original_generator": {"sha256": generator["sha256"], "bytes": generator["bytes"]}}
        value["recovery"] = {"original_generator_sha256": generator["sha256"]}
        self.put(folder + "recovery/source_recovery.json", recovery)
        self.put(folder + "publication_manifest.json", value)
        self.put(folder + "verification.json", gate)
        return folder, value, gate

    def test_positive_publication_binds_sources_dependencies_and_endpoints(self):
        self.positive()
        self.assertEqual(audit_checkpoints.run()["failure_count"], 0)

    def test_positive_publication_rejects_missing_observed_endpoint(self):
        folder, value, gate = self.positive()
        gate["endpoint_audits"] = {}
        self.put(folder + "verification.json", gate)
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_positive_publication_rejects_changed_dependency(self):
        self.positive()
        self.put("lean/P196/Base.lean", b"-- altered dependency\n")
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_positive_publication_rejects_unlisted_direct_dependency(self):
        folder, value, gate = self.positive()
        value["modules"][0]["imports"].append("P196.Unlisted")
        self.put(folder + "publication_manifest.json", value)
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)




    def test_positive_compatibility_map_cannot_hide_missing_recovery(self):
        folder, value, gate = self.positive()
        row = value["modules"][0]
        value["files"] = {row["path"]: {"sha256": row["source_sha256"], "bytes": row["bytes"]}}
        self.put(folder + "publication_manifest.json", value)
        (self.root / (folder + "recovery/source_recovery.json")).unlink()
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_positive_compatibility_map_is_checked_before_named_contract(self):
        folder, value, gate = self.positive()
        row = value["modules"][0]
        value["files"] = {row["path"]: {"sha256": "0" * 64, "bytes": row["bytes"]}}
        self.put(folder + "publication_manifest.json", value)
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_positive_source_byte_count_rejects_boolean(self):
        folder, value, gate = self.positive()
        value["modules"][0]["bytes"] = True
        self.put(folder + "publication_manifest.json", value)
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_positive_rejects_failed_phase_despite_passed_top_level(self):
        folder, value, gate = self.positive()
        gate["phases"]["kernel_replay"]["status"] = "failed"
        self.put(folder + "verification.json", gate)
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)


class PinnedHistoricalTransportTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        subprocess.run(["git", "init", "-q", str(self.root)], check=True)
        self.name = "docs/audit/ebec_proof_delivery_manifest.json"
        self.original = {
            "docs/audit/state.json": b'{"scope":"original"}\n',
            "tools/fixture.py": b"# original fixture\n",
        }
        for path, body in self.original.items():
            self.put(path, body)
        subprocess.run(["git", "add", "."], cwd=self.root, check=True)
        subprocess.run(["git", "-c", "user.name=Historical transport fixture",
                        "-c", "user.email=fixture@example.invalid",
                        "commit", "-qm", "Retain original transport outputs"], cwd=self.root, check=True)
        self.commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=self.root).decode().strip()
        self.value = {"schema": 1, "files": {
            path: self.identity(body) for path, body in self.original.items()}}
        self.bindings = {}
        self.pin()
        self.put("docs/audit/state.json", b'{"scope":"current"}\n')
        self.put("tools/fixture.py", b"# current fixture\n")
        for field, value in (("ROOT", self.root), ("DATA", self.root / "docs/audit"),
                             ("HISTORICAL_TRANSPORT_BINDINGS", self.bindings)):
            change = patch.object(audit_checkpoints, field, value)
            change.start()
            self.addCleanup(change.stop)

    def put(self, path, body):
        destination = self.root / path
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(body)

    @staticmethod
    def identity(body):
        return {"bytes": len(body), "sha256": hashlib.sha256(body).hexdigest(),
                "git_blob_sha1": hashlib.sha1(
                    b"blob " + str(len(body)).encode() + b"\0" + body).hexdigest()}

    def pin(self, retained=None):
        body = (json.dumps(self.value, sort_keys=True) + "\n").encode()
        self.put(self.name, body)
        ids = self.identity(body)
        self.bindings[self.name] = {
            "manifest_sha256": ids["sha256"], "manifest_git_blob_sha1": ids["git_blob_sha1"],
            "output_commit": self.commit, "retained_paths": retained or {},
        }

    def test_all_original_identities_checked_after_current_outputs_change(self):
        result = audit_checkpoints.run()
        self.assertEqual(result["failure_count"], 0)
        self.assertEqual(result["file_record_count"], 2)
        self.assertEqual(result["status_counts"], {"verified-historical-git": 2})
        for row in result["records"]:
            self.assertEqual(row["snapshot_commit"], self.commit)
            self.assertEqual(row["actual_sha256"], row["expected_sha256"])
            self.assertEqual(row["actual_git_blob_sha1"], row["expected_git_blob_sha1"])
            self.assertEqual(row["bytes"], row["expected_bytes"])
            self.assertFalse(row["current_tree_identity_claimed"])
            self.assertFalse(row["compiler_acceptance_claimed"])

    def test_rewritten_manifest_cannot_inherit_the_old_history_binding(self):
        self.value["files"]["tools/fixture.py"]["sha256"] = "0" * 64
        self.put(self.name, json.dumps(self.value).encode())
        result = audit_checkpoints.run()
        self.assertGreater(result["failure_count"], 0)
        self.assertEqual(result["manifests"][0]["status"], "needs-schema-review")
        self.assertEqual(result["file_record_count"], 0)

    def test_wrong_original_sha256_is_rejected_even_in_a_pinned_manifest(self):
        self.value["files"]["tools/fixture.py"]["sha256"] = "0" * 64
        self.pin()
        result = audit_checkpoints.run()
        self.assertGreater(result["failure_count"], 0)
        self.assertEqual(result["status_counts"]["digest-mismatch"], 1)

    def test_wrong_original_git_blob_is_rejected_separately(self):
        self.value["files"]["tools/fixture.py"]["git_blob_sha1"] = "0" * 40
        self.pin()
        result = audit_checkpoints.run()
        self.assertGreater(result["failure_count"], 0)
        self.assertEqual(result["status_counts"]["digest-mismatch"], 1)

    def test_wrong_original_byte_count_is_rejected_separately(self):
        self.value["files"]["tools/fixture.py"]["bytes"] += 1
        self.pin()
        result = audit_checkpoints.run()
        self.assertGreater(result["failure_count"], 0)
        self.assertEqual(result["status_counts"]["size-mismatch"], 1)

    def test_missing_output_commit_never_falls_back_to_current_files(self):
        for path, body in self.original.items():
            self.put(path, body)
        self.bindings[self.name]["output_commit"] = "0" * 40
        result = audit_checkpoints.run()
        self.assertGreater(result["failure_count"], 0)
        self.assertEqual(result["status_counts"]["missing"], 2)

    def reference_copy(self):
        self.value = {"schema": 1, "entries": [
            {"path": path, **self.identity(body)} for path, body in self.original.items()]}
        retained = "docs/audit/history/reference_citations_399.json"
        self.put(retained, self.original["docs/audit/state.json"])
        self.pin({"docs/audit/state.json": retained})
        return retained

    def test_explicit_retained_path_and_pinned_commit_bind_all_entries(self):
        retained = self.reference_copy()
        result = audit_checkpoints.run()
        self.assertEqual(result["failure_count"], 0)
        self.assertEqual(result["status_counts"], {
            "verified-historical-git": 1, "verified-historical-map": 1})
        row = next(row for row in result["records"] if row["resolved_path"] == retained)
        self.assertEqual(row["declared_path"], "docs/audit/state.json")
        self.assertFalse(row["current_tree_identity_claimed"])

    def test_tampered_exact_retained_copy_fails_even_when_git_has_original(self):
        retained = self.reference_copy()
        self.put(retained, b'{"scope":"tampered"}\n')
        result = audit_checkpoints.run()
        self.assertGreater(result["failure_count"], 0)
        self.assertEqual(result["status_counts"]["digest-mismatch"], 1)

    def test_duplicate_historical_entries_are_rejected(self):
        self.reference_copy()
        self.value["entries"].append(dict(self.value["entries"][0]))
        self.pin()
        result = audit_checkpoints.run()
        self.assertGreater(result["failure_count"], 0)
        self.assertEqual(result["manifests"][0]["status"], "needs-schema-review")

    def test_unpinned_history_manifest_still_checks_current_files(self):
        other = "docs/audit/history/unreviewed_manifest.json"
        self.put(other, json.dumps(self.value).encode())
        result = audit_checkpoints.run()
        self.assertGreater(result["failure_count"], 0)
        ordinary = [row for row in result["records"] if row["manifest"] == other]
        self.assertEqual(len(ordinary), 2)
        self.assertTrue(all(row["status"] == "digest-mismatch" for row in ordinary))


    def test_later_reference_list_retains_its_exact_older_snapshot(self):
        (self.root / self.name).unlink()
        self.bindings.clear()
        self.name = "docs/audit/history/reference_closure_430_manifest.json"
        self.value = {"schema": 1, "entries": [
            {"path": path, **self.identity(body)} for path, body in self.original.items()]}
        retained = "docs/audit/history/reference_citations_430.json"
        self.put(retained, self.original["docs/audit/state.json"])
        self.pin({"docs/audit/state.json": retained})
        result = audit_checkpoints.run()
        self.assertEqual(result["failure_count"], 0)
        self.assertEqual(result["status_counts"], {
            "verified-historical-git": 1, "verified-historical-map": 1})
        self.put(retained, b'{"scope":"tampered"}\n')
        tampered = audit_checkpoints.run()
        self.assertGreater(tampered["failure_count"], 0)
        (self.root / retained).unlink()
        missing = audit_checkpoints.run()
        self.assertGreater(missing["failure_count"], 0)
        self.assertEqual(missing["status_counts"]["missing"], 1)



class Archive17NestedTransportTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.name = audit_checkpoints.ARCHIVE17_TRANSPORT_PATH
        self.base = str(Path(self.name).parent)
        self.folder = "docs/audit/collected/archive_K7C005_serial_51571092675"
        self.value = {"schema": 1, "source_contract_commit": "f0226331937874c910faa84d6bf48c4f426e94a3",
                      "accepted_packages": ["K7C000", "K7C005"], "additive_packages": {},
                      "canonical_package_files": {}, "frozen_publication_accepted_count": 1,
                      "full_archive_accepted": False, "proofs_launched": False,
                      "verified_archive_modules": 2, "verified_final_theorems": 4}
        self.bodies = {}
        fingerprints = {"K7C000": "1" * 64, "K7C005": "2" * 64}
        candidates = []
        for pkg in self.value["accepted_packages"]:
            parts = {"archive-preparation.json": self.encode({"package": pkg}),
                     "verification.json": self.encode({"status": "passed", "package": pkg}),
                     "verification.log": ("ALL CHECKS PASSED " + pkg + "\n").encode()}
            parts["receipt.json"] = self.encode({"status": "passed", "return_code": 0,
                "completion_marker_found": True, "validation_errors": [], "selected_packages": [pkg],
                "input_fingerprint": fingerprints[pkg],
                "verification_report_sha256": self.ident(parts["verification.json"])["sha256"],
                "verification_log_sha256": self.ident(parts["verification.log"])["sha256"]})
            self.bodies[pkg] = parts
            self.value["canonical_package_files"][pkg] = {k: self.ident(v) for k, v in parts.items()}
            candidates.append({"package": pkg, "selected": True, "path": pkg + "/receipt.json",
                "receipt_sha256": self.ident(parts["receipt.json"])["sha256"], "input_fingerprint": fingerprints[pkg]})
        for leaf, body in self.bodies["K7C005"].items():
            self.write(self.folder + "/canonical/" + leaf, body)
        compressed = io.BytesIO()
        with tarfile.open(fileobj=compressed, mode="w:gz") as tar:
            for leaf, body in self.bodies["K7C000"].items():
                member = tarfile.TarInfo("retained/K7C000/" + leaf)
                member.size = len(body)
                tar.addfile(member, io.BytesIO(body))
        self.history_raw = compressed.getvalue()
        self.write(audit_checkpoints.ARCHIVE17_HISTORY_PATH, self.history_raw)
        selection = {"source_contract_commit": self.value["source_contract_commit"],
            "canonical_aggregate_return_code": 1, "complete_acceptance_requires_unchanged_aggregate_pass": True,
            "original_history_edited": False, "selected_receipts": {p: p + "/receipt.json" for p in fingerprints},
            "retained_candidates": candidates}
        aggregate = {"status": "failed", "verified_packages": self.value["accepted_packages"],
            "verified_archive_modules": 2, "verified_final_theorems": 4,
            "errors": ["remaining packages are unverified"], "package_input_fingerprints": fingerprints}
        self.value["aggregate_validation"] = self.write(self.base + "/accepted-17-aggregate.json", self.encode(aggregate))
        self.value["receipt_selection"] = self.write(self.base + "/accepted-17-receipt-selection.json", self.encode(selection))
        diagnostic = self.ident(b"external complete diagnostic ZIP")
        artifact = {"id": 10, "run": 51571092675, "head": "a" * 40, "name": "retained-artifact",
                    "sha256": diagnostic["sha256"], "bytes": diagnostic["bytes"]}
        self.value["aggregate_artifact"] = dict(artifact)
        summary = self.write(self.folder + "/diagnostics/recovery-outcome.json", b"{}\n")
        item = {"canonical_artifact": dict(artifact), "diagnostic_artifact": dict(artifact),
                "progress_artifact": dict(artifact), "source_input_fingerprint": fingerprints["K7C005"],
                "canonical_files": self.value["canonical_package_files"]["K7C005"].copy(),
                "diagnostic_summary_files": {"recovery-outcome.json": summary},
                "independent_full_diagnostic_artifact": diagnostic,
                "progress_payload_independently_downloaded": False}
        self.value["additive_packages"]["K7C005"] = item
        self.sidecar = {"package": "K7C005", "input_fingerprint": fingerprints["K7C005"],
            "complete_archive_acceptance": False, "compiler_invoked_by_this_review": False,
            "canonical_artifact": dict(artifact), "diagnostic_artifact": dict(artifact),
            "progress_artifact": dict(artifact), "progress_payload_independently_downloaded": False}
        original = b"-- original archived Branch\n"
        member = "math_v7/lean/P196/BatchPrefix4K8/K8C004Branch.lean"
        zipped = io.BytesIO()
        with zipfile.ZipFile(zipped, "w") as z:
            z.writestr(member, original)
        self.write("calculation/math_v7.zip", zipped.getvalue())
        failure_file = self.write("docs/audit/collected/archive_K8C004_original_51531667591/canonical/receipt.json", b'{"status":"failed"}\n')
        self.value["failed_K8C004"] = {"status": "failed; no acceptance inferred", "artifact": dict(artifact),
            "files": {"receipt.json": failure_file}, "original_branch_source": dict(self.ident(original), member=member)}
        self.value["source_selection"] = self.ident(b"external selection")
        self.value["source_observed_jobs"] = self.ident(b"external jobs")
        self.value["preserved_prior_queue_action"] = {"artifact": dict(artifact),
            "original_monitor_later_failed_closed": True, "files": {"decision.json": self.ident(b"original failed monitor")}}
        self.validation = {"full_archive_acceptance": False, "proofs_rerun_by_this_review": False,
            "accepted_packages": self.value["accepted_packages"], "expected_incomplete_errors": aggregate["errors"],
            "receipt_validation_errors": []}
        self.pin_fixture()

    @staticmethod
    def encode(value):
        return (json.dumps(value, sort_keys=True) + "\n").encode()

    @staticmethod
    def ident(raw):
        return audit_checkpoints._transport_identity(raw)

    def write(self, path, raw):
        p = self.root / path
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(raw)
        return self.ident(raw)

    def pin_fixture(self):
        self.pin = self.write(self.name, self.encode(self.value))
        self.sidecar["collector_manifest_git_blob_sha1"] = self.pin["git_blob_sha1"]
        self.validation["collector_manifest_git_blob_sha1"] = self.pin["git_blob_sha1"]
        self.write(self.folder + "/validation.json", self.encode(self.sidecar))
        self.write(self.base + "/accepted-17-validation.json", self.encode(self.validation))

    def inspect(self):
        rows = []
        paths = [p.relative_to(self.root).as_posix() for p in self.root.rglob("*") if p.is_file()]
        with patch.object(audit_checkpoints, "ROOT", self.root), \
             patch.object(audit_checkpoints, "ARCHIVE17_TRANSPORT_SHA256", self.pin["sha256"]), \
             patch.object(audit_checkpoints, "ARCHIVE17_TRANSPORT_GIT_BLOB", self.pin["git_blob_sha1"]), \
             patch.object(audit_checkpoints, "ARCHIVE17_HISTORY_SHA256", self.ident(self.history_raw)["sha256"]):
            result = audit_checkpoints.inspect_archive17_transport(self.name, self.value, paths, rows)
        return result, rows

    def rejected(self):
        result, _ = self.inspect()
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertTrue(result["errors"])

    def test_local_and_tar_identity_pass_without_claiming_external_payload_check(self):
        result, rows = self.inspect()
        self.assertEqual(result["errors"], [])
        self.assertEqual(result["status"], "inspected-archive-transport")
        self.assertFalse(result["verification_claimed"])
        self.assertFalse(result["remote_payloads_rehashed_here"])
        self.assertTrue(result["external_identity_records"])
        self.assertTrue(any("historical_archive_ci" in row["resolved_path"] for row in rows))

    def test_changed_collector_manifest_cannot_inherit_binding(self):
        self.write(self.name, self.encode(dict(self.value, proofs_launched=True)))
        self.rejected()

    def test_missing_old_canonical_container_fails(self):
        (self.root / audit_checkpoints.ARCHIVE17_HISTORY_PATH).unlink()
        self.rejected()

    def test_changed_old_canonical_container_fails(self):
        self.write(audit_checkpoints.ARCHIVE17_HISTORY_PATH, self.history_raw + b"changed")
        self.rejected()

    def test_changed_local_canonical_report_fails(self):
        self.write(self.folder + "/canonical/verification.json", b"changed")
        self.rejected()

    def test_changed_local_diagnostic_summary_fails(self):
        self.write(self.folder + "/diagnostics/recovery-outcome.json", b"changed")
        self.rejected()

    def test_wrong_selected_package_set_fails(self):
        self.validation["accepted_packages"] = ["K7C000"]
        self.write(self.base + "/accepted-17-validation.json", self.encode(self.validation))
        self.rejected()

    def test_external_diagnostic_metadata_cannot_mismatch_artifact(self):
        self.value["additive_packages"]["K7C005"]["independent_full_diagnostic_artifact"] = dict(self.ident(b"another external ZIP"))
        self.pin_fixture()
        self.rejected()

    def test_sidecar_cannot_claim_full_archive_acceptance(self):
        self.sidecar["complete_archive_acceptance"] = True
        self.write(self.folder + "/validation.json", self.encode(self.sidecar))
        self.rejected()

    def test_failed_package_cannot_be_promoted_by_manifest_status(self):
        self.value["failed_K8C004"]["status"] = "passed"
        self.pin_fixture()
        self.rejected()


class Archive17StatusTransitionTests(unittest.TestCase):
    def fixtures(self):
        old = {"path": audit_checkpoints.ARCHIVE17_STATUS_PATH, **audit_checkpoints._transport_identity(b"accepted10")}
        history = dict(old, path=audit_checkpoints.ARCHIVE17_ACCEPTED10_PATH)
        new = {"path": audit_checkpoints.ARCHIVE17_STATUS_PATH, **audit_checkpoints._transport_identity(b"accepted17")}
        ten = {"entries": [old]}
        seventeen = {"mode": "additive-evidence-and-guarded-status-update", "entries": [history, new],
            "status_update_guard": {"path": audit_checkpoints.ARCHIVE17_STATUS_PATH,
            "expected_before_sha256": old["sha256"], "expected_before_git_blob_sha1": old["git_blob_sha1"]}}
        return ten, seventeen

    def test_status_transition_requires_exact_history_and_distinct_current(self):
        old, new = self.fixtures()
        result = audit_checkpoints.archive17_status_bindings(old, new)
        self.assertEqual(result["previous"]["sha256"], result["retained"]["sha256"])
        self.assertNotEqual(result["previous"]["sha256"], result["current"]["sha256"])

    def test_retained_history_sha_git_and_size_are_independently_bound(self):
        for key, bad in (("sha256", "0" * 64), ("git_blob_sha1", "0" * 40), ("bytes", 99)):
            with self.subTest(key=key):
                old, new = self.fixtures()
                new["entries"][0][key] = bad
                with self.assertRaises(ValueError):
                    audit_checkpoints.archive17_status_bindings(old, new)

    def test_missing_history_cannot_use_current_status(self):
        old, new = self.fixtures()
        new["entries"].pop(0)
        with self.assertRaises(ValueError):
            audit_checkpoints.archive17_status_bindings(old, new)

    def test_wrong_guard_is_rejected(self):
        old, new = self.fixtures()
        new["status_update_guard"]["expected_before_git_blob_sha1"] = "f" * 40
        with self.assertRaises(ValueError):
            audit_checkpoints.archive17_status_bindings(old, new)

    def test_duplicate_transition_paths_are_rejected(self):
        old, new = self.fixtures()
        new["entries"].append(dict(new["entries"][0]))
        with self.assertRaises(ValueError):
            audit_checkpoints.archive17_status_bindings(old, new)


class HistoricalCheckpointDocumentTests(unittest.TestCase):
    """An exact old prose snapshot must not relax live source/data checks."""

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        subprocess.run(["git", "init", "-q", str(self.root)], check=True)
        self.folder = "research/checkpoints/document-fixture/"
        self.name = self.folder + "source_manifest.json"
        self.original = {"README.md": b"# Original status\n",
                         "DERIVATION.md": b"Original scoped derivation.\n",
                         "Source.lean.txt": b"-- unchanged retained proof\n",
                         "OTHER.md": b"Unbound current prose.\n"}
        for path, body in self.original.items():
            self.put(self.folder + path, body)
        self.value = {"status": "UNCOMPILED_DRAFT", "files": {
            path: {"sha256": hashlib.sha256(body).hexdigest(), "bytes": len(body)}
            for path, body in self.original.items()}}
        self.raw_manifest = (json.dumps(self.value, indent=2) + "\n").encode()
        self.put(self.name, self.raw_manifest)
        subprocess.run(["git", "add", "."], cwd=self.root, check=True)
        subprocess.run(["git", "-c", "user.name=Checkpoint fixture",
                        "-c", "user.email=fixture@example.invalid",
                        "commit", "-qm", "Original immutable source packet"],
                       cwd=self.root, check=True)
        self.commit = subprocess.check_output(["git", "rev-parse", "HEAD"],
                                              cwd=self.root).decode().strip()
        self.binding = {"manifest_sha256": hashlib.sha256(self.raw_manifest).hexdigest(),
                        "manifest_git_blob_sha1": self.blob(self.raw_manifest),
                        "source_commit": self.commit,
                        "documents": {path: {**self.value["files"][path],
                                             "git_blob_sha1": self.blob(self.original[path])}
                                      for path in ("README.md", "DERIVATION.md")}}
        self.bindings = {self.name: self.binding}
        for path in self.binding["documents"]:
            self.put(self.folder + path, b"Current review; original text follows.\n" + self.original[path])
        for field, value in (("ROOT", self.root), ("DATA", self.root / "docs/audit"),
                             ("HISTORICAL_CHECKPOINT_DOCUMENTS", self.bindings)):
            change = patch.object(audit_checkpoints, field, value)
            change.start()
            self.addCleanup(change.stop)

    @staticmethod
    def blob(body):
        return hashlib.sha1(b"blob " + str(len(body)).encode() + b"\0" + body).hexdigest()

    def put(self, path, body):
        p = self.root / path
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(body)

    def test_corrected_docs_bind_exact_originals_and_all_payloads_are_still_checked(self):
        result = audit_checkpoints.run()
        self.assertEqual(result["failure_count"], 0)
        self.assertEqual(result["file_record_count"], 4)
        self.assertEqual(result["status_counts"], {"verified": 2, "verified-historical-git": 2})
        docs = [row for row in result["records"] if row["role"] == "historical-checkpoint-document"]
        self.assertEqual(len(docs), 2)
        for row in docs:
            self.assertEqual(row["snapshot_commit"], self.commit)
            self.assertEqual(row["snapshot_sha256"], row["expected_sha256"])
            self.assertEqual(row["snapshot_git_blob_sha1"], row["expected_git_blob_sha1"])
            self.assertEqual(row["snapshot_bytes"], row["expected_bytes"])
            self.assertNotEqual(row["actual_sha256"], row["snapshot_sha256"])
        self.assertFalse(result["manifests"][0]["compiler_acceptance_claimed"])

    def test_manifest_rewrite_cannot_inherit_binding(self):
        self.put(self.name, self.raw_manifest + b" ")
        result = audit_checkpoints.run()
        self.assertGreater(result["failure_count"], 0)
        self.assertEqual(result["file_record_count"], 0)
        self.assertEqual(result["manifests"][0]["status"], "needs-schema-review")

    def test_changed_proof_is_not_accepted_from_old_commit(self):
        self.put(self.folder + "Source.lean.txt", b"-- changed retained proof\n")
        result = audit_checkpoints.run()
        self.assertGreater(result["failure_count"], 0)
        row = next(r for r in result["records"] if r["declared_path"] == "Source.lean.txt")
        self.assertEqual(row["status"], "digest-mismatch")
        self.assertNotIn("snapshot_commit", row)

    def test_unlisted_prose_is_not_accepted_from_old_commit(self):
        self.put(self.folder + "OTHER.md", b"Changed unbound prose.\n")
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_unavailable_pinned_commit_fails_closed(self):
        self.binding["source_commit"] = "0" * 40
        result = audit_checkpoints.run()
        self.assertEqual(result["status_counts"]["digest-mismatch"], 2)
        self.assertGreater(result["failure_count"], 0)

    def test_wrong_historical_git_identity_is_rejected(self):
        self.binding["documents"]["README.md"]["git_blob_sha1"] = "0" * 40
        result = audit_checkpoints.run()
        row = next(r for r in result["records"] if r["declared_path"] == "README.md")
        self.assertEqual(row["status"], "digest-mismatch")
        self.assertGreater(result["failure_count"], 0)

    def test_wrong_declared_document_digest_or_size_is_rejected(self):
        for field, value in (("sha256", "0" * 64), ("bytes", 1), ("bytes", True)):
            with self.subTest(field=field, value=value):
                saved = self.binding["documents"]["README.md"][field]
                self.binding["documents"]["README.md"][field] = value
                result = audit_checkpoints.run()
                self.assertGreater(result["failure_count"], 0)
                self.assertEqual(result["file_record_count"], 0)
                self.binding["documents"]["README.md"][field] = saved

    def test_non_document_cannot_gain_historical_override(self):
        self.binding["documents"]["Source.lean.txt"] = {
            **self.value["files"]["Source.lean.txt"],
            "git_blob_sha1": self.blob(self.original["Source.lean.txt"])}
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_unknown_manifest_keeps_current_byte_contract(self):
        self.bindings.clear()
        result = audit_checkpoints.run()
        self.assertEqual(result["status_counts"]["digest-mismatch"], 2)
        self.assertGreater(result["failure_count"], 0)

    def test_generated_tsv_preserves_existing_map_and_names_exact_git_docs(self):
        result = audit_checkpoints.run()
        result["records"].append({"manifest": "legacy/manifest.json",
                                  "declared_path": "/old/Source.lean",
                                  "resolved_path": "legacy/Source.lean.txt",
                                  "actual_sha256": "1" * 64,
                                  "status": "verified-historical-map"})
        with patch.object(audit_checkpoints, "run", return_value=result), \
                patch("sys.argv", ["audit_checkpoints.py", "--write"]), \
                patch("sys.stdout", new_callable=io.StringIO):
            self.assertEqual(audit_checkpoints.main(), 0)
        body = (self.root / "docs/audit/frozen_source_map.tsv").read_text()
        rows = list(audit_checkpoints.csv.DictReader(io.StringIO(body), delimiter="\t"))
        self.assertEqual(len(rows), 3)
        self.assertEqual(rows[-1]["resolved_path"], "legacy/Source.lean.txt")
        for row in rows[:2]:
            self.assertEqual(row["status"], "verified-historical-git")
            self.assertEqual(row["resolved_path"],
                             "git:" + self.commit + ":" + self.folder + row["declared_path"])
            self.assertEqual(row["sha256"], self.value["files"][row["declared_path"]]["sha256"])

class Serotine4ArchiveManifestTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        subprocess.run(["git", "init", "-q", str(self.root)], check=True)
        for attribute, value in (("ROOT", self.root), ("DATA", self.root / "docs/audit")):
            mocked = patch.object(audit_checkpoints, attribute, value)
            mocked.start()
            self.addCleanup(mocked.stop)

    def put(self, name, value):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        raw = value if isinstance(value, bytes) else (json.dumps(value) + "\n").encode()
        path.write_bytes(raw)
        return {"sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw)}

    def sources(self):
        folder = "research/checkpoints/serotine4-stationary-fourth-projection/"
        modules = {}
        for short in ("StationaryFourthScalar", "StationaryFourthProjection", "StationaryFourthStream"):
            path = short + ".lean.txt"
            identity = self.put(folder + path, ("-- uncompiled snapshot " + short + "\n").encode())
            modules["P196.UniformSixRelaxationProbe." + short] = {
                "path": path, "source_sha256": identity["sha256"], "bytes": identity["bytes"]}
        value = {"status": "SOURCE_COMPLETE_UNCOMPILED", "modules": modules,
                 "prior_compiler_runs": 0, "prior_replay_runs": 0, "p196": "UNRESOLVED",
                 "original_relation": "N76UniformLeftTemporal.FourTailStep H false",
                 "accepted_dependency_receipt_commit": "a" * 40, "issue_comment": 17}
        name = folder + "SOURCE_MANIFEST.json"
        self.put(name, value)
        return name, value

    def objects(self):
        package = "research/checkpoints/serotine4-stationary-pathlift/publication/"
        value = {}
        for short in ("StationaryTripleCycle", "StationaryTripleProjection",
                      "StationaryTriplePathLift", "StationaryTripleFiniteLift"):
            module = "P196.UniformSixRelaxationProbe." + short
            source_path = "sources/" + module.replace(".", "/") + ".lean.txt"
            source = self.put(package + source_path, ("-- exact archived " + short + "\n").encode())
            payload = ("opaque retained object " + short).encode()
            encoded = base64.b64encode(gzip.compress(payload, mtime=0)) + b"\n"
            object_path = "objects/" + short + ".olean.gz.b64"
            encoding = self.put(package + object_path, encoded)
            value[short] = {"module": module, "source_path": source_path,
                "source_sha256": source["sha256"], "object_path": object_path,
                "object_sha256": hashlib.sha256(payload).hexdigest(), "object_bytes": len(payload),
                "encoding_sha256": encoding["sha256"], "encoding_bytes": encoding["bytes"],
                "new_result": short in {"StationaryTriplePathLift", "StationaryTripleFiniteLift"}}
        name = package + "objects/manifest.json"
        self.put(name, value)
        return name, value, package

    def test_uncompiled_sources_bind_all_bytes_without_acceptance_or_manifest_changes(self):
        name, value = self.sources()
        original = (self.root / name).read_bytes()
        result = audit_checkpoints.run()
        self.assertEqual(result["failure_count"], 0)
        self.assertEqual(len(result["records"]), 3)
        self.assertFalse(result["manifests"][0]["compiler_acceptance_claimed"])
        self.assertEqual((self.root / name).read_bytes(), original)
        row = next(iter(value["modules"].values()))
        self.put(str(Path(name).parent / row["path"]), b"-- changed candidate\n")
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_uncompiled_source_schema_rejects_optimism_unsafe_paths_and_compatibility_bypass(self):
        name, original = self.sources()
        variants = []
        for field, value in (("status", "passed"), ("prior_compiler_runs", True),
                             ("prior_replay_runs", 1), ("files", {})):
            item = json.loads(json.dumps(original))
            item[field] = value
            variants.append(item)
        for field, value in (("path", "../outside.lean.txt"), ("path", "WrongModule.lean.txt"), ("bytes", True)):
            item = json.loads(json.dumps(original))
            next(iter(item["modules"].values()))[field] = value
            variants.append(item)
        for value in variants:
            with self.subTest(value=value):
                self.put(name, value)
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_encoded_objects_bind_source_transport_and_decoded_bytes_without_acceptance(self):
        name, _, _ = self.objects()
        original = (self.root / name).read_bytes()
        result = audit_checkpoints.run()
        self.assertEqual(result["failure_count"], 0)
        self.assertEqual(result["status_counts"]["verified-decoded-object"], 4)
        self.assertEqual(len(result["records"]), 12)
        self.assertFalse(result["manifests"][0]["canonical_acceptance_claimed"])
        self.assertEqual((self.root / name).read_bytes(), original)

    def test_encoded_objects_reject_each_digest_and_length_independently(self):
        name, original, _ = self.objects()
        for field in ("source_sha256", "encoding_sha256", "object_sha256", "encoding_bytes", "object_bytes"):
            with self.subTest(field=field):
                value = json.loads(json.dumps(original))
                row = value["StationaryTriplePathLift"]
                row[field] = "0" * 64 if field.endswith("sha256") else row[field] + 1
                self.put(name, value)
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_encoded_objects_reject_aliases_and_changed_original_result_flags(self):
        name, original, _ = self.objects()
        for field, replacement in (("module", "P196.Other"), ("source_path", "../outside.lean.txt"),
                                   ("object_path", "objects/other.olean.gz.b64"),
                                   ("new_result", True), ("object_bytes", True),
                                   ("object_bytes", 64 * 1024 ** 2 + 1)):
            with self.subTest(field=field):
                value = json.loads(json.dumps(original))
                value["StationaryTripleCycle"][field] = replacement
                self.put(name, value)
                self.assertGreater(audit_checkpoints.run()["failure_count"], 0)
        value = json.loads(json.dumps(original))
        value["files"] = {}
        self.put(name, value)
        self.assertGreater(audit_checkpoints.run()["failure_count"], 0)

    def test_bad_encoding_fails_even_when_its_outer_digest_and_length_are_updated(self):
        name, original, package = self.objects()
        for payload in (b"not base64!\n", base64.b64encode(b"not a gzip stream") + b"\n"):
            with self.subTest(payload=payload):
                value = json.loads(json.dumps(original))
                row = value["StationaryTriplePathLift"]
                identity = self.put(package + row["object_path"], payload)
                row.update(encoding_sha256=identity["sha256"], encoding_bytes=identity["bytes"])
                self.put(name, value)
                result = audit_checkpoints.run()
                self.assertGreater(result["failure_count"], 0)
                self.assertTrue(any(r["role"] == "decoded-archived-object" and r["status"] == "digest-mismatch"
                                    for r in result["records"]))

    def test_missing_archived_source_or_encoding_never_uses_a_historical_fallback(self):
        for field in ("source_path", "object_path"):
            with self.subTest(field=field):
                _, value, package = self.objects()
                (self.root / (package + value["StationaryTriplePathLift"][field])).unlink()
                result = audit_checkpoints.run()
                self.assertGreater(result["failure_count"], 0)
                self.assertTrue(any(r["status"] == "missing" for r in result["records"]))


if __name__ == "__main__":
    unittest.main()
