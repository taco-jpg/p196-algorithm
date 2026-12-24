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
            generator = root / "reproduction/actual196_twenty_one_recovery_41ada/generate_negative_sources.py"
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


if __name__ == "__main__":
    unittest.main()
