"""Reconstruct one pending target over exact old verified inputs; no Lean here."""
from pathlib import Path, PurePosixPath
import gzip
import hashlib
import io
import json
import os
import subprocess
import sys
import tarfile

BASE = "9e9574f7c7ce57c4799163df489e5aa1fc84d4b6"
BRANCH = "research/05cba-strongphysical-only"
OLD_SCOPE = "reports/research/FixedTraceK4PhysicalGate"
SCOPE = "reports/research/UniformPrefixStrongPhysicalGate"
OLD_MANIFEST = "bab11884796a5fb859b76629e941e7fce07024ea098ff875b93909c9ae05dd4c"
OLD_ARCHIVE = "741909d1a24f08ec65942eb52ef348d0fb8aee21dbc5817a63cc402b22389caa"
EXTENSION = "9f0ac1cead073d418ad8e42d3e3985372103211b858b0402152692ab6b09e956"
RUNNER = "e7dd4ca9334b18ef81f1b823cd78ef054c7f05bdfe89af2cb4c8103cbe2a8f23"
ORIGINAL_LOCAL_CHECKER = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
TARGET = "P196.UniformPrefixCountermodel.StrongPhysical"
TARGET_SOURCE = "c98e2fee598fba7f67a260a86f1e58f2648d8b97c3705b3552e8c2b05e9c1d1d"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
EVIDENCE = "evidence/strongphysical_recovery/"
sha = lambda data: hashlib.sha256(data).hexdigest()


def load_parts(root, parts, byte_count, expected_sha):
    chunks = []
    for row in parts:
        path = PurePosixPath(row["path"])
        assert not path.is_absolute() and ".." not in path.parts
        data = (root / path).read_bytes()
        assert len(data) == row["bytes"] and sha(data) == row["sha256"], row["path"]
        chunks.append(data)
    packed = b"".join(chunks)
    assert len(packed) == byte_count and sha(packed) == expected_sha
    return packed


def read_archive(packed, pins):
    files = {}
    with tarfile.open(fileobj=io.BytesIO(packed), mode="r:gz") as archive:
        for member in archive:
            path = PurePosixPath(member.name)
            assert member.isfile() and not path.is_absolute() and ".." not in path.parts
            assert member.name not in files and member.name in pins, member.name
            data = archive.extractfile(member).read()
            assert sha(data) == pins[member.name], member.name
            files[member.name] = data
    assert set(files) == set(pins)
    return files


def validate_modules(modules, files, lexical):
    imports, banned_matches, meta_matches, strip = lexical
    prior, pending = [], []
    for module, row in modules.items():
        stem = "overlay/" + module.replace(".", "/")
        source = files[stem + ".lean"]
        assert sha(source) == row["source_sha256"], module
        text = source.decode()
        assert imports(text) == row["imports"], module
        assert not list(banned_matches(strip(text))) and not list(meta_matches(strip(text))), module
        assert all(d in modules for d in row["imports"] if d.startswith("P196.")), module
        if row["status"] == "previously_verified":
            obj = files[stem + ".olean"]
            assert obj and sha(obj) == row["olean_sha256"], module
            prior.append(module)
        else:
            assert row["status"] == "pending_target" and stem + ".olean" not in files
            pending.append(module)
    return prior, pending


def check_added_evidence(extension, modules, files):
    original = json.loads(files[EVIDENCE + "ORIGINAL_STRONG_DEPENDENCIES.json"])
    old_rows = {r["module"]: r for r in original["modules"]}
    for module, row in extension["delta_modules"].items():
        if row["status"] == "pending_target":
            assert module == TARGET and row["source_sha256"] == TARGET_SOURCE
            continue
        evidence = files[row["evidence_path"]]
        assert sha(evidence) == row["original_evidence_sha256"], module
        rec = json.loads(evidence)
        assert row["source_sha256"] == old_rows[module]["source_sha256"]
        if row.get("fresh_local_compile_replay_pass_reused"):
            assert rec["passed"] is True
            assert [s["step"] for s in rec["steps"]] == ["compile", "kernel_replay"]
            assert all(s["exit"] == 0 for s in rec["steps"])
            assert rec["checker_sha256"] == ORIGINAL_LOCAL_CHECKER
            assert rec["source_unchanged"] and rec["object_unchanged_during_replay"]
            assert rec["source_sha256"] == row["source_sha256"]
            assert rec["olean_sha256"] == rec["compiled_olean_sha256"] == row["olean_sha256"]
            assert all(set(a) <= ALLOWED for a in rec["axioms"].values())
            name = module.rsplit(".", 1)[1]
            if name == "Main":
                assert set(rec["axioms"]) == {"N76UniformPrefixCountermodel." + n for n in [
                    "every_original_phase", "temporal_prefix", "relaxed_nonuniform_exists",
                    "prefix_obligations_do_not_force_uniform", "rows_size", "nonuniform_first_column"]}
            else:
                assert name == "Strong" and rec["definitions_only"] and rec["axioms"] == {}
            for step in rec["steps"]:
                log = files[EVIDENCE + name + "/" + step["step"] + ".log"]
                assert sha(log) == step["log_sha256"]
            for dep, pins in rec["dependency_source_object_hashes"].items():
                assert modules[dep]["source_sha256"] == pins["source_sha256"], dep
                assert modules[dep]["olean_sha256"] == pins["object_sha256"], dep
        else:
            # Preserve old source receipts plus separately recorded object pins.
            # These are not new builds or fresh official replays.
            assert module.startswith("P196.UniformCapAccounting.")
            assert row["olean_sha256"] == old_rows[module]["object_sha256"]
            assert "COMPILED" in rec["status"]
            assert "REPLAY" in rec["status"] or "KERNEL" in rec["status"]
            if "modules" in rec:
                entry = next(r for r in rec["modules"] if r["module"] == module)
                assert entry["source_sha256"] == row["source_sha256"]
                assert all(set(a) <= ALLOWED for a in entry["axioms"].values())
            else:
                assert rec["module"] == module and rec["source_sha256"] == row["source_sha256"]
                for key in ["build_receipt", "official_replay_receipt"]:
                    name = Path(rec[key]).name
                    assert sha(files[EVIDENCE + "old_accounting/" + name]) == rec[key + "_sha256"]


def merge_inputs(old_bytes, extension_bytes, old_files, delta_files, lexical):
    assert sha(old_bytes) == OLD_MANIFEST and sha(extension_bytes) == EXTENSION
    old, extension = json.loads(old_bytes), json.loads(extension_bytes)
    assert old["archive_sha256"] == OLD_ARCHIVE
    assert old["runner_sha256"] == extension["runner_sha256"] == RUNNER
    assert extension["base_commit"] == BASE and extension["base_manifest_sha256"] == OLD_MANIFEST
    assert extension["official_checker_binary_sha256"] == ORIGINAL_LOCAL_CHECKER
    assert len(old["archive_parts"]) == 107 and len(old["archive_files"]) == 224
    assert len(old["pending_modules"]) == 6 and len(old["modules"]) == 104
    assert old["pending_modules"] == extension["excluded_original_pending_modules"]
    assert extension["pending_modules"] == [TARGET] and extension["target_endpoint_count"] == 6
    assert len(extension["delta_modules"]) == 8 and len(delta_files) == 48
    prior, pending = validate_modules(old["modules"], old_files, lexical)
    assert len(prior) == 98 and set(pending) == set(old["pending_modules"])
    config = json.loads(old_bytes)
    files = dict(old_files)
    for module in old["pending_modules"]:
        del config["modules"][module]
        del files["overlay/" + module.replace(".", "/") + ".lean"]
    assert not set(files) & set(delta_files)
    files.update(delta_files)
    assert not set(config["modules"]) & set(extension["delta_modules"])
    config["modules"].update(extension["delta_modules"])
    prior, pending = validate_modules(config["modules"], files, lexical)
    assert len(prior) == 105 and pending == [TARGET] and len(config["modules"]) == 106
    assert len(config["modules"][TARGET]["expected_endpoints"]) == 6
    assert not any(d in old["pending_modules"] for r in config["modules"].values() for d in r["imports"])
    check_added_evidence(extension, config["modules"], files)
    seen = set()
    def visit(module):
        for dep in config["modules"][module]["imports"]:
            if dep.startswith("P196.") and dep not in seen:
                seen.add(dep)
                visit(dep)
    visit(TARGET)
    assert len(seen) == 97 and TARGET not in seen
    return config, files


def deterministic_archive(files):
    buffer = io.BytesIO()
    with gzip.GzipFile(fileobj=buffer, mode="wb", mtime=0, compresslevel=6) as compressed:
        with tarfile.open(fileobj=compressed, mode="w|") as archive:
            for name, data in sorted(files.items()):
                entry = tarfile.TarInfo(name)
                entry.size, entry.mode, entry.mtime = len(data), 0o644, 0
                archive.addfile(entry, io.BytesIO(data))
    return buffer.getvalue()


def main():
    root = Path.cwd()
    scope, old_scope = root / SCOPE, root / OLD_SCOPE
    assert os.environ["GITHUB_REF_NAME"] == BRANCH
    assert subprocess.check_output(["git", "rev-parse", "HEAD^"], text=True).strip() == BASE
    old_bytes = (old_scope / "manifest.json").read_bytes()
    extension_bytes = (scope / "extension-manifest.json").read_bytes()
    assert sha(old_bytes) == OLD_MANIFEST and sha(extension_bytes) == EXTENSION
    old, extension = json.loads(old_bytes), json.loads(extension_bytes)
    assert sha((old_scope / "run_targets.py").read_bytes()) == RUNNER
    assert old["toolchain"] == "leanprover/lean4:v4.19.0"
    assert old["official_checker_commit"] == "e11f65c651edd58d68ba260015d2bfde5102cd7f"
    assert old["resource_limits"] == {"one_cpu": True, "lean_threads": 1,
        "address_space_bytes": 8589934592, "cpu_seconds_per_command": 1200,
        "wall_seconds_per_command": 1200}
    for path, want in old["protected_git_blobs"].items():
        assert subprocess.check_output(["git", "hash-object", path], text=True).strip() == want, path
    for path, want in old["protected_source_pins"].items():
        assert sha((root / path).read_bytes()) == want, path
    old_packed = load_parts(root, old["archive_parts"], old["archive_bytes"], OLD_ARCHIVE)
    old_files = read_archive(old_packed, old["archive_files"])
    delta_packed = load_parts(root, extension["delta_parts"], extension["delta_archive_bytes"], extension["delta_archive_sha256"])
    delta_files = read_archive(delta_packed, extension["delta_files"])
    del old_packed, delta_packed
    sys.path.insert(0, str(root / "tools"))
    from lean_source import imports, banned_matches, meta_matches, strip
    config, files = merge_inputs(old_bytes, extension_bytes, old_files, delta_files,
        (imports, banned_matches, meta_matches, strip))
    provenance = {
        "status": "EXACT_OLD_INPUTS_VALIDATED_ONLY_STRONGPHYSICAL_PENDING",
        "old_source_commit": BASE, "new_source_commit": os.environ["GITHUB_SHA"],
        "old_manifest_sha256": OLD_MANIFEST, "old_archive_sha256": OLD_ARCHIVE,
        "extension_manifest_sha256": EXTENSION,
        "delta_archive_sha256": extension["delta_archive_sha256"],
        "old_chunks_checked": 107, "old_payloads_checked": 224,
        "delta_chunks_checked": len(extension["delta_parts"]), "delta_payloads_checked": 48,
        "retained_previous_objects": 105, "actual_transitive_previous_imports": 97,
        "old_source_modules_checked": 104, "new_pending_modules": [TARGET],
        "old_module_compiles": 0, "old_module_replays": 0,
        "excluded_original_six_target_modules": old["pending_modules"],
        "original_six_target_run_untouched": 51547145834,
        "original_local_checker_receipt_hash": ORIGINAL_LOCAL_CHECKER,
        "fresh_checker_identity": "Pinned official source commit; actual binary hash is collected by the unchanged runner.",
        "old_accounting_provenance": "Original source receipts plus separately recorded byte-identical object pins; no new object replay claim.",
        "failed_local_attempts_preserved_as_failures": [1, 2],
        "runner_sha256": RUNNER, "P196_decided": False,
    }
    files["evidence/cloud_strongphysical/ORIGINAL_INPUT_MANIFEST.json"] = old_bytes
    files["evidence/cloud_strongphysical/EXTENSION_MANIFEST.json"] = extension_bytes
    files["evidence/cloud_strongphysical/PROVENANCE.json"] = (json.dumps(provenance, indent=2) + "\n").encode()
    packed = deterministic_archive(files)
    archive_path = scope / "generated-input.tar.gz"
    archive_path.write_bytes(packed)
    config.pop("active_strongphysical_excluded", None)
    config.update(status="RECONSTRUCTED_INPUTS_PENDING_TARGET_GATE", branch=BRANCH,
        parent_commit=BASE, pending_modules=[TARGET], already_verified_local_targets=[],
        current_target_endpoint_count=6, archive_sha256=sha(packed), archive_bytes=len(packed),
        archive_parts=[{"path": str(archive_path.relative_to(root)), "sha256": sha(packed), "bytes": len(packed)}],
        archive_files={name: sha(data) for name, data in sorted(files.items())},
        claim_scope="Only StrongPhysical receives a new compile, official replay and six endpoint audits. All 105 prior objects are reused without compilation or replay; the original six symbolic targets are excluded.",
        cloud_reconstruction_provenance=provenance, P196_decided=False)
    manifest_path = scope / "generated-manifest.json"
    manifest_path.write_text(json.dumps(config, indent=2) + "\n")
    pins = dict(provenance, generated_manifest_sha256=sha(manifest_path.read_bytes()),
        generated_archive_sha256=sha(packed), generated_archive_bytes=len(packed),
        generated_archive_payloads=len(files), generated_manifest_path=str(manifest_path.relative_to(root)),
        target_module_count=1, target_endpoint_count=6)
    (scope / "NEW_INPUT_PINS.json").write_text(json.dumps(pins, indent=2) + "\n")
    print("P196_STRONGPHYSICAL_INPUT_PINS_BEGIN")
    print(json.dumps(pins, indent=2))
    print("P196_STRONGPHYSICAL_INPUT_PINS_END")


if __name__ == "__main__":
    main()
