"""Reconstruct fourteen pending targets over exact old verified inputs; no Lean here."""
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
BRANCH = "research/05cba-head-arithmetic-repair1"
OLD_SCOPE = "reports/research/FixedTraceK4PhysicalGate"
SCOPE = "reports/research/UniformHeadZeroArithmeticRepair1Gate"
OLD_MANIFEST = "bab11884796a5fb859b76629e941e7fce07024ea098ff875b93909c9ae05dd4c"
OLD_ARCHIVE = "741909d1a24f08ec65942eb52ef348d0fb8aee21dbc5817a63cc402b22389caa"
RUNNER = "e7dd4ca9334b18ef81f1b823cd78ef054c7f05bdfe89af2cb4c8103cbe2a8f23"
SPECS_SHA256 = "6f1a56c1421a8effb88dd7554b88ea6b9371228d3959f554e88411a6e014b55f"
ORIGINAL_ARITHMETIC = "13907e4637f750d91c242da7801ea80adda619a2c9f8789f929b6c282fc931ca"
PREFIX = "P196.UniformHeadZeroCut."
ORDER = ["ArithmeticDefs"] + ["Predecessor" + str(i) for i in range(227,219,-1)] + [
    "Arithmetic", "Window", "Main", "Physical", "Thin"]
EXCLUDED = [
    "P196.UniformRightCapCorner.EvenArithmetic",
    "P196.UniformRightCapCorner.EvenHead",
    PREFIX + "Arithmetic", PREFIX + "Window", PREFIX + "Main", PREFIX + "Physical"]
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

def signature(source, phase):
    start = source.index("theorem predecessor_" + str(phase) + " ")
    return source[start:source.index(" := by\n", start)]

def merge_inputs(old_bytes, specs_bytes, old_files, new_sources, lexical):
    assert sha(old_bytes) == OLD_MANIFEST and sha(specs_bytes) == SPECS_SHA256
    old, specs = json.loads(old_bytes), json.loads(specs_bytes)
    assert old["archive_sha256"] == OLD_ARCHIVE and old["runner_sha256"] == RUNNER
    assert len(old["archive_parts"]) == 107 and len(old["archive_files"]) == 224
    assert len(old["modules"]) == 104 and old["pending_modules"] == EXCLUDED
    assert [s["module"] for s in specs] == [PREFIX + n for n in ORDER]
    assert len(specs) == len({s["module"] for s in specs}) == 14
    assert set(new_sources) == {s["module"] for s in specs}
    prior, pending = validate_modules(old["modules"], old_files, lexical)
    assert len(prior) == 98 and set(pending) == set(EXCLUDED)
    original = old_files["overlay/P196/UniformHeadZeroCut/Arithmetic.lean"]
    assert sha(original) == ORIGINAL_ARITHMETIC
    original_text = original.decode()
    prefix = original_text[:original_text.index("theorem predecessor_227")]
    assert new_sources[PREFIX + "ArithmeticDefs"].decode() == prefix + "end N76UniformHeadZeroCut\n"
    statement_pins = {}
    for phase in range(227,219,-1):
        before = signature(original_text, phase)
        after = signature(new_sources[PREFIX + "Predecessor" + str(phase)].decode(), phase)
        assert after == before, phase
        statement_pins[str(phase)] = sha(before.encode())
    for name in ["Window", "Main", "Physical"]:
        assert new_sources[PREFIX + name] == old_files["overlay/P196/UniformHeadZeroCut/" + name + ".lean"]
    config = json.loads(old_bytes)
    files = dict(old_files)
    for module in EXCLUDED:
        del config["modules"][module]
        del files["overlay/" + module.replace(".", "/") + ".lean"]
    for spec in specs:
        module = spec["module"]
        assert module not in config["modules"]
        source = new_sources[module]
        assert sha(source) == spec["sha256"]
        assert len(source) == spec["bytes"]
        assert hashlib.sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest() == spec["git_blob"]
        files["overlay/" + module.replace(".", "/") + ".lean"] = source
        config["modules"][module] = {
            "status": "pending_target", "source_sha256": spec["sha256"],
            "imports": spec["imports"], "expected_endpoints": spec["endpoints"]}
    prior, pending = validate_modules(config["modules"], files, lexical)
    assert len(prior) == 98 and len(config["modules"]) == 112
    assert pending == [PREFIX + n for n in ORDER]
    assert len(files) == 232
    assert sum(len(s["endpoints"]) for s in specs) == 22
    assert len({e for s in specs for e in s["endpoints"]}) == 14
    known = set(prior)
    for module in pending:
        assert all(d in known for d in config["modules"][module]["imports"] if d.startswith("P196.")), module
        known.add(module)
    assert known == set(config["modules"])
    assert all(n not in config["modules"] for n in EXCLUDED[:2])
    assert PREFIX + "AllWidth" not in config["modules"] and PREFIX + "SmallWidth" not in config["modules"]
    return config, files, statement_pins

def deterministic_archive(files):
    buffer = io.BytesIO()
    with gzip.GzipFile(fileobj=buffer, mode="wb", mtime=0, compresslevel=6) as compressed:
        with tarfile.open(fileobj=compressed, mode="w|") as archive:
            for name, data in sorted(files.items()):
                entry = tarfile.TarInfo(name)
                entry.size, entry.mode, entry.mtime = len(data), 0o644, 0
                archive.addfile(entry, io.BytesIO(data))
    return buffer.getvalue()

def emit_inputs(root, old_bytes, specs_bytes, config, files, statement_pins, source_commit):
    scope = root / SCOPE
    provenance = {
        "status": "EXACT_OLD_INPUTS_VALIDATED_FOURTEEN_NEW_TARGETS_PENDING",
        "old_source_commit": BASE, "new_source_commit": source_commit,
        "old_manifest_sha256": OLD_MANIFEST, "old_archive_sha256": OLD_ARCHIVE,
        "target_specs_sha256": SPECS_SHA256, "old_chunks_checked": 107,
        "old_archive_payloads_checked": 224, "old_source_modules_checked": 104,
        "unchanged_previously_verified_objects": 98,
        "new_pending_modules": [PREFIX + n for n in ORDER],
        "endpoint_audit_entries": 22, "unique_endpoint_declarations": 14,
        "old_module_compiles": 0, "old_module_replays": 0,
        "excluded_original_pending_modules": EXCLUDED,
        "original_failed_source_sha256": ORIGINAL_ARITHMETIC,
        "original_failure_run_preserved": 51547145834,
        "original_failure_declaration": "UNKNOWN",
        "definitions_prefix_exact_original": True,
        "unchanged_public_statement_sha256": statement_pins,
        "unchanged_downstream_sources": ["Window", "Main", "Physical"],
        "standalone_smallwidth_and_upper_gate_untouched": True,
        "allwidth_consumer_excluded": True,
        "runner_sha256": RUNNER, "P196_decided": False}
    files["evidence/arithmetic_repair1/ORIGINAL_INPUT_MANIFEST.json"] = old_bytes
    files["evidence/arithmetic_repair1/TARGET_SPECS.json"] = specs_bytes
    files["evidence/arithmetic_repair1/PROVENANCE.json"] = (json.dumps(provenance, indent=2) + "\n").encode()
    assert len(files) == 235
    packed = deterministic_archive(files)
    archive_path = scope / "generated-input.tar.gz"
    archive_path.write_bytes(packed)
    config.update(
        status="RECONSTRUCTED_INPUTS_PENDING_TARGET_GATE",
        branch=BRANCH, parent_commit=BASE,
        pending_modules=[PREFIX + n for n in ORDER],
        already_verified_local_targets=[], current_target_endpoint_count=22,
        archive_sha256=sha(packed), archive_bytes=len(packed),
        archive_parts=[{"path": str(archive_path.relative_to(root)), "sha256": sha(packed), "bytes": len(packed)}],
        archive_files={name: sha(data) for name,data in sorted(files.items())},
        claim_scope="Fourteen new modules only, 22 endpoint audit entries for 14 unique declarations; 98 exact previous objects reused without compilation or replay. Passed Even modules and the AllWidth/SmallWidth consumers are excluded.",
        cloud_reconstruction_provenance=provenance, P196_decided=False)
    manifest_path = scope / "generated-manifest.json"
    manifest_path.write_text(json.dumps(config, indent=2) + "\n")
    pins = dict(provenance,
        generated_manifest_sha256=sha(manifest_path.read_bytes()),
        generated_archive_sha256=sha(packed), generated_archive_bytes=len(packed),
        generated_archive_payloads=len(files),
        generated_manifest_path=str(manifest_path.relative_to(root)),
        target_module_count=14, target_endpoint_audit_entries=22)
    (scope / "NEW_INPUT_PINS.json").write_text(json.dumps(pins, indent=2) + "\n")
    return pins

def main():
    root = Path.cwd()
    scope, old_scope = root / SCOPE, root / OLD_SCOPE
    assert os.environ["GITHUB_REF_NAME"] == BRANCH
    assert subprocess.check_output(["git", "rev-parse", "HEAD^"], text=True).strip() == BASE
    old_bytes = (old_scope / "manifest.json").read_bytes()
    specs_bytes = (scope / "TARGET_SPECS.json").read_bytes()
    assert sha(old_bytes) == OLD_MANIFEST and sha(specs_bytes) == SPECS_SHA256
    old, specs = json.loads(old_bytes), json.loads(specs_bytes)
    assert sha((old_scope / "run_targets.py").read_bytes()) == RUNNER
    assert old["toolchain"] == "leanprover/lean4:v4.19.0"
    assert old["official_checker_commit"] == "e11f65c651edd58d68ba260015d2bfde5102cd7f"
    assert old["resource_limits"] == {"one_cpu": True, "lean_threads": 1,
        "address_space_bytes": 8589934592, "cpu_seconds_per_command": 1200,
        "wall_seconds_per_command": 1200}
    for path,want in old["protected_git_blobs"].items():
        assert subprocess.check_output(["git", "hash-object", path], text=True).strip() == want, path
    for path,want in old["protected_source_pins"].items():
        assert sha((root / path).read_bytes()) == want, path
    packed = load_parts(root, old["archive_parts"], old["archive_bytes"], OLD_ARCHIVE)
    old_files = read_archive(packed, old["archive_files"])
    del packed
    new_sources = {}
    for spec in specs:
        path = PurePosixPath(spec["file"])
        assert path.name == path.as_posix() and path.name == spec["module"].rsplit(".",1)[1] + ".lean"
        source = (scope / path).read_bytes()
        assert sha(source) == spec["sha256"] and len(source) == spec["bytes"]
        assert subprocess.check_output(["git", "hash-object", str(scope / path)], text=True).strip() == spec["git_blob"]
        new_sources[spec["module"]] = source
    sys.path.insert(0, str(root / "tools"))
    from lean_source import imports, banned_matches, meta_matches, strip
    config, files, statement_pins = merge_inputs(old_bytes, specs_bytes, old_files, new_sources,
        (imports, banned_matches, meta_matches, strip))
    pins = emit_inputs(root, old_bytes, specs_bytes, config, files, statement_pins, os.environ["GITHUB_SHA"])
    print("P196_ARITHMETIC_REPAIR_INPUT_PINS_BEGIN")
    print(json.dumps(pins, indent=2))
    print("P196_ARITHMETIC_REPAIR_INPUT_PINS_END")

if __name__ == "__main__":
    main()
