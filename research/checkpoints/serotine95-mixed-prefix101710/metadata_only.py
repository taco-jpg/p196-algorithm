#!/usr/bin/env python3
"""Metadata only; preserve accepted mathematics and export actual catalog bytes."""
from pathlib import Path
import base64, hashlib, json, os, shutil, subprocess, sys, tarfile, time, traceback
sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
ANCHOR = "6a7daf80b1b719deeeb41d3cf6160a83e6614433"
INPUT_MAIN = "e8a9f3dc37d6edb9a1e6b8ff240dd79fc0eec16e"
SOURCE_CHECKPOINT = "b96e302f44d21bcaa86bea4b656ec7132ba63135"
NATIVE_SOURCE = "c3a0658a2f4add89f083e401041dca8bf2b9e506"
PROOF = HERE / "accepted/run-51662616406-1"
OUT = Path(os.environ["RUNNER_TEMP"]) / "r95-metadata"
OUT.mkdir(parents=True, exist_ok=True)
SCOPE = "P196.Actual196NongrowthAdjacency.MixedPrefix101710"
MODULES = {SCOPE + "." + p for p in ("Growth", "Inverse", "Consumer", "Sharpness", "Orbit")}
ARCHIVE_SHA = "c11c4b254527a397374944c815adcf0e4296545de5a45d6499a7460bda795f4a"
REPORT_SHA = "f1a86e89a415fccc205cf7fefe81f8d65565fcf970d8e11ca5d61daf3b25e6b5"
TOOLCHAIN = "leanprover/lean4:v4.19.0"
DEPENDENCY_SOURCE_SHAS = {
    "P196.Foundations.LychrelDigitSums": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction": "16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da",
    "P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix": "f9e2424ee00c27179d752c52c7d8f779f3f9c9f6d95cbd2a34060d2eb49693f6",
}
checks = []
verified_tree_sha = None

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args])

def save(name, value):
    (OUT / name).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

def unchanged():
    subprocess.run(
        ["git", "-C", str(ROOT), "diff", "--exit-code", ANCHOR, "--",
         "lean", "tools", str(PROOF.relative_to(ROOT)),
         str((HERE / "attempts").relative_to(ROOT)),
         str((HERE / "metadata-failures").relative_to(ROOT)),
         "research/checkpoints/serotine95-outer11-scalar-support",
         "research/checkpoints/serotine95-outer11-automatic-history",
         ".github/workflows/verify.yml",
         ".github/workflows/research-serotine95-full.yml"],
        check=True, stdout=subprocess.DEVNULL)

def check_original_proof():
    unchanged()
    accepted_bytes = (PROOF / "Acceptance.json").read_bytes()
    accepted = json.loads(accepted_bytes)
    assert accepted["status"] == "PASS"
    assert accepted["source_commit"] == NATIVE_SOURCE
    assert set(accepted["bindings"]) == MODULES
    assert len(accepted["endpoints"]) == 16
    archive = PROOF / "actual-evidence.tar.gz"
    assert archive.stat().st_size == 1266186
    assert sha(archive.read_bytes()) == ARCHIVE_SHA
    assert (ROOT / "lean/lean-toolchain").read_text().strip() == TOOLCHAIN
    dependencies = {}
    for module, expected in DEPENDENCY_SOURCE_SHAS.items():
        source = ROOT / "lean" / (module.replace(".", "/") + ".lean")
        actual = sha(source.read_bytes())
        assert actual == expected, "Accepted dependency source changed: " + module
        dependencies[module] = actual
    with tarfile.open(archive, "r:gz") as tar:
        def member(name):
            info = tar.getmember(name)
            assert info.isfile(), name
            stream = tar.extractfile(info)
            assert stream is not None, name
            return stream.read()
        assert json.loads(member("accepted-target.json")) == accepted
        report_bytes = member("r95-full-verification.json")
        assert sha(report_bytes) == REPORT_SHA
        report = json.loads(report_bytes)
        assert report["status"] == "passed"
        assert report["source_commit"] == NATIVE_SOURCE
        assert set(report["requested_build_modules"]) == MODULES
        for module, binding in accepted["bindings"].items():
            rel = module.replace(".", "/")
            source = "lean/" + rel + ".lean"
            obj = member("lean/.lake/build/lib/lean/" + rel + ".olean")
            trace = member("lean/.lake/build/lib/lean/" + rel + ".trace")
            assert (ROOT / source).read_bytes() == member(source)
            assert sha(member(source)) == binding["source_sha256"]
            assert sha(obj) == binding["object_sha256"]
            assert sha(trace) == binding["trace_sha256"]
            key = sha(TOOLCHAIN.encode() + obj + trace)
            assert key == binding["actual_replay_key"]
            assert report["phases"]["kernel_replay"]["accepted_module_keys"][module] == key
    save("accepted-evidence-binding.json", {
        "status": "passed", "anchor": ANCHOR,
        "original_mathematical_source": NATIVE_SOURCE, "original_native_run": 51662616406,
        "archive_sha256": ARCHIVE_SHA, "acceptance_sha256": sha(accepted_bytes),
        "canonical_report_sha256": REPORT_SHA, "module_count": 5,
        "endpoint_count": 16, "objects_read_from_archive_only": True,
        "dependency_source_sha256": dependencies})

def run(command):
    number = len(checks) + 1
    started = time.monotonic()
    stdout = OUT / f"check-{number:02d}.stdout.log"
    stderr = OUT / f"check-{number:02d}.stderr.log"
    timed_out = False
    with stdout.open("wb") as out, stderr.open("wb") as err:
        try:
            rc = subprocess.run(command, cwd=ROOT, stdout=out, stderr=err, timeout=1200).returncode
        except subprocess.TimeoutExpired:
            rc, timed_out = 124, True
    checks.append({
        "command": command, "returncode": rc, "timeout": timed_out,
        "elapsed_seconds": time.monotonic() - started,
        "stdout": stdout.name, "stderr": stderr.name,
        "stdout_sha256": sha(stdout.read_bytes()), "stderr_sha256": sha(stderr.read_bytes())})
    save("checks.json", checks)
    print("R95_METADATA_CHECK "+json.dumps(checks[-1]), flush=True)
    if rc:
        print(stdout.read_text(errors="replace")[-10000:],flush=True)
        print(stderr.read_text(errors="replace")[-10000:],flush=True)

status, error = "failed", None
try:
    check_original_proof()
    commands = [
        ["python3", str((HERE / "fetch_snapshot_refs.py").relative_to(ROOT))],
        ["python3", "-B", "-m", "unittest", "discover", "-s", "tools", "-p", "test_*.py"],
        ["python3", "tools/research_catalog.py", "--write"],
        ["python3", "tools/research_catalog.py", "--check"],
        ["python3", "tools/check_references.py", "--check"],
        ["python3", "tools/audit_checkpoints.py", "--check"],
        ["python3", "tools/audit_preservation.py", "--check"]]
    for command in commands:
        run(command)
    unchanged()
    sys.path.insert(0, str(ROOT / "tools"))
    from research_catalog import OUTPUTS
    changed = set(git("diff", "--name-only", "HEAD", "--").decode().splitlines())
    untracked = set(git("ls-files", "--others", "--exclude-standard").decode().splitlines())
    assert changed | untracked <= set(OUTPUTS), (
        "Unexpected working-tree changes", sorted(changed | untracked))
    catalog_write = next(c for c in checks if c["command"] == ["python3", "tools/research_catalog.py", "--write"])
    catalog_check = next(c for c in checks if c["command"] == ["python3", "tools/research_catalog.py", "--check"])
    catalog_ready = catalog_write["returncode"] == 0 and catalog_check["returncode"] == 0
    save("catalog-generation.json", {
        "status": "generated-and-checked" if catalog_ready else "not-generated",
        "write_returncode": catalog_write["returncode"],
        "check_returncode": catalog_check["returncode"],
        "inherited_catalog_bytes_exported_as_generated": False})
    if catalog_ready:
        generated = {}
        for rel in OUTPUTS:
            source = ROOT / rel
            destination = OUT / "payload" / rel
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, destination)
            generated[rel] = {"bytes": source.stat().st_size,
                              "sha256": sha(source.read_bytes()), "changed": rel in changed}
        save("generated-files.json", generated)
        (OUT / "catalog.patch").write_bytes(git("diff", "--binary", "HEAD", "--", *OUTPUTS))
    status = "passed" if all(c["returncode"] == 0 for c in checks) else "failed"
    if status == "passed":
        subprocess.run(["git", "-C", str(ROOT), "add", "--", *OUTPUTS], check=True)
        verified_tree_sha = git("write-tree").decode().strip()
except Exception as exc:
    status = "failed"
    error = repr(exc)
    (OUT/"exception.log").write_text(traceback.format_exc())
finally:
    result = {
        "status": status, "error": error, "source_commit": git("rev-parse", "HEAD").decode().strip(),
        "anchor": ANCHOR, "input_main": INPUT_MAIN, "source_checkpoint": SOURCE_CHECKPOINT,
        "original_mathematical_source": NATIVE_SOURCE, "checks": checks,
        "verified_tree_sha": verified_tree_sha,
        "new_lean_builds": 0, "new_kernel_replays": 0,
        "remote_refs_modified": False, "p196": "UNRESOLVED"}
    save("actual_metadata_results.json", result)
    print("R95_METADATA_RESULT "+json.dumps(result), flush=True)
    save("artifact-bindings.json", {
        "files": {str(p.relative_to(OUT)): {"bytes":p.stat().st_size,"sha256":sha(p.read_bytes())}
                  for p in OUT.rglob("*") if p.is_file()}})
    bundle = OUT.parent / "r95-metadata-evidence.tar.gz"
    with tarfile.open(bundle,"w:gz") as tar:
        for path in sorted(OUT.rglob("*")):
            if path.is_file(): tar.add(path,arcname=str(path.relative_to(OUT)),recursive=False)
    raw = bundle.read_bytes()
    print("R95_METADATA_BUNDLE "+json.dumps({"bytes":len(raw),"sha256":sha(raw)}),flush=True)
    encoded = base64.b64encode(raw).decode()
    for i in range(0,len(encoded),6000): print("R95_METADATA_B64 "+encoded[i:i+6000],flush=True)

raise SystemExit(0 if status == "passed" else 1)
