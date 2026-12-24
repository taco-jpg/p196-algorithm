"""Restore authenticated peer outputs without writing replay-ledger entries."""
import argparse, hashlib, io, json, os, stat, tarfile
from pathlib import Path, PurePosixPath

REPORT = Path("reports/research/W20ScalarT240OuterJoint53To61")
ARCHIVE_SHA = "382f60040c940391faf167dad89ef3b7b4c25b2bd55bcad7d7cc37707f895b64"
ARCHIVE_BYTES = 278920
PINS = (
    ("verification.json", "03ed279b118bd7e9fb120981430fd7b9d79ea32d438b15ce689bbe8947c6d3a8",
     "eae1efdeedf824aa795c7ab8eff11713138589dc", 0, 2),
    ("integration-verification.json", "090d536d7a84cf9cb85f67c09b737e54f16f69599baec6dedcac79e0fdc2d537",
     "ccd28a633061c7025e2440ad6ce7cc52ffdc84c0", 2, 0),
)
EXPECTED = {
    "P196.W20ScalarT240.OuterJoint53To61": "ea45e28350fd5854e2bba0ad0cc04de6156c9821c416039dede8d031150ebada",
    "P196.W20ScalarT240.OuterJoint53To61Finite": "4df52b6fd87e1d40cc6ac31fd38e0aa4c912ca7a5577ce4fa8221fa10c5f2217",
}
ALLOWED = {"Classical.choice", "Quot.sound", "propext"}
PROJECT = "W20ScalarT240OuterJoint53To61"
SUFFIXES = (".olean", ".ilean", ".trace")

def digest(data):
    return hashlib.sha256(data).hexdigest()

def require(ok, message):
    if not ok:
        raise SystemExit(message)

def pinned_receipt(pin):
    name, expected_sha, source, reused, replayed = pin
    raw = (REPORT / name).read_bytes()
    require(digest(raw) == expected_sha, "Peer receipt bytes differ: " + name)
    r = json.loads(raw)
    require(r["status"] == "passed" and r["errors"] == [] and r["source_commit"] == source,
            "Peer receipt was not accepted.")
    require(set(r["requested_build_modules"]) == set(EXPECTED)
            and r["requested_audit_projects"] == [PROJECT], "Peer receipt scope differs.")
    require(set(r["allowed_axioms"]) == ALLOWED, "Peer axiom policy differs.")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        require(r["phases"][phase]["status"] == "passed"
                and not r["phases"][phase].get("errors", []), "Peer phase did not pass: " + phase)
    kr = r["phases"]["kernel_replay"]
    require(kr["accepted_module_keys"] == EXPECTED and kr["module_count"] == 2
            and kr["incomplete_count"] == 0 and kr["accepted_unchanged_count"] == reused
            and kr["requested_replay_count"] == replayed, "Peer replay identity differs.")
    require(r["phases"]["build"]["selected_module_count"] == 2
            and r["phases"]["build"]["returncode"] == 0
            and r["phases"]["axioms"]["endpoint_entries_checked"] == 3,
            "Peer build or endpoint coverage differs.")
    require(set(r["endpoint_audits"]) == {PROJECT}, "Peer audit groups differ.")
    audit = r["endpoint_audits"][PROJECT]
    require(len(audit["requested"]) == 3
            and set(audit["requested"]) == set(audit["observed_axioms"])
            and all(set(xs) <= ALLOWED for xs in audit["observed_axioms"].values()),
            "Peer endpoint axiom audit differs.")
    return r

def safe_output(root, relative):
    parts = PurePosixPath(relative)
    require(not parts.is_absolute() and ".." not in parts.parts, "Unsafe peer output path.")
    require(parts.parts[:2] == ("lean", ".lake"), "Peer output escaped the cache.")
    path = root
    for part in parts.parts[:-1]:
        path = path / part
        require(not path.is_symlink(), "Peer output parent is a symlink: " + str(path))
        path.mkdir(exist_ok=True)
        require(path.is_dir(), "Peer output parent is not a directory.")
    target = path / parts.name
    require(not target.is_symlink(), "Peer output target is a symlink.")
    if target.exists():
        require(stat.S_ISREG(target.lstat().st_mode), "Peer output target is not regular.")
    target.resolve().relative_to(root / "lean" / ".lake")
    return target

def atomic_write(target, data):
    if target.exists() and target.read_bytes() == data:
        return False
    temporary = target.with_name("." + target.name + ".peer-import-" + str(os.getpid()) + ".tmp")
    created = False
    try:
        with temporary.open("xb") as stream:
            created = True
            stream.write(data)
        require(digest(temporary.read_bytes()) == digest(data), "Peer output staging changed.")
        os.chmod(temporary, 0o644)
        os.replace(temporary, target)
        return True
    finally:
        if created and temporary.exists():
            temporary.unlink()

def safe_report(root, name):
    temporary_root = Path(os.environ["RUNNER_TEMP"])
    require(temporary_root.is_dir() and not temporary_root.is_symlink(),
            "RUNNER_TEMP must be a real directory.")
    temporary_root = temporary_root.resolve()
    destination = Path(name)
    require(destination.is_absolute(), "Peer report path must be absolute.")
    try:
        relative = destination.relative_to(temporary_root)
    except ValueError:
        raise SystemExit("Peer report must be under RUNNER_TEMP.")
    require(relative.parts and ".." not in relative.parts,
            "Peer report escaped RUNNER_TEMP.")
    require(not destination.resolve().is_relative_to(root),
            "Peer report must stay outside the checkout and its cache.")
    parent = temporary_root
    for part in relative.parts[:-1]:
        parent = parent / part
        require(not parent.is_symlink(), "Peer report parent is a symlink.")
        parent.mkdir(exist_ok=True)
        require(parent.is_dir(), "Peer report parent is not a directory.")
    require(not destination.is_symlink(), "Peer report target is a symlink.")
    if destination.exists():
        require(stat.S_ISREG(destination.lstat().st_mode), "Peer report target is not regular.")
    destination.resolve().relative_to(temporary_root)
    return destination

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--report", required=True)
    args = ap.parse_args()
    root = Path.cwd().resolve()
    destination = safe_report(root, args.report)
    receipts = [pinned_receipt(pin) for pin in PINS]
    toolchain = Path("lean/lean-toolchain").read_text().strip()
    for receipt in receipts:
        require(receipt["toolchain"] == toolchain, "Peer pinned toolchain differs.")
        require(digest(Path("tools/verify.py").read_bytes()) == receipt["verification_script_sha256"]
                and digest(Path("tools/lean_source.py").read_bytes())
                    == receipt["verification_support_sha256"]["lean_source.py"],
                "Peer canonical verifier/support differs.")
    archive = (REPORT / "accepted-objects.tar.gz").read_bytes()
    require(len(archive) == ARCHIVE_BYTES and digest(archive) == ARCHIVE_SHA,
            "Permanent accepted peer archive differs.")
    needed = set()
    for module in EXPECTED:
        stem = module.replace(".", "/")
        needed.add("lean/" + stem + ".lean")
        needed.update("lean/.lake/build/lib/lean/" + stem + ext for ext in SUFFIXES)
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:gz") as packed:
        members = packed.getmembers()
        require(len(members) == 9 and {m.name for m in members} == needed | {"manifest.json"},
                "Peer archive membership differs.")
        require(all(m.isfile() for m in members), "Peer archive contains a nonregular member.")
        manifest = json.load(packed.extractfile("manifest.json"))
        require(manifest["source_commit"] == PINS[0][2], "Peer archive source differs.")
        declared = {item["path"]: item for item in manifest["files"]}
        require(set(declared) == needed and len(manifest["files"]) == 8,
                "Peer archive file manifest differs.")
        data = {name: packed.extractfile(name).read() for name in needed}
    for name, raw in data.items():
        require(len(raw) == declared[name]["bytes"] and digest(raw) == declared[name]["sha256"],
                "Peer archived file differs: " + name)
    restore = {}
    for module, key in EXPECTED.items():
        stem = module.replace(".", "/")
        source = "lean/" + stem + ".lean"
        require(Path(source).read_bytes() == data[source], "Current peer source differs: " + module)
        require(all(digest(data[source]) == r["source_modules_sha256"][module] for r in receipts),
                "Peer source receipt differs.")
        base = "lean/.lake/build/lib/lean/" + stem
        require(digest(toolchain.encode() + data[base + ".olean"] + data[base + ".trace"]) == key,
                "Peer actual archived object key differs: " + module)
        restore.update({base + ext: data[base + ext] for ext in SUFFIXES})
    ledger_path = Path("lean/.lake/kernel-replay-ok.json")
    before = ledger_path.read_bytes() if ledger_path.exists() else None
    ledger = json.loads(before) if before is not None else {}
    require(isinstance(ledger, dict), "Existing replay ledger has an invalid shape.")
    changed = []
    for name, raw in sorted(restore.items()):
        if atomic_write(safe_output(root, name), raw):
            changed.append(name)
    require((ledger_path.read_bytes() if ledger_path.exists() else None) == before,
            "Peer object restoration unexpectedly changed the replay ledger.")
    for name, raw in restore.items():
        require(Path(name).read_bytes() == raw, "Restored peer output differs: " + name)
    result = {
        "schema": 1, "status": "authenticated-peer-objects-restored-canonical-verification-required",
        "archive_sha256": ARCHIVE_SHA, "archive_compressed_bytes": ARCHIVE_BYTES,
        "expanded_catalog_bytes": 883821, "archive_members": 9, "source_files": 2, "output_files": 6,
        "original_source_commit": PINS[0][2], "integration_source_commit": PINS[1][2],
        "current_source_commit": os.environ.get("GITHUB_SHA"),
        "original_receipt_sha256": PINS[0][1], "integration_receipt_sha256": PINS[1][1],
        "changed_output_paths": changed, "replay_ledger_modified": False,
        "ledger_sha256_before": digest(before) if before is not None else None,
        "ledger_sha256_after": digest(before) if before is not None else None,
        "modules": {m: {"actual_object_key": k, "actual_saved_ledger_key": ledger.get(m),
                        "actual_object_and_saved_ledger_match": ledger.get(m) == k}
                    for m, k in EXPECTED.items()},
        "missing_peer_ledger_keys_require_fresh_canonical_replay_if_selected": True,
        "no_key_synthesized_from_receipts": True,
    }
    atomic_write(destination, (json.dumps(result, indent=2, sort_keys=True) + "\n").encode())
    print(json.dumps(result, sort_keys=True))

if __name__ == "__main__":
    main()
