"""Optional exact-artifact intake; tools/verify.py remains the only verifier."""
import hashlib, json, os, re, subprocess, sys, tarfile, urllib.error, urllib.request
from pathlib import Path, PurePosixPath

REPORT = Path("reports/research/W20WindowReconciliation")
EXPECTED = {"P196.W20ScalarT240." + name for name in (
    "PrefixTransport", "PrefixWindow45", "PrefixWindowCaps", "WidthFour",
    "PrefixWindowNoWidth", "PrefixWindowProfileNoWidth", "WidthFive", "SavedPrefixNoWidth",
    "PrefixWindowTable", "PrefixWindowForward", "PrefixWindowForwardTable",
    "PrefixWindowEdges", "PrefixWindowEdgeTable", "SavedFiveCuts", "SavedFiveThreeCuts",
    "SavedFiveSpecial52", "SavedFivePhase53", "SavedFiveValues", "SavedFiveCarry",
    "PrefixWindowRefined", "PrefixWindowRefinedTable")}
ALLOWED = {"Classical.choice", "Quot.sound", "propext"}
WORKFLOW = ".github/workflows/research-w20-window-profile.yml"
BRANCH = "research/494839-w20-window-profile"
PROJECTS = {"W20PrefixTransport", "W20PrefixWindow45", "W20PrefixWindowForward",
            "W20PrefixWindowEdges", "W20SavedFiveCuts", "W20PrefixWindowRefined"}

def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()

def load(path):
    return json.loads(Path(path).read_text())

def object_key(module, toolchain):
    base = Path("lean/.lake/build/lib/lean").joinpath(*module.split("."))
    olean, trace = Path(str(base) + ".olean"), Path(str(base) + ".trace")
    if not olean.exists():
        return None
    h = hashlib.sha256(toolchain.encode())
    with olean.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    if trace.exists():
        h.update(trace.read_bytes())
    return h.hexdigest()

def output(**values):
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as stream:
        for key, value in values.items():
            print(key + "=" + str(value), file=stream)

def evidence():
    receipt = load(REPORT / "verification.json")
    manifest = load(REPORT / "source_manifest.json")
    binding = load(REPORT / "cache-binding.json")
    record = load(REPORT / "artifact.json")
    source = load(REPORT / "artifact-source.json")
    assert receipt["status"] == "passed" and receipt["mode"] == "changed" and not receipt["errors"]
    assert set(receipt["requested_build_modules"]) == EXPECTED
    assert set(receipt["requested_audit_projects"]) == PROJECTS == set(receipt["endpoint_audits"])
    assert set(receipt["allowed_axioms"]) == ALLOWED
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        assert receipt["phases"][phase]["status"] == "passed" and not receipt["phases"][phase].get("errors", [])
    replay = receipt["phases"]["kernel_replay"]
    assert replay["module_count"] == 21 and replay["incomplete_count"] == 0
    assert replay["accepted_unchanged_count"] + replay["requested_replay_count"] == 21
    assert set(replay["accepted_module_keys"]) == EXPECTED
    assert receipt["phases"]["build"]["selected_module_count"] == 21
    assert receipt["phases"]["build"]["returncode"] == 0
    assert receipt["phases"]["axioms"]["endpoint_entries_checked"] == 78
    for audit in receipt["endpoint_audits"].values():
        assert set(audit["requested"]) == set(audit["observed_axioms"])
        assert all(set(xs) <= ALLOWED for xs in audit["observed_axioms"].values())
    assert source["status"] == "accepted-canonical-build-artifact"
    assert record["workflow"] == WORKFLOW and source["branch"] == BRANCH
    assert source["repository"] == record["repository"] == os.environ["GITHUB_REPOSITORY"]
    assert source["source_commit"] == record["source_commit"] == receipt["source_commit"] == manifest["source_commit"]
    assert re.fullmatch(r"[0-9a-f]{40}", receipt["source_commit"])
    assert isinstance(record["run_id"], int) and record["run_id"] > 0
    assert source["toolchain"] == receipt["toolchain"]
    assert source["run_id"] == record["run_id"] and source["run_attempt"] == record["run_attempt"]
    assert source["artifact_name"] == record["artifact_name"]
    assert source["archive_sha256"] == record["archive_sha256"]
    assert set(source["objects"]) == EXPECTED
    assert {m: v["accepted_key"] for m, v in source["objects"].items()} == replay["accepted_module_keys"]
    assert set(source["evidence_sha256"]) == {"verification.json", "source_manifest.json", "cache-binding.json", "cohorts.json"}
    for name, digest in source["evidence_sha256"].items():
        assert sha(REPORT / name) == digest
    assert set(manifest["source_files"]) == {"lean/" + m.replace(".", "/") + ".lean" for m in EXPECTED}
    assert receipt["base"] == manifest["base_commit"] == source["main_base"] == binding["main_base"]
    assert re.fullmatch(r"[0-9a-f]{40}", receipt["base"]) and set(binding["projects"]) == PROJECTS
    for path, item in manifest["source_files"].items():
        module = path.removeprefix("lean/").removesuffix(".lean").replace("/", ".")
        assert item["sha256"] == receipt["source_modules_sha256"][module]
    tree = {"modules": receipt["source_modules_sha256"], "registry": receipt["registry_sha256"], "toolchain": receipt["toolchain"]}
    assert hashlib.sha256(json.dumps(tree, sort_keys=True).encode()).hexdigest() == receipt["source_tree_sha256"]
    return receipt, manifest, binding, record, source

def api(path):
    base = os.environ.get("GITHUB_API_URL", "https://api.github.com").rstrip("/")
    request = urllib.request.Request(base + path, headers={
        "Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
        "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28"})
    with urllib.request.urlopen(request, timeout=30) as response:
        return json.load(response)

def plan():
    if not (REPORT / "artifact.json").exists():
        output(required="false", reason="no-reviewed-handoff"); return
    receipt, manifest, binding, record, source = evidence()
    applicable = (
        Path("lean/lean-toolchain").read_text().strip() == receipt["toolchain"]
        and sha("tools/verify.py") == receipt["verification_script_sha256"]
        and sha("tools/lean_source.py") == receipt["verification_support_sha256"]["lean_source.py"]
        and all(Path(path).exists() and sha(path) == item["sha256"] and Path(path).stat().st_size == item["bytes"]
                for path, item in manifest["source_files"].items())
        and all(Path("lean/registry.d/" + name + ".json").exists()
                and load("lean/registry.d/" + name + ".json") == {name: reg}
                for name, reg in binding["projects"].items()))
    if not applicable:
        output(required="false", reason="current-source-or-verifier-differs"); return
    ledger_path = Path("lean/.lake/kernel-replay-ok.json")
    ledger = load(ledger_path) if ledger_path.exists() else {}
    accepted = receipt["phases"]["kernel_replay"]["accepted_module_keys"]
    if all(ledger.get(m) == key == object_key(m, receipt["toolchain"]) for m, key in accepted.items()):
        output(required="false", reason="all-21-already-in-normal-cache"); return
    assert isinstance(record["artifact_id"], int) and record["artifact_id"] > 0
    repo = os.environ["GITHUB_REPOSITORY"]
    try:
        artifact = api("/repos/" + repo + "/actions/artifacts/" + str(record["artifact_id"]))
        run = api("/repos/" + repo + "/actions/runs/" + str(record["run_id"]))
    except urllib.error.HTTPError as error:
        if error.code == 404:
            output(required="false", reason="accepted-run-or-artifact-no-longer-available")
            print("Accepted artifact metadata returned 404; optional intake skipped and ordinary canonical verification will run.")
            return
        raise
    assert run["status"] == "completed" and run["conclusion"] == "success"
    assert run["head_sha"] == record["source_commit"] and run["head_branch"] == BRANCH
    assert run["run_attempt"] == record["run_attempt"] and run["event"] == "push"
    assert run["path"].split("@", 1)[0] == WORKFLOW
    assert artifact["id"] == record["artifact_id"] and artifact["name"] == record["artifact_name"]
    if artifact["expired"]:
        output(required="false", reason="accepted-artifact-expired")
        print("Accepted artifact expired; optional intake skipped and ordinary canonical verification will run.")
        return
    assert artifact["workflow_run"]["id"] == record["run_id"]
    assert artifact["workflow_run"]["head_sha"] == record["source_commit"]
    digest = str(record["artifact_digest"]).removeprefix("sha256:")
    assert re.fullmatch(r"[0-9a-f]{64}", digest)
    assert str(artifact["digest"]).removeprefix("sha256:") == digest
    output(required="true", artifact_id=record["artifact_id"], run_id=record["run_id"])
    print("Exact successful source-bound artifact selected; intake must succeed before ordinary verification.")

def install(directory):
    receipt, manifest, binding, record, source = evidence()
    bundle = Path(directory)
    assert (bundle / "artifact-source.json").read_bytes() == (REPORT / "artifact-source.json").read_bytes()
    for name, digest in source["evidence_sha256"].items():
        assert sha(bundle / name) == digest
    archive = bundle / source["archive"]
    assert source["archive"] == "lake.tar.zst"
    assert archive.stat().st_size == source["archive_bytes"]
    assert sha(archive) == source["archive_sha256"] == record["archive_sha256"]
    ledger_path = Path("lean/.lake/kernel-replay-ok.json")
    old_ledger = load(ledger_path) if ledger_path.exists() else {}
    assert isinstance(old_ledger, dict)
    # Overlay the authenticated archive so unrelated normal-cache objects remain.
    # Streaming extraction avoids keeping a second unpacked .lake tree on disk.
    assert hasattr(tarfile, "data_filter"), "safe extraction filter unavailable"
    lake_root = Path("lean").resolve() / ".lake"
    assert not lake_root.is_symlink(), "cache root must not redirect outside the checkout"
    def lake_filter(member, destination):
        checked = tarfile.data_filter(member, destination)
        member_path = Path(destination) / checked.name
        member_path.resolve().relative_to(lake_root)
        if checked.issym():
            (member_path.parent / checked.linkname).resolve().relative_to(lake_root)
        elif checked.islnk():
            (Path(destination) / checked.linkname).resolve().relative_to(lake_root)
        return checked
    with subprocess.Popen(["zstd", "-d", "-c", str(archive)], stdout=subprocess.PIPE) as process:
        with tarfile.open(fileobj=process.stdout, mode="r|") as packed:
            for member in packed:
                path = PurePosixPath(member.name)
                assert not path.is_absolute() and ".." not in path.parts
                assert path.parts and path.parts[0] == ".lake", "archive member outside .lake"
                packed.extract(member, path="lean", filter=lake_filter)
        process.stdout.close()
        assert process.wait() == 0, "archive decompression failed"
    restored_ledger = load(ledger_path)
    assert isinstance(restored_ledger, dict)
    accepted = receipt["phases"]["kernel_replay"]["accepted_module_keys"]
    for module, key in accepted.items():
        assert restored_ledger.get(module) == key == object_key(module, receipt["toolchain"]), "restored accepted key mismatch: " + module
        base = Path("lean/.lake/build/lib/lean").joinpath(*module.split("."))
        assert sha(str(base) + ".olean") == source["objects"][module]["olean_sha256"]
        trace = Path(str(base) + ".trace")
        assert (sha(trace) if trace.exists() else None) == source["objects"][module]["trace_sha256"]
    # Merge actual saved ledgers; never manufacture keys from a receipt.
    # The unchanged canonical verifier recomputes each key before any reuse.
    merged = dict(old_ledger)
    merged.update(restored_ledger)
    tmp = ledger_path.with_name("kernel-replay-ok.import.tmp")
    tmp.write_text(json.dumps(merged, indent=2, sort_keys=True) + "\n")
    os.replace(tmp, ledger_path)
    result = {"schema": 1, "status": "accepted-artifact-intake-complete",
              "source_commit": record["source_commit"], "run_id": record["run_id"],
              "artifact_id": record["artifact_id"], "archive_sha256": record["archive_sha256"],
              "accepted_module_keys": accepted, "canonical_verifier_unchanged": True}
    Path(os.environ["RUNNER_TEMP"], "w20-main-cache-intake.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Authenticated artifact restored; all 21 object/trace/ledger identities matched. Ordinary canonical verification follows.")

if __name__ == "__main__":
    if sys.argv[1:] == ["plan"]:
        plan()
    elif len(sys.argv) == 3 and sys.argv[1] == "install":
        install(sys.argv[2])
    else:
        raise SystemExit("usage: w20_accepted_cache.py plan | install DIRECTORY")
