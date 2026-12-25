# Optional preservation only. The accepted no-argument program below is unchanged.
def _w20_partial_bundle():
    import hashlib, json, os, re, stat, subprocess, tarfile
    from pathlib import Path, PurePosixPath

    def need(condition, message):
        if not condition:
            raise SystemExit("Partial bundle refused: " + message)

    def digest(data):
        return hashlib.sha256(data).hexdigest()

    def read_hash(stream):
        h, size = hashlib.sha256(), 0
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
            size += len(block)
        return {"bytes": size, "sha256": h.hexdigest()}

    def relpath(value):
        need(isinstance(value, str) and value and "\\" not in value,
             "invalid relative path")
        p = PurePosixPath(value)
        need(not p.is_absolute() and ".." not in p.parts and str(p) == value,
             "unsafe or noncanonical relative path: " + value)
        return p

    def inside(path, scope):
        resolved = path.resolve(strict=True)
        need(resolved.is_relative_to(scope.resolve(strict=True)),
             "path escapes its permitted root: " + str(path))
        need(resolved.is_file(), "not a regular input file: " + str(path))
        return resolved

    def opened(path, scope):
        resolved = inside(path, scope)
        fd = os.open(resolved, os.O_RDONLY | os.O_NOFOLLOW)
        try:
            need(stat.S_ISREG(os.fstat(fd).st_mode), "nonregular open input")
            actual = Path("/proc/self/fd/" + str(fd)).resolve(strict=True)
            need(actual.is_relative_to(scope.resolve(strict=True)),
                 "opened input escapes its permitted root")
            return os.fdopen(fd, "rb")
        except BaseException:
            os.close(fd)
            raise

    def snapshot(path, scope):
        with opened(path, scope) as stream:
            before = os.fstat(stream.fileno())
            result = read_hash(stream)
            after = os.fstat(stream.fileno())
        need((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns)
             == (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns),
             "input changed while hashing: " + str(path))
        result.update(source_mode=before.st_mode & 0o777,
                      archive_type="regular",
                      dereferenced_source_symlink=path.is_symlink(),
                      resolved_source=str(path.resolve(strict=True)))
        return result

    def git_bytes(*args):
        return subprocess.check_output(["git", *args])

    repo = Path(git_bytes("rev-parse", "--show-toplevel").decode().strip()).resolve()
    need(Path.cwd().resolve() == repo, "run from the repository root")
    commit = git_bytes("rev-parse", "HEAD").decode().strip()
    need(re.fullmatch(r"[0-9a-f]{40}", commit) is not None
         and commit == os.environ["GITHUB_SHA"], "actual HEAD differs from GITHUB_SHA")
    temp = Path(os.environ["RUNNER_TEMP"])
    need(temp.is_absolute(), "RUNNER_TEMP is not absolute")
    temp = temp.resolve(strict=True)
    need(not temp.is_relative_to(repo), "RUNNER_TEMP must be outside the checkout")
    gate_root = relpath(os.environ["GATE_ROOT"])
    cfg_path = repo / gate_root / "INPUTS.json"
    cfg_raw = inside(cfg_path, repo).read_bytes()
    expected = os.environ["INPUTS_SHA256"]
    need(re.fullmatch(r"[0-9a-f]{64}", expected) is not None
         and digest(cfg_raw) == expected, "INPUTS_SHA256 differs")
    need(git_bytes("show", commit + ":" + str(gate_root / "INPUTS.json")) == cfg_raw,
         "configuration differs from the actual commit")
    cfg = json.loads(cfg_raw)
    need(cfg.get("ready") is True, "configuration is not activated")
    need(cfg["gate_root"] == str(gate_root), "gate_root differs")
    need(cfg["repository"] == os.environ["GITHUB_REPOSITORY"]
         and cfg["branch"] == os.environ["GITHUB_REF_NAME"], "repository/branch differs")
    need(os.environ["GITHUB_WORKFLOW_REF"].split("@", 1)[0].endswith("/" + cfg["workflow"]),
         "workflow identity differs")
    own_pin = cfg["support_files"]["gate/bundle.py"]
    own_raw = inside(Path(__file__), repo).read_bytes()
    need(Path(__file__).resolve() == (repo / gate_root / "gate/bundle.py").resolve()
         and digest(own_raw) == own_pin["sha256"] and len(own_raw) == own_pin["bytes"],
         "packager bytes differ from the authenticated configuration")
    binding_path = temp / "w20-downstream-input-binding.json"
    binding_raw = inside(binding_path, temp).read_bytes()
    binding = json.loads(binding_raw)
    need(binding["source_commit"] == commit and binding["source_files"] == cfg["source_files"],
         "input binding source/configuration differs")
    need(binding.get("status") == "source-bindings-checked-before-build",
         "input binding was not produced by the source guard")
    need(binding["main_base"] == cfg["fresh_main_base"], "input binding base differs")
    closure = binding["current_import_closure_sha256"]
    need(isinstance(closure, dict) and closure, "empty source import closure")
    sources = {}
    for module, sha in sorted(closure.items()):
        need(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*", module)
             is not None and re.fullmatch(r"[0-9a-f]{64}", sha) is not None,
             "invalid source-closure entry")
        relative = "lean/" + module.replace(".", "/") + ".lean"
        data = inside(repo / relative, repo).read_bytes()
        need(digest(data) == sha, "source closure changed: " + relative)
        need(git_bytes("show", commit + ":" + relative) == data,
             "source differs from actual HEAD: " + relative)
        sources[relative] = data
    selected_modules = set()
    for relative, pin in cfg["source_files"].items():
        relpath(relative)
        need(relative.startswith("lean/") and relative.endswith(".lean")
             and relative in sources, "selected source is absent from the closure: " + relative)
        data = sources[relative]
        need(digest(data) == pin["sha256"] and len(data) == pin["bytes"],
             "selected source pin differs: " + relative)
        selected_modules.add(relative[5:-5].replace("/", "."))
    need(set(binding["modules"]) == selected_modules, "selected-module binding differs")

    lake = repo / "lean/.lake"
    need(lake.is_dir() and not lake.is_symlink() and lake.resolve().is_relative_to(repo),
         "actual .lake directory is missing or redirected")
    output_paths, module_outputs, missing = {}, {}, []
    for module in sorted(closure):
        found = []
        for root in (".lake/build/lib/lean", ".lake/build/ir"):
            stem = repo / "lean" / root / module.replace(".", "/")
            for candidate in sorted(stem.parent.glob(stem.name + ".*")):
                relative = candidate.relative_to(repo / "lean").as_posix()
                inside(candidate, lake)
                need(relative not in output_paths, "duplicate output: " + relative)
                output_paths[relative] = candidate
                found.append(relative)
        module_outputs[module] = sorted(found)
        olean = ".lake/build/lib/lean/" + module.replace(".", "/") + ".olean"
        if olean not in found:
            missing.append({"kind": "module-object", "module": module, "path": olean})
    ledger_relative = ".lake/kernel-replay-ok.json"
    ledger = repo / "lean" / ledger_relative
    ledger_present = ledger.exists() or ledger.is_symlink()
    if ledger_present:
        inside(ledger, lake)
        output_paths[ledger_relative] = ledger
    else:
        missing.append({"kind": "actual-replay-ledger", "path": ledger_relative})
    manifests = {name: snapshot(path, lake) for name, path in sorted(output_paths.items())}
    bundle = temp / "w20-downstream-partial-builds"
    bundle.mkdir(exist_ok=False)
    saved = {}

    def preserve(name, data):
        relative = relpath(name)
        path = bundle / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as stream:
            stream.write(data)
        saved[name] = {"bytes": len(data), "sha256": digest(data)}

    preserve("evidence/INPUTS.json", cfg_raw)
    preserve("evidence/w20-downstream-input-binding.json", binding_raw)
    preserve("evidence/bundle.py", own_raw)
    for relative, data in sources.items():
        preserve("sources/" + relative, data)
    evidence = [
        (temp / name, temp, "evidence/" + name) for name in (
            "w20-downstream-verification.json",
            "w20-resource-monitor.json",
            "w20-downstream-cache-binding.json",
            "w20-main-cache-intake.json",
            "w20-dependency21-plan.json",
            "w20-dependency21-intake.json",
            "w20-foundation31-provenance.json",
            "w20-foundation31-intake.json",
            "w20-foundation31-prior-verification.json",
            "w20-foundation31-prior-resource.json",
            "w20-foundation31-prior-binding.json",
            "w20-foundation31-preinstall-ledger.json",
            "w20-foundation157-prebuild-ledger.json",
            "w20-foundation191-prebuild-ledger.json",
            "w20-foundation191-original157-ledger.json",
            "w20-foundation191-original/MATERIALIZED.json",
            "w20-foundation191-original/RETENTION.json",
            "w20-foundation191-provenance.json",
            "w20-foundation191-intake.json",
            "w20-foundation191-fixtures.json",
            "w20-foundation191-fixtures.log",
            "w20-foundation191-fixtures-execution.json",
            "w20-foundation191-fixtures-execution.log",
            "w20-foundation157-provenance.json",
            "w20-foundation157-intake.json",
            "w20-foundation157-original143-ledger.json",
            "w20-foundation157-light6-original-ledger.json",
            "w20-foundation157-priority8-original-ledger.json",
            "w20-foundation157-fixtures.json",
            "w20-foundation157-fixtures.log",
            "w20-foundation157-fixtures-execution.json",
            "w20-foundation157-fixtures-execution.log",
            "w20-terminal16-leaf4-parser.json",
            "w20-foundation157-light6/ACTUAL_WORKFLOW.json",
            "w20-foundation157-light6/MATERIALIZED.json",
            "w20-foundation157-priority8/ACTUAL_WORKFLOW.json",
            "w20-foundation157-priority8/MATERIALIZED.json",
            "w20-foundation43-fixtures.json",
            "w20-foundation43-fixtures.log",
            "w20-foundation43-fixtures-execution.log",
            "w20-prebuild-fixtures.json",
            "w20-prebuild-fixtures.log",
            "w20-prebuild-fixtures-execution.json",
            "w20-partial-retry-intake.json",
            "w20-partial-retry-prior-resource.json",
            "w20-partial-retry-prior-prebuild.json",
            "w20-partial-retry-failed-source-history.json",
            "w20-partial-retry-earlier-failed-source-history.json",
            "w20-partial-retry-combined-failed-source-history.json",
            "w20-partial-retry-fixtures.json",
            "w20-partial-retry-fixtures.log",
            "w20-partial-retry-fixture-execution.json",
            "w20-partial-retry-fixtures-execution.log",
            "w20-partial-retry-original/MATERIALIZED.json",
            "w20-partial-retry-original/RETENTION.json",
            "w20-prebuild-verification.json",
        )
    ] + [
        (lake / "verification-build.log", lake, "evidence/verification-build.log"),
        (repo / "lean/lean-toolchain", repo, "evidence/lean-toolchain"),
    ]
    log_root = temp / "w20-prebuild-logs"
    if log_root.exists() or log_root.is_symlink():
        need(log_root.is_dir() and not log_root.is_symlink(), "unsafe compiler log directory")
        for path in sorted(log_root.iterdir()):
            need(path.is_file() and not path.is_symlink(), "nonregular compiler output")
            evidence.append((path, temp, "evidence/w20-prebuild-logs/" + path.name))
    for name in ("SOURCE_PACKET.json", "SOURCE_IDENTITY.json", "PARSER_COVERAGE.json",
                 "source-reviews/REPORT_PREPARATION.json", "FOUNDATION157_INPUTS.json",
                 "SOURCE_PLAN.json", "SOURCE_INVENTORY.json",
                 "CURRENT_SOURCE_INVENTORY.json", "REPAIR1_TWOFIVE_MAP.json",
                 "gate/partial_retry.py", "gate/test_partial_retry.py",
                 "FOUNDATION191_INPUTS.json", "FOUNDATION191_CONTRACT.json",
                 "gate/verify_new_sources.py", "gate/foundation191.py", "gate/test_foundation191.py",
                 "FOUNDATION157_COMPOSITION.json", "FOUNDATION157_CONTRACT.json",
                 "foundation157/COMPOSED_LEDGER.json", "foundation157/OBJECT_INVENTORY.json",
                 "foundation157/OBJECT_RESOURCES.json", "foundation157/OUTPUT_FILES.json",
                 "foundation157/original143/LEDGER.json",
                 "foundation157/original143/OBJECT_INVENTORY.json",
                 "foundation157/original143/OBJECT_RESOURCES.json",
                 "gate/prebuild_verify.py", "gate/prebuild_monitor.py", "gate/resource_monitor.py",
                 "gate/foundation31.py", "gate/foundation157.py", "gate/test_foundation157.py",
                 "gate/gate.py"):
        evidence.append((repo / gate_root / name, repo, "evidence/gate-support/" + name))
    for path, scope, name in evidence:
        if path.exists() or path.is_symlink():
            with opened(path, scope) as stream:
                preserve(name, stream.read())
        else:
            missing.append({"kind": "evidence", "path": str(path), "saved_as": name})
    cache_manifest = {
        "schema": 1, "status": "UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS",
        "archive_kind": "partial-import-closure-builds-and-actual-ledger",
        "modules": module_outputs, "files": manifests,
        "ledger": ledger_relative if ledger_present else None,
    }
    preserve("cache-files.json", (json.dumps(cache_manifest, indent=2, sort_keys=True) + "\n").encode())
    archive = bundle / "lake.tar.zst"
    with archive.open("xb") as compressed:
        process = subprocess.Popen(["zstd", "-q", "-T1", "-3", "-c"],
                                   stdin=subprocess.PIPE, stdout=compressed)
        try:
            with tarfile.open(fileobj=process.stdin, mode="w|", format=tarfile.PAX_FORMAT) as tar:
                for relative, path in sorted(output_paths.items()):
                    with opened(path, lake) as stream:
                        info = os.fstat(stream.fileno())
                        entry = tarfile.TarInfo(relative)
                        entry.size, entry.mode, entry.mtime = info.st_size, info.st_mode & 0o777, int(info.st_mtime)
                        tar.addfile(entry, stream)
            process.stdin.close()
            need(process.wait() == 0, "zstd archive creation failed")
        except BaseException:
            process.kill()
            process.wait()
            raise
    process = subprocess.Popen(["zstd", "-q", "-d", "-c", str(archive)], stdout=subprocess.PIPE)
    seen = set()
    try:
        with tarfile.open(fileobj=process.stdout, mode="r|") as tar:
            for entry in tar:
                need(entry.isfile() and entry.name in manifests and entry.name not in seen,
                     "unexpected or duplicate archive member: " + entry.name)
                stream = tar.extractfile(entry)
                need(stream is not None, "unreadable archive member")
                with stream:
                    actual = read_hash(stream)
                expected_member = manifests[entry.name]
                need(actual == {key: expected_member[key] for key in ("bytes", "sha256")},
                     "archive member content differs: " + entry.name)
                need(entry.mode == expected_member["source_mode"], "archive mode differs: " + entry.name)
                seen.add(entry.name)
        need(not process.stdout.read().strip(b"\0"), "nonzero trailing archive data")
        need(process.wait() == 0 and seen == set(manifests), "archive member set/readback differs")
    except BaseException:
        process.kill()
        process.wait()
        raise
    for name, path in output_paths.items():
        need(snapshot(path, lake) == manifests[name], "source output changed during archiving: " + name)
    for relative, data in sources.items():
        need(inside(repo / relative, repo).read_bytes() == data, "source changed during archiving")
    need(cfg_path.read_bytes() == cfg_raw and binding_path.read_bytes() == binding_raw
         and git_bytes("rev-parse", "HEAD").decode().strip() == commit,
         "configuration/binding/HEAD changed during archiving")
    for name, pin in saved.items():
        data = (bundle / name).read_bytes()
        need(len(data) == pin["bytes"] and digest(data) == pin["sha256"],
             "preserved evidence/source changed: " + name)
    with archive.open("rb") as stream:
        archive_pin = read_hash(stream)
    environment = {name: os.environ.get(name) for name in (
        "GITHUB_REPOSITORY", "GITHUB_REF", "GITHUB_REF_NAME", "GITHUB_SHA",
        "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_JOB", "GITHUB_WORKFLOW",
        "GITHUB_WORKFLOW_REF", "RUNNER_OS", "RUNNER_ARCH",
        "CANONICAL_OUTCOME", "CANONICAL_CONCLUSION")}
    need(re.fullmatch(r"[0-9]+", environment["GITHUB_RUN_ID"] or "")
         and re.fullmatch(r"[0-9]+", environment["GITHUB_RUN_ATTEMPT"] or ""),
         "run identity is missing")
    identity = {
        "schema": 1, "status": "UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS",
        "source_commit": commit, "main_base": cfg["fresh_main_base"],
        "inputs_sha256": expected, "environment": environment,
        "artifact_name": "w20-downstream-partial-builds-" + commit + "-" +
                         environment["GITHUB_RUN_ID"] + "-" + environment["GITHUB_RUN_ATTEMPT"],
        "archive": "lake.tar.zst", "archive_bytes": archive_pin["bytes"],
        "archive_sha256": archive_pin["sha256"], "cache_files_manifest": "cache-files.json",
        "current_import_closure_sha256": closure, "preserved_files": saved, "missing": missing,
        "ledger_present": ledger_present, "ledger_modified": False,
        "acceptance_inferred": False, "archive_members_verified_before_and_after": True,
        "reuse_requirements": [
            "Actual canonical verification remains required; this bundle grants no acceptance.",
            "Preserve actual object/trace/source identity and the actual saved ledger; never synthesize keys.",
            "Carry actual prior compilation/replay resource costs with these objects; do not reset costs.",
            "Missing or incomplete resource evidence leaves prior costs unresolved and must be resolved under the resource policy before reuse.",
        ],
    }
    (bundle / "artifact-source.json").write_text(json.dumps(identity, indent=2, sort_keys=True) + "\n")
    print("Immutable UNACCEPTED partial bundle prepared: " + identity["artifact_name"])

import sys as _w20_bundle_sys
if _w20_bundle_sys.argv[1:]:
    if _w20_bundle_sys.argv[1:] != ["--partial"]:
        raise SystemExit("Usage: bundle.py [--partial]")
    _w20_partial_bundle()
    raise SystemExit(0)

import hashlib, json, os, shutil, subprocess
from pathlib import Path

report = Path(os.environ["DOWNSTREAM_REPORT"])
receipt = json.loads((report / "verification.json").read_text())
binding = json.loads((report / "cache-binding.json").read_text())
assert receipt["status"] == "passed" and receipt["source_commit"] == os.environ["GITHUB_SHA"]
accepted = receipt["phases"]["kernel_replay"]["accepted_module_keys"]
assert set(accepted) == set(binding["modules"]) and len(accepted) == len(binding["source_files"])
ledger = json.loads(Path("lean/.lake/kernel-replay-ok.json").read_text())
toolchain = Path("lean/lean-toolchain").read_text().strip()
objects = {}
for module, key in accepted.items():
    base = Path("lean/.lake/build/lib/lean").joinpath(*module.split("."))
    olean, trace = Path(str(base) + ".olean"), Path(str(base) + ".trace")
    h, oh = hashlib.sha256(toolchain.encode()), hashlib.sha256()
    with olean.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block); oh.update(block)
    th = None
    if trace.exists():
        data = trace.read_bytes(); h.update(data); th = hashlib.sha256(data).hexdigest()
    assert h.hexdigest() == key == ledger.get(module), "post-verification accepted artifact changed: " + module
    objects[module] = {"accepted_key": key, "olean_sha256": oh.hexdigest(), "trace_sha256": th}
bundle = Path(os.environ["RUNNER_TEMP"], "w20-downstream-accepted-builds")
bundle.mkdir()
for name in ("verification.json", "source_manifest.json", "cache-binding.json", "cohorts.json", "resource-monitor.json"):
    shutil.copyfile(report / name, bundle / name)
module_outputs = {}
file_paths = set()
for module in sorted(accepted):
    found = set()
    for output_root in (".lake/build/lib/lean", ".lake/build/ir"):
        stem = Path("lean", output_root).joinpath(*module.split("."))
        for candidate in stem.parent.glob(stem.name + "*"):
            if candidate.name != stem.name and not candidate.name.startswith(stem.name + "."):
                continue
            assert candidate.is_file(), "unexpected non-file module output: " + str(candidate)
            candidate.resolve().relative_to(Path("lean/.lake").resolve())
            relative = candidate.relative_to("lean").as_posix()
            found.add(relative)
    required_olean = ".lake/build/lib/lean/" + module.replace(".", "/") + ".olean"
    assert required_olean in found, "owned module object missing: " + module
    module_outputs[module] = sorted(found)
    file_paths.update(found)
file_paths.add(".lake/kernel-replay-ok.json")
file_manifest = {}
for relative in sorted(file_paths):
    path = Path("lean", relative)
    assert path.is_file(), "cache output disappeared: " + relative
    path.resolve().relative_to(Path("lean/.lake").resolve())
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            digest.update(block)
    file_manifest[relative] = {
        "bytes": path.stat().st_size, "sha256": digest.hexdigest(),
        "source_mode": path.stat().st_mode & 0o777,
        "archive_type": "regular", "dereferenced_source_symlink": path.is_symlink(),
    }
cache_manifest = {
    "schema": 1, "archive_kind": "owned-module-builds-and-actual-ledger",
    "modules": module_outputs, "ledger": ".lake/kernel-replay-ok.json",
    "files": file_manifest,
}
(bundle / "cache-files.json").write_text(json.dumps(cache_manifest, indent=2, sort_keys=True) + "\n")
(report / "cache-files.json").write_bytes((bundle / "cache-files.json").read_bytes())
archive = bundle / "lake.tar.zst"
member_list = b"\0".join(path.encode() for path in sorted(file_paths)) + b"\0"
subprocess.run([
    "tar", "--dereference", "--hard-dereference", "--use-compress-program=zstd -T1 -3",
    "-cf", str(archive), "-C", "lean", "--null", "-T", "-",
], input=member_list, check=True)
h = hashlib.sha256()
with archive.open("rb") as stream:
    for block in iter(lambda: stream.read(1 << 20), b""):
        h.update(block)
identity = {
    "schema": 2, "status": "accepted-canonical-build-artifact",
    "archive_kind": "owned-module-builds-and-actual-ledger", "cache_files_manifest": "cache-files.json",
    "repository": os.environ["GITHUB_REPOSITORY"], "branch": os.environ["GITHUB_REF_NAME"],
    "source_commit": receipt["source_commit"], "main_base": receipt["base"],
    "run_id": int(os.environ["GITHUB_RUN_ID"]), "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
    "artifact_name": "w20-downstream-accepted-builds-" + receipt["source_commit"] + "-" + os.environ["GITHUB_RUN_ID"] + "-" + os.environ["GITHUB_RUN_ATTEMPT"],
    "toolchain": toolchain, "archive": "lake.tar.zst", "archive_bytes": archive.stat().st_size,
    "archive_sha256": h.hexdigest(), "objects": objects,
    "evidence_sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in bundle.glob("*.json")},
}
(bundle / "artifact-source.json").write_text(json.dumps(identity, indent=2, sort_keys=True) + "\n")
(report / "artifact-source.json").write_bytes((bundle / "artifact-source.json").read_bytes())
print("Immutable accepted build bundle prepared: " + identity["artifact_name"])
