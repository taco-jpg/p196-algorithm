#!/usr/bin/env python3
"""Bound one canonical changed-source gate; never publish or edit verification policy."""
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import signal
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
PACKAGE = ROOT / "reports/research/AAECRightPhaseSixtyOneSixtyNineSixCoreHosted"
MANIFEST = PACKAGE / "input_manifest.json"
WORKFLOW = ROOT / ".github/workflows/research-aaec-right-phase-sixty-one-sixty-nine-six-core.yml"
OUT = Path(os.environ["RUNNER_TEMP"]) / "aaec-right-phase-sixty-one-sixty-nine-six-core" / (
    "run_" + os.environ["GITHUB_RUN_ID"] + "_attempt_" + os.environ["GITHUB_RUN_ATTEMPT"])
MEMORY = 8 * 1024**3
SECONDS = 1200
FLOOR = 180 * 1024**2
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
MODULES = ["P196.UniformCapGluing.RightPhaseSixtyNineHeadSelection","P196.UniformCapGluing.RightPhaseSixtyOnePrefix267Carry","P196.UniformCapGluing.RightPhaseSixtySixPrefix248FourthCarry","P196.UniformCapGluing.RightPhaseSixtySixPrefix249Carry","P196.UniformCapGluing.RightPhaseSixtyOnePrefix267FourthOne","P196.UniformCapGluing.RightPhaseSixtyNinePrefix123CarryBound"]
PROJECT = "UniformCapRightPhaseSixtyOneSixtyNineSixCore"
BRANCH = "research/aaec-right-phase-sixty-one-sixty-nine-six-core-native-01"

CAPTURE_OBSERVER_SHA256 = "9dc75f1dcfc073904b2dd56d21bd119138fac63dea9d9e0fb9df5f51df258eda"
CAPTURE_OBSERVER_BYTES = 8666
CAPTURE_VERIFIER_SHA256 = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
CAPTURE_BUILD_LINE = "    r = subprocess.run([\"lake\", \"build\", *sorted(targets or [])], cwd=LEAN, capture_output=True, text=True)"
CAPTURE_NEXT_LINE = "sys.stdout.write(r.stdout[-4000:]); sys.stderr.write(r.stderr[-4000:])"
CAPTURE_CONTRACT = {
    "schema": "aaec-complete-build-capture-v1",
    "observer_path": "reports/research/AAECRightPhaseSixtyOneSixtyNineSixCoreHosted/complete_build_capture.py",
    "observer_sha256": "9dc75f1dcfc073904b2dd56d21bd119138fac63dea9d9e0fb9df5f51df258eda",
    "observer_bytes": 8666,
    "verifier_sha256": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "build_line": 307,
    "capture_line": 308,
    "maximum_stream_utf8_bytes": 67108864,
    "maximum_total_utf8_bytes": 134217728,
    "scope": "Complete text returned by the original selected Lake build; killed builds are incomplete."
}

UNACCEPTED_BUILD_CACHE_CONTRACT = {
    "schema": "aaec-unaccepted-original-cache-retention-v1",
    "original_input_commit": "efdea3fa4c7e4586943070b279b3e741abaa63a3",
    "original_run_id": 52054266134,
    "original_job_id": 160952257795,
    "original_attempt": 1,
    "exact_cache_key": "lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-efdea3fa4c7e4586943070b279b3e741abaa63a3-52054266134-1",
    "toolchain": "leanprover/lean4:v4.19.0",
    "original_ledger": {
        "git_blob": "6a522900c15bc4327ca74fb395620b2d99a73928",
        "sha256": "778dd89c889cd6ff7a5e4a33e880097feb726f88fe61c42ae09212210d4a6896",
        "bytes": 19985
    },
    "original_ledger_entry_count": 186,
    "original_pair_publication": {
        "sha256": "d1ddcf001ad44c6836c0a1b7c1b8ab681d2503ad5497c2dd9f746cf5658efa89",
        "bytes": 9036,
        "git_blob": "ce6556c77110105c5a1bba69269088b83114f2ce"
    },
    "original_raw_review": {
        "status": "PENDING_OFFLINE",
        "original_artifact_custody": {
            "sha256": "5ad511faf28990b69e35f728f8cb5cc503d58747e0ee438144a23a3d3e89b2e8",
            "bytes": 4585,
            "git_blob": "817558622676182bc988cc08b643781c2e1f05d2"
        },
        "terminal_custody_addendum": {
            "sha256": "5277cefcb0e930abd24034a98367efa2779c38b2200bb860fc56d05f6749bc74",
            "bytes": 1010,
            "git_blob": "36a2180fc89ca885de9a21d1bd37f3fec78d99be"
        },
        "qualification": "Five original pairs remain unaccepted. The fourth and fifth raw pairs are console-bound; actual restored-byte identities and all keys must pass the unchanged read-only guard before canonical proof work."
    },
    "original_terminal": {
        "sha256": "ebb7d558636850b7a0f46410980ec17fc098fcc90900b8e9a59d6ec1b359c1f8",
        "bytes": 48883,
        "git_blob": "08087e2fea87a35697aa0a9f7b3c7be81325a36e"
    },
    "pairs": [
        {
            "module": "P196.UniformCapGluing.RightPhaseSixtyOnePrefix267Carry",
            "source_path": "lean/P196/UniformCapGluing/RightPhaseSixtyOnePrefix267Carry.lean",
            "source": {
                "git_blob": "0e219c1c4852aabddeded5e51f4e0e38f62f676e",
                "sha256": "0afa046728d85cae584e887080b73dbef848e6ed32292e88347c4d87958a1aa6",
                "bytes": 18691
            },
            "object": {
                "git_blob": "a18ffc60b3bc653aee815d213bcca0ffd8677224",
                "sha256": "ef3a8ef29e861b1aac495b0bc279769e0439f571b33b72c6ba84dace0182f8dd",
                "bytes": 1978944
            },
            "trace": {
                "git_blob": "3872e9383232ad918366b6ecbdc87a54f5038371",
                "sha256": "07762b9c34f1de18a468ba436f3ce4a41aa8f4e118c94c73bdf6f7d046240df5",
                "bytes": 805
            },
            "unaccepted_replay_key": "3200618f5e763570e1d68d46af274823fa4c7851ceab8f326a22b7e02ad80992"
        },
        {
            "module": "P196.UniformCapGluing.RightPhaseSixtySixPrefix248FourthCarry",
            "source_path": "lean/P196/UniformCapGluing/RightPhaseSixtySixPrefix248FourthCarry.lean",
            "source": {
                "git_blob": "82231be4ee3721283c53f4683c4c029296fd31d7",
                "sha256": "939ea5347d269d51d31cdb284df730a15fdd58db51269e4b030426dc0ab02c22",
                "bytes": 16110
            },
            "object": {
                "git_blob": "5d1f55312396f5d61f14a8e3108758a7ba7739ee",
                "sha256": "48298c39b93b9e4d9032bccd96c73ba7613462b9ef5d1269186034666b2f3859",
                "bytes": 2900480
            },
            "trace": {
                "git_blob": "efd6acc4a44299dd2b494ad71d41fc94bc66333e",
                "sha256": "a66937c612cbf947b002b7125a86030062cc992dcee9745730e589540e6d3b53",
                "bytes": 835
            },
            "unaccepted_replay_key": "146e7d5f2513f91db99f37e41ecd2e1b84ae402195a14517da33bcf4e4e5f345"
        },
        {
            "module": "P196.UniformCapGluing.RightPhaseSixtyNineHeadSelection",
            "source_path": "lean/P196/UniformCapGluing/RightPhaseSixtyNineHeadSelection.lean",
            "source": {
                "git_blob": "18609914559d4ea30c0301974a34908375117c97",
                "sha256": "6d884e2738bf13d03c06bddb72bbca8e9f4aad4fc0b38bc6e60ed880a659303b",
                "bytes": 11669
            },
            "object": {
                "git_blob": "e420a0f292ae9a4c6e9e9e27c9eb3b8ab1df966f",
                "sha256": "31fe9ba3cab399ce685dce2b18aae499fe7972b3e3bb6453016323da1d1578e5",
                "bytes": 4159888
            },
            "trace": {
                "git_blob": "54b1cf73150208e2ebac3f6e37ecc6c92e812a94",
                "sha256": "f08730dd0932cc24d709d01749cb6f496d7a128ef10c8451137df7d1dcd1634e",
                "bytes": 1047
            },
            "unaccepted_replay_key": "c3e5009762f78f947ad5c6e88e94ddf4fe305920cf7d9119365022bcee1387cb"
        },
        {
            "module": "P196.UniformCapGluing.RightPhaseSixtySixPrefix249Carry",
            "source_path": "lean/P196/UniformCapGluing/RightPhaseSixtySixPrefix249Carry.lean",
            "source": {
                "git_blob": "faf73ae9d64ef9f6807512d704ca8ce6c1045527",
                "sha256": "9f0ab18317b52413e8f34952b91a3c1afd74dcef5bfed2b61dc1c601a6b5cbe6",
                "bytes": 19249
            },
            "object": {
                "sha256": "fa7ed804a84581dae41d8d343da92e8cc8d44567f06ee46f5f695ea3175b0cc0",
                "bytes": 2242352
            },
            "trace": {
                "sha256": "74ce81857ae0355eaff8eeccda8606642db1f340764af23ee871716dd9c4fe0b",
                "bytes": 1049
            },
            "unaccepted_replay_key": "994950f487f508d762a33d8020599d7b59c44a628b91bdc7999a74f483d82717"
        },
        {
            "module": "P196.UniformCapGluing.RightPhaseSixtyOnePrefix267FourthOne",
            "source_path": "lean/P196/UniformCapGluing/RightPhaseSixtyOnePrefix267FourthOne.lean",
            "source": {
                "git_blob": "ae08656f82ddd65d8e2a9f8f6959115239c8470d",
                "sha256": "787cbaa8dab5c880522aaff5b9a51f179d9328989f9c653a59a74239feb004f5",
                "bytes": 34628
            },
            "object": {
                "bytes": 4881808,
                "sha256": "0578e85c5e86ee90fa62835e2d946f33d0597310d66b836f3faf0af533d6bde9"
            },
            "trace": {
                "bytes": 1091,
                "sha256": "6b7d89943ff1f5e05c35cb5a7340a1b282677e5c91773ffe3fc1efd344d604e9"
            },
            "unaccepted_replay_key": "785a515fdb114f8719284ae6f90ea2b842855b1062498a1e1bfb51df677f28ed"
        }
    ],
    "expected_selected_ledger_entries_before": 0,
    "canonical_fresh_replays_required": 6,
    "canonical_accepted_reuse_required": 0,
    "canonical_endpoint_inventories_required": 10,
    "staging": "Only the genuine original actions/cache entry is restored. This controller reads and verifies original files; it does not insert objects, traces or ledger entries.",
    "missing_or_mismatched_cache": "Fail before the canonical invocation. No fallback cache, archive acquisition or fabricated ledger.",
    "acceptance": "The five retained pairs remain unaccepted until all original canonical gates and six fresh official replays succeed."
}

def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def command(argv, cwd=ROOT):
    return subprocess.check_output(argv, cwd=cwd, text=True).strip()

def write_json(name, value):
    path = OUT / name
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + ".tmp")
    temp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    os.replace(temp, path)

def pin(path, row):
    require(path.is_file() and not path.is_symlink(), "Missing regular pinned file: " + str(path))
    require(digest(path) == row["sha256"], "Pinned bytes changed: " + str(path))
    require(path.stat().st_size == row["bytes"], "Pinned size changed: " + str(path))

def inputs():
    raw = MANIFEST.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == os.environ["EXPECTED_MANIFEST_SHA256"],
            "Manifest does not match workflow pin")
    m = json.loads(raw)
    require(m["schema"] == "p196-right-phase-sixty-one-sixty-nine-six-core-hosted-v1", "Manifest schema")
    require(m["modules"] == MODULES and m["project"] == PROJECT and m["branch"] == BRANCH, "Scope drift")
    require(m["diagnostic_capture"] == CAPTURE_CONTRACT, "Complete-build capture contract changed")
    require(m.get("unaccepted_build_cache") == UNACCEPTED_BUILD_CACHE_CONTRACT,
            "Unaccepted original-cache contract changed")
    require(m["resources"] == {"one_cpu": True, "address_space_bytes": MEMORY,
            "cpu_seconds": SECONDS, "invocation_wall_seconds": SECONDS,
            "prelaunch_free_bytes": FLOOR}, "Resource drift")
    require(digest(__file__) == os.environ["EXPECTED_HELPER_SHA256"] == m["helper_sha256"],
            "Supervisor pin changed")
    yaml = WORKFLOW.read_text()
    for value, token in [(os.environ["EXPECTED_MANIFEST_SHA256"], "@MANIFEST_SHA256@"),
                         (os.environ["EXPECTED_HELPER_SHA256"], "@HELPER_SHA256@")]:
        require(yaml.count(value) == 1, "Workflow control pin must occur once")
        yaml = yaml.replace(value, token)
    require(hashlib.sha256(yaml.encode()).hexdigest() == m["workflow_template_sha256"],
            "Workflow template changed")
    for rel, row in {**m["baseline_files"], **m["payload_files"]}.items():
        pin(ROOT / rel, row)
    require(command(["git", "rev-parse", "HEAD"]) == os.environ["GITHUB_SHA"], "Checkout/head mismatch")
    require(os.environ["GITHUB_REF_NAME"] == BRANCH and os.environ["GITHUB_EVENT_NAME"] == "push",
            "Wrong activation event or branch")
    require(command(["git", "status", "--porcelain", "--untracked-files=no", "--",
                     "lean", "tools", ".github"]) == "", "Protected working tree changed")
    return m

def floor():
    observed = {str(p): shutil.disk_usage(p).free for p in (ROOT, OUT.parent)}
    require(all(v >= FLOOR for v in observed.values()), "Insufficient existing disk headroom")
    return observed

def catalog_outputs():
    sys.path.insert(0, str(ROOT / "tools"))
    from research_catalog import OUTPUTS
    return [str(x) for x in OUTPUTS]

def working_tree_catalog_only():
    allowed = set(catalog_outputs())
    changed = set(command(["git", "diff", "--name-only"]).splitlines())
    added = set(command(["git", "ls-files", "--others", "--exclude-standard"]).splitlines())
    require((changed | added) <= allowed, "Unexpected working tree output: " + repr(sorted((changed | added) - allowed)))

def runtime_identity():
    compiler = Path(command(["elan", "which", "lean"], ROOT / "lean")).resolve()
    lake = Path(command(["elan", "which", "lake"], ROOT / "lean")).resolve()
    checker = ROOT / "lean/.lake/lean4checker"
    require(command(["git", "rev-parse", "HEAD"], checker) == CHECKER_COMMIT, "Official checker commit")
    require(command(["git", "status", "--porcelain", "--untracked-files=no"], checker) == "",
            "Official checker tracked sources changed")
    files = command(["git", "ls-files"], checker).splitlines()
    tracked = {rel: digest(checker / rel) for rel in files if (checker / rel).is_file()}
    binary = checker / ".lake/build/bin/lean4checker"
    ledger_path = ROOT / "lean/.lake/kernel-replay-ok.json"
    ledger_entries = {module: None for module in MODULES}
    if ledger_path.is_file():
        try:
            ledger_data = json.loads(ledger_path.read_bytes())
            ledger_entries = {module: ledger_data.get(module) for module in MODULES}
        except (OSError, ValueError, AttributeError):
            pass
    return {"kernel_replay_ledger_sha256": digest(ledger_path) if ledger_path.is_file() else None,
            "selected_ledger_entries": ledger_entries,
            "compiler_path": str(compiler), "compiler_sha256": digest(compiler),
            "lake_path": str(lake), "lake_sha256": digest(lake),
            "checker_commit": CHECKER_COMMIT, "checker_tracked_files": tracked,
            "checker_binary_path": str(binary),
            "checker_binary_sha256": digest(binary) if binary.is_file() else None}

def inspect_unaccepted_build_cache(m, phase):
    names = {"preflight": "UNACCEPTED_BUILD_CACHE_PREFLIGHT.json",
             "before": "UNACCEPTED_BUILD_CACHE_BEFORE.json",
             "after": "UNACCEPTED_BUILD_CACHE_AFTER.json"}
    checks = {}
    files = {}
    pairs = {}
    error = None
    matched_key = None
    ledger_entries = {}
    try:
        require(phase in names, "Unknown unaccepted-cache inspection phase")
        require(m.get("unaccepted_build_cache") == UNACCEPTED_BUILD_CACHE_CONTRACT,
                "Unaccepted original-cache contract changed")
        contract = UNACCEPTED_BUILD_CACHE_CONTRACT
        checks["toolchain_unchanged"] = m["toolchain"] == contract["toolchain"]
        if phase == "preflight":
            matched_key = os.environ.get("AAEC_CACHE_MATCHED_KEY", "")
        else:
            preflight_path = OUT / "SOURCE_PREFLIGHT.json"
            require(preflight_path.is_file() and not preflight_path.is_symlink(),
                    "Missing original-cache source preflight")
            preflight = json.loads(preflight_path.read_bytes())
            matched_key = preflight.get("cache_matched_key", "")
            checks["source_preflight_same_input"] = preflight.get("input_commit") == os.environ["GITHUB_SHA"]
            cached = OUT / names["preflight"]
            require(cached.is_file() and not cached.is_symlink(), "Missing cache preflight receipt")
            checks["cache_preflight_receipt_unchanged"] = digest(cached) == preflight.get(
                "unaccepted_build_cache_preflight_sha256")
            checks["cache_preflight_passed"] = json.loads(cached.read_bytes()).get("status") == "PASS"
        checks["exact_original_cache_key"] = matched_key == contract["exact_cache_key"]
        for row in contract["pairs"]:
            module = row["module"]
            require(module in MODULES, "Original unaccepted pair is outside the selected modules")
            source = ROOT / row["source_path"]
            pin(source, row["source"])
            checks[module + ":source_identity"] = m["source_sha256"].get(module) == row["source"]["sha256"]
            base = ROOT / "lean/.lake/build/lib/lean" / module.replace(".", "/")
            obj = Path(str(base) + ".olean")
            trace = Path(str(base) + ".trace")
            pin(obj, row["object"])
            pin(trace, row["trace"])
            key = hashlib.sha256(m["toolchain"].encode())
            key.update(obj.read_bytes())
            key.update(trace.read_bytes())
            checks[module + ":original_pair_key"] = key.hexdigest() == row["unaccepted_replay_key"]
            for label, path in (("source", source), ("object", obj), ("trace", trace)):
                files[str(path.relative_to(ROOT))] = {"sha256": digest(path), "bytes": path.stat().st_size}
            pairs[module] = {"source_sha256": digest(source), "object_sha256": digest(obj),
                "trace_sha256": digest(trace), "unaccepted_replay_key": key.hexdigest()}
        ledger_path = ROOT / "lean/.lake/kernel-replay-ok.json"
        require(ledger_path.is_file() and not ledger_path.is_symlink(), "Missing genuine cache ledger")
        require(ledger_path.stat().st_size <= 64 * 1024 * 1024, "Cache ledger exceeds data bound")
        ledger = json.loads(ledger_path.read_bytes())
        require(isinstance(ledger, dict), "Cache ledger is not an object")
        files[str(ledger_path.relative_to(ROOT))] = {"sha256": digest(ledger_path), "bytes": ledger_path.stat().st_size}
        ledger_entries = {module: ledger.get(module) for module in MODULES}
        if phase in ("preflight", "before"):
            pin(ledger_path, contract["original_ledger"])
            checks["original_ledger_entry_count"] = len(ledger) == contract["original_ledger_entry_count"]
            checks["no_selected_ledger_entries"] = not (set(MODULES) & set(ledger))
        checks["exact_pair_count"] = len(pairs) == len(contract["pairs"]) == 5
    except (OSError, ValueError, KeyError, TypeError, RuntimeError) as exc:
        error = type(exc).__name__ + ": " + str(exc)
    result = {"status": "PASS" if checks and all(checks.values()) and error is None else "FAILED_OR_INCOMPLETE",
        "phase": phase, "input_commit": os.environ["GITHUB_SHA"],
        "original_input_commit": UNACCEPTED_BUILD_CACHE_CONTRACT["original_input_commit"],
        "original_run_id": UNACCEPTED_BUILD_CACHE_CONTRACT["original_run_id"],
        "cache_matched_key": matched_key, "checks": checks, "files": files,
        "pairs": pairs, "selected_ledger_entries": ledger_entries, "error": error,
        "acceptance": False, "cache_staging_writes": 0, "ledger_writes": 0,
        "scope": "Read-only identity check of five original unaccepted cache pairs. No replay or admission is performed."}
    write_json(names.get(phase, "UNACCEPTED_BUILD_CACHE_INVALID.json"), result)
    return result

def preflight(m):
    require(not OUT.exists(), "Fresh output directory already exists")
    OUT.mkdir(parents=True)
    require(command(["git", "status", "--porcelain", "--untracked-files=all"]) == "", "Input checkout is not clean")
    subprocess.run(["git", "merge-base", "--is-ancestor", m["baseline_commit"], "HEAD"], cwd=ROOT, check=True)
    expected = set(m["payload_files"]) | {
        str(MANIFEST.relative_to(ROOT)), str(WORKFLOW.relative_to(ROOT))}
    delta = command(["git", "diff", "--name-status", "--no-renames", m["baseline_commit"], "HEAD"]).splitlines()
    observed = {}
    for line in delta:
        fields = line.split("\t")
        require(len(fields) == 2 and fields[0] == "A", "Only the reviewed additions may differ from baseline")
        observed[fields[1]] = fields[0]
    require(set(observed) == expected, "Input addition inventory differs")
    registry = json.loads((ROOT / m["registry_path"]).read_bytes())
    require(set(registry) == {PROJECT}, "Registry project mismatch")
    entry = registry[PROJECT]
    require(entry["modules"] == MODULES and entry["roots"] == MODULES, "Registry widens build selection")
    require(entry["endpoints"] == m["endpoints"], "Registry endpoints differ")
    require(entry["endpoint_modules"] == m["endpoint_modules"]
            and set(m["endpoint_modules"]) == set(m["endpoints"])
            and set(m["endpoint_modules"].values()) == set(MODULES), "Endpoint owner mismatch")
    current = json.loads((ROOT / "lean/registry.json").read_bytes())
    require(sorted(current["allowed_axioms"]) == m["allowed_axioms"], "Axiom policy changed")
    actual_runtime = runtime_identity()
    require(actual_runtime["compiler_sha256"] == m["compiler_binary_sha256"], "Official compiler binary changed")
    cache_preflight = inspect_unaccepted_build_cache(m, "preflight")
    require(cache_preflight["status"] == "PASS", "Original unaccepted cache preflight failed")
    ledger = ROOT / "lean/.lake/kernel-replay-ok.json"
    if ledger.is_file():
        shutil.copyfile(ledger, OUT / "kernel-replay-ok.before.json")
    for rel in sorted(expected):
        target = OUT / "input" / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / rel, target)
    write_json("SOURCE_PREFLIGHT.json", {"status": "PASS", "input_commit": os.environ["GITHUB_SHA"],
        "baseline_commit": m["baseline_commit"], "input_paths": sorted(expected),
        "manifest_sha256": digest(MANIFEST), "helper_sha256": digest(__file__),
        "workflow_sha256": digest(WORKFLOW), "runtime": actual_runtime,
        "free_bytes": floor(), "actual_build_started": False,
        "cache_matched_key": os.environ.get("AAEC_CACHE_MATCHED_KEY", ""),
        "unaccepted_build_cache_preflight_sha256": digest(OUT / "UNACCEPTED_BUILD_CACHE_PREFLIGHT.json")})

def process_group_sample(group):
    ticks = os.sysconf("SC_CLK_TCK")
    page = os.sysconf("SC_PAGE_SIZE")
    live = []
    for item in Path("/proc").iterdir():
        if not item.name.isdigit():
            continue
        try:
            raw = (item / "stat").read_text()
            fields = raw[raw.rfind(")") + 2:].split()
            if int(fields[2]) != group:
                continue
            pid = int(item.name)
            argv = (item / "cmdline").read_bytes().split(b"\0")
            live.append({"pid": pid, "start_ticks": int(fields[19]),
                "cpu_seconds_including_reaped_children": sum(int(fields[j]) for j in (11,12,13,14)) / ticks,
                "rss_bytes": max(0, int(fields[21])) * page,
                "affinity": sorted(os.sched_getaffinity(pid)),
                "argv": [x.decode(errors="replace") for x in argv if x]})
        except (FileNotFoundError, ProcessLookupError, PermissionError, ValueError, IndexError):
            continue
    return live

def bounded(label, argv, env=None):
    work = OUT / label
    work.mkdir(parents=True, exist_ok=False)
    cpu = min(os.sched_getaffinity(0))
    free = floor()
    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
        resource.setrlimit(resource.RLIMIT_CPU, (SECONDS, SECONDS))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        os.sched_setaffinity(0, {cpu})
    start = time.monotonic()
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    child = None
    trigger = None
    seen = {}
    peak_rss = 0
    peak_cpu = 0.0
    write_json(label + "/START.json", {"status": "RUNNING", "argv": argv, "cwd": str(ROOT),
        "resources": {"affinity": [cpu], "address_space_bytes_per_process": MEMORY,
                      "cpu_seconds": SECONDS, "whole_invocation_wall_seconds": SECONDS},
        "free_bytes": free})
    try:
        with (work / "stdout.log").open("xb") as out, (work / "stderr.log").open("xb") as err:
            child = subprocess.Popen(argv, cwd=ROOT, env=env, stdout=out, stderr=err,
                                     preexec_fn=limits, start_new_session=True)
            write_json(label + "/CHILD.json", {"pid": child.pid, "process_group": child.pid})
            while child.poll() is None:
                live = process_group_sample(child.pid)
                rss = sum(x["rss_bytes"] for x in live)
                elapsed_cpu = sum(x["cpu_seconds_including_reaped_children"] for x in live)
                peak_rss = max(peak_rss, rss)
                peak_cpu = max(peak_cpu, elapsed_cpu)
                for row in live:
                    key = str(row["pid"]) + ":" + str(row["start_ticks"]) + ":" + repr(row["argv"])
                    seen[key] = row
                if any(x["affinity"] != [cpu] for x in live):
                    trigger = "CHILD_AFFINITY_CHANGED"
                if rss > MEMORY:
                    trigger = "OBSERVED_PROCESS_GROUP_RSS_LIMIT"
                if elapsed_cpu >= SECONDS:
                    trigger = "OBSERVED_PROCESS_GROUP_CPU_LIMIT"
                if time.monotonic() - start >= SECONDS:
                    trigger = "WHOLE_INVOCATION_WALL_LIMIT"
                if shutil.disk_usage(ROOT).free < FLOOR or shutil.disk_usage(OUT).free < FLOOR:
                    trigger = "EXISTING_DISK_HEADROOM_GUARD"
                if trigger is not None:
                    try:
                        os.killpg(child.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    break
                time.sleep(0.10)
            rc = child.wait()
            remaining = process_group_sample(child.pid)
            if remaining:
                trigger = trigger or "CHILDREN_REMAINED_AFTER_VERIFIER_EXIT"
                try:
                    os.killpg(child.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
    except BaseException as exc:
        if child is not None and child.poll() is None:
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            child.wait()
        write_json(label + "/CONTROLLER_EXCEPTION.json", {
            "error": str(exc), "native_returncode": child.returncode if child is not None else None,
            "wall_seconds": time.monotonic() - start})
        raise
    elapsed = time.monotonic() - start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu_used = (after.ru_utime + after.ru_stime) - (before.ru_utime + before.ru_stime)
    if elapsed > SECONDS:
        trigger = trigger or "WHOLE_INVOCATION_WALL_LIMIT"
    if cpu_used > SECONDS:
        trigger = trigger or "REAPED_CHILD_CPU_LIMIT"
    receipt = {"status": "PASS" if rc == 0 and trigger is None else "FAILED_OR_INCOMPLETE",
        "native_returncode": rc, "wall_seconds": elapsed, "reaped_child_cpu_seconds": cpu_used,
        "watchdog_trigger": trigger, "peak_observed_process_group_rss_bytes": peak_rss,
        "peak_observed_process_group_cpu_seconds": peak_cpu, "observed_processes": list(seen.values()),
        "sampling_complete": False, "stdout_sha256": digest(work / "stdout.log"),
        "stderr_sha256": digest(work / "stderr.log")}
    write_json(label + "/receipt.json", receipt)
    print(json.dumps({"record": label + "/receipt.json", "status": receipt["status"],
                      "native_returncode": rc, "wall_seconds": elapsed,
                      "watchdog_trigger": trigger}), flush=True)
    return receipt

def metadata(m):
    require(json.loads((OUT / "SOURCE_PREFLIGHT.json").read_bytes())["status"] == "PASS", "Preflight missing")
    existing = ROOT / ".github/workflows/verify.yml"
    lines = existing.read_text().splitlines()
    starts = [i for i, line in enumerate(lines) if line.strip() == "python3 - <<'PY'"]
    require(len(starts) == 1, "Authoritative history-fetch block changed")
    start = starts[0]
    indent = len(lines[start]) - len(lines[start].lstrip())
    end = next(i for i in range(start + 1, len(lines)) if lines[i].strip() == "PY")
    script = "\n".join(line[indent:] for line in lines[start+1:end]) + "\n"
    history = OUT / "historical_snapshot_fetch.py"
    history.write_text(script)
    plan = [
        ("history_fetch", ["python3", "-B", str(history)]),
        ("metadata_01_tests", ["python3", "-B", "-m", "unittest", "discover", "-s", "tools", "-p", "test_*.py"]),
        ("metadata_02_catalog_write", ["python3", "-B", "tools/research_catalog.py", "--write"]),
        ("metadata_03_catalog_check", ["python3", "-B", "tools/research_catalog.py", "--check"]),
        ("metadata_04_references", ["python3", "-B", "tools/check_references.py", "--check"]),
        ("metadata_05_checkpoints", ["python3", "-B", "tools/audit_checkpoints.py", "--check"]),
        ("metadata_06_preservation", ["python3", "-B", "tools/audit_preservation.py", "--check"]),
        ("metadata_07_alert", ["python3", "-B", "calculation/new_structures/U44/test_alert_check.py"]),
    ]
    steps = []
    write_json("METADATA_PLAN.json", {"commands": plan, "historical_fetch_sha256": digest(history),
               "authoritative_workflow_sha256": digest(existing)})
    for label, argv in plan:
        inputs()
        receipt = bounded(label, argv, dict(os.environ, PYTHONDONTWRITEBYTECODE="1"))
        steps.append({"label": label, "status": receipt["status"], "native_returncode": receipt["native_returncode"]})
        write_json("METADATA_RECEIPT.json", {"status": "INCOMPLETE", "steps": steps})
        if receipt["status"] != "PASS":
            write_json("METADATA_RECEIPT.json", {"status": "FAILED_OR_INCOMPLETE", "steps": steps})
            return 1
    inputs()
    working_tree_catalog_only()
    generated = {}
    for rel in catalog_outputs():
        path = ROOT / rel
        if path.is_file():
            target = OUT / "generated_catalog" / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, target)
            generated[rel] = {"sha256": digest(path), "bytes": path.stat().st_size}
    write_json("GENERATED_CATALOG.json", {"files": generated})
    write_json("METADATA_RECEIPT.json", {"status": "PASS", "steps": steps})
    return 0

def prepare_build_capture(m, argv, env):
    observer = PACKAGE / "complete_build_capture.py"
    require(digest(observer) == CAPTURE_OBSERVER_SHA256 and observer.stat().st_size == CAPTURE_OBSERVER_BYTES,
            "Complete-build observer changed")
    require(m["diagnostic_capture"] == CAPTURE_CONTRACT, "Complete-build capture contract changed")
    require(argv[:3] == ["python3", "-B", "tools/verify.py"], "Unexpected verifier entry")
    verifier = ROOT / "tools/verify.py"
    require(digest(verifier) == CAPTURE_VERIFIER_SHA256, "Capture verifier changed")
    lines = verifier.read_text().splitlines()
    require(lines[306] == CAPTURE_BUILD_LINE and lines[307] == CAPTURE_NEXT_LINE,
            "Complete-build source boundary changed")
    directory = OUT / "complete_build"
    require(directory == directory.resolve() and Path(os.environ["RUNNER_TEMP"]).resolve() in directory.parents,
            "Complete-build output is outside the owned temporary root")
    directory.mkdir(mode=0o700, parents=False, exist_ok=False)
    injection = directory / "injection"
    injection.mkdir(mode=0o700, exist_ok=False)
    copied = injection / "sitecustomize.py"
    with copied.open("xb") as stream:
        stream.write(observer.read_bytes())
    copied.chmod(0o600)
    require(digest(copied) == CAPTURE_OBSERVER_SHA256, "Observer copy changed")
    config = {
        "schema": "aaec-complete-build-capture-v1", "input_commit": os.environ["GITHUB_SHA"],
        "repository_root": str(ROOT), "verifier": str(verifier), "verifier_argv": argv[2:],
        "verifier_sha256": CAPTURE_VERIFIER_SHA256, "observer_sha256": CAPTURE_OBSERVER_SHA256,
        "lean_directory": str(ROOT / "lean"), "output_directory": str(directory),
        "build_argv": ["lake", "build", *sorted(MODULES)],
        "build_line": 307, "capture_line": 308,
        "expected_build_line": CAPTURE_BUILD_LINE, "expected_capture_line": CAPTURE_NEXT_LINE,
    }
    config_raw = (json.dumps(config, indent=2, sort_keys=True) + "\n").encode("utf-8")
    require(len(config_raw) <= 65536, "Capture config exceeds bound")
    config_path = directory / "config.json"
    with config_path.open("xb") as stream:
        stream.write(config_raw)
    config_path.chmod(0o600)
    config_hash = hashlib.sha256(config_raw).hexdigest()
    for name in ("PYTHONPATH", "PYTHONHOME", "AAEC_FULL_BUILD_CAPTURE_CONFIG",
                 "AAEC_FULL_BUILD_CAPTURE_CONFIG_SHA256"):
        env.pop(name, None)
    env.update(PYTHONPATH=str(injection),
               AAEC_FULL_BUILD_CAPTURE_CONFIG=str(config_path),
               AAEC_FULL_BUILD_CAPTURE_CONFIG_SHA256=config_hash)
    setup = {"schema": "aaec-complete-build-capture-setup-v1",
        "directory": str(directory), "config": config, "config_sha256": config_hash,
        "copied_observer_sha256": digest(copied),
        "canonical_verifier_bytes_changed": False,
        "canonical_verifier_argv_changed": False,
        "resource_limits_changed": False}
    write_json("COMPLETE_BUILD_CAPTURE_SETUP.json", setup)
    return setup

def inspect_build_capture(setup, report):
    directory = Path(setup["directory"])
    config = setup["config"]
    checks = {}
    files = {}
    error = None
    receipt = {}
    try:
        expected_names = {"config.json", "injection", "INSTALL.json", "BUILD_START.json",
                          "CAPTURE_RECEIPT.json", "build.stdout.log", "build.stderr.log"}
        checks["exact_capture_files"] = {p.name for p in directory.iterdir()} == expected_names
        checks["no_capture_error"] = not (directory / "CAPTURE_ERROR.json").exists()
        records = {}
        for name in ("INSTALL.json", "BUILD_START.json", "CAPTURE_RECEIPT.json", "config.json"):
            path = directory / name
            require(path.is_file() and not path.is_symlink() and path.stat().st_size <= 65536,
                    "Missing bounded capture record: " + name)
            raw = path.read_bytes()
            records[name] = json.loads(raw)
            files["complete_build/" + name] = {"sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw)}
        install = records["INSTALL.json"]
        start = records["BUILD_START.json"]
        receipt = records["CAPTURE_RECEIPT.json"]
        checks["config_unchanged"] = records["config.json"] == config and digest(directory / "config.json") == setup["config_sha256"]
        checks["installed_exact_input"] = install.get("status") == "INSTALLED" and install.get("input_commit") == os.environ["GITHUB_SHA"]
        checks["installed_exact_verifier"] = install.get("verifier_sha256") == CAPTURE_VERIFIER_SHA256 and install.get("argv") == config["verifier_argv"]
        checks["installed_exact_observer"] = install.get("observer_sha256") == CAPTURE_OBSERVER_SHA256
        checks["original_build_start"] = start.get("argv") == config["build_argv"] and start.get("cwd") == config["lean_directory"] and start.get("verifier_line") == 307 and start.get("native_command_not_modified") is True
        checks["complete_exact_input"] = receipt.get("status") == "COMPLETE" and receipt.get("complete") is True and receipt.get("input_commit") == os.environ["GITHUB_SHA"]
        checks["complete_source_bindings"] = receipt.get("verifier_sha256") == CAPTURE_VERIFIER_SHA256 and receipt.get("observer_sha256") == CAPTURE_OBSERVER_SHA256 and receipt.get("config_sha256") == setup["config_sha256"]
        checks["one_original_selected_build"] = receipt.get("build_argv") == config["build_argv"] and receipt.get("cwd") == config["lean_directory"] and receipt.get("subprocess_count") == 1 and receipt.get("native_result_not_modified") is True
        checks["build_returncode_matches_report"] = type(receipt.get("returncode")) is int and receipt["returncode"] == report.get("phases", {}).get("build", {}).get("returncode")
        checks["selected_modules_match_report"] = report.get("requested_build_modules") == sorted(MODULES)
        total = 0
        for stream_name in ("stdout", "stderr"):
            name = "build." + stream_name + ".log"
            path = directory / name
            require(path.is_file() and not path.is_symlink() and path.stat().st_size <= 64 * 1024 * 1024,
                    "Missing bounded full capture stream: " + name)
            row = {"sha256": digest(path), "bytes": path.stat().st_size}
            total += row["bytes"]
            files["complete_build/" + name] = row
            checks[stream_name + "_full_identity"] = receipt.get(stream_name) == row
        checks["total_capture_bound"] = total <= 128 * 1024 * 1024
        copied = directory / "injection/sitecustomize.py"
        checks["exact_injection_files"] = {p.name for p in (directory / "injection").iterdir()} == {"sitecustomize.py"}
        checks["observer_copy_unchanged"] = copied.is_file() and not copied.is_symlink() and copied.stat().st_size == CAPTURE_OBSERVER_BYTES and digest(copied) == CAPTURE_OBSERVER_SHA256
        files["complete_build/injection/sitecustomize.py"] = {"sha256": digest(copied), "bytes": copied.stat().st_size}
    except (OSError, ValueError, KeyError, TypeError, RuntimeError) as exc:
        error = type(exc).__name__ + ": " + str(exc)
    result = {"status": "PASS" if checks and all(checks.values()) and error is None else "FAILED_OR_INCOMPLETE",
        "input_commit": os.environ["GITHUB_SHA"], "checks": checks, "files": files,
        "error": error, "build_returncode": receipt.get("returncode"),
        "scope": "Complete text stdout/stderr returned by the one original selected Lake build. No pre-decoding raw-byte or killed-build completeness claim.",
        "canonical_verifier_bytes_changed": False, "canonical_result_changed": False,
        "proof_or_build_replays": 0}
    write_json("COMPLETE_BUILD_CAPTURE_BINDING.json", result)
    return result

def verify(m):
    require(json.loads((OUT / "METADATA_RECEIPT.json").read_bytes())["status"] == "PASS", "Metadata incomplete")
    working_tree_catalog_only()
    catalog = json.loads((OUT / "GENERATED_CATALOG.json").read_bytes())["files"]
    for rel, row in catalog.items():
        pin(ROOT / rel, row)
    runtime_before = runtime_identity()
    require(runtime_before["compiler_sha256"] == m["compiler_binary_sha256"], "Compiler changed")
    write_json("RUNTIME_BEFORE.json", runtime_before)
    cache_before = inspect_unaccepted_build_cache(m, "before")
    require(cache_before["status"] == "PASS", "Original unaccepted pairs changed before invocation")
    env = dict(os.environ)
    env.pop("LEAN4CHECKER", None)
    env.pop("LEAN_PATH", None)
    env.update(LEAN_NUM_THREADS="1", KERNEL_REPLAY_JOBS="1",
               KERNEL_REPLAY_BATCH_SIZE="1", KERNEL_REPLAY_BUDGET_MIN="20",
               PYTHONDONTWRITEBYTECODE="1", ELAN_TOOLCHAIN=m["toolchain"])
    report_path = OUT / "verification_report.json"
    argv = ["python3", "-B", "tools/verify.py", "--changed", m["baseline_commit"],
            "--report-json", str(report_path)]
    capture_setup = prepare_build_capture(m, argv, env)
    native = bounded("canonical_verify", argv, env)
    inputs()
    working_tree_catalog_only()
    for rel, row in catalog.items():
        pin(ROOT / rel, row)
    runtime_after = runtime_identity()
    write_json("RUNTIME_AFTER.json", runtime_after)
    require(runtime_before["compiler_sha256"] == runtime_after["compiler_sha256"], "Compiler identity changed")
    require(runtime_before["checker_tracked_files"] == runtime_after["checker_tracked_files"],
            "Official checker source changed during invocation")
    cache_after = inspect_unaccepted_build_cache(m, "after")
    try:
        report = json.loads(report_path.read_bytes()) if report_path.exists() else {}
    except (OSError, ValueError) as exc:
        report = {}
        write_json("REPORT_PARSE_FAILURE.json", {"error": str(exc), "raw_report_preserved": report_path.exists()})
    capture_binding = inspect_build_capture(capture_setup, report)
    phases = report.get("phases", {})
    replay = phases.get("kernel_replay", {})
    audit = report.get("endpoint_audits", {}).get(PROJECT, {})
    axioms = audit.get("observed_axioms", {})
    checks = {
        "native_command_and_resources": native["status"] == "PASS",
        "complete_original_build_diagnostics": capture_binding["status"] == "PASS",
        "original_unaccepted_pairs_preserved": cache_before["status"] == cache_after["status"] == "PASS",
        "canonical_pass": report.get("status") == "passed" and not report.get("errors"),
        "changed_mode": report.get("mode") == "changed" and report.get("base") == m["baseline_commit"],
        "exact_input_head": report.get("source_commit") == os.environ["GITHUB_SHA"],
        "six_selected_modules": report.get("requested_build_modules") == sorted(MODULES),
        "one_selected_project": report.get("requested_audit_projects") == [PROJECT],
        "exact_new_sources": set(m["source_sha256"]) == set(MODULES) and all(
            report.get("source_modules_sha256", {}).get(module) == m["source_sha256"][module]
            for module in MODULES),
        "toolchain": report.get("toolchain") == m["toolchain"],
        "unchanged_verifier": report.get("verification_script_sha256") == m["baseline_files"]["tools/verify.py"]["sha256"],
        "unchanged_parser": report.get("verification_support_sha256", {}).get("lean_source.py") ==
                            m["baseline_files"]["tools/lean_source.py"]["sha256"],
        "all_canonical_phases": all(phases.get(x, {}).get("status") == "passed"
                                   for x in ("rules", "build", "kernel_replay", "axioms")),
        "all_build_selections": phases.get("build", {}).get("selected_module_count") == len(MODULES),
        "all_fresh_official_replays": replay.get("module_count") == len(MODULES) and replay.get("incomplete_count") == 0
            and replay.get("requested_replay_count") == len(MODULES) and replay.get("accepted_unchanged_count") == 0,
        "endpoint_scope": audit.get("requested") == m["endpoints"] and set(axioms) == set(m["endpoints"])
            and phases.get("axioms", {}).get("endpoint_entries_checked") == len(m["endpoints"]),
        "allowed_axioms": report.get("allowed_axioms") == m["allowed_axioms"]
            and all(set(v) <= set(m["allowed_axioms"]) for v in axioms.values()),
    }
    module_bindings = {}
    for module in MODULES:
        object_base = ROOT / "lean/.lake/build/lib/lean" / module.replace(".", "/")
        obj = Path(str(object_base) + ".olean")
        trace = Path(str(object_base) + ".trace")
        key = hashlib.sha256(m["toolchain"].encode())
        if obj.is_file():
            key.update(obj.read_bytes())
            if trace.is_file():
                key.update(trace.read_bytes())
        module_bindings[module] = {
            "source_sha256": m["source_sha256"][module],
            "object_sha256": digest(obj) if obj.is_file() else None,
            "trace_sha256": digest(trace) if trace.is_file() else None,
            "replay_key": key.hexdigest() if obj.is_file() else None,
            "exported_replay_key_matches": obj.is_file() and
                replay.get("accepted_module_keys", {}).get(module) == key.hexdigest(),
            "endpoint_axioms": {e: axioms[e] for e in m["endpoints"]
                if m["endpoint_modules"][e] == module and e in axioms}}
    checks["same_exported_replay_keys"] = all(
        row["exported_replay_key_matches"] for row in module_bindings.values())
    accepted = all(checks.values())
    stdout = (OUT / "canonical_verify/stdout.log").read_text(errors="replace")
    if replay.get("requested_replay_count") == len(MODULES):
        checker_mode = ("official_interpreter" if "using the interpreter (lean --run)" in stdout
                        else "official_compiled_binary")
    elif replay.get("accepted_unchanged_count") == len(MODULES):
        checker_mode = "canonical_unchanged_accepted_key"
    else:
        checker_mode = "not_established"
    binding = {"status": "PASS" if accepted else "FAILED_OR_INCOMPLETE",
        "scope": "Six selected canonical modules; imported cache fills receive zero new mathematical credit",
        "input_commit": os.environ["GITHUB_SHA"], "baseline_commit": m["baseline_commit"],
        "modules": MODULES, "module_bindings": module_bindings,
        "fresh_replays": replay.get("requested_replay_count"),
        "accepted_unchanged_replays": replay.get("accepted_unchanged_count"),
        "endpoint_axioms": axioms, "checks": checks,
        "complete_build_capture": capture_binding,
        "complete_build_capture_binding_sha256": digest(OUT / "COMPLETE_BUILD_CAPTURE_BINDING.json"),
        "unaccepted_build_cache": {"contract": UNACCEPTED_BUILD_CACHE_CONTRACT,
            "before": cache_before, "after": cache_after,
            "receipt_sha256": {name: digest(OUT / name) for name in (
                "UNACCEPTED_BUILD_CACHE_PREFLIGHT.json", "UNACCEPTED_BUILD_CACHE_BEFORE.json",
                "UNACCEPTED_BUILD_CACHE_AFTER.json")}},
        "raw_report_sha256": digest(report_path) if report_path.exists() else None,
        "native_receipt_sha256": digest(OUT / "canonical_verify/receipt.json"),
        "checker_mode": checker_mode,
        "checker_commit": runtime_after["checker_commit"],
        "checker_binary_sha256": runtime_after["checker_binary_sha256"],
        "compiler_sha256": runtime_after["compiler_sha256"],
        "canonical_whole_repository_claim": False, "reverse646_restarted": False}
    write_json("ACCEPTANCE_BINDING.json", binding)
    print(json.dumps({"record": "ACCEPTANCE_BINDING.json", "value": binding}, sort_keys=True), flush=True)
    return 0 if accepted else 1

def finalize():
    OUT.mkdir(parents=True, exist_ok=True)
    final_integrity = True
    try:
        inputs()
    except BaseException as exc:
        final_integrity = False
        write_json("FINAL_INTEGRITY_FAILURE.json", {"error": str(exc),
            "raw_evidence_exported": True, "no_acceptance_inferred": True})
    exports = {}
    for module in MODULES:
        base = ROOT / "lean/.lake/build/lib/lean" / module.replace(".", "/")
        for suffix in (".olean", ".ilean", ".trace"):
            path = Path(str(base) + suffix)
            if path.is_file():
                destination = OUT / "native_output" / (module.rsplit(".", 1)[1] + suffix)
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, destination)
                exports[str(destination.relative_to(OUT))] = {
                    "sha256": digest(destination), "bytes": destination.stat().st_size}
    ledger = ROOT / "lean/.lake/kernel-replay-ok.json"
    if ledger.is_file():
        shutil.copyfile(ledger, OUT / "kernel-replay-ok.after.json")
    accepted = False
    binding = {}
    if (OUT / "ACCEPTANCE_BINDING.json").is_file():
        try:
            binding = json.loads((OUT / "ACCEPTANCE_BINDING.json").read_bytes())
        except (OSError, ValueError) as exc:
            write_json("BINDING_PARSE_FAILURE.json", {"error": str(exc), "raw_binding_preserved": True})
    capture = binding.get("complete_build_capture", {})
    capture_names = {"complete_build/" + x for x in ("config.json", "injection/sitecustomize.py",
        "INSTALL.json", "BUILD_START.json", "CAPTURE_RECEIPT.json", "build.stdout.log", "build.stderr.log")}
    final_checks = {
        "all_control_and_source_pins_unchanged": final_integrity,
        "accepted_binding": binding.get("status") == "PASS",
        "unaccepted_cache_receipts_unchanged": binding.get("unaccepted_build_cache", {}).get("contract") == UNACCEPTED_BUILD_CACHE_CONTRACT
            and set(binding.get("unaccepted_build_cache", {}).get("receipt_sha256", {})) == {
                "UNACCEPTED_BUILD_CACHE_PREFLIGHT.json", "UNACCEPTED_BUILD_CACHE_BEFORE.json", "UNACCEPTED_BUILD_CACHE_AFTER.json"}
            and all((OUT / name).is_file() and not (OUT / name).is_symlink() and digest(OUT / name) == value
                for name, value in binding.get("unaccepted_build_cache", {}).get("receipt_sha256", {}).items()),
        "retained_original_pair_exports": all(
            exports.get("native_output/" + row["module"].rsplit(".", 1)[1] + ".olean") ==
                {"sha256": row["object"]["sha256"], "bytes": row["object"]["bytes"]}
            and exports.get("native_output/" + row["module"].rsplit(".", 1)[1] + ".trace") ==
                {"sha256": row["trace"]["sha256"], "bytes": row["trace"]["bytes"]}
            for row in UNACCEPTED_BUILD_CACHE_CONTRACT["pairs"]),
        "complete_build_capture_binding_unchanged": (OUT / "COMPLETE_BUILD_CAPTURE_BINDING.json").is_file() and
            digest(OUT / "COMPLETE_BUILD_CAPTURE_BINDING.json") == binding.get("complete_build_capture_binding_sha256"),
        "complete_build_capture_preserved": capture.get("status") == "PASS" and
            set(capture.get("files", {})) == capture_names and not (OUT / "complete_build/CAPTURE_ERROR.json").exists() and
            all((OUT / rel).is_file() and not (OUT / rel).is_symlink() and
                (OUT / rel).stat().st_size == row.get("bytes") and digest(OUT / rel) == row.get("sha256")
                for rel, row in capture.get("files", {}).items()),
        "exported_objects_match": all(
            exports.get("native_output/" + module.rsplit(".", 1)[1] + ".olean", {}).get("sha256")
                == binding.get("module_bindings", {}).get(module, {}).get("object_sha256")
                and bool(binding.get("module_bindings", {}).get(module, {}).get("object_sha256"))
            for module in MODULES),
        "exported_traces_match": all(
            exports.get("native_output/" + module.rsplit(".", 1)[1] + ".trace", {}).get("sha256")
                == binding.get("module_bindings", {}).get(module, {}).get("trace_sha256")
            for module in MODULES),
        "raw_report_unchanged": (OUT / "verification_report.json").is_file() and
            digest(OUT / "verification_report.json") == binding.get("raw_report_sha256"),
        "native_receipt_unchanged": (OUT / "canonical_verify/receipt.json").is_file() and
            digest(OUT / "canonical_verify/receipt.json") == binding.get("native_receipt_sha256"),
    }
    accepted = all(final_checks.values())
    write_json("OUTPUT_STATUS.json", {"status": "ACCEPTED_BY_BOUND_CANONICAL_GATE" if accepted else
        "UNACCEPTED_OR_INCOMPLETE", "files": exports, "final_checks": final_checks,
        "scope": "An exported object alone is not acceptance; no reverse646 state is used.",
        "log_scope": "Original verifier stdout/stderr and separately retained complete returned Lake build text; the canonical verifier and its own tail fields are unchanged. Missing or interrupted build capture is incomplete."})
    for name in ("UNACCEPTED_BUILD_CACHE_PREFLIGHT.json", "UNACCEPTED_BUILD_CACHE_BEFORE.json",
                 "UNACCEPTED_BUILD_CACHE_AFTER.json", "SOURCE_PREFLIGHT.json", "METADATA_RECEIPT.json", "canonical_verify/receipt.json",
                 "COMPLETE_BUILD_CAPTURE_BINDING.json", "ACCEPTANCE_BINDING.json", "OUTPUT_STATUS.json"):
        path = OUT / name
        if path.is_file():
            try:
                value = json.loads(path.read_bytes())
            except (OSError, ValueError) as exc:
                print(json.dumps({"record": name, "sha256": digest(path),
                                  "parse_error": str(exc), "raw_file_preserved": True}), flush=True)
                continue
            if "observed_processes" in value:
                value["observed_process_count"] = len(value.pop("observed_processes"))
            if "runtime" in value:
                value["runtime"].pop("checker_tracked_files", None)
            print(json.dumps({"record": name, "sha256": digest(path), "value": value}, sort_keys=True), flush=True)
        else:
            print(json.dumps({"record": name, "observed": False}), flush=True)
    for path in sorted(OUT.rglob("*.log")):
        raw = path.read_bytes()
        print(json.dumps({"log": str(path.relative_to(OUT)), "sha256": digest(path),
                          "bytes": len(raw), "tail": raw[-12000:].decode(errors="replace")}), flush=True)
    index = {str(p.relative_to(OUT)): {"sha256": digest(p), "bytes": p.stat().st_size}
             for p in sorted(OUT.rglob("*")) if p.is_file() and p.name != "ARTIFACT_INDEX.json"}
    write_json("ARTIFACT_INDEX.json", {"input_commit": os.environ["GITHUB_SHA"], "files": index})
    print(json.dumps({"artifact_index_sha256": digest(OUT / "ARTIFACT_INDEX.json"),
                      "file_count": len(index), "output_directory": str(OUT)}), flush=True)
    return 0 if final_integrity else 1

if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) == 2 else ""
    require(mode in ("preflight", "metadata", "verify", "finalize"), "Expected one lifecycle phase")
    try:
        if mode == "finalize":
            result = finalize()
        else:
            manifest = inputs()
            if mode == "preflight":
                preflight(manifest)
                result = 0
            elif mode == "metadata":
                result = metadata(manifest)
            else:
                result = verify(manifest)
    except BaseException as exc:
        if OUT.exists():
            write_json("CONTROLLER_FAILURE_" + mode + ".json", {"status": "FAILED_OR_INCOMPLETE",
                       "phase": mode, "error": str(exc), "no_acceptance_inferred": True})
        print(json.dumps({"controller_phase": mode, "error": str(exc)}), flush=True)
        raise
    sys.exit(result)
