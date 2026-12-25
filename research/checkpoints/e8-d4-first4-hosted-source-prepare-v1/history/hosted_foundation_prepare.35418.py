#!/usr/bin/env python3
"""Restore actual615, compose existing D3 certificates, and freeze pending native11 sources.
No original intake main, Lean/checker, finite predicate, runtime installer or query.
"""
from pathlib import Path, PurePosixPath
import argparse, ast, contextlib, hashlib, importlib.util, json, os, re, resource
import shutil, signal, stat, subprocess, sys, time, urllib.parse, urllib.request
sys.dont_write_bytecode = True

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-native11-foundation-prepare"
WORKFLOW = ".github/workflows/research-e8-native11-foundation-prepare.yml"
SCHEMA = "e8-native11-foundation-prepare-plan-v1"
BASE = "d788998ed6ac44d7ec5c3549ab48990e47ec417d"
BASE_TREE = "920207a90fd9c0209ec66ab9059bd149e27a532f"
SOURCE = "daff4c8869d7e5b08a2a485dac6af5411666ae6c"
SOURCE_TREE = "17ff1810635afe75b270c3bfdd1bf8fa20f89205"
SOURCE_PLAN_PATH = "research/ci/e8_prefix_certificate_recovery/native10_source_pins.json"
SOURCE_PLAN_SHA = "bc9288f6ef2522e5672ebb4e11ad4350bde30eb3befd80664254080687169f4d"
SOURCE_PLAN_BYTES = 422261
BUNDLE_SHA = "026a4b22525b94526560560b060ef2f055cfe36803780caf76c06caf3ac1dd41"
BUNDLE_BYTES = 2892862
B00 = "b00ded0f016cd8bf14b60db3b61597580caf707e00c4d7cff387ed5b037edd4d"
B9 = "b9fc2db1abbc97cfcd95569bd1981a8cb8ca8692d625b43df3d1703b0fedcbc5"
UTILITY = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
LEGACY = "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"
DD5 = "dd5e2dd17d8c143638f5835a2f5cf7b3b495991baa64918123296fd43cac3e03"
BASE_HELPER = "fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8"
INTAKE_PLAN_SHA = "becd910aacde9e42e8d50095a0ea4f68c898116790cd6d4de2e0d62292279a70"
INTAKE_STATUS = "EXACT_SOURCE_BOUND_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION"
P6 = "research/ci/e8_hosted_native6_wrapper_v1"
P10 = "research/ci/e8_hosted_native10_wrapper_v1"
RP = "reports/research/EightPrefixCertificateNative/e8-native-0010-51700350288"
MIB = 1048576
LIMITS = {"cpu_affinity_count": 1, "address_space_bytes": 8 * 1024**3,
          "cpu_seconds": 1200, "wall_seconds": 1260}
PARENT = {
    "pairs": 516,
    "source_plan_sha256": "ec849aabd1eeef05340178c89dc7ed0b8e1377136042071fad1f757a9dd47d60",
    "intake_receipt_sha256": "5e65faf6bc2ce0336850aecc3ff13dcc35c936cc0748d50ccf0b49148ae9210a",
    "modules_sha256": "03e388f1fa5d8c6830b74e3102ed4964116dff6fcc319d6b1f41e7106bdd3bd9"}
BASE_ZIP = {"bytes": 50903004, "sha256": "d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3"}
DELTA_ZIP = {"bytes": 53902971, "sha256": "b8fbda4e6fd9118b18b6b34886a3fa2aa5dc929d23b35c22a1a0afe0bb471d93"}
RESULT_ZIP = {"bytes": 17810890, "sha256": "c10af16e703583f9ffc99c6d39f23c2bf45d456f7cb79013e66ec027bf27ca81"}
BASE_MANIFEST = "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2"
DELTA_MANIFEST = "5e9cabafae95448394972914d96e3ae4cf66cf8f491cf42bc3ffb0eca9d8aa7b"
MASTER = "c90d510cfc54c244e3a36908902c0cf62e638ce382e589be83452e1cae2ea57a"
GATE_MANIFEST = "c1faa0e4db3cc30610ef12356cc772049af81db7480224e348167a1b891aed7e"
NATIVE_CONTEXT = "f9897c161b031dd14ddf7a1c0e9a0cd4a709eee13a98a1b94e963db5b3f4c422"
HELPERS = {
    "base_parts": {"path": P6 + "/reassemble_intake_parts.py", "bytes": 3696,
        "sha256": "c8b2331194550028fe042aa974f96f8a85f942d1526bacd0eb488fd678682218"},
    "delta_parts": {"path": "research/ci/e8_native11_foundation_prepare_v1/reassemble_delta_parts.py", "bytes": 3702,
        "sha256": "a74df3ff3eea435b7e24f373f956f8027a3806fc4c5080c88ca43cc512437ec0"},
    "base_content": {"path": P6 + "/intake_content_transport_v2.py", "bytes": 9720, "sha256": BASE_HELPER},
    "delta_content": {"path": P10 + "/intake_delta_content_transport.py", "bytes": 15193, "sha256": DD5}}
ARTIFACTS = {
    "base": {"archive": BASE_ZIP, "manifest_sha256": BASE_MANIFEST,
        "parts_manifest": {"path": P6 + "/assets/intake243_parts/PARTS.json", "bytes": 2393,
            "sha256": "6339a5832ef8eca343800c57ed0ee634876e08ed010c262e3d1f84de7b263a22"}},
    "delta": {"archive": DELTA_ZIP, "manifest_sha256": DELTA_MANIFEST,
        "parts_manifest": {"path": "research/ci/e8_native11_foundation_prepare_v1/assets/intake615_delta_parts/PARTS.json", "bytes": 2400,
            "sha256": "f11934cb070a9f18dda992dd332fabaf2270f4962e720aba70d25d591c333c28"}}}
SOURCE_BINDING = {"base_commit": BASE, "base_tree": BASE_TREE, "commit": SOURCE, "tree": SOURCE_TREE,
    "bundle": {"path": P10 + "/assets/native10_source.bundle", "sha256": BUNDLE_SHA, "bytes": BUNDLE_BYTES},
    "proof_plan_path": SOURCE_PLAN_PATH, "proof_plan_sha256": SOURCE_PLAN_SHA, "proof_plan_bytes": SOURCE_PLAN_BYTES}
ORIGINAL_INTAKE = {"plan": {"path": RP + "/intake_preparation/source_pins.json",
    "sha256": INTAKE_PLAN_SHA, "bytes": 47666},
    "controller_sha256": B00, "utility_sha256": UTILITY, "legacy_sha256": LEGACY}
EXPECTED_RESULT = {"pairs": 615, "accepted_target_count": 99, "reused_existing_pair_count": 516,
    "parent_master_status": "failed", "execution_sha256": MASTER,
    "gate_manifest_sha256": GATE_MANIFEST, "native_context_sha256": NATIVE_CONTEXT}
C11 = "research/ci/e8_native11_foundation_prepare_v1"
ACCEPTED = {
    "pairs": 615,
    "source_plan_sha256": "becd910aacde9e42e8d50095a0ea4f68c898116790cd6d4de2e0d62292279a70",
    "intake_receipt_sha256": "a5429fb6976d464acd6d594f43f53a466dbb45988b36e272b10069d09992d48e",
    "modules_sha256": "5924819c47e00376677b0a242f183a72d2ab2a03f645a00d88ba8cbaf2b8f6ae"}
STATIC_INPUTS = {"path": C11 + "/STATIC_FILES.json", "sha256": "566ee9c9c842f56135565b05a8d773620d327ac0f151dcf107b29aaafbcac4c5", "bytes": 28466}
D3_STAGE = "7225957b23ec0bf345b4263bd27d581e494eb04bf4748797878ac99acfab8521"
STAGER = "72d5ccb5eb64485cabb6ea51ae57c99923be360e81d3dec0642280d55503c816"
NEW_GATE = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
RESULT_INTAKE = "ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556"
CI = "research/ci/e8_prefix_certificate_recovery/"
NEW_GATE_PATH = CI + "gate_native_depth4_partition_v2.py"
RESULT_INTAKE_PATH = CI + "intake_native_depth4_partition_v2.py"
NEW_PLAN = CI + "native11_source_pins.json"
SOURCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/sources"
EVIDENCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/evidence/native11_foundation"
DATA4_PATH = SOURCE_PREFIX + "/P196/NeutralNineCap/RankDataRecovered/Depth4.lean"
OLD_DATA4 = "f29801e379f6037f3637261ce46ace0055018fdd730252d5dbf0e2e954912c1a"
NEW_DATA4 = "e8a010e959f5c64dc5e26dcc1561ef003364e8eb0a3a1b06461e1f926b31243f"
TOOLS_TREE = "7a2212e642c70d6c13ef32511f0817390b646618"
CATALOG_SHA = "63345cbe30796d954ae0979377c41a3af5cbfb14e4b9f593b590b3092e8d6d5a"
VERIFY_SHA = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
BINDINGS_SHA = "5a4e12c8c7bf1193f0c91fa38eca4880ccfb2620e4617508161f325f637b377c"
LOCAL_BRANCH = "e8-native-source/e8-native-0011"
D3_STATUS = "ORIGINAL80_PASSED_LEAVES_BOUND_SIX_D3_SOURCES_READY_NOT_COMPILED"
FOUNDATION = {"static_inputs": STATIC_INPUTS, "d3_stage_sha256": D3_STAGE,
    "stager_sha256": STAGER, "source_branch": LOCAL_BRANCH, "source_plan_path": NEW_PLAN,
    "include_d3_assembly": True, "target_count": 31, "printed_endpoints": 14,
    "literal_modules": 23, "proof_modules": 8, "d4_source_leaves": 0,
    "original_intake_main_invocations": 0, "original_failed_source_sha256": OLD_DATA4,
    "replacement_facade_sha256": NEW_DATA4, "tools_tree": TOOLS_TREE,
    "maintenance_tests": "REUSE_EXACT_ORIGINAL_104_PASS_WITH_UNCHANGED_TOOLS_TREE"}
PLAN_KEYS = {"schema", "binding_status", "repository", "branch", "workflow_path", "runner",
    "helpers", "artifacts", "source", "original_intake", "accepted_input", "foundation", "limits"}

DEADLINE = None


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(MIB), b""):
            h.update(block)
    return h.hexdigest()


def unique(pairs):
    value = {}
    for key, item in pairs:
        need(key not in value, "Duplicate JSON key")
        value[key] = item
    return value


def reject_constant(value):
    raise ValueError("Nonfinite JSON constant: " + value)


def read_json(path):
    return json.loads(Path(path).read_bytes(), object_pairs_hook=unique, parse_constant=reject_constant)


def write_json(path, value, replace=False):
    path = Path(path)
    target = path.with_name(path.name + ".tmp") if replace else path
    with target.open("x", encoding="utf-8") as stream:
        json.dump(value, stream, indent=2, sort_keys=True, allow_nan=False)
        stream.write("\n"); stream.flush(); os.fsync(stream.fileno())
    if replace:
        os.replace(target, path)


def relative(value):
    need(isinstance(value, str) and re.fullmatch(r"[A-Za-z0-9_./-]+", value), "Unsafe relative path")
    p = PurePosixPath(value)
    need(not p.is_absolute() and all(x not in ("", ".", "..") for x in value.split("/")),
         "Noncanonical relative path")
    need(p.as_posix() == value, "Noncanonical spelling")
    return p


def digest(value, size=64):
    need(isinstance(value, str) and re.fullmatch("[0-9a-f]{" + str(size) + "}", value), "Invalid digest")
    return value


def regular(root, name):
    p = Path(root).joinpath(*relative(name).parts)
    need(p == p.resolve() and p.resolve().is_relative_to(root), "Aliased file")
    need(stat.S_ISREG(p.lstat().st_mode), "Expected regular file")
    return p


def pinned(root, binding):
    need(isinstance(binding, dict) and set(binding) == {"path", "sha256", "bytes"}, "Invalid descriptor")
    digest(binding["sha256"])
    need(type(binding["bytes"]) is int and binding["bytes"] >= 0, "Invalid byte count")
    p = regular(root, binding["path"])
    need(p.stat().st_size == binding["bytes"] and sha(p) == binding["sha256"], "Pinned file mismatch")
    return p


def exact_archive(path, binding):
    need(path.is_file() and not path.is_symlink(), "Missing archive")
    need(path.stat().st_size == binding["bytes"] and sha(path) == binding["sha256"], "Archive mismatch")


def clean_env():
    env = dict(os.environ)
    for key in list(env):
        upper = key.upper()
        if upper.startswith(("GITHUB_", "ACTIONS_", "GIT_")) or any(
                word in upper for word in ("TOKEN", "PASSWORD", "SECRET", "CREDENTIAL", "AUTHORIZATION")):
            env.pop(key, None)
    env.update(PYTHONDONTWRITEBYTECODE="1", PYTHONNOUSERSITE="1", LANG="C", LC_ALL="C",
        GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_SYSTEM=os.devnull, GIT_CONFIG_GLOBAL=os.devnull,
        GIT_NO_REPLACE_OBJECTS="1", GIT_TERMINAL_PROMPT="0")
    return env


def remaining():
    need(DEADLINE is not None, "Phase deadline absent")
    value = DEADLINE - time.monotonic()
    need(value > 0, "Phase wall deadline exhausted")
    return value


def resource_limits():
    global DEADLINE
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_AS, (LIMITS["address_space_bytes"],) * 2)
    resource.setrlimit(resource.RLIMIT_CPU, (LIMITS["cpu_seconds"],) * 2)
    DEADLINE = time.monotonic() + LIMITS["wall_seconds"]
    def timeout(signum, frame):
        signal.setitimer(signal.ITIMER_REAL, 0)
        raise TimeoutError("Metadata phase wall limit")
    signal.signal(signal.SIGALRM, timeout)
    signal.signal(signal.SIGTERM, timeout)
    signal.signal(signal.SIGINT, timeout)
    signal.setitimer(signal.ITIMER_REAL, LIMITS["wall_seconds"])


def command(c, label, argv, cwd, timeout=180):
    need(re.fullmatch(r"[a-z][a-z0-9_-]{0,79}", label), "Invalid command label")
    prefix = c["evidence"] / (c["phase"] + "-" + label)
    started = time.monotonic()
    record = {"argv": [str(x) for x in argv], "cwd": str(cwd), "status": "STARTED"}
    write_json(prefix.with_suffix(".started.json"), record)
    child = None
    try:
        with prefix.with_suffix(".stdout.log").open("xb") as out, prefix.with_suffix(".stderr.log").open("xb") as err:
            child = subprocess.Popen(record["argv"], cwd=cwd, env=clean_env(),
                stdin=subprocess.DEVNULL, stdout=out, stderr=err, start_new_session=True)
            child.wait(timeout=min(timeout, remaining()))
        record.update(exit_code=child.returncode, status="PASS" if child.returncode == 0 else "FAILED")
        need(child.returncode == 0, "Metadata command failed: " + label)
    except BaseException as error:
        record.update(status="FAILED", error_type=type(error).__name__)
        raise
    finally:
        if child is not None and child.poll() is None:
            os.killpg(child.pid, signal.SIGTERM)
            try:
                child.wait(timeout=15)
            except subprocess.TimeoutExpired:
                os.killpg(child.pid, signal.SIGKILL)
                child.wait(timeout=5)
        record["seconds"] = time.monotonic() - started
        if child is not None:
            record["exit_code"] = child.returncode
        for suffix in ("stdout.log", "stderr.log"):
            path = prefix.with_suffix("." + suffix)
            if path.exists():
                record[suffix] = {"bytes": path.stat().st_size, "sha256": sha(path)}
        write_json(prefix.with_suffix(".json"), record)
    raw = prefix.with_suffix(".stdout.log")
    need(raw.stat().st_size <= 2 * MIB, "Metadata command stdout bound")
    return raw.read_text(encoding="utf-8")


def git(c, label, argv):
    executable = shutil.which("git")
    need(executable is not None, "Git unavailable")
    return command(c, label, [executable, "-c", "core.hooksPath=" + os.devnull,
        "-c", "core.fsmonitor=false", *argv], c["source_repo"])


def check_source(c, label, commit=SOURCE, tree=SOURCE_TREE):
    need(git(c, label + "-head", ["rev-parse", "HEAD"]).strip() == commit, "Source HEAD mismatch")
    need(git(c, label + "-tree", ["rev-parse", "HEAD^{tree}"]).strip() == tree, "Source tree mismatch")
    need(git(c, label + "-clean", ["status", "--porcelain=v1", "--untracked-files=all"]) == "",
         "Source checkout is not clean")


def common(a):
    if not __debug__:
        raise RuntimeError("Python optimization is not permitted")
    controls, repo, root = (Path(x).absolute() for x in (a.controls, a.source_repo, a.root))
    for p in (controls, repo, root):
        need(p == p.resolve() and not p.is_symlink(), "Aliased root")
    need(controls.is_dir() and repo.is_dir() and root.is_dir(), "Missing YAML-provided root")
    for x, y in ((root, controls), (root, repo)):
        need(not x.is_relative_to(y) and not y.is_relative_to(x), "Overlapping roots")
    need(controls != repo and not controls.is_relative_to(repo), "Source checkout contains controls")
    if repo.is_relative_to(controls):
        need(repo == controls / "e8-foundation-prepare-source", "Unexpected nested source checkout")
    pp = Path(a.plan).absolute()
    need(pp.is_relative_to(controls), "Plan must be inside controls checkout")
    need(sha(regular(controls, pp.relative_to(controls).as_posix())) == digest(a.plan_sha256),
         "Wrapper plan mismatch")
    p = read_json(pp)
    need(set(p) == PLAN_KEYS and p["schema"] == SCHEMA and p["binding_status"] == "FROZEN_READY",
         "Unexpected plan schema or state")
    for key, value in (("repository", REPO), ("branch", BRANCH), ("workflow_path", WORKFLOW),
            ("helpers", HELPERS), ("artifacts", ARTIFACTS), ("source", SOURCE_BINDING),
            ("original_intake", ORIGINAL_INTAKE), ("accepted_input", ACCEPTED),
            ("foundation", FOUNDATION), ("limits", LIMITS)):
        need(p[key] == value, "Fixed binding mismatch: " + key)
    need(p["runner"]["path"] == C11 + "/hosted_foundation_prepare.py", "Runner publication path changed")
    need(pinned(controls, p["runner"]) == Path(__file__).resolve(), "Runner identity mismatch")
    for binding in HELPERS.values():
        pinned(controls, binding)
    for item in ARTIFACTS.values():
        pinned(controls, item["parts_manifest"])
    pinned(controls, SOURCE_BINDING["bundle"])
    pinned(controls, ORIGINAL_INTAKE["plan"])
    static = validate_static(controls)
    need(os.environ.get("GITHUB_REPOSITORY") == REPO and os.environ.get("GITHUB_REF_NAME") == BRANCH,
         "Wrong workflow repository or branch")
    need(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Only original attempt is permitted")
    need(os.environ.get("GITHUB_EVENT_NAME") == "push" and
         os.environ.get("GITHUB_JOB") == "foundation-prepare", "Wrong workflow event or job")
    run = os.environ.get("GITHUB_RUN_ID", "")
    need(re.fullmatch(r"[1-9][0-9]{0,19}", run), "Invalid actual run ID")
    context = {"repository": REPO, "branch": BRANCH, "workflow_path": WORKFLOW,
        "workflow_source_commit": digest(os.environ.get("GITHUB_SHA", ""), 40),
        "run_id": run, "run_attempt": "1"}
    evidence = root / "evidence"
    need(evidence.is_dir() and evidence == evidence.resolve(), "Missing owned evidence root")
    preflight = read_json(regular(root, "evidence/JOB_STARTED.json"))
    need(preflight["status"] == "STARTED" and preflight["wrapper_plan_sha256"] == a.plan_sha256,
         "Preflight status or plan differs")
    need(all(preflight["context"].get(k) == v for k, v in context.items()), "Preflight context differs")
    identity = {"context": context, "wrapper_plan_sha256": a.plan_sha256,
                "controls": str(controls), "source_repo": str(repo), "work_root": str(root)}
    if a.phase == "restore":
        for name in ("inputs", "accepted615", "d3_stage", "foundation_bundle", "staging", "freeze"):
            need(not os.path.lexists(root / name), "Preserve previous phase output")
        (root / "inputs").mkdir()
        write_json(evidence / "RUNNER_CONTEXT.json", identity)
    else:
        need(read_json(regular(root, "evidence/RUNNER_CONTEXT.json")) == identity,
             "Missing or different original runner context")
    return {"controls": controls, "source_repo": repo, "root": root, "static": static,
            "evidence": evidence, "context": identity, "plan": p, "phase": a.phase}

def first_attempt(c):
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, request, fp, code, message, headers, newurl):
            return None
    token = os.environ.pop("GH_TOKEN", None)
    need(isinstance(token, str) and token, "Restore requires authorized read-only API token")
    opener = urllib.request.build_opener(NoRedirect())
    def api(suffix):
        request = urllib.request.Request("https://api.github.com/repos/" + REPO + suffix,
            headers={"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                     "User-Agent": "e8-native11-foundation-prepare", "X-GitHub-Api-Version": "2022-11-28"})
        with opener.open(request, timeout=min(30, remaining())) as response:
            need(response.status == 200, "GitHub metadata response failed")
            raw = response.read(2 * MIB + 1)
        need(len(raw) <= 2 * MIB, "GitHub metadata size bound")
        return json.loads(raw, object_pairs_hook=unique, parse_constant=reject_constant)
    ctx = c["context"]["context"]
    current = api("/actions/runs/" + ctx["run_id"])
    need(str(current["id"]) == ctx["run_id"] and current["head_sha"] == ctx["workflow_source_commit"],
         "Actual run identity differs")
    need(current["head_branch"] == BRANCH and current["run_attempt"] == 1 and current["path"] == WORKFLOW,
         "Actual workflow identity differs")
    runs = api("/actions/workflows/" + str(current["workflow_id"]) +
               "/runs?branch=" + urllib.parse.quote(BRANCH, safe="") + "&per_page=100")
    need(runs["total_count"] == len(runs["workflow_runs"]) == 1, "Prior branch run exists")
    need(str(runs["workflow_runs"][0]["id"]) == ctx["run_id"], "Different branch run")
    del token
    write_json(c["evidence"] / "FIRST_ATTEMPT_GUARD.json",
        {"status": "PASS", "context": c["context"], "actual_run": current, "actual_branch_runs": runs})


def prior_phase(c, phase, status):
    record = read_json(c["evidence"] / (phase + ".json"))
    need(record["status"] == status and record["context"] == c["context"], "Prior phase is not passed")
    guard = read_json(c["evidence"] / "FIRST_ATTEMPT_GUARD.json")
    need(guard["status"] == "PASS" and guard["context"] == c["context"], "Original run guard absent")
    return record


def exact_native_bundle(c):
    check_source(c, "base", BASE, BASE_TREE)
    need(git(c, "base-shallow", ["rev-parse", "--is-shallow-repository"]).strip() == "false",
         "Original b00 requires a nonshallow source object graph")
    path = pinned(c["controls"], SOURCE_BINDING["bundle"])
    with path.open("rb") as stream:
        need(stream.readline(128) == b"# v2 git bundle\n", "Expected v2 bundle")
        header = []
        for _ in range(128):
            line = stream.readline(65537)
            need(line and len(line) <= 65536 and line.endswith(b"\n"), "Bounded bundle header")
            if line == b"\n":
                break
            header.append(line[:-1].decode("utf-8"))
        else:
            raise ValueError("Unbounded bundle header")
    prerequisites = [x[1:].split(" ", 1)[0] for x in header if x.startswith("-")]
    heads = [x for x in header if not x.startswith("-")]
    need(prerequisites == [BASE] and len(heads) == 1, "Wrong bundle prerequisites or heads")
    commit, ref = heads[0].split(" ", 1)
    need(commit == SOURCE and re.fullmatch(r"refs/heads/e8-native-source/[A-Za-z0-9_-]{1,96}", ref),
         "Wrong source bundle ref")
    git(c, "bundle-verify", ["bundle", "verify", str(path)])
    need(git(c, "bundle-heads", ["bundle", "list-heads", str(path)]).strip() == heads[0],
         "Bundle head readback mismatch")
    git(c, "bundle-fetch", ["-c", "transfer.fsckObjects=true", "-c", "fetch.fsckObjects=true",
        "-c", "protocol.file.allow=always", "fetch", "--no-tags", "--no-recurse-submodules",
        "--no-write-fetch-head", str(path), ref])
    git(c, "source-checkout", ["checkout", "--detach", SOURCE])
    check_source(c, "frozen")
    proof = regular(c["source_repo"], SOURCE_PLAN_PATH)
    need(proof.stat().st_size == SOURCE_PLAN_BYTES and sha(proof) == SOURCE_PLAN_SHA,
         "Original source plan mismatch")
    old = read_json(proof)
    need(old["runner_sha256"] == B9 and old["intake_sha256"] == B00 and
         old["utility_sha256"] == UTILITY and old["native_input"] == PARENT and
         len(old["target_order"]) == 102, "Original native10 control/input mismatch")


def intake_plan(c):
    path = pinned(c["controls"], ORIGINAL_INTAKE["plan"])
    plan = read_json(path)
    for path_key, hash_key, wanted in (("intake_path", "intake_sha256", B00),
            ("utility_path", "utility_sha256", UTILITY),
            ("legacy_intake_path", "legacy_intake_sha256", LEGACY)):
        need(plan[hash_key] == wanted and sha(regular(c["source_repo"], plan[path_key])) == wanted,
             "Original intake control mismatch")
    artifact = plan["transport_artifact"]
    for key, value in (("bytes", RESULT_ZIP["bytes"]), ("sha256", RESULT_ZIP["sha256"]),
            ("source_commit", SOURCE), ("source_tree", SOURCE_TREE), ("source_plan_sha256", SOURCE_PLAN_SHA),
            ("baseline_pair_count", 516), ("baseline_source_plan_sha256", PARENT["source_plan_sha256"]),
            ("baseline_intake_receipt_sha256", PARENT["intake_receipt_sha256"]),
            ("baseline_modules_sha256", PARENT["modules_sha256"]), ("baseline_intake_prefix", None),
            ("execution_sha256", MASTER), ("gate_manifest_sha256", GATE_MANIFEST),
            ("native_context_sha256", NATIVE_CONTEXT), ("accepted_pair_count", 615),
            ("master_status", "failed"), ("execution_mode", "native")):
        need(artifact[key] == value, "Original result transport mismatch: " + key)
    need(len(artifact["accepted_target_order"]) == len(set(artifact["accepted_target_order"])) == 99,
         "Original complete prefix cardinality mismatch")
    proof = read_json(c["source_repo"] / SOURCE_PLAN_PATH)
    need(artifact["accepted_target_order"] == proof["target_order"][:99], "Original passed prefix changed")
    return path, plan


def base_arguments(c):
    return ["--base-archive", str(c["root"] / "inputs/base243.zip"),
        "--base-archive-bytes", str(BASE_ZIP["bytes"]), "--base-archive-sha256", BASE_ZIP["sha256"],
        "--base-manifest-sha256", BASE_MANIFEST,
        "--base-helper", str(pinned(c["controls"], HELPERS["base_content"])),
        "--base-helper-sha256", BASE_HELPER]


def original_recovered(c, accepted):
    path, plan = intake_plan(c)
    actual = accepted_metadata(c)
    helper_path = regular(c["source_repo"], plan["intake_path"])
    spec = importlib.util.spec_from_file_location("unchanged_original_b00", helper_path)
    helper = importlib.util.module_from_spec(spec)
    cwd = Path.cwd()
    write_json(c["evidence"] / "ORIGINAL_RECOVERED_STARTED.json",
        {"controller_sha256": B00, "input": str(accepted), "context": c["context"],
         "actual_input": actual, "original_intake_main_invocations": 0})
    try:
        os.chdir(c["source_repo"])
        with (c["evidence"] / "original-recovered.stdout.log").open("x") as out, \
             (c["evidence"] / "original-recovered.stderr.log").open("x") as err, \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            spec.loader.exec_module(helper)
            old_plan = helper.read_json(accepted / "source_pins.json")
            utility = helper.utility(c["source_repo"], old_plan)
            recovered = helper.recovered(accepted, old_plan, utility)
        need(len(recovered["modules"]) == 615 and
             sha(recovered["receipt_path"]) == ACCEPTED["intake_receipt_sha256"],
             "Original b00 existing615 validation mismatch")
        need(accepted_metadata(c) == actual, "Original615 metadata changed during validation")
        write_json(c["evidence"] / "ORIGINAL_RECOVERED.json",
            {"status": "PASS", "controller_sha256": B00, "accepted_input": actual,
             "input": str(accepted), "context": c["context"], "proof_actions": 0,
             "original_intake_main_invocations": 0, "original_receipts_rewritten": False})
    finally:
        os.chdir(cwd)

def restore(c):
    first_attempt(c)
    for key, archive_name in (("base", "base243.zip"), ("delta", "delta615.zip")):
        item = ARTIFACTS[key]
        command(c, key + "-parts", [sys.executable, str(pinned(c["controls"], HELPERS[key + "_parts"])),
            "--manifest", str(pinned(c["controls"], item["parts_manifest"])),
            "--manifest-sha256", item["parts_manifest"]["sha256"],
            "--output", str(c["root"] / "inputs" / archive_name),
            "--receipt", str(c["evidence"] / (key + "-parts.json"))], c["controls"], 90)
        exact_archive(c["root"] / "inputs" / archive_name, item["archive"])
    exact_native_bundle(c)
    intake_plan(c)
    command(c, "restore615", [sys.executable, str(pinned(c["controls"], HELPERS["delta_content"])),
        "restore", *base_arguments(c), "--delta-archive", str(c["root"] / "inputs/delta615.zip"),
        "--delta-archive-bytes", str(DELTA_ZIP["bytes"]), "--delta-archive-sha256", DELTA_ZIP["sha256"],
        "--delta-manifest-sha256", DELTA_MANIFEST, "--accepted-pairs", "615",
        "--source-plan-sha256", ACCEPTED["source_plan_sha256"],
        "--intake-receipt-sha256", ACCEPTED["intake_receipt_sha256"],
        "--modules-sha256", ACCEPTED["modules_sha256"], "--output", str(c["root"] / "accepted615")],
        c["controls"], LIMITS["wall_seconds"])
    rec = read_json(c["root"] / "accepted615/RESTORATION_ACTION.json")
    need(rec["status"] == "EXACT_DELTA_CONTENT_TRANSPORT_RESTORE_PASS" and
         rec["accepted_input"] == ACCEPTED and rec["producer_sha256"] == DD5,
         "Original exact615 delta restore failed")
    original_recovered(c, c["root"] / "accepted615/intake")
    src = c["static"]["static/actual615_bindings.json"]
    need(sha(src) == BINDINGS_SHA and read_json(src) == ACCEPTED, "Original binding file changed")
    copy_file(src, c["evidence"] / "ACTUAL_INTAKE_BINDINGS.json")
    check_source(c, "restored-final")
    return {"status": "EXACT_SOURCE_AND_ORIGINAL615_RESTORED", "accepted_input": ACCEPTED,
            "original_b00_recovered_invoked": True, "original_intake_main_invocations": 0,
            "original_receipts_rewritten": False}

# Original result_archive intentionally absent: no intake main or duplicate transport production.

# Original actual_intake intentionally absent: no intake main or duplicate transport production.

# Original intake intentionally absent: no intake main or duplicate transport production.

# Original pack intentionally absent: no intake main or duplicate transport production.

def validate_static(controls):
    manifest = read_json(pinned(controls, STATIC_INPUTS))
    need(manifest["schema"] == "e8-native11-foundation-static-input-files-v1" and
         manifest["helper_invocations"] == manifest["proof_invocations"] == 0,
         "Static source inventory is not the fixed preparation")
    root = controls / C11
    files = {}
    for item in manifest["files"]:
        need(item["path"].startswith("static/") and item["path"] not in files,
             "Duplicate or escaped static input")
        files[item["path"]] = pinned(root, item)
    observed = set()
    for path in (root / "static").rglob("*"):
        need(not path.is_symlink() and path == path.resolve(), "Aliased static input")
        if path.is_file():
            observed.add(path.relative_to(root).as_posix())
        else:
            need(path.is_dir(), "Unsupported static path type")
    need(observed == set(files), "Incomplete static input inventory")
    need(sha(files["static/d3_stage/source/prepare_d3_sources.py"]) == D3_STAGE and
         sha(files["static/stager/source/stage_native11_foundation.py"]) == STAGER,
         "Reviewed stage or stager changed")
    return files


def copy_file(source, destination):
    source, destination = Path(source), Path(destination)
    need(source == source.resolve() and stat.S_ISREG(source.lstat().st_mode), "Copy source must be regular")
    need(not os.path.lexists(destination) and destination == destination.resolve(), "Copy destination not fresh")
    before = {"sha256": sha(source), "bytes": source.stat().st_size}
    destination.parent.mkdir(parents=True, exist_ok=True)
    with source.open("rb") as incoming, destination.open("xb") as outgoing:
        shutil.copyfileobj(incoming, outgoing, MIB)
        outgoing.flush(); os.fsync(outgoing.fileno())
    need(source.stat().st_size == destination.stat().st_size == before["bytes"] and
         sha(source) == sha(destination) == before["sha256"], "Copy byte readback failed")
    return before


def inventory(root, max_files=4096, max_bytes=256 * MIB):
    need(root.is_dir() and root == root.resolve(), "Canonical inventory root required")
    rows, total = [], 0
    for path in sorted(root.rglob("*")):
        need(path == path.resolve() and not path.is_symlink(), "Inventory path alias")
        if path.is_dir():
            continue
        need(stat.S_ISREG(path.lstat().st_mode), "Unsupported inventory path type")
        name = relative(path.relative_to(root).as_posix()).as_posix()
        total += path.stat().st_size
        need(len(rows) < max_files and total <= max_bytes, "Owned source inventory bound exceeded")
        rows.append({"path": name, "sha256": sha(path), "bytes": path.stat().st_size})
    return rows


def accepted_metadata(c):
    root = c["root"] / "accepted615/intake"
    for name, key, size in (("source_pins.json", "source_plan_sha256", 47666),
                            ("intake_receipt.json", "intake_receipt_sha256", 488785),
                            ("modules.json", "modules_sha256", 1788830)):
        pinned(root, {"path": name, "sha256": ACCEPTED[key], "bytes": size})
    receipt, modules = read_json(root / "intake_receipt.json"), read_json(root / "modules.json")
    need(receipt["status"] == INTAKE_STATUS and receipt["pairs"] == len(modules) == 615,
         "Original actual615 metadata differs")
    need(receipt["accepted_target_count"] == 99 and receipt["reused_existing_pair_count"] == 516 and
         receipt["parent_master_status"] == "failed" and
         receipt["parent_intake_receipt_sha256"] == PARENT["intake_receipt_sha256"],
         "Original complete failed-master prefix changed")
    need(receipt["source_plan_sha256"] == ACCEPTED["source_plan_sha256"] and
         receipt["modules_sha256"] == ACCEPTED["modules_sha256"] and
         receipt["new_mathematical_results_in_this_intake"] == 0,
         "Original metadata receipt binding differs")
    need(all(receipt[key] == 0 for key in ("compilers_invoked", "checkers_invoked", "graph_queries_invoked")),
         "Unexpected original intake proof action")
    return dict(ACCEPTED)


def build_actual_specification(c):
    bundle = c["root"] / "foundation_bundle"
    need(not os.path.lexists(bundle), "Preserve previous actual staging bundle")
    bundle.mkdir()
    for name, source in c["static"].items():
        copy_file(source, bundle / relative(name))
    accepted = c["root"] / "accepted615/intake"
    anchor_paths = {"input_plan": "source_pins.json", "receipt": "intake_receipt.json",
        "modules": "modules.json", "execution": "proof_basis/execution.json",
        "gate_manifest": "proof_basis/artifact_files.json", "failed_target_receipt": "proof_basis/target-99.json"}
    anchor = {}
    for key, name in anchor_paths.items():
        destination = "actual/native10_anchor/" + key + ".json"
        copy_file(regular(accepted, name), bundle / destination)
        anchor[key] = destination
    d3 = c["root"] / "d3_stage"
    d3_result = read_json(regular(d3, "evidence/RESULT.json"))
    need(d3_result["status"] == D3_STATUS and d3_result["actual_input"] == ACCEPTED and
         d3_result["source_sha256"] == D3_STAGE and d3_result["acceptance_claimed"] is False,
         "Actual D3 source stage has not completed")
    for item in inventory(d3):
        copy_file(pinned(d3, item), bundle / "actual/d3_stage" / relative(item["path"]))
    base = read_json(regular(c["source_repo"], SOURCE_PLAN_PATH))
    profile = read_json(bundle / "static/control_pair/FIXED_LITERAL_PROFILE.json")
    candidates = read_json(bundle / "static/control_pair/evidence/candidate_modules.json")
    assembly = read_json(bundle / "actual/d3_stage/assembly/assembly_manifest.json")
    need(len(assembly["target_order"]) == 6 and len(set(assembly["target_order"])) == 6,
         "Actual D3 assembly order differs")
    target_order = candidates["literal_module_order"] + candidates["unchanged_dependent_module_order"] + assembly["target_order"]
    need(len(target_order) == len(set(target_order)) == 31, "Foundation target scope differs")
    control_paths = {"stager": CI + "native11_stage_sources.py",
        "specification": CI + "native11_staging_inputs.json",
        "accepted_input": CI + "native11_accepted_input_source_pins.json"}
    controls = {key: base[key] for key in ("intake_path", "intake_sha256", "utility_path", "utility_sha256", "limits", "runtime")}
    controls.update(runner_path=NEW_GATE_PATH, runner_sha256=NEW_GATE,
        result_intake_path=RESULT_INTAKE_PATH, result_intake_sha256=RESULT_INTAKE)
    spec = {"schema": "e8-native11-foundation-source-staging-inputs-v1", "stager_sha256": STAGER,
        "exclusive_checkout_ownership": True, "immutable_inputs_during_staging": True,
        "expected_repo_head": SOURCE, "expected_repo_tree": SOURCE_TREE, "batch_id": "native11_foundation",
        "control_paths": control_paths, "output_plan_path": NEW_PLAN, "branch": LOCAL_BRANCH,
        "base_plan": {"path": SOURCE_PLAN_PATH, "sha256": SOURCE_PLAN_SHA, "bytes": SOURCE_PLAN_BYTES},
        "controls": controls, "files": inventory(bundle),
        "control_source_packet": "static/control_pair/SOURCE_PACKET.json", "control_packet_prefix": "static/control_pair",
        "runner_source": "static/control_pair/source/gate_native_depth4_partition_v2.py",
        "result_intake_source": "static/control_pair/source/intake_native_depth4_partition_v2.py",
        "accepted_input": dict(ACCEPTED), "expected_reused_pairs": 615, "native10_anchor": anchor,
        "native10_passed_inputs": base["target_order"][:99], "source_prefix": SOURCE_PREFIX,
        "evidence_prefix": EVIDENCE_PREFIX,
        "literal_partition": {"fixed_profile": "static/control_pair/FIXED_LITERAL_PROFILE.json",
            "profile_evidence_files": {name: "static/control_pair/evidence/" + name for name in profile["files"]},
            "emitted_files": "static/literal_output/FILES.json", "emitted_prefix": "static/literal_output"},
        "control_pair_review": "static/control_pair/review.json", "include_d3_assembly": True,
        "assembly": {"assembler_source": "static/d3_stage/references/assemble_valid_ranges_grouped.87ff.py",
            "manifest_builder_source": "static/d3_stage/references/build_passed_manifest.bba58160.py",
            "expected_leaves": "static/d3_stage/references/expected_leaves.json",
            "input_manifest": "actual/d3_stage/passed_manifest/input_manifest.json",
            "source_manifest": "actual/d3_stage/assembly/assembly_manifest.json",
            "manifest_build_receipt": "actual/d3_stage/passed_manifest/manifest_build_receipt.json",
            "sources_prefix": "actual/d3_stage/assembly"},
        "expected_target_count": 31, "expected_endpoint_count": 14, "target_order": target_order}
    required = read_json(bundle / "static/stager/REQUIRED_SPEC_FIELDS.json")
    need(set(spec) == set(required["required_top_level"]), "Actual specification ABI differs from reviewed stager")
    write_json(bundle / "specification.json", spec)
    write_json(c["evidence"] / "ACTUAL_STAGING_BINDING.json", {
        "status": "ACTUAL_D3_OUTPUTS_AND_ORIGINAL615_BOUND_PENDING_STAGING", "accepted_input": ACCEPTED,
        "specification_sha256": sha(bundle / "specification.json"), "files": len(spec["files"]),
        "bytes": sum(row["bytes"] for row in spec["files"]), "target_count": 31, "printed_endpoints": 14,
        "d3_result_sha256": sha(d3 / "evidence/RESULT.json"), "source_acceptance_claimed": False})
    return bundle, spec


def prepare(c):
    prior_phase(c, "restore", "EXACT_SOURCE_AND_ORIGINAL615_RESTORED")
    need(accepted_metadata(c) == ACCEPTED, "Actual615 changed before preparation")
    check_source(c, "prepare-initial")
    stage_root = c["controls"] / C11 / "static/d3_stage"
    stage = c["static"]["static/d3_stage/source/prepare_d3_sources.py"]
    command(c, "original-d3-stage", [sys.executable, str(stage), "--controls", str(stage_root),
        "--source-sha256", D3_STAGE, "--source-repo", str(c["source_repo"]),
        "--evidence-root", str(c["root"]), "--accepted-directory", "accepted615/intake",
        "--bindings", str(c["evidence"] / "ACTUAL_INTAKE_BINDINGS.json"),
        "--bindings-sha256", BINDINGS_SHA, "--out", str(c["root"] / "d3_stage")],
        c["source_repo"], LIMITS["wall_seconds"])
    check_source(c, "after-d3")
    bundle, spec = build_actual_specification(c)
    stager = c["static"]["static/stager/source/stage_native11_foundation.py"]
    command(c, "reviewed-foundation-stager", [sys.executable, str(stager),
        "--repo", str(c["source_repo"]), "--bundle", str(bundle),
        "--specification-sha256", sha(bundle / "specification.json"),
        "--intake", str(c["root"] / "accepted615/intake"), "--intake-receipt-relative", "intake_receipt.json",
        "--payload-relative", "payload", "--input-plan-sha256", ACCEPTED["source_plan_sha256"],
        "--intake-receipt-sha256", ACCEPTED["intake_receipt_sha256"],
        "--modules-sha256", ACCEPTED["modules_sha256"], "--runner-relative", NEW_GATE_PATH,
        "--out", str(c["root"] / "staging")], c["source_repo"], LIMITS["wall_seconds"])
    record, plan = checked_staging(c, "post-stage")
    git(c, "working-diff", ["diff", "--binary", "--no-ext-diff", "--no-textconv",
        "--output=" + str(c["evidence"] / "STAGED_WORKING_DIFF.patch"), SOURCE, "--"])
    need(accepted_metadata(c) == ACCEPTED, "Original615 metadata changed while staging")
    return {"status": "FOUNDATION31_STAGED_SOURCE_ONLY_NOT_COMPILED", "accepted_input": ACCEPTED,
        "source_plan": record["source_plan_output"], "specification_sha256": sha(bundle / "specification.json"),
        "staging_review_sha256": sha(c["root"] / "staging/STAGING_REVIEW.json"),
        "target_count": 31, "printed_endpoints": 14, "acceptance_claimed": False}


def git_status(c, label):
    raw = git(c, label, ["status", "--porcelain=v1", "-z", "--untracked-files=all"])
    items = {}
    for text in raw.split("\0"):
        if not text:
            continue
        need(len(text) >= 4 and text[2] == " ", "Unsupported Git status record")
        code, name = text[:2], relative(text[3:]).as_posix()
        need(code in ("??", " M", "A ", "M ") and name not in items, "Unexpected Git change type")
        items[name] = code
    return items


def checked_staging(c, label, catalog_paths=()):
    record = read_json(regular(c["root"], "staging/STAGING_REVIEW.json"))
    need(record["status"] == "STAGED_SOURCE_ONLY_NOT_RUN" and record["helper_sha256"] == STAGER and
         record["base_head"] == SOURCE and record["base_tree"] == SOURCE_TREE and
         record["base_plan_sha256"] == SOURCE_PLAN_SHA and record["native_input"] == ACCEPTED,
         "Reviewed stager has not produced the fixed foundation")
    need(record["all_accepted_source_files_preserved"] is True and record["original_failed_source_preserved"] is True,
         "Stager source-preservation checks absent")
    for key in ("compiler_invoked", "checker_invoked", "intake_invoked", "generator_invoked",
                "predicate_evaluated", "catalog_invoked", "git_mutation", "source_commit_or_context_created"):
        need(record[key] is False, "Unexpected staging action: " + key)
    spec_path = regular(c["root"], "foundation_bundle/specification.json")
    need(record["specification_sha256"] == sha(spec_path), "Staging specification changed")
    spec = read_json(spec_path)
    for item in spec["files"]:
        pinned(c["root"] / "foundation_bundle", item)
    path = pinned(c["source_repo"], record["source_plan_output"])
    need(record["source_plan_output"]["path"] == NEW_PLAN, "Unexpected new proof-plan path")
    plan = read_json(path)
    base = read_json(regular(c["source_repo"], SOURCE_PLAN_PATH))
    need(sha(c["source_repo"] / SOURCE_PLAN_PATH) == SOURCE_PLAN_SHA and
         plan["status"] == "SOURCE_READY_NOT_RUN" and plan["native_input"] == ACCEPTED and
         plan["target_order"] == record["target_order"] == spec["target_order"], "Source plan or base changed")
    need(len(plan["target_order"]) == len(plan["modules"]) == 31 and
         sum(len(item["endpoints"]) for item in plan["modules"].values()) == 14,
         "Foundation count or endpoint scope changed")
    need(sum(item["definition_only"] is True for item in plan["modules"].values()) == 23 and
         plan["runner_sha256"] == NEW_GATE and plan["runner_path"] == NEW_GATE_PATH and
         plan["required_result_intake"] == {"path": RESULT_INTAKE_PATH, "sha256": RESULT_INTAKE, "bytes": 55258},
         "Literal gate/result pairing changed")
    for key in ("runtime", "limits", "intake_path", "intake_sha256", "utility_path", "utility_sha256", "historical_attempts"):
        need(plan[key] == base[key], "Original proof control changed: " + key)
    need(plan["branch"] == LOCAL_BRANCH and plan["proposal_parent_commit"] == SOURCE and
         plan["scope"]["d4_source_leaf_targets"] == 0 and plan["scope"]["HeadRigid7_proved"] is False,
         "Foundation descriptive scope changed")
    need(git(c, label + "-head", ["rev-parse", "HEAD"]).strip() == SOURCE and
         git(c, label + "-tree", ["rev-parse", "HEAD^{tree}"]).strip() == SOURCE_TREE,
         "Source checkout moved before authorized freeze")
    need(git(c, label + "-index", ["diff", "--cached", "--name-only", "-z"]) == "",
         "Unexpected staged changes before freeze")
    writes = {}
    for item in record["writes"]:
        need(set(item) == {"path", "sha256", "bytes", "replaced_original_sha256"} and item["path"] not in writes,
             "Invalid stager write ledger")
        pinned(c["source_repo"], {k: item[k] for k in ("path", "sha256", "bytes")})
        need(item["path"].startswith((CI, SOURCE_PREFIX + "/", EVIDENCE_PREFIX + "/")),
             "Stager wrote outside reviewed source/evidence scope")
        writes[item["path"]] = item
    replacements = [item for item in writes.values() if item["replaced_original_sha256"] is not None]
    need(len(replacements) == 1 and replacements[0]["path"] == DATA4_PATH and
         replacements[0]["replaced_original_sha256"] == OLD_DATA4 and replacements[0]["sha256"] == NEW_DATA4,
         "Single authorized facade replacement changed")
    backup = record["original_failed_source_backup"]
    need(backup == EVIDENCE_PREFIX + "/original_failed_source/P196/NeutralNineCap/RankDataRecovered/Depth4.lean",
         "Original source backup path changed")
    pinned(c["source_repo"], {"path": backup, "sha256": OLD_DATA4, "bytes": 2360740})
    for item in list(plan["modules"].values()) + plan["evidence"] + plan["support_files"]:
        pinned(c["source_repo"], {k: item[k] for k in ("path", "sha256", "bytes")})
    for item in list(base["modules"].values()) + base["evidence"] + base["support_files"]:
        descriptor = {k: item[k] for k in ("path", "sha256", "bytes")}
        if descriptor["path"] == DATA4_PATH:
            descriptor["path"] = backup
        pinned(c["source_repo"], descriptor)
    changes = git_status(c, label + "-status")
    need(set(writes).issubset(changes) and set(changes).issubset(set(writes) | set(catalog_paths)),
         "Unexpected or missing working-tree change")
    for name, code in changes.items():
        expected = " M" if name == DATA4_PATH or name in catalog_paths else "??"
        need(code == expected, "Unexpected tracked change or index mutation: " + name)
    return record, plan


def catalog_outputs(c):
    source = regular(c["source_repo"], "tools/research_catalog.py")
    need(sha(source) == CATALOG_SHA and sha(regular(c["source_repo"], "tools/verify.py")) == VERIFY_SHA,
         "Original source-validation tools changed")
    tree = ast.parse(source.read_text(encoding="utf-8"))
    nodes = [node.value for node in tree.body if isinstance(node, ast.Assign) and
             any(isinstance(target, ast.Name) and target.id == "OUTPUTS" for target in node.targets)]
    need(len(nodes) == 1, "Original research_catalog.OUTPUTS is not unique")
    outputs = ast.literal_eval(nodes[0])
    need(isinstance(outputs, tuple) and len(outputs) == len(set(outputs)) == 12 and
         all(isinstance(name, str) and name.startswith("docs/") for name in outputs),
         "Unexpected original catalog output interface")
    for name in outputs:
        relative(name)
    return outputs


def limited_source_command(c, label, arguments, memory_bytes):
    need(memory_bytes in (512 * MIB, 2 * 1024**3), "Unexpected source-maintenance memory bound")
    # This fixed launcher changes only the child address-space limit. The driver
    # and original metadata tools retain their original 8 GiB hard limit.
    code = ("import os,resource,sys; "
            "resource.setrlimit(resource.RLIMIT_AS,(int(sys.argv[1]),)*2); "
            "os.environ['MALLOC_ARENA_MAX']='1'; "
            "os.execv(sys.executable,[sys.executable]+sys.argv[2:])")
    return command(c, label, [sys.executable, "-c", code, str(memory_bytes), *arguments],
                   c["source_repo"], LIMITS["wall_seconds"])


def reuse_maintenance_tests(c):
    need(git(c, "tools-tree", ["rev-parse", SOURCE + ":tools"]).strip() == TOOLS_TREE,
         "Original tools tree differs from historical104 tests")
    need(git(c, "tools-diff", ["diff", "--name-only", SOURCE, "--", "tools"]) == "",
         "Working tools differ from historical104 tests")
    prefix = "static/maintenance/"
    original = c["static"][prefix + "reused-original-maintenance-tests.receipt.json"]
    out = c["static"][prefix + "reused-original-maintenance-tests.stdout.log"]
    err = c["static"][prefix + "reused-original-maintenance-tests.stderr.log"]
    historical = c["static"][prefix + "maintenance-tests-reuse.receipt.json"]
    receipt, reused = read_json(original), read_json(historical)
    need(sha(original) == "7fc31b9784bbb064f17d706a910f673851f4f6c1d8b19d21c4c8dc72a91cea2b" and
         receipt["status"] == "PASSED" and receipt["exit_code"] == 0 and
         receipt["stdout_sha256"] == sha(out) and receipt["stderr_sha256"] == sha(err),
         "Historical maintenance PASS is not bound to its original logs")
    need(reused["original_receipt_sha256"] == sha(original) and
         reused["current_tools_tree"] == reused["original_tools_tree"] == TOOLS_TREE and
         reused["new_test_invocations"] == 0 and reused["proof_calls"] == 0 and
         "Ran 104 tests" in err.read_text() and err.read_text().rstrip().endswith("OK"),
         "Historical104 maintenance evidence differs")
    write_json(c["evidence"] / "MAINTENANCE_TESTS_REUSE.json", {
        "status": "REUSED_ORIGINAL104_PASS_UNCHANGED_TOOLS_NO_NEW_TEST_EXECUTION", "exit_code": 0,
        "original_receipt_sha256": sha(original), "historical_reuse_sha256": sha(historical),
        "tools_tree": TOOLS_TREE, "source_base": SOURCE, "new_test_invocations": 0,
        "proof_invocations": 0, "original_logs_preserved_in_static_inputs": True})


def source_maintenance(c, record, outputs):
    need(not set(record["writes"][i]["path"] for i in range(len(record["writes"]))).intersection(outputs),
         "Stager must not modify generated catalogs")
    for item in record["writes"]:
        name = item["path"]
        need(name.startswith((CI, SOURCE_PREFIX + "/", EVIDENCE_PREFIX + "/")),
             "Changed-only verification would include an unsupported input")
    limited_source_command(c, "catalog-write", ["tools/research_catalog.py", "--write"], 512 * MIB)
    limited_source_command(c, "catalog-check", ["tools/research_catalog.py", "--check"], 512 * MIB)
    reuse_maintenance_tests(c)
    checked_staging(c, "after-catalog", outputs)
    stdout = limited_source_command(c, "canonical-changed", ["tools/verify.py", "--changed", SOURCE], 2 * 1024**3)
    need("0 new/changed Lean file(s), 0 removed module(s); building 0 module(s); auditing 0 project(s)" in stdout and
         "[axioms] 0 endpoints checked" in stdout and "ALL CHECKS PASSED (changed files only" in stdout,
         "Canonical changed-only scope was not zero proof modules/endpoints")
    result = {"status": "SOURCE_MAINTENANCE_PASS_ZERO_PROOF_SCOPE", "base": SOURCE,
        "catalog_outputs": list(outputs), "catalog_sha256": CATALOG_SHA, "verify_sha256": VERIFY_SHA,
        "catalog_address_space_bytes": 512 * MIB, "verify_address_space_bytes": 2 * 1024**3,
        "maintenance_tests": "REUSED_ORIGINAL104_PASS_UNCHANGED_TOOLS", "selected_proof_modules": 0,
        "printed_endpoints": 0, "builds": 0, "replays": 0, "axiom_audits": 0}
    write_json(c["evidence"] / "SOURCE_VALIDATION.json", result)
    return result


def freeze(c):
    prior = prior_phase(c, "prepare", "FOUNDATION31_STAGED_SOURCE_ONLY_NOT_COMPILED")
    need(accepted_metadata(c) == ACCEPTED, "Original615 changed before source freeze")
    record, plan = checked_staging(c, "pre-freeze")
    need(prior["source_plan"] == record["source_plan_output"] and
         prior["staging_review_sha256"] == sha(c["root"] / "staging/STAGING_REVIEW.json"),
         "Actual staging outcome changed between phases")
    out = c["root"] / "freeze"
    need(not os.path.lexists(out), "Preserve previous freeze attempt")
    out.mkdir()
    write_json(out / "STARTED.json", {"status": "STARTED_SOURCE_MAINTENANCE_AND_LOCAL_FREEZE",
        "source_base": SOURCE, "source_base_tree": SOURCE_TREE, "bundle_base": BASE,
        "local_branch": LOCAL_BRANCH, "source_plan": record["source_plan_output"], "actual_input": ACCEPTED,
        "remote_ref_mutations": 0, "all_new_targets_uncompiled": True})
    outputs = catalog_outputs(c)
    validation = source_maintenance(c, record, outputs)
    record, plan = checked_staging(c, "validated", outputs)
    changed = git_status(c, "freeze-changes")
    need(len(changed) <= 4096 and DATA4_PATH in changed, "Unexpected source-freeze change count")
    changed_rows = []
    for name in sorted(changed):
        source = regular(c["source_repo"], name)
        binding = copy_file(source, out / "changed_files" / relative(name))
        changed_rows.append({"path": name, **binding, "status_before_stage": changed[name]})
    write_json(out / "CHANGED_FILES.json", {"status": "EXACT_SOURCE_DELTA_SAVED_BEFORE_GIT_MUTATION",
        "base_commit": SOURCE, "files": changed_rows, "only_preexisting_source_replacement": DATA4_PATH,
        "original_failed_source_backup": record["original_failed_source_backup"]})
    copy_file(regular(c["source_repo"], NEW_PLAN), out / "native11_source_pins.json")
    need(git(c, "branch-absent", ["for-each-ref", "--format=%(refname)", "refs/heads/" + LOCAL_BRANCH]) == "",
         "Preserve existing local source branch")
    git(c, "branch-create", ["checkout", "-b", LOCAL_BRANCH])
    names = sorted(changed)
    for i in range(0, len(names), 64):
        git(c, "stage-" + str(i // 64), ["add", "--", *names[i:i + 64]])
    staged = git(c, "staged-names", ["diff", "--cached", "--name-only", "-z", SOURCE]).split("\0")
    need({name for name in staged if name} == set(names), "Staged paths differ from verified source delta")
    need(git(c, "unstaged-after-add", ["diff", "--name-only", "-z"]) == "", "Source changed while staging Git index")
    for item in changed_rows:
        pinned(c["source_repo"], {k: item[k] for k in ("path", "sha256", "bytes")})
    git(c, "staged-diff", ["diff", "--cached", "--binary", "--no-ext-diff", "--no-textconv",
        "--output=" + str(out / "SOURCE_DELTA.patch"), SOURCE, "--"])
    candidate_tree = digest(git(c, "candidate-tree", ["write-tree"]).strip(), 40)
    write_json(out / "COMMIT_INTENT.json", {"status": "VALIDATED_SOURCE_COMMIT_INTENT",
        "parent": SOURCE, "tree": candidate_tree, "local_branch": LOCAL_BRANCH,
        "source_plan": record["source_plan_output"], "source_validation": validation,
        "changed_files_sha256": sha(out / "CHANGED_FILES.json"), "new_acceptance_claimed": False})
    git(c, "commit", ["-c", "user.name=E8 source preparation", "-c", "user.email=e8-source@invalid.example",
        "-c", "commit.gpgsign=false", "commit", "--no-gpg-sign", "-m",
        "Preserve pending native11 literal foundation and D3 source assemblies"])
    commit = digest(git(c, "new-head", ["rev-parse", "HEAD"]).strip(), 40)
    tree = digest(git(c, "new-tree", ["rev-parse", "HEAD^{tree}"]).strip(), 40)
    need(tree == candidate_tree and git(c, "new-parent", ["rev-parse", "HEAD^"]).strip() == SOURCE,
         "Frozen source parent or tree differs from intent")
    check_source(c, "frozen-source", commit, tree)
    write_json(out / "ACTUAL_SOURCE_COMMIT.json", {"status": "LOCAL_SOURCE_COMMIT_CREATED_NOT_COMPILED",
        "source_commit": commit, "source_tree": tree, "parent_commit": SOURCE,
        "local_branch": LOCAL_BRANCH, "remote_ref_mutations": 0, "new_acceptance_claimed": False})
    bundle = out / "native11_source.bundle"
    need(not os.path.lexists(bundle), "Preserve previous source bundle")
    git(c, "bundle-create", ["bundle", "create", str(bundle), "refs/heads/" + LOCAL_BRANCH, "^" + BASE])
    with bundle.open("rb") as stream:
        need(stream.readline(128) == b"# v2 git bundle\n", "Expected original Git v2 bundle format")
        header = []
        for _ in range(128):
            line = stream.readline(65537)
            need(line and len(line) <= 65536 and line.endswith(b"\n"), "Bounded new source bundle header")
            if line == b"\n":
                break
            header.append(line[:-1].decode("utf-8"))
        else:
            raise ValueError("Unbounded new source bundle header")
    need([line[1:].split(" ", 1)[0] for line in header if line.startswith("-")] == [BASE] and
         [line for line in header if not line.startswith("-")] == [commit + " refs/heads/" + LOCAL_BRANCH],
         "New bundle does not have one exact BASE prerequisite and actual source head")
    git(c, "new-bundle-verify", ["bundle", "verify", str(bundle)])
    need(git(c, "new-bundle-heads", ["bundle", "list-heads", str(bundle)]).strip() ==
         commit + " refs/heads/" + LOCAL_BRANCH, "New bundle head readback differs")
    check_source(c, "final-source", commit, tree)
    for item in changed_rows:
        pinned(c["source_repo"], {k: item[k] for k in ("path", "sha256", "bytes")})
    need(accepted_metadata(c) == ACCEPTED, "Original615 metadata changed during local freeze")
    result = {"schema": "e8-native11-foundation-source-freeze-receipt-v1",
        "status": "FOUNDATION31_SOURCE_FROZEN_NOT_COMPILED", "source_commit": commit, "source_tree": tree,
        "parent_commit": SOURCE, "bundle_base": BASE, "branch": LOCAL_BRANCH,
        "bundle": {"path": "native11_source.bundle", "sha256": sha(bundle), "bytes": bundle.stat().st_size},
        "source_plan": record["source_plan_output"], "actual_input": ACCEPTED,
        "specification_sha256": record["specification_sha256"],
        "staging_review_sha256": sha(c["root"] / "staging/STAGING_REVIEW.json"),
        "source_validation_sha256": sha(c["evidence"] / "SOURCE_VALIDATION.json"),
        "changed_files_sha256": sha(out / "CHANGED_FILES.json"),
        "source_delta_sha256": sha(out / "SOURCE_DELTA.patch"),
        "target_count": 31, "printed_endpoints": 14, "literal_modules": 23, "proof_modules": 8,
        "original_failed_source_backup": record["original_failed_source_backup"],
        "all_new_targets_uncompiled": True, "compiler_invocations": 0, "checker_invocations": 0,
        "predicate_or_graph_queries": 0, "original_intake_main_invocations": 0,
        "remote_ref_mutations": 0, "new_acceptance_claimed": False}
    write_json(out / "FREEZE_RECEIPT.json", result)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("restore", "prepare", "freeze"))
    for name in ("controls", "plan", "plan-sha256", "root", "source-repo"):
        parser.add_argument("--" + name, required=True)
    args = parser.parse_args()
    resource_limits()
    c = common(args)
    receipt = c["evidence"] / (args.phase + ".json")
    need(not os.path.lexists(receipt), "Preserve previous phase result")
    rec = {"status": "STARTED", "phase": args.phase, "context": c["context"], "limits": LIMITS,
           "compiler_invocations": 0, "checker_invocations": 0, "query_invocations": 0,
           "original_intake_main_invocations": 0, "acceptance_claimed": False}
    write_json(receipt, rec)
    started = time.monotonic()
    try:
        rec.update({"restore": restore, "prepare": prepare, "freeze": freeze}[args.phase](c))
    except BaseException as error:
        rec.update(status="FAILED_FOUNDATION_PREPARATION_PRESERVED", error_type=type(error).__name__,
                   error=str(error)[:1000])
        raise
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        rec["seconds"] = time.monotonic() - started
        write_json(receipt, rec, replace=True)
        print(json.dumps({"phase": args.phase, "status": rec["status"], "receipt": str(receipt)},
                         sort_keys=True), flush=True)

if __name__ == "__main__":
    main()




