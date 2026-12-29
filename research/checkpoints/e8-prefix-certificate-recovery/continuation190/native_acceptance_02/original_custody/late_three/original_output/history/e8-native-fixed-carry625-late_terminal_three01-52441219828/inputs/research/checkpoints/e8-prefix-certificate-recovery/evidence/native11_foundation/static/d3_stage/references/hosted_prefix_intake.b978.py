#!/usr/bin/env python3
"""Metadata-only exact parent restoration, original b00 intake, and dd5 packing."""
from pathlib import Path, PurePosixPath
import argparse, contextlib, hashlib, importlib.util, json, os, re, resource
import shutil, signal, stat, subprocess, sys, time, urllib.parse, urllib.request
sys.dont_write_bytecode = True

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-native10-prefix-intake"
WORKFLOW = ".github/workflows/research-e8-native10-prefix-intake.yml"
SCHEMA = "e8-native10-hosted-prefix-intake-plan-v1"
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
DELTA_ZIP = {"bytes": 39078378, "sha256": "22be82feb0be288b2eaa67b19553ad53e2b70c3e51ae75beda2bf2dbe8b649c9"}
RESULT_ZIP = {"bytes": 17810890, "sha256": "c10af16e703583f9ffc99c6d39f23c2bf45d456f7cb79013e66ec027bf27ca81"}
BASE_MANIFEST = "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2"
DELTA_MANIFEST = "2dfd91d00410ab93afd02d4044adef2d944724ba4b7cff0d09acfab2c9a9820e"
MASTER = "c90d510cfc54c244e3a36908902c0cf62e638ce382e589be83452e1cae2ea57a"
GATE_MANIFEST = "c1faa0e4db3cc30610ef12356cc772049af81db7480224e348167a1b891aed7e"
NATIVE_CONTEXT = "f9897c161b031dd14ddf7a1c0e9a0cd4a709eee13a98a1b94e963db5b3f4c422"
HELPERS = {
    "base_parts": {"path": P6 + "/reassemble_intake_parts.py", "bytes": 3696,
        "sha256": "c8b2331194550028fe042aa974f96f8a85f942d1526bacd0eb488fd678682218"},
    "delta_parts": {"path": P10 + "/reassemble_delta_parts.py", "bytes": 3702,
        "sha256": "9dd20748dd02d7610311833f4329eab1d0de06c9e51cd917b1e8c5c52e6b6665"},
    "base_content": {"path": P6 + "/intake_content_transport_v2.py", "bytes": 9720, "sha256": BASE_HELPER},
    "delta_content": {"path": P10 + "/intake_delta_content_transport.py", "bytes": 15193, "sha256": DD5}}
ARTIFACTS = {
    "base": {"archive": BASE_ZIP, "manifest_sha256": BASE_MANIFEST,
        "parts_manifest": {"path": P6 + "/assets/intake243_parts/PARTS.json", "bytes": 2393,
            "sha256": "6339a5832ef8eca343800c57ed0ee634876e08ed010c262e3d1f84de7b263a22"}},
    "delta": {"archive": DELTA_ZIP, "manifest_sha256": DELTA_MANIFEST,
        "parts_manifest": {"path": P10 + "/assets/intake516_delta_parts/PARTS.json", "bytes": 1893,
            "sha256": "1cdddf1ad94b8879ca282e7db9131c4d9cfd1d5941f3a5d30f7235507b8cc3f6"}},
    "original_result": {"archive": RESULT_ZIP,
        "parts_manifest": {"path": RP + "/result_packet/PARTS.json", "bytes": 1710,
            "sha256": "e0d1654569f96d14953c48d75da45b50116961455329a609a7e40fefc4bda551"}}}
SOURCE_BINDING = {"base_commit": BASE, "base_tree": BASE_TREE, "commit": SOURCE, "tree": SOURCE_TREE,
    "bundle": {"path": P10 + "/assets/native10_source.bundle", "sha256": BUNDLE_SHA, "bytes": BUNDLE_BYTES},
    "proof_plan_path": SOURCE_PLAN_PATH, "proof_plan_sha256": SOURCE_PLAN_SHA, "proof_plan_bytes": SOURCE_PLAN_BYTES}
ORIGINAL_INTAKE = {"plan": {"path": RP + "/intake_preparation/source_pins.json",
    "sha256": INTAKE_PLAN_SHA, "bytes": 47666},
    "controller_sha256": B00, "utility_sha256": UTILITY, "legacy_sha256": LEGACY}
EXPECTED_RESULT = {"pairs": 615, "accepted_target_count": 99, "reused_existing_pair_count": 516,
    "parent_master_status": "failed", "execution_sha256": MASTER,
    "gate_manifest_sha256": GATE_MANIFEST, "native_context_sha256": NATIVE_CONTEXT}
PLAN_KEYS = {"schema", "binding_status", "repository", "branch", "workflow_path", "runner",
    "helpers", "artifacts", "source", "original_intake", "accepted_parent", "expected_result", "limits"}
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
                child.wait(timeout=5)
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
        need(repo == controls / "e8-prefix-intake-source", "Unexpected nested source checkout")
    pp = Path(a.plan).absolute()
    need(pp.is_relative_to(controls), "Plan must be inside controls checkout")
    need(sha(regular(controls, pp.relative_to(controls).as_posix())) == digest(a.plan_sha256),
         "Wrapper plan mismatch")
    p = read_json(pp)
    need(set(p) == PLAN_KEYS and p["schema"] == SCHEMA and p["binding_status"] == "FROZEN_READY",
         "Unexpected plan schema or state")
    for key, value in (("repository", REPO), ("branch", BRANCH), ("workflow_path", WORKFLOW),
            ("helpers", HELPERS), ("artifacts", ARTIFACTS), ("source", SOURCE_BINDING),
            ("original_intake", ORIGINAL_INTAKE), ("accepted_parent", PARENT),
            ("expected_result", EXPECTED_RESULT), ("limits", LIMITS)):
        need(p[key] == value, "Fixed original binding mismatch: " + key)
    need(p["runner"]["path"] == "research/ci/e8_native10_prefix_intake_v1/hosted_prefix_intake.py",
         "Runner publication path changed")
    need(pinned(controls, p["runner"]) == Path(__file__).resolve(), "Runner identity mismatch")
    for binding in HELPERS.values():
        pinned(controls, binding)
    for item in ARTIFACTS.values():
        pinned(controls, item["parts_manifest"])
    pinned(controls, SOURCE_BINDING["bundle"]); pinned(controls, ORIGINAL_INTAKE["plan"])
    need(os.environ.get("GITHUB_REPOSITORY") == REPO and os.environ.get("GITHUB_REF_NAME") == BRANCH,
         "Wrong original workflow repository or branch")
    need(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Only original attempt is permitted")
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
        for name in ("inputs", "accepted516", "prefix_intake", "packed"):
            need(not os.path.lexists(root / name), "Preserve previous phase output")
        (root / "inputs").mkdir()
        write_json(evidence / "RUNNER_CONTEXT.json", identity)
    else:
        need(read_json(regular(root, "evidence/RUNNER_CONTEXT.json")) == identity,
             "Missing or different original runner context")
    return {"controls": controls, "source_repo": repo, "root": root,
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
                     "User-Agent": "e8-native10-prefix-intake", "X-GitHub-Api-Version": "2022-11-28"})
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
    helper_path = regular(c["source_repo"], plan["intake_path"])
    spec = importlib.util.spec_from_file_location("unchanged_original_b00", helper_path)
    helper = importlib.util.module_from_spec(spec)
    cwd = Path.cwd()
    write_json(c["evidence"] / "ORIGINAL_RECOVERED_STARTED.json",
        {"controller_sha256": B00, "input": str(accepted), "context": c["context"]})
    try:
        os.chdir(c["source_repo"])
        with (c["evidence"] / "original-recovered.stdout.log").open("x") as out, \
             (c["evidence"] / "original-recovered.stderr.log").open("x") as err, \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            spec.loader.exec_module(helper)
            old_plan = helper.read_json(accepted / "source_pins.json")
            utility = helper.utility(c["source_repo"], old_plan)
            actual = helper.recovered(accepted, old_plan, utility)
        need(len(actual["modules"]) == 516 and sha(actual["receipt_path"]) == PARENT["intake_receipt_sha256"],
             "Original b00 parent validation mismatch")
        write_json(c["evidence"] / "ORIGINAL_RECOVERED.json",
            {"status": "PASS", "controller_sha256": B00, "accepted_parent": PARENT,
             "input": str(accepted), "context": c["context"], "proof_actions": 0})
    finally:
        os.chdir(cwd)


def restore(c):
    first_attempt(c)
    for key, archive_name in (("base", "base243.zip"), ("delta", "delta516.zip")):
        item = ARTIFACTS[key]
        command(c, key + "-parts", [sys.executable, str(pinned(c["controls"], HELPERS[key + "_parts"])),
            "--manifest", str(pinned(c["controls"], item["parts_manifest"])),
            "--manifest-sha256", item["parts_manifest"]["sha256"],
            "--output", str(c["root"] / "inputs" / archive_name),
            "--receipt", str(c["evidence"] / (key + "-parts.json"))], c["controls"], 90)
        exact_archive(c["root"] / "inputs" / archive_name, item["archive"])
    exact_native_bundle(c)
    intake_plan(c)
    command(c, "restore516", [sys.executable, str(pinned(c["controls"], HELPERS["delta_content"])),
        "restore", *base_arguments(c), "--delta-archive", str(c["root"] / "inputs/delta516.zip"),
        "--delta-archive-bytes", str(DELTA_ZIP["bytes"]), "--delta-archive-sha256", DELTA_ZIP["sha256"],
        "--delta-manifest-sha256", DELTA_MANIFEST, "--accepted-pairs", "516",
        "--source-plan-sha256", PARENT["source_plan_sha256"],
        "--intake-receipt-sha256", PARENT["intake_receipt_sha256"],
        "--modules-sha256", PARENT["modules_sha256"], "--output", str(c["root"] / "accepted516")],
        c["controls"], LIMITS["wall_seconds"])
    rec = read_json(c["root"] / "accepted516/RESTORATION_ACTION.json")
    need(rec["status"] == "EXACT_DELTA_CONTENT_TRANSPORT_RESTORE_PASS" and
         rec["accepted_input"] == PARENT and rec["producer_sha256"] == DD5, "Original delta restore failed")
    original_recovered(c, c["root"] / "accepted516/intake")
    check_source(c, "restored-final")
    return {"status": "EXACT_SOURCE_AND_ORIGINAL516_RESTORED", "accepted_parent": PARENT,
            "original_b00_recovered_invoked": True, "original_receipts_rewritten": False}


def result_archive(c):
    binding = ARTIFACTS["original_result"]["parts_manifest"]
    m = read_json(pinned(c["controls"], binding))
    need(set(m) == {"schema", "original_name", "original_bytes", "original_sha256",
                    "original_zip_repacked", "parts"}, "Unexpected result parts schema")
    need(m["schema"] == "e8-exact-original-native-result-byte-parts-v1" and
         m["original_name"] == "native_result.zip" and m["original_bytes"] == RESULT_ZIP["bytes"] and
         m["original_sha256"] == RESULT_ZIP["sha256"] and m["original_zip_repacked"] is False and
         len(m["parts"]) == 5, "Original result manifest identity mismatch")
    out = c["root"] / "inputs/native_result.zip"
    partial = out.with_name(out.name + ".partial")
    need(not os.path.lexists(out) and not os.path.lexists(partial), "Preserve previous reconstruction")
    write_json(c["evidence"] / "RESULT_RECONSTRUCTION_STARTED.json",
               {"manifest_sha256": binding["sha256"], "original_archive": RESULT_ZIP})
    total = 0
    whole = hashlib.sha256()
    with partial.open("xb") as target:
        for index, item in enumerate(m["parts"]):
            need(set(item) == {"relative", "offset", "bytes", "sha256", "git_blob"}, "Part keys changed")
            need(item["relative"] == "result_packet/native_result.parts/native_result.zip.part" + f"{index:03d}",
                 "Part order/path changed")
            need(item["offset"] == total and item["bytes"] == min(4 * MIB, RESULT_ZIP["bytes"] - total),
                 "Part extent mismatch")
            digest(item["sha256"]); digest(item["git_blob"], 40)
            source = regular(c["controls"], RP + "/" + item["relative"])
            need(source.stat().st_size == item["bytes"], "Part size mismatch")
            part = hashlib.sha256()
            git_blob = hashlib.sha1(("blob " + str(item["bytes"]) + "\0").encode())
            count = 0
            with source.open("rb") as stream:
                for block in iter(lambda: stream.read(MIB), b""):
                    count += len(block); need(count <= item["bytes"], "Part overrun")
                    part.update(block); whole.update(block); git_blob.update(block); target.write(block)
            need(count == item["bytes"] and part.hexdigest() == item["sha256"] and
                 git_blob.hexdigest() == item["git_blob"], "Original part content mismatch")
            total += count
        target.flush(); os.fsync(target.fileno())
    need(total == RESULT_ZIP["bytes"] and whole.hexdigest() == RESULT_ZIP["sha256"],
         "Original result concatenation mismatch")
    pinned(c["controls"], binding)
    os.replace(partial, out)
    exact_archive(out, RESULT_ZIP)
    write_json(c["evidence"] / "RESULT_RECONSTRUCTION.json",
        {"status": "EXACT_ORIGINAL_RESULT_RECONSTRUCTED", **RESULT_ZIP,
         "manifest_sha256": binding["sha256"], "recompression": False})
    return out


def actual_intake(c):
    out = c["root"] / "prefix_intake"
    rec = read_json(out / "intake_receipt.json")
    modules = read_json(out / "modules.json")
    path, plan = intake_plan(c)
    need(rec["status"] == INTAKE_STATUS and rec["pairs"] == 615 and len(modules) == 615,
         "Original intake has not accepted the expected successor")
    need(rec["accepted_target_count"] == 99 and rec["reused_existing_pair_count"] == 516 and
         rec["parent_master_status"] == "failed" and rec["new_mathematical_results_in_this_intake"] == 0,
         "Original failed-master prefix scope changed")
    need(rec["compilers_invoked"] == rec["checkers_invoked"] == rec["graph_queries_invoked"] == 0,
         "Unexpected proof/query activity")
    need(rec["source_plan_sha256"] == sha(out / "source_pins.json") == INTAKE_PLAN_SHA and
         rec["modules_sha256"] == sha(out / "modules.json") and
         rec["parent_intake_receipt_sha256"] == PARENT["intake_receipt_sha256"],
         "Actual intake metadata binding mismatch")
    old_modules = read_json(c["root"] / "accepted516/intake/modules.json")
    names = set(plan["transport_artifact"]["accepted_target_order"])
    need(set(modules) == set(old_modules) | names and not set(old_modules) & names,
         "Successor membership differs from complete original prefix")
    return {"pairs": 615, "source_plan_sha256": INTAKE_PLAN_SHA,
            "intake_receipt_sha256": sha(out / "intake_receipt.json"),
            "modules_sha256": sha(out / "modules.json")}


def intake(c):
    prior_phase(c, "restore", "EXACT_SOURCE_AND_ORIGINAL516_RESTORED")
    check_source(c, "intake-source")
    archive = result_archive(c)
    path, plan = intake_plan(c)
    out = c["root"] / "prefix_intake"
    need(not os.path.lexists(out), "Preserve previous intake attempt")
    command(c, "original-b00", [sys.executable, str(regular(c["source_repo"], plan["intake_path"])),
        "--artifact", str(archive), "--pins", str(path), "--pins-sha256", INTAKE_PLAN_SHA,
        "--parent-intake", str(c["root"] / "accepted516/intake"), "--out", str(out)],
        c["source_repo"], LIMITS["wall_seconds"])
    bindings = actual_intake(c)
    exact_archive(archive, RESULT_ZIP)
    check_source(c, "intake-final")
    write_json(c["evidence"] / "ACTUAL_INTAKE_BINDINGS.json", bindings)
    return {"status": "ORIGINAL_B00_PREFIX_INTAKE_PASS", "actual_intake": bindings,
            "accepted_target_count": 99, "original_master_status": "failed",
            "new_mathematical_results_in_this_intake": 0}


def pack(c):
    prior = prior_phase(c, "intake", "ORIGINAL_B00_PREFIX_INTAKE_PASS")
    check_source(c, "pack-source")
    bindings = actual_intake(c)
    need(bindings == prior["actual_intake"] == read_json(c["evidence"] / "ACTUAL_INTAKE_BINDINGS.json"),
         "Actual successful intake changed before packing")
    out = c["root"] / "packed"
    need(not os.path.lexists(out), "Preserve previous transport attempt")
    command(c, "original-dd5", [sys.executable, str(pinned(c["controls"], HELPERS["delta_content"])),
        "pack", *base_arguments(c), "--input", str(c["root"] / "prefix_intake"),
        "--accepted-pairs", str(bindings["pairs"]), "--source-plan-sha256", bindings["source_plan_sha256"],
        "--intake-receipt-sha256", bindings["intake_receipt_sha256"],
        "--modules-sha256", bindings["modules_sha256"], "--output", str(out)],
        c["controls"], LIMITS["wall_seconds"])
    rec = read_json(out / "PACK_RECEIPT.json")
    need(rec["status"] == "EXACT_DELTA_CONTENT_TRANSPORT_PACK_PASS" and
         rec["accepted_input"] == bindings and rec["producer_sha256"] == DD5,
         "Original exact transport pack did not pass")
    need(rec["original_receipts_rewritten"] is False and rec["proof_or_intake_invocations"] == 0,
         "Transport changed original provenance")
    exact_archive(out / "intake_delta_content.zip",
        {"bytes": rec["delta_archive_bytes"], "sha256": rec["delta_archive_sha256"]})
    need(sha(out / "MANIFEST.json") == rec["delta_manifest_sha256"] and
         sha(out / "INVENTORY.json") == rec["inventory_sha256"], "Actual transport metadata mismatch")
    files = {}
    for name in ("PACK_STARTED.json", "INVENTORY.json", "MANIFEST.json",
                 "intake_delta_content.zip", "PACK_RECEIPT.json"):
        path = out / name
        files[name] = {"bytes": path.stat().st_size, "sha256": sha(path)}
    need(actual_intake(c) == bindings, "Intake changed while transport was packed")
    check_source(c, "pack-final")
    record = {"status": "EXACT_SUCCESSOR_INTAKE_TRANSPORT_PASS", "actual_intake": bindings,
        "base_archive": BASE_ZIP, "base_manifest_sha256": BASE_MANIFEST, "files": files,
        "original_master_status": "failed", "compiler_invocations": 0,
        "checker_invocations": 0, "query_invocations": 0}
    write_json(c["evidence"] / "SUCCESSOR_TRANSPORT_BINDINGS.json", record)
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("restore", "intake", "pack"))
    for name in ("controls", "plan", "plan-sha256", "root", "source-repo"):
        parser.add_argument("--" + name, required=True)
    args = parser.parse_args()
    resource_limits()
    c = common(args)
    receipt = c["evidence"] / (args.phase + ".json")
    need(not os.path.lexists(receipt), "Preserve previous phase result")
    rec = {"status": "STARTED", "phase": args.phase, "context": c["context"], "limits": LIMITS,
           "compiler_invocations": 0, "checker_invocations": 0, "query_invocations": 0}
    write_json(receipt, rec)
    started = time.monotonic()
    try:
        rec.update({"restore": restore, "intake": intake, "pack": pack}[args.phase](c))
    except BaseException as error:
        rec.update(status="FAILED_METADATA_CONTINUATION", error_type=type(error).__name__,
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




