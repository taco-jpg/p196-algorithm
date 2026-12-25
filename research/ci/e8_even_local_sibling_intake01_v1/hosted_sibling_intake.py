#!/usr/bin/env python3
"""Fixed Even616 plus Local616 metadata composition. Original proof programs are never invoked."""
from pathlib import Path, PurePosixPath
import argparse, contextlib, hashlib, importlib.util, json, os, re, resource
import shutil, signal, stat, subprocess, sys, time, urllib.parse, urllib.request
sys.dont_write_bytecode = True

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-even-local-sibling-intake01"
WORKFLOW = ".github/workflows/research-e8-even-local-sibling-intake01.yml"
SCHEMA = "e8-fixed-even-local-sibling-hosted-producer-plan-v1"
BASE = "d788998ed6ac44d7ec5c3549ab48990e47ec417d"
BASE_TREE = "920207a90fd9c0209ec66ab9059bd149e27a532f"
SOURCE = "d6c5fdeb13912ac2ae97c2b5d64b0dac8e29e02f"
SOURCE_TREE = "2e53fabb56ba82439cfae6ce01d50d3bb9cfbf53"
SOURCE_PLAN_PATH = "research/ci/e8_prefix_certificate_recovery/primitive_three03_source_pins.json"
SOURCE_PLAN_SHA = "39f4d082cd8c22180ee162e854fb6f5778c6d0a2ab493f5b81e2cf8ae95fe862"
SOURCE_PLAN_BYTES = 303897
BUNDLE_SHA = "54c7f46280fa715697f2467e901a9f431eeefd1f04f9d293913402f7a82ceead"
BUNDLE_BYTES = 5124460
B00 = "b00ded0f016cd8bf14b60db3b61597580caf707e00c4d7cff387ed5b037edd4d"
NATIVE_GATE = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
DED = "ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556"
DED_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_depth4_partition_v2.py"
B875 = "b87588c8dc9da1d56bc6bc8ad24331c9c8f3a3b2cd6b5620aa7fdd8c68679458"
UTILITY = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
LEGACY = "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"
DD5 = "dd5e2dd17d8c143638f5835a2f5cf7b3b495991baa64918123296fd43cac3e03"
BASE_HELPER = "fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8"
INTAKE_STATUS = "EXACT_FIXED_EVEN_LOCAL_SIBLING_BINDINGS_RESTORED_NO_PROOF_EXECUTION"
# The original Primitive03 freeze supplies only the exact validator workspace.
# Its proof targets are not invoked or admitted by this metadata producer.
CONTROL_PREFIX = "research/ci/e8_even_local_sibling_intake01_v1"
MIB = 1048576
LIMITS = {"address_space_bytes":8589934592,"cpu_affinity_count":1,"cpu_seconds":1200,"wall_seconds":1260}
PARENT = {"intake_receipt_sha256":"0a7075f64cac66a755eeec969c1bc9986862d14e38aad0f17dd6fd3f4a66d491","modules_sha256":"05f1a89e789a22f49602d127fe35f451d7e85b3951983e5223a7f2bdef51fb5a","pairs":616,"source_plan_sha256":"03445d05ddb859f70a988b52dec9aca5e9c2bceadcb0ebf0b0717efd08ebaa12"}
BASE_ZIP = {"bytes":50903004,"sha256":"d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3"}
BASE_MANIFEST = "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2"
HELPERS = {"base_content":{"bytes":9720,"path":"research/ci/e8_hosted_native6_wrapper_v1/intake_content_transport_v2.py","sha256":"fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8"},"base_parts":{"bytes":3696,"path":"research/ci/e8_hosted_native6_wrapper_v1/reassemble_intake_parts.py","sha256":"c8b2331194550028fe042aa974f96f8a85f942d1526bacd0eb488fd678682218"},"delta_content":{"bytes":15482,"path":"research/ci/e8_even_local_sibling_intake01_v1/intake_delta_content_transport_partitioned_v1.py","sha256":"b87588c8dc9da1d56bc6bc8ad24331c9c8f3a3b2cd6b5620aa7fdd8c68679458"},"even_parts":{"path":"research/ci/e8_even_local_sibling_intake01_v1/reassemble_even616_original_member.py","sha256":"d9ddd44613edfe9b2e5ffe7edcb60fea36c41eb2464d14c07093d64e0619490b","bytes":6084},"local_parts":{"path":"research/ci/e8_even_local_sibling_intake01_v1/reassemble_local616_original_member.py","sha256":"aea6fe450cad266ed39fe09e4ffa7fe4e37b31c393f663764b0e749b6138a1c8","bytes":6088},"sibling":{"path":"research/ci/e8_prefix_certificate_recovery/intake_even_local_siblings_v1.py","sha256":"56dbb2c074091c104bf5cf7006cb55e076d9bd80209a979bafdab134d1837e8b","bytes":55308},"sibling_profile":{"path":"research/ci/e8_prefix_certificate_recovery/even_local_sibling_profile_v1.json","sha256":"23b04fca6ba2c6050be4aa52c86b58d068a0f59b3c8d3a2ee39acb6c5a27c72f","bytes":25057},"result_content":{"path":"research/ci/e8_even_local_sibling_intake01_v1/intake_even_local_sibling_delta_transport.py","sha256":"367ecced4b5a9623c7e33613840f8ef5665472a90a6b08ed705ac364fc464748","bytes":15478}}
ARTIFACTS = {"base":{"archive":{"bytes":50903004,"sha256":"d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3"},"manifest_sha256":"6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2","parts_manifest":{"bytes":2393,"path":"research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/PARTS.json","sha256":"6339a5832ef8eca343800c57ed0ee634876e08ed010c262e3d1f84de7b263a22"}},"even":{"archive":{"bytes":71937617,"sha256":"1f1e3dcf22a616f001b86bc6ecd49afd0f86bba8032a71be4ad33f6eed41eba3"},"manifest_sha256":"cb2fb7dd4d711edf0477380e8bfded1b3e6df619e278af94b221329f8631a11a","parts_manifest":{"path":"reports/research/EightEvenChargePrefixIntake/51797876036/original_member_parts/17854030629/packed/intake_delta_content.zip/PARTS.json","sha256":"08b52e3aa727294b6af55830f0b6153849e7a604e3be78b85c448f7ed623fbeb","bytes":8387},"pack_receipt":{"path":"reports/research/EightEvenChargePrefixIntake/51797876036/original_output/packed/PACK_RECEIPT.json","sha256":"c070e1b5c0b0dabc5a3907914047bf133ba664cdb664a6c19e1000911443ddae","bytes":1326},"archive_path":"reports/research/EightEvenChargePrefixIntake/51797876036/original_output/packed/intake_delta_content.zip"},"local":{"archive":{"bytes":72039070,"sha256":"3f3baa1651ad2cf491c6a5816413f8a767eab237f119b6221e4f862e856d342a"},"manifest_sha256":"1007d5b8afe1f549442677da89c6b20a4a4a67d2b54dcda1ada40df6f3f023d3","parts_manifest":{"path":"reports/research/EightLocalColumnsPrefixIntake/51799160201/original_member_parts/17854106537/packed/intake_delta_content.zip/PARTS.json","sha256":"1465f63d747cba97af2c0c30b23180b921702d027a0f5258118c0ed6f78c4434","bytes":8425},"pack_receipt":{"path":"reports/research/EightLocalColumnsPrefixIntake/51799160201/original_output/packed/PACK_RECEIPT.json","sha256":"932a159cf23446395a5b2fd5e9ede7eb791484922951ff01f262e8c6055a258d","bytes":1327},"archive_path":"reports/research/EightLocalColumnsPrefixIntake/51799160201/original_output/packed/intake_delta_content.zip"}}
SOURCE_BINDING = {"base_commit":"d788998ed6ac44d7ec5c3549ab48990e47ec417d","base_tree":"920207a90fd9c0209ec66ab9059bd149e27a532f","commit":"d6c5fdeb13912ac2ae97c2b5d64b0dac8e29e02f","tree":"2e53fabb56ba82439cfae6ce01d50d3bb9cfbf53","bundle":{"path":"reports/research/EightPrimitiveThree03Source/51830022084/original_output/freeze/primitive_three_source.bundle","sha256":"54c7f46280fa715697f2467e901a9f431eeefd1f04f9d293913402f7a82ceead","bytes":5124460},"proof_plan_path":"research/ci/e8_prefix_certificate_recovery/primitive_three03_source_pins.json","proof_plan_sha256":"39f4d082cd8c22180ee162e854fb6f5778c6d0a2ab493f5b81e2cf8ae95fe862","proof_plan_bytes":303897}
ACCEPTED_INPUTS = {"even":{"intake_receipt_sha256":"f17a0c6f0eb7fe01447085b69bc51978bff49149327fe8cc128ba615e933047d","modules_sha256":"2d292110de7acbcc6174cb467da037d335cc7ce6893ce6cd0ed78787cbd13c2a","pairs":616,"source_plan_sha256":"04e6a00dac5577490221db52ad5445eb28ecb2f71495f25493619c7c0e4e5d4f"},"local":{"intake_receipt_sha256":"0a7075f64cac66a755eeec969c1bc9986862d14e38aad0f17dd6fd3f4a66d491","modules_sha256":"05f1a89e789a22f49602d127fe35f451d7e85b3951983e5223a7f2bdef51fb5a","pairs":616,"source_plan_sha256":"03445d05ddb859f70a988b52dec9aca5e9c2bceadcb0ebf0b0717efd08ebaa12"}}
COMPOSITION_PLAN = {"path":"research/ci/e8_even_local_sibling_intake01_v1/actual_composition/source_pins.json","sha256":"2361e0b98dc84ad23e223beb570efa8f21cdb5da735e812e085ac00f26ec1d65","bytes":8156}
EXPECTED_RESULT = {"pairs":617,"unchanged_common_pairs":615,"accepted_contributions":2,"new_mathematical_results":0}
INSTALLED_KEYS = ("sibling", "sibling_profile")
TARGET_COUNTS = {"modules":3,"restoration_modules":0,"new_proof_modules":3,"literal_data_modules":0,"printed_endpoints":6,"restored_endpoints":0,"new_endpoints":6}
PLAN_KEYS = {"schema", "binding_status", "repository", "branch", "workflow_path", "runner",
    "helpers", "artifacts", "source", "accepted_inputs", "composition_plan", "expected_result", "limits"}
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
    need(git(c, label + "-head", ["rev-parse", "HEAD"]).strip() == commit, "Validator workspace HEAD mismatch")
    need(git(c, label + "-tree", ["rev-parse", "HEAD^{tree}"]).strip() == tree, "Validator workspace tree mismatch")
    expected = ""
    if commit == SOURCE:
        present = [key for key in INSTALLED_KEYS
                   if os.path.lexists(c["source_repo"] / HELPERS[key]["path"])]
        need(not present or set(present) == set(INSTALLED_KEYS), "Partial fixed control installation")
        for key in present:
            pinned(c["source_repo"], HELPERS[key])
        expected = "".join("?? " + HELPERS[key]["path"] + "\n"
                           for key in sorted(present, key=lambda k: HELPERS[k]["path"]))
    need(git(c, label + "-clean", ["status", "--porcelain=v1", "--untracked-files=all"]) == expected,
         "Original source changed outside the two fixed new validator files")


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
        need(repo == controls / "e8-even-local-sibling-intake01-source", "Unexpected nested source checkout")
    pp = Path(a.plan).absolute()
    need(pp.is_relative_to(controls), "Plan must be inside controls checkout")
    need(sha(regular(controls, pp.relative_to(controls).as_posix())) == digest(a.plan_sha256),
         "Wrapper plan mismatch")
    p = read_json(pp)
    need(set(p) == PLAN_KEYS and p["schema"] == SCHEMA and p["binding_status"] == "FROZEN_READY",
         "Unexpected plan schema or state")
    for key, value in (("repository", REPO), ("branch", BRANCH), ("workflow_path", WORKFLOW),
            ("helpers", HELPERS), ("artifacts", ARTIFACTS), ("source", SOURCE_BINDING),
            ("accepted_inputs", ACCEPTED_INPUTS), ("composition_plan", COMPOSITION_PLAN),
            ("expected_result", EXPECTED_RESULT), ("limits", LIMITS)):
        need(p[key] == value, "Fixed original binding mismatch: " + key)
    need(p["runner"]["path"] == CONTROL_PREFIX + "/hosted_sibling_intake.py",
         "Runner publication path changed")
    need(pinned(controls, p["runner"]) == Path(__file__).resolve(), "Runner identity mismatch")
    for binding in HELPERS.values():
        pinned(controls, binding)
    pinned(controls, COMPOSITION_PLAN)
    for item in ARTIFACTS.values():
        pinned(controls, item["parts_manifest"])
        if "pack_receipt" in item:
            pinned(controls, item["pack_receipt"])
    pinned(controls, SOURCE_BINDING["bundle"])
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
        for name in ("inputs", "even616", "local616", "prefix_intake", "packed"):
            need(not os.path.lexists(root / name), "Preserve previous phase output")
        (root / "inputs").mkdir()
        write_json(evidence / "RUNNER_CONTEXT.json", identity)
    else:
        need(read_json(regular(root, "evidence/RUNNER_CONTEXT.json")) == identity,
             "Missing or different original runner context")
    return {"controls": controls, "source_repo": repo, "root": root,
            "evidence": evidence, "context": identity, "plan": p, "phase": a.phase}


def composition_plan(c):
    path = pinned(c["controls"], COMPOSITION_PLAN)
    plan = read_json(path)
    need(plan["schema"] == "e8-native-even-local-sibling-plan-v1" and
         plan["status"] == "ACTUAL_ORIGINAL_RECORDS_BOUND_PENDING_COMPOSITION",
         "Bound fixed sibling plan required")
    need(plan["intake_path"] == HELPERS["sibling"]["path"] and
         plan["intake_sha256"] == HELPERS["sibling"]["sha256"] and
         plan["sibling_profile"] == HELPERS["sibling_profile"], "Fixed sibling implementation differs")
    need([x["id"] for x in plan["cohorts"]] == ["even", "local"] and
         {x["id"]: x["intake"] for x in plan["cohorts"]} == ACCEPTED_INPUTS,
         "Original sibling tuples changed")
    return path, plan


def first_attempt(c):
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, request, fp, code, message, headers, newurl):
            return None
    token = os.environ.pop("GH_TOKEN", None)
    need(isinstance(token, str) and token, "Restore requires authorized read-only API token")
    opener = urllib.request.build_opener(NoRedirect())
    def api(suffix, evidence_name):
        need(evidence_name in ("FIRST_ATTEMPT_CURRENT_RUN.json", "FIRST_ATTEMPT_BRANCH_RUNS.json",
                              "FIRST_ATTEMPT_BRANCH_RUNS_OBSERVATION_02.json",
                              "FIRST_ATTEMPT_BRANCH_RUNS_OBSERVATION_03.json"),
             "Unexpected first-attempt observation name")
        request = urllib.request.Request("https://api.github.com/repos/" + REPO + suffix,
            headers={"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                     "User-Agent": "e8-native10-prefix-intake", "X-GitHub-Api-Version": "2022-11-28"})
        with opener.open(request, timeout=min(30, remaining())) as response:
            need(response.status == 200, "GitHub metadata response failed")
            raw = response.read(2 * MIB + 1)
        need(len(raw) <= 2 * MIB, "GitHub metadata size bound")
        with (c["evidence"] / evidence_name).open("xb") as observed:
            observed.write(raw)
            observed.flush()
            os.fsync(observed.fileno())
        return json.loads(raw, object_pairs_hook=unique, parse_constant=reject_constant)
    ctx = c["context"]["context"]
    current = api("/actions/runs/" + ctx["run_id"], "FIRST_ATTEMPT_CURRENT_RUN.json")
    need(str(current["id"]) == ctx["run_id"] and current["head_sha"] == ctx["workflow_source_commit"],
         "Actual run identity differs")
    need(current["head_branch"] == BRANCH and current["run_attempt"] == 1 and current["path"] == WORKFLOW,
         "Actual workflow identity differs")
    inventory_path = ("/actions/workflows/" + str(current["workflow_id"]) +
                      "/runs?branch=" + urllib.parse.quote(BRANCH, safe="") + "&per_page=100")
    observation_names = ("FIRST_ATTEMPT_BRANCH_RUNS.json",
                         "FIRST_ATTEMPT_BRANCH_RUNS_OBSERVATION_02.json",
                         "FIRST_ATTEMPT_BRANCH_RUNS_OBSERVATION_03.json")
    for observation_index, evidence_name in enumerate(observation_names):
        runs = api(inventory_path, evidence_name)
        need(isinstance(runs, dict), "Malformed branch inventory")
        total = runs.get("total_count")
        rows = runs.get("workflow_runs")
        need(type(total) is int and total >= 0 and isinstance(rows, list),
             "Malformed branch inventory")
        need(total <= 1 and len(rows) <= 1, "Prior branch run exists")
        for row in rows:
            need(isinstance(row, dict) and str(row.get("id")) == ctx["run_id"],
                 "Different branch run")
        if total == len(rows) == 1:
            break
        need(not rows, "Inconsistent branch inventory")
        need(observation_index + 1 < len(observation_names), "Incomplete branch run inventory")
        need(remaining() > 2, "Insufficient original phase time for inventory observation")
        time.sleep(2)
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
    need(old["runner_sha256"] == NATIVE_GATE and old["intake_sha256"] == DED and
         old["utility_sha256"] == UTILITY and old["native_input"] == PARENT and
         len(old["target_order"]) == 3 and old["target_counts"] == TARGET_COUNTS and
         old["required_result_intake"] == {"path": DED_PATH, "sha256": DED, "bytes": 55258},
         "Original native11 control/input/profile mismatch")


def install_fixed_controls(c):
    check_source(c, "before-fixed-controls")
    for key in INSTALLED_KEYS:
        binding = HELPERS[key]
        source = pinned(c["controls"], binding)
        target = c["source_repo"] / binding["path"]
        need(not os.path.lexists(target), "Original workspace already contains a proposed fixed control")
        target.parent.mkdir(parents=True, exist_ok=True)
        need(target.parent == target.parent.resolve(), "Aliased control parent")
        with target.open("xb") as out:
            out.write(source.read_bytes())
            out.flush()
            os.fsync(out.fileno())
        pinned(c["source_repo"], binding)
    check_source(c, "fixed-controls-installed")
    composition_plan(c)


def base_arguments(c):
    return ["--base-archive", str(c["root"] / "inputs/base243.zip"),
        "--base-archive-bytes", str(BASE_ZIP["bytes"]), "--base-archive-sha256", BASE_ZIP["sha256"],
        "--base-manifest-sha256", BASE_MANIFEST,
        "--base-helper", str(pinned(c["controls"], HELPERS["base_content"])),
        "--base-helper-sha256", BASE_HELPER]


def restore(c):
    first_attempt(c)
    base = ARTIFACTS["base"]
    command(c, "base-parts", [sys.executable, str(pinned(c["controls"], HELPERS["base_parts"])),
        "--manifest", str(pinned(c["controls"], base["parts_manifest"])),
        "--manifest-sha256", base["parts_manifest"]["sha256"],
        "--output", str(c["root"] / "inputs/base243.zip"),
        "--receipt", str(c["evidence"] / "base-parts.json")], c["controls"], 90)
    exact_archive(c["root"] / "inputs/base243.zip", base["archive"])
    exact_native_bundle(c)
    install_fixed_controls(c)
    restored = {}
    for cid in ("even", "local"):
        item, binding = ARTIFACTS[cid], ACCEPTED_INPUTS[cid]
        original_pack = read_json(pinned(c["controls"], item["pack_receipt"]))
        need(original_pack["status"] == "EXACT_DELTA_CONTENT_TRANSPORT_PACK_PASS" and
             original_pack["accepted_input"] == binding and original_pack["producer_sha256"] == B875 and
             original_pack["delta_archive_bytes"] == item["archive"]["bytes"] and
             original_pack["delta_archive_sha256"] == item["archive"]["sha256"] and
             original_pack["delta_manifest_sha256"] == item["manifest_sha256"],
             "Original sibling transport receipt differs")
        delta = c["controls"] / item["archive_path"]
        need(delta.parent.is_dir() and delta.parent == delta.parent.resolve(),
             "Sparse checkout omitted the pinned PACK_RECEIPT parent materializer")
        need(not os.path.lexists(delta), "Preserve previous original sibling reconstruction")
        command(c, cid + "-parts", [sys.executable, str(pinned(c["controls"], HELPERS[cid + "_parts"])),
            "--repository-root", str(c["controls"]),
            "--manifest", str(pinned(c["controls"], item["parts_manifest"])),
            "--manifest-sha256", item["parts_manifest"]["sha256"],
            "--output", str(delta),
            "--receipt", str(c["evidence"] / (cid + "-parts.json"))], c["controls"], 90)
        delta = regular(c["controls"], item["archive_path"])
        exact_archive(delta, item["archive"])
        output = c["root"] / (cid + "616")
        command(c, cid + "-restore616", [sys.executable,
            str(pinned(c["controls"], HELPERS["delta_content"])), "restore", *base_arguments(c),
            "--delta-archive", str(delta), "--delta-archive-bytes", str(item["archive"]["bytes"]),
            "--delta-archive-sha256", item["archive"]["sha256"],
            "--delta-manifest-sha256", item["manifest_sha256"], "--accepted-pairs", "616",
            "--source-plan-sha256", binding["source_plan_sha256"],
            "--intake-receipt-sha256", binding["intake_receipt_sha256"],
            "--modules-sha256", binding["modules_sha256"], "--output", str(output)],
            c["controls"], LIMITS["wall_seconds"])
        rec = read_json(output / "RESTORATION_ACTION.json")
        need(rec["status"] == "EXACT_DELTA_CONTENT_TRANSPORT_RESTORE_PASS" and
             rec["accepted_input"] == binding and rec["producer_sha256"] == B875,
             "Original sibling delta restoration failed")
        for filename, key in (("source_pins.json", "source_plan_sha256"),
                ("intake_receipt.json", "intake_receipt_sha256"), ("modules.json", "modules_sha256")):
            need(sha(regular(output / "intake", filename)) == binding[key],
                 "Restored original metadata hash changed")
        restored[cid] = binding
    check_source(c, "restored-final")
    return {"status": "ORIGINAL_SIBLING_TRANSPORTS_AND_VALIDATOR_WORKSPACE_RESTORED",
            "accepted_original_inputs": restored, "original_receipts_rewritten": False,
            "sibling_composition_invoked": False, "common_output_accepted": False}


def actual_intake(c, label):
    need(label in ("intake-final", "pack-initial", "pack-final"), "Unknown recovery observation")
    path, plan = composition_plan(c)
    directory = c["root"] / "prefix_intake"
    need(sha(regular(directory, "source_pins.json")) == COMPOSITION_PLAN["sha256"] and
         read_json(directory / "source_pins.json") == plan, "Actual composition plan changed")
    helper_path = pinned(c["source_repo"], HELPERS["sibling"])
    spec = importlib.util.spec_from_file_location("exact_fixed_even_local_siblings", helper_path)
    helper = importlib.util.module_from_spec(spec)
    prefix = c["evidence"] / ("recovered-" + label)
    write_json(prefix.with_suffix(".started.json"),
        {"status": "STARTED", "controller": HELPERS["sibling"], "context": c["context"]})
    cwd = Path.cwd()
    try:
        os.chdir(c["source_repo"])
        with prefix.with_suffix(".stdout.log").open("x") as out, \
             prefix.with_suffix(".stderr.log").open("x") as err, \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            spec.loader.exec_module(helper)
            utility = helper.utility(c["source_repo"], plan)
            result = helper.recovered(directory, plan, utility)
        receipt = result["receipt"]
        need(receipt["status"] == INTAKE_STATUS and len(result["modules"]) == receipt["pairs"] == 617,
             "Actual fixed sibling recovery did not validate617")
        need(receipt["original_common_parent"] == plan["common_parent"] and
             receipt["accepted_target_count"] == 2 and receipt["reused_existing_pair_count"] == 615 and
             receipt["original_entries_unchanged"] is True and receipt["all_original_chains_preserved"] is True and
             receipt["new_mathematical_results_in_this_intake"] == 0,
             "Original sibling scope or preservation differs")
        need(receipt["compilers_invoked"] == receipt["checkers_invoked"] == receipt["graph_queries_invoked"] == 0,
             "Metadata producer cannot execute proofs")
        actual = {"pairs": 617, "source_plan_sha256": sha(directory / "source_pins.json"),
                  "intake_receipt_sha256": sha(result["receipt_path"]),
                  "modules_sha256": sha(directory / "modules.json")}
        need(actual["source_plan_sha256"] == COMPOSITION_PLAN["sha256"] and
             receipt["modules_sha256"] == actual["modules_sha256"], "Actual output hashes differ")
        write_json(prefix.with_suffix(".json"), {"status": "PASS", "actual_intake": actual,
            "forest_ancestry": result["forest_ancestry"], "context": c["context"],
            "original_native_contexts_rebased": False, "proof_actions": 0})
        return actual
    except BaseException as error:
        write_json(prefix.with_suffix(".failure.json"),
            {"status": "FAILED", "error_type": type(error).__name__, "context": c["context"]})
        raise
    finally:
        os.chdir(cwd)


def intake(c):
    prior_phase(c, "restore", "ORIGINAL_SIBLING_TRANSPORTS_AND_VALIDATOR_WORKSPACE_RESTORED")
    check_source(c, "intake-source")
    path, plan = composition_plan(c)
    out = c["root"] / "prefix_intake"
    need(not os.path.lexists(out), "Preserve previous composition attempt")
    command(c, "fixed-sibling-composition",
        [sys.executable, str(pinned(c["source_repo"], HELPERS["sibling"])),
         "--pins", str(path), "--pins-sha256", COMPOSITION_PLAN["sha256"],
         "--parent-intake", str(c["root"] / "local616/intake/parent_intake"),
         "--child-intake", "even=" + str(c["root"] / "even616/intake"),
         "--child-intake", "local=" + str(c["root"] / "local616/intake"),
         "--out", str(out)], c["source_repo"], LIMITS["wall_seconds"])
    bindings = actual_intake(c, "intake-final")
    for cid in ("even", "local"):
        exact_archive(regular(c["controls"], ARTIFACTS[cid]["archive_path"]), ARTIFACTS[cid]["archive"])
    check_source(c, "intake-final")
    write_json(c["evidence"] / "ACTUAL_INTAKE_BINDINGS.json", bindings)
    return {"status": "FIXED_ORIGINAL_EVEN_LOCAL_SIBLING_COMPOSITION_PASS",
            "actual_intake": bindings, "accepted_original_contributions": 2,
            "original_master_statuses": {"even": "failed", "local": "passed"},
            "new_mathematical_results_in_this_intake": 0}


def pack(c):
    prior = prior_phase(c, "intake", "FIXED_ORIGINAL_EVEN_LOCAL_SIBLING_COMPOSITION_PASS")
    check_source(c, "pack-source")
    bindings = actual_intake(c, "pack-initial")
    need(bindings == prior["actual_intake"] == read_json(c["evidence"] / "ACTUAL_INTAKE_BINDINGS.json"),
         "Actual successful composition changed before packing")
    out = c["root"] / "packed"
    need(not os.path.lexists(out), "Preserve previous transport attempt")
    command(c, "fixed-sibling-transport", [sys.executable,
        str(pinned(c["controls"], HELPERS["result_content"])),
        "pack", *base_arguments(c), "--input", str(c["root"] / "prefix_intake"),
        "--accepted-pairs", str(bindings["pairs"]), "--source-plan-sha256", bindings["source_plan_sha256"],
        "--intake-receipt-sha256", bindings["intake_receipt_sha256"],
        "--modules-sha256", bindings["modules_sha256"], "--output", str(out)],
        c["controls"], LIMITS["wall_seconds"])
    rec = read_json(out / "PACK_RECEIPT.json")
    need(rec["status"] == "EXACT_DELTA_CONTENT_TRANSPORT_PACK_PASS" and
         rec["accepted_input"] == bindings and rec["producer_sha256"] == HELPERS["result_content"]["sha256"],
         "Fixed sibling transport pack did not pass")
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
    need(actual_intake(c, "pack-final") == bindings, "Composition changed while transport was packed")
    check_source(c, "pack-final")
    record = {"status": "EXACT_SUCCESSOR_INTAKE_TRANSPORT_PASS", "actual_intake": bindings,
        "base_archive": BASE_ZIP, "base_manifest_sha256": BASE_MANIFEST, "files": files,
        "original_master_statuses": {"even": "failed", "local": "passed"},
        "compiler_invocations": 0, "checker_invocations": 0, "query_invocations": 0}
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




