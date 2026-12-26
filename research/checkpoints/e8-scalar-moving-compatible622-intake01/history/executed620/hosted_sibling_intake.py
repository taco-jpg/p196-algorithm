#!/usr/bin/env python3
"""Fixed accepted617 forest plus original Mass617, Boundary617 and Charge617 composition. Original proof programs are never invoked."""
from pathlib import Path, PurePosixPath
import argparse, contextlib, hashlib, importlib.util, json, os, re, resource
import shutil, signal, stat, subprocess, sys, time, urllib.parse, urllib.request
sys.dont_write_bytecode = True

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-physical-width-compatible620-intake01"
WORKFLOW = ".github/workflows/research-e8-physical-width-compatible620-intake01.yml"
SCHEMA = "e8-fixed-physical-width620-hosted-producer-plan-v1"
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
INTAKE_STATUS = "EXACT_FIXED_PHYSICAL_WIDTH620_BINDINGS_RESTORED_NO_PROOF_EXECUTION"
# The original Primitive03 freeze supplies only the exact validator workspace.
# Its proof targets are not invoked or admitted by this metadata producer.
CONTROL_PREFIX = "research/ci/e8_physical_width_compatible620_intake01_v1"
MIB = 1048576
LIMITS = {"address_space_bytes":8589934592,"cpu_affinity_count":1,"cpu_seconds":1200,"wall_seconds":1260}
PARENT = {"intake_receipt_sha256":"0a7075f64cac66a755eeec969c1bc9986862d14e38aad0f17dd6fd3f4a66d491","modules_sha256":"05f1a89e789a22f49602d127fe35f451d7e85b3951983e5223a7f2bdef51fb5a","pairs":616,"source_plan_sha256":"03445d05ddb859f70a988b52dec9aca5e9c2bceadcb0ebf0b0717efd08ebaa12"}
BASE_ZIP = {"bytes":50903004,"sha256":"d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3"}
BASE_MANIFEST = "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2"
HELPERS = {"base_content":{"bytes":9720,"path":"research/ci/e8_hosted_native6_wrapper_v1/intake_content_transport_v2.py","sha256":"fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8"},"base_parts":{"bytes":3696,"path":"research/ci/e8_hosted_native6_wrapper_v1/reassemble_intake_parts.py","sha256":"c8b2331194550028fe042aa974f96f8a85f942d1526bacd0eb488fd678682218"},"delta_content":{"bytes":15482,"path":"research/ci/e8_physical_width_compatible620_intake01_v1/intake_delta_content_transport_partitioned_v1.py","sha256":"b87588c8dc9da1d56bc6bc8ad24331c9c8f3a3b2cd6b5620aa7fdd8c68679458"},"forest_content":{"path":"research/ci/e8_physical_width_compatible620_intake01_v1/intake_even_local_sibling_delta_transport.py","sha256":"367ecced4b5a9623c7e33613840f8ef5665472a90a6b08ed705ac364fc464748","bytes":15478},"mass_parts":{"path":"research/ci/e8_physical_width_compatible620_intake01_v1/reassemble_mass617_original_member.py","sha256":"6caf682eaf2e84c0cb5652f58b94b94be0a8dbd639d19ac24581371c6518c69d","bytes":6086},"boundary_parts":{"path":"research/ci/e8_physical_width_compatible620_intake01_v1/reassemble_boundary617_original_member.py","sha256":"c42bd798176929ba05b2e2236650978fdc93f81d2dfc6789cde355332b1efc85","bytes":6084},"charge_parts":{"path":"research/ci/e8_physical_width_compatible620_intake01_v1/reassemble_charge617_original_member.py","sha256":"f4820dfd835fb3c276418d14cf5a21687cae7764c386251eb81326287303590e","bytes":6091},"sibling":{"path":"research/ci/e8_prefix_certificate_recovery/intake_even_local_siblings_v1.py","sha256":"56dbb2c074091c104bf5cf7006cb55e076d9bd80209a979bafdab134d1837e8b","bytes":55308},"sibling_profile":{"path":"research/ci/e8_prefix_certificate_recovery/even_local_sibling_profile_v1.json","sha256":"23b04fca6ba2c6050be4aa52c86b58d068a0f59b3c8d3a2ee39acb6c5a27c72f","bytes":25057},"compatible":{"path":"research/ci/e8_prefix_certificate_recovery/intake_physical_width_compatible620_v1.py","sha256":"aedfeec8c8f0f8bcaaea7787ef866c037fb957966d3c7ee34f91c059e05d0058","bytes":65482},"compatible_profile":{"path":"research/ci/e8_prefix_certificate_recovery/physical_width_compatible620_profile_v1.json","sha256":"178bc89a11d3b763f5a9aaec36b5ed7d1c3a90b4bb1bbef555a3d651a344f17b","bytes":49578},"result_content":{"path":"research/ci/e8_physical_width_compatible620_intake01_v1/intake_physical_width620_delta_transport.py","sha256":"ef4ed18b1d5d318ad8f62229c3439ac1a8401e5502aa5709968ae9bc7084e2aa","bytes":15486},"forest_parts":{"path":"research/ci/e8_physical_width_compatible620_intake01_v1/reassemble_base617_original_member.py","sha256":"251f04ed326376d8ab946288d43b8772a247f4b27fba2bf866c09a2862d03552","bytes":6085}}

ARTIFACTS = {"base":{"archive":{"bytes":50903004,"sha256":"d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3"},"manifest_sha256":"6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2","parts_manifest":{"bytes":2393,"path":"research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/PARTS.json","sha256":"6339a5832ef8eca343800c57ed0ee634876e08ed010c262e3d1f84de7b263a22"}},"forest":{"archive":{"bytes":96269003,"sha256":"69e07e633aa8a0f393a2a118679036ed5da190b59d30d8af36f72b7ff4d61c65"},"manifest_sha256":"a0eef5a6bd62dcedc5d4e1091d8677d67d9a501958a1d248363e2f0d83955aeb","parts_manifest":{"path":"reports/research/EightEvenLocalSiblingIntake/51848360395/original_member_parts/17873307478/packed/intake_delta_content.zip/PARTS.json","sha256":"134c349a8fc3b1b408a1f417cf78f59d03ca1079f956de2dc23fecee66b2cc83","bytes":10213},"pack_receipt":{"path":"reports/research/EightEvenLocalSiblingIntake/51848360395/original_output/packed/PACK_RECEIPT.json","sha256":"30e4423f3a4ba4569691448fe14e8c6df278dce358be4756a27297644d740799","bytes":1328},"archive_path":"reports/research/EightEvenLocalSiblingIntake/51848360395/original_output/packed/intake_delta_content.zip"},"mass":{"archive":{"bytes":90295065,"sha256":"b0f5c5619eedad069182e085fa5b6fb9a57687e31b86ed0f0352c955579f6f6e"},"manifest_sha256":"6598664295d7519a7cb8732fe3c939d0c34bc6cee75b0f173704b0930e5e1810","parts_manifest":{"path":"reports/research/EightMassCover03PrefixIntake/51844053724/original_member_parts/17870599698/packed/intake_delta_content.zip/PARTS.json","sha256":"6e8dd2ffd59bca7365e0daf43329734883c588e14c32db575893cb8d12fbabf1","bytes":9871},"pack_receipt":{"path":"reports/research/EightMassCover03PrefixIntake/51844053724/original_output/packed/PACK_RECEIPT.json","sha256":"d97aa009e2efbb02b7fffddf005b08ea23b3ed10b1817b04246387b9b0d728e8","bytes":1321},"archive_path":"reports/research/EightMassCover03PrefixIntake/51844053724/original_output/packed/intake_delta_content.zip"},"boundary":{"archive":{"bytes":90160749,"sha256":"dd04435dc9d8be78a3992de10cc47951f0a180f7e26a136407925be803305ed4"},"manifest_sha256":"ee71fa9e19e18e51bf728d8e5d1b1d666a16e3fbd9b779cbcb6e93051dc082d2","parts_manifest":{"path":"reports/research/EightBoundary02PrefixIntake/51853095310/original_member_parts/17874268919/packed/intake_delta_content.zip/PARTS.json","sha256":"2dc9f894614a5f59e9aa0fe8f22d2f269876b9fa02475b3857fc648492c414a9","bytes":9848},"pack_receipt":{"path":"reports/research/EightBoundary02PrefixIntake/51853095310/original_output/packed/PACK_RECEIPT.json","sha256":"e6e34894611ab815f99884bbbda334edd65c1530ee376f750e5c2588062c5593","bytes":1327},"archive_path":"reports/research/EightBoundary02PrefixIntake/51853095310/original_output/packed/intake_delta_content.zip"},"charge":{"archive":{"bytes":90066422,"sha256":"10346262576cf9f9ef45397fa75fadae6d0f5b9b05f18bd69e6bd9cee95be3cd"},"manifest_sha256":"a03ced15762371722a39ef7adbe02981f6effd8597e80348aeb1463e00ec270e","parts_manifest":{"path":"reports/research/EightPhaseOneChargePrefixIntake/51860741811/original_member_parts/17877039440/packed/intake_delta_content.zip/PARTS.json","sha256":"e8ecc31ccebf25c76e1bd13f294b8f26a6c0467eff0c2d3bb6955fa31ec99830","bytes":9938},"pack_receipt":{"path":"reports/research/EightPhaseOneChargePrefixIntake/51860741811/original_output/packed/PACK_RECEIPT.json","sha256":"ea3c4174e2bc79db58300ae4661af4544f3cc0bba59f4917f2c24e0b7cd8740e","bytes":1327},"archive_path":"reports/research/EightPhaseOneChargePrefixIntake/51860741811/original_output/packed/intake_delta_content.zip"}}
SOURCE_BINDING = {"base_commit":"d788998ed6ac44d7ec5c3549ab48990e47ec417d","base_tree":"920207a90fd9c0209ec66ab9059bd149e27a532f","commit":"d6c5fdeb13912ac2ae97c2b5d64b0dac8e29e02f","tree":"2e53fabb56ba82439cfae6ce01d50d3bb9cfbf53","bundle":{"path":"reports/research/EightPrimitiveThree03Source/51830022084/original_output/freeze/primitive_three_source.bundle","sha256":"54c7f46280fa715697f2467e901a9f431eeefd1f04f9d293913402f7a82ceead","bytes":5124460},"proof_plan_path":"research/ci/e8_prefix_certificate_recovery/primitive_three03_source_pins.json","proof_plan_sha256":"39f4d082cd8c22180ee162e854fb6f5778c6d0a2ab493f5b81e2cf8ae95fe862","proof_plan_bytes":303897}
ACCEPTED_INPUTS = {"forest":{"intake_receipt_sha256":"20c5ba90ee135f30bd6d8c3fd1752da08173a04fc3263235f9305439e5a69d9b","modules_sha256":"d0eef2a31e5e43250948dc0dda40e07aa3adcc9c38fdbdd1be8abd0ae3a57940","pairs":617,"source_plan_sha256":"2361e0b98dc84ad23e223beb570efa8f21cdb5da735e812e085ac00f26ec1d65"},"mass":{"intake_receipt_sha256":"f30ed213150ae8b21300d44580a17d176ed5db28f6a2fa7ecbf56b1dc16fa9af","modules_sha256":"bf0bee9dd1fa5c0318480328124efd030a111f1a43ef58301be1fe501b9e2ffc","pairs":617,"source_plan_sha256":"1679a9647b66377461201aee0470f0815e460f7f3c3f4ecb9dfecd5b6c1b157a"},"boundary":{"intake_receipt_sha256":"abe66f9e00609a4defd92a56718651a63ff39bfb94cddcddc5831afc96b66e57","modules_sha256":"5efe5e71a6d3d7abc816aa1140285742943aef568bfb27d258a2a2c02f09e059","pairs":617,"source_plan_sha256":"b0fc808ac1a27dc55747815104dcdd1d09ef37652adf945b20402efe99855121"},"charge":{"intake_receipt_sha256":"6e5645c368dca8f98fcab99f5d43022cfb6d469344ff938db555e81967e1de5b","modules_sha256":"67d1d4f6fd4794d21e322c4115cb35792eaf2efe9c176e67f3ec6c995841f753","pairs":617,"source_plan_sha256":"087149bcc72f0cc2562b1f6d561182c5b442ad91202a1a27dbc65c54fd138a95"}}
COMPOSITION_PLAN = {"path":"research/ci/e8_physical_width_compatible620_intake01_v1/actual_composition/source_pins.json","sha256":"1f8b84dfa06a34d6d7a5a9fd2dff1f6e5a61f45d08d6ac1f1f013fb139f663df","bytes":12865}

EXPECTED_RESULT = {"pairs":620,"unchanged_base_pairs":617,"unchanged_common_pairs":615,"accepted_contributions":3,"all_original_contributions":5,"new_mathematical_results":0}
INSTALLED_KEYS = ("sibling", "sibling_profile", "compatible", "compatible_profile")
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
         "Original source changed outside the four fixed new validator files")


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
        need(repo == controls / "e8-physical-width-compatible620-intake01-source", "Unexpected nested source checkout")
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
        for name in ("inputs", "forest617", "mass617", "boundary617", "charge617", "prefix_intake", "packed"):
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
    need(plan["schema"] == "e8-native-physical-width-compatible620-plan-v1" and
         plan["status"] == "ACTUAL_ORIGINAL_RECORDS_BOUND_PENDING_COMPOSITION",
         "Bound fixed compatible620 plan required")
    need(plan["intake_path"] == HELPERS["compatible"]["path"] and
         plan["intake_sha256"] == HELPERS["compatible"]["sha256"] and
         plan["composition_profile"] == HELPERS["compatible_profile"],
         "Fixed compatible620 implementation differs")
    need(plan["base_sibling_intake"] == HELPERS["sibling"] and
         plan["base_sibling_profile"] == HELPERS["sibling_profile"] and
         plan["common_parent"] == ACCEPTED_INPUTS["forest"],
         "Original accepted617 forest differs")
    need([x["id"] for x in plan["cohorts"]] == ["mass", "boundary", "charge"] and
         {x["id"]: x["intake"] for x in plan["cohorts"]} ==
         {key: ACCEPTED_INPUTS[key] for key in ("mass", "boundary", "charge")},
         "Original extension tuples changed")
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
    for cid in ("forest", "mass", "boundary", "charge"):
        item, binding = ARTIFACTS[cid], ACCEPTED_INPUTS[cid]
        transport = HELPERS["forest_content" if cid == "forest" else "delta_content"]
        original_pack = read_json(pinned(c["controls"], item["pack_receipt"]))
        need(original_pack["status"] == "EXACT_DELTA_CONTENT_TRANSPORT_PACK_PASS" and
             original_pack["accepted_input"] == binding and
             original_pack["producer_sha256"] == transport["sha256"] and
             original_pack["delta_archive_bytes"] == item["archive"]["bytes"] and
             original_pack["delta_archive_sha256"] == item["archive"]["sha256"] and
             original_pack["delta_manifest_sha256"] == item["manifest_sha256"],
             "Original fixed input transport receipt differs")
        delta = c["controls"] / item["archive_path"]
        need(delta.parent.is_dir() and delta.parent == delta.parent.resolve(),
             "Sparse checkout omitted the pinned PACK_RECEIPT parent materializer")
        need(not os.path.lexists(delta), "Preserve previous original input reconstruction")
        command(c, cid + "-parts", [sys.executable, str(pinned(c["controls"], HELPERS[cid + "_parts"])),
            "--repository-root", str(c["controls"]),
            "--manifest", str(pinned(c["controls"], item["parts_manifest"])),
            "--manifest-sha256", item["parts_manifest"]["sha256"],
            "--output", str(delta),
            "--receipt", str(c["evidence"] / (cid + "-parts.json"))], c["controls"], 90)
        delta = regular(c["controls"], item["archive_path"])
        exact_archive(delta, item["archive"])
        output = c["root"] / (cid + "617")
        command(c, cid + "-restore617", [sys.executable,
            str(pinned(c["controls"], transport)), "restore", *base_arguments(c),
            "--delta-archive", str(delta), "--delta-archive-bytes", str(item["archive"]["bytes"]),
            "--delta-archive-sha256", item["archive"]["sha256"],
            "--delta-manifest-sha256", item["manifest_sha256"], "--accepted-pairs", "617",
            "--source-plan-sha256", binding["source_plan_sha256"],
            "--intake-receipt-sha256", binding["intake_receipt_sha256"],
            "--modules-sha256", binding["modules_sha256"], "--output", str(output)],
            c["controls"], LIMITS["wall_seconds"])
        rec = read_json(output / "RESTORATION_ACTION.json")
        need(rec["status"] == "EXACT_DELTA_CONTENT_TRANSPORT_RESTORE_PASS" and
             rec["accepted_input"] == binding and rec["producer_sha256"] == transport["sha256"],
             "Original fixed input restoration failed")
        for filename, key in (("source_pins.json", "source_plan_sha256"),
                ("intake_receipt.json", "intake_receipt_sha256"), ("modules.json", "modules_sha256")):
            need(sha(regular(output / "intake", filename)) == binding[key],
                 "Restored original metadata hash changed")
        restored[cid] = binding
    check_source(c, "restored-final")
    return {"status": "ORIGINAL_FIXED620_INPUT_TRANSPORTS_AND_VALIDATOR_WORKSPACE_RESTORED",
            "accepted_original_inputs": restored, "original_receipts_rewritten": False,
            "compatible620_composition_invoked": False, "common_output_accepted": False}


def actual_intake(c, label):
    need(label in ("intake-final", "pack-initial", "pack-final"), "Unknown recovery observation")
    path, plan = composition_plan(c)
    directory = c["root"] / "prefix_intake"
    need(sha(regular(directory, "source_pins.json")) == COMPOSITION_PLAN["sha256"] and
         read_json(directory / "source_pins.json") == plan, "Actual composition plan changed")
    helper_path = pinned(c["source_repo"], HELPERS["compatible"])
    spec = importlib.util.spec_from_file_location("exact_fixed_physical_width620", helper_path)
    helper = importlib.util.module_from_spec(spec)
    prefix = c["evidence"] / ("recovered-" + label)
    write_json(prefix.with_suffix(".started.json"),
        {"status": "STARTED", "controller": HELPERS["compatible"], "context": c["context"]})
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
        need(receipt["status"] == INTAKE_STATUS and len(result["modules"]) == receipt["pairs"] == 620,
             "Actual fixed compatible recovery did not validate620")
        need(receipt["base_forest_intake"] == plan["common_parent"] and
             receipt["accepted_target_count"] == 3 and receipt["reused_existing_pair_count"] == 617 and
             receipt["original_entries_unchanged"] is True and receipt["all_original_chains_preserved"] is True and
             receipt["new_mathematical_results_in_this_intake"] == 0 and
             receipt["direct_input_validation_calls"] == 4 and
             result["forest_ancestry"]["maximum_effective_ancestry_depth"] == 15,
             "Original compatible620 scope or preservation differs")
        need(receipt["compilers_invoked"] == receipt["checkers_invoked"] == receipt["graph_queries_invoked"] == 0,
             "Metadata producer cannot execute proofs")
        actual = {"pairs": 620, "source_plan_sha256": sha(directory / "source_pins.json"),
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
    prior_phase(c, "restore", "ORIGINAL_FIXED620_INPUT_TRANSPORTS_AND_VALIDATOR_WORKSPACE_RESTORED")
    check_source(c, "intake-source")
    path, plan = composition_plan(c)
    out = c["root"] / "prefix_intake"
    need(not os.path.lexists(out), "Preserve previous composition attempt")
    command(c, "fixed-compatible620-composition",
        [sys.executable, str(pinned(c["source_repo"], HELPERS["compatible"])),
         "--pins", str(path), "--pins-sha256", COMPOSITION_PLAN["sha256"],
         "--parent-intake", str(c["root"] / "forest617/intake"),
         "--child-intake", "mass=" + str(c["root"] / "mass617/intake"),
         "--child-intake", "boundary=" + str(c["root"] / "boundary617/intake"),
         "--child-intake", "charge=" + str(c["root"] / "charge617/intake"),
         "--out", str(out)], c["source_repo"], LIMITS["wall_seconds"])
    bindings = actual_intake(c, "intake-final")
    for cid in ("forest", "mass", "boundary", "charge"):
        exact_archive(regular(c["controls"], ARTIFACTS[cid]["archive_path"]), ARTIFACTS[cid]["archive"])
    check_source(c, "intake-final")
    write_json(c["evidence"] / "ACTUAL_INTAKE_BINDINGS.json", bindings)
    return {"status": "FIXED_ORIGINAL_PHYSICAL_WIDTH620_COMPOSITION_PASS",
            "actual_intake": bindings, "accepted_original_contributions": 3,
            "original_master_statuses": {"even": "failed", "local": "passed",
                                        "mass": "failed", "boundary": "failed", "charge": "passed"},
            "new_mathematical_results_in_this_intake": 0}


def pack(c):
    prior = prior_phase(c, "intake", "FIXED_ORIGINAL_PHYSICAL_WIDTH620_COMPOSITION_PASS")
    check_source(c, "pack-source")
    bindings = actual_intake(c, "pack-initial")
    need(bindings == prior["actual_intake"] == read_json(c["evidence"] / "ACTUAL_INTAKE_BINDINGS.json"),
         "Actual successful composition changed before packing")
    out = c["root"] / "packed"
    need(not os.path.lexists(out), "Preserve previous transport attempt")
    command(c, "fixed-compatible620-transport", [sys.executable,
        str(pinned(c["controls"], HELPERS["result_content"])),
        "pack", *base_arguments(c), "--input", str(c["root"] / "prefix_intake"),
        "--accepted-pairs", str(bindings["pairs"]), "--source-plan-sha256", bindings["source_plan_sha256"],
        "--intake-receipt-sha256", bindings["intake_receipt_sha256"],
        "--modules-sha256", bindings["modules_sha256"], "--output", str(out)],
        c["controls"], LIMITS["wall_seconds"])
    rec = read_json(out / "PACK_RECEIPT.json")
    need(rec["status"] == "EXACT_DELTA_CONTENT_TRANSPORT_PACK_PASS" and
         rec["accepted_input"] == bindings and rec["producer_sha256"] == HELPERS["result_content"]["sha256"],
         "Fixed compatible620 transport pack did not pass")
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
        "original_master_statuses": {"even": "failed", "local": "passed",
                                     "mass": "failed", "boundary": "failed", "charge": "passed"},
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




