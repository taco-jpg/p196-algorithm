#!/usr/bin/env python3
"""Metadata-only accepted Carry08 prefix continuation over exact Tail623. No proof is invoked."""
from pathlib import Path, PurePosixPath
import argparse, contextlib, hashlib, importlib.util, json, os, re, resource
import shutil, signal, stat, subprocess, sys, time, urllib.parse, urllib.request
sys.dont_write_bytecode = True

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-carry08-after-tail623-intake01"
WORKFLOW = ".github/workflows/research-e8-carry08-after-tail623-intake01.yml"
SCHEMA = "e8-carry08-after-tail623-original-results-intake-plan-v1"
BASE = "d788998ed6ac44d7ec5c3549ab48990e47ec417d"
BASE_TREE = "920207a90fd9c0209ec66ab9059bd149e27a532f"
SOURCE = "4eff3b22d71806a5c06f5a7ebd8a301f32dacb18"
SOURCE_TREE = "e03b1a816759f7dfba8e266358935bf2f758bfea"
SOURCE_PLAN_PATH = "research/ci/e8_prefix_certificate_recovery/carry08_sixth_tail62301_source_pins.json"
SOURCE_PLAN_SHA = "f32d10dae5842e44201bf91661be6f82e2b9497b1a8321994ed1865a7d4c8590"
SOURCE_PLAN_BYTES = 304420
BUNDLE_SHA = "009955a9f3a8fb93e8030dae20b862ea7c26f17ecc0e8752a99548c5cb5d0a9e"
BUNDLE_BYTES = 5590130
B00 = "b00ded0f016cd8bf14b60db3b61597580caf707e00c4d7cff387ed5b037edd4d"
NATIVE_GATE = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
PARENT_INTAKE = "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26"
PARENT_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py"
INPUT_TRANSPORT = "a0b48d107fc983b6b2b5ac8c387f1af675cce058cbb8b824b21313923a8b8390"
RESULT_INTAKE = "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26"
RESULT_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py"
CURRENT_RESULT_INTAKE = "e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858"
CURRENT_RESULT_INTAKE_PATH = "research/ci/e8_carry08_after_tail623_intake01_v1/intake_after_scalar_moving622_reuse.py"
OUTPUT_TRANSPORT = "484b6de37b1d756ff3831d89fb3bf15a6f3a7d4049209feaf9ac430e5f1546e2"
UTILITY = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
LEGACY = "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"
DD5 = "dd5e2dd17d8c143638f5835a2f5cf7b3b495991baa64918123296fd43cac3e03"
BASE_HELPER = "fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8"
INTAKE_STATUS = "EXACT_AFTER_FIXED_SCALAR_MOVING622_NATIVE_RESULTS_RESTORED_NO_PROOF_EXECUTION"
CONTROL_PREFIX = "research/ci/e8_carry08_after_tail623_intake01_v1"
RESULT_PREFIX = CONTROL_PREFIX + "/actual_result"
ORIGINAL_RESULT_FILE = {"path": "reports/research/EightCarry08SixthTail623Native01/52122351257/original_output/result_packet/native_result.zip", "sha256": "49bf0580aa25a154b2dfd720eeb7b38e25a7e359f3608f9846bb6c5cea36df82", "bytes": 29788184, "git_blob": "ae0976b8c6cff62ab7f5c8574a3b31796ac5d629"}
MIB = 1048576
LIMITS = {"address_space_bytes": 8589934592, "cpu_affinity_count": 1, "cpu_seconds": 1200, "wall_seconds": 1260, "intake_wall_seconds": 3600}
PARENT = {"intake_receipt_sha256": "e9dd9322b6f6e3d91fb9264990acf759ac60b1c4825bd5f5fbdeb729dc09be45", "modules_sha256": "030ddec0a56d7154b979f62b1cfa97671abdb0cb9d34994c1ea1405bc2204a93", "pairs": 623, "source_plan_sha256": "35c965c18c1c9bbbfe993221c5de44beca1bd9db8a8838fc141e00c816c276be"}
BASE_ZIP = {"bytes": 50903004, "sha256": "d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3"}
DELTA_ZIP = {"bytes": 238064193, "sha256": "5b286202c907eb1adca4d4c8f0add2bdf546cba1f42615b958895dc1eb50b62e"}
DELTA_ARCHIVE_PATH = "reports/research/EightTailAfter622Intake01/52053258506/original_output/packed/intake_delta_content.zip"
BASE_MANIFEST = "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2"
DELTA_MANIFEST = "bd869251c23586805de3421f3787d927b94052fe4e792b4fc1f15db38c5edde9"
HELPERS = {"base_content": {"bytes": 9720, "path": "research/ci/e8_hosted_native6_wrapper_v1/intake_content_transport_v2.py", "sha256": "fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8"}, "base_parts": {"bytes": 3696, "path": "research/ci/e8_hosted_native6_wrapper_v1/reassemble_intake_parts.py", "sha256": "c8b2331194550028fe042aa974f96f8a85f942d1526bacd0eb488fd678682218"}, "delta_content": {"path": "research/ci/e8_carry08_after_tail623_intake01_v1/restore_tail623.py", "sha256": "a0b48d107fc983b6b2b5ac8c387f1af675cce058cbb8b824b21313923a8b8390", "bytes": 15491}, "delta_parts": {"path": "research/ci/e8_carry08_after_tail623_intake01_v1/reassemble_tail623.py", "sha256": "0456a5dd84f532c3405751d0badcfd7a09666ecfe0b9e5d382ba32ee779af1cf", "bytes": 6082}, "result_content": {"path": "research/ci/e8_carry08_after_tail623_intake01_v1/intake_delta_content_transport_after622_v1.py", "sha256": "484b6de37b1d756ff3831d89fb3bf15a6f3a7d4049209feaf9ac430e5f1546e2", "bytes": 15491}, "result_parts": {"path": "research/ci/e8_carry08_after_tail623_intake01_v1/reassemble_carry_original.py", "sha256": "fc00300b39c9ce823bffc8ebc7495b6060dd6d8703b6e550a0ecfa775232f2ba", "bytes": 10304}, "historical_result_intake": {"path": "research/ci/e8_carry08_after_tail623_intake01_v1/intake_after_scalar_moving622_c458_history.py", "sha256": "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26", "bytes": 78898}}
ARTIFACTS = {"base": {"archive": {"bytes": 50903004, "sha256": "d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3"}, "manifest_sha256": "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2", "parts_manifest": {"bytes": 2393, "path": "research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/PARTS.json", "sha256": "6339a5832ef8eca343800c57ed0ee634876e08ed010c262e3d1f84de7b263a22"}}, "delta": {"archive": {"bytes": 238064193, "sha256": "5b286202c907eb1adca4d4c8f0add2bdf546cba1f42615b958895dc1eb50b62e"}, "manifest_sha256": "bd869251c23586805de3421f3787d927b94052fe4e792b4fc1f15db38c5edde9", "parts_manifest": {"path": "reports/research/EightTailAfter622Intake01/52053258506/original_member_parts/17955260000/packed/intake_delta_content.zip/PARTS.json", "sha256": "7382ed4661ae8046c19b647663c5cce8dd549be69f344ff121d8ba38d479b74a", "bytes": 25207}}}
SOURCE_BINDING = {"base_commit": "d788998ed6ac44d7ec5c3549ab48990e47ec417d", "base_tree": "920207a90fd9c0209ec66ab9059bd149e27a532f", "commit": "4eff3b22d71806a5c06f5a7ebd8a301f32dacb18", "tree": "e03b1a816759f7dfba8e266358935bf2f758bfea", "bundle": {"path": "reports/research/EightCarry08SixthTail623Native01/52122351257/original_output/result_packet/native_source/native_source.bundle", "sha256": "009955a9f3a8fb93e8030dae20b862ea7c26f17ecc0e8752a99548c5cb5d0a9e", "bytes": 5590130}, "proof_plan_path": "research/ci/e8_prefix_certificate_recovery/carry08_sixth_tail62301_source_pins.json", "proof_plan_sha256": "f32d10dae5842e44201bf91661be6f82e2b9497b1a8321994ed1865a7d4c8590", "proof_plan_bytes": 304420}
ORIGINAL_INTAKE = {"controller_sha256": "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26", "legacy_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95", "plan": {"path": "research/ci/e8_carry08_after_tail623_intake01_v1/actual_parent/source_pins.json", "sha256": "35c965c18c1c9bbbfe993221c5de44beca1bd9db8a8838fc141e00c816c276be", "bytes": 3689}, "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"}
RESULT_CONTROL = {"controller_path": "research/ci/e8_carry08_after_tail623_intake01_v1/intake_after_scalar_moving622_reuse.py", "controller_sha256": "e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858", "controller_bytes": 90387, "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9", "legacy_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"}
RESULT_PLAN_CONTROL = {"schema": "e8-native-passed-prefix-intake-plan-v1", "execution_mode": "native_metadata_intake", "intake_path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py", "intake_sha256": "e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858", "legacy_intake_path": "research/ci/e8_prefix_certificate_recovery/intake127.py", "legacy_intake_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95", "utility_path": "research/ci/d13_spatial4_periodfree/gate.py", "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9", "runtime": {"lean_release": "leanprover/lean4:v4.19.0", "compiler_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023", "checker_sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9", "checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f", "checker_repository": "https://github.com/leanprover/lean4checker"}, "limits": {"cpu_affinity_count": 1, "threads": 1, "address_space_bytes": 8589934592, "proof_action_cpu_seconds": 1200, "proof_action_wall_seconds": 1210, "native_attempt_is_fresh": True}, "storage": {"mode": "FULL_CHAINS_IMMUTABLE_HARDLINK_OR_EXACT_COPY", "maximum_copy_bytes": 25598848712, "minimum_free_after_bytes": 268435456}}
TARGET_COUNTS = {"modules": 2, "restoration_modules": 0, "new_proof_modules": 2, "literal_data_modules": 0, "printed_endpoints": 7, "restored_endpoints": 0, "new_endpoints": 7}
PLAN_KEYS = {"schema", "binding_status", "repository", "branch", "workflow_path", "runner",
    "helpers", "artifacts", "source", "original_intake", "result_intake",
    "accepted_parent", "expected_result", "approvals", "limits"}
EXPECTED_RESULT = {"pairs": 624, "accepted_target_count": 1, "reused_existing_pair_count": 623, "parent_master_status": "failed", "execution_sha256": "e4a3cacc046a64532b6d473def8891bdf3902e0aeb4acef9c1e5139d4eeb3464", "gate_manifest_sha256": "70c123ace4fc55d5b61a9acf796a404fb1c89907e2d6c580c3c0a5a46f8efdee", "native_context_sha256": "7a766bc3713800bfdc3a301b01d0b2e44a51b5fa00124f48cad1e5f53f72be0f", "native_run_id": "e8-native-fixed-tail623-carry08sixth01-52122351257", "accepted_endpoint_count": 6, "excluded_target_order": ["P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"], "unaccepted_objects": {}}
EXPECTED_RESULT_KEYS = set(EXPECTED_RESULT)
RESULT_ARTIFACT = {"archive": {"bytes": 29788184, "sha256": "49bf0580aa25a154b2dfd720eeb7b38e25a7e359f3608f9846bb6c5cea36df82"}, "file": {"path": "reports/research/EightCarry08SixthTail623Native01/52122351257/original_output/result_packet/native_result.zip", "sha256": "49bf0580aa25a154b2dfd720eeb7b38e25a7e359f3608f9846bb6c5cea36df82", "bytes": 29788184, "git_blob": "ae0976b8c6cff62ab7f5c8574a3b31796ac5d629"}, "outer_manifest": {"path": "reports/research/EightCarry08SixthTail623Native01/52122351257/original_archives/17983445522/PARTS.json", "sha256": "72138895c602bfa4c28361b1198fac1650a22d94fea523881c502e6e433b47ac", "bytes": 9875}, "directory": {"path": "research/ci/e8_carry08_after_tail623_intake01_v1/ORIGINAL_ARCHIVE_DIRECTORY.json", "sha256": "b92f55b5eba7074d446c0f903ae7571a9a8356cdd7e23d96fd153d43adc9f50a", "bytes": 647342}}
APPROVALS = {"carry": {"path": "research/ci/e8_carry08_after_tail623_intake01_v1/accepted_carry_root.json", "sha256": "acceeea0b4bf414c529a6b84f758fa3ac36f83c80ccd98a92e887e76e3060f1c", "bytes": 22419}, "tail": {"path": "research/ci/e8_carry08_after_tail623_intake01_v1/accepted_tail_root.json", "sha256": "d608d39d8b5be38f2f3d032bd08788388d25e34f58aa583428e262f3821bef64", "bytes": 9115}, "profile_source": {"path": "research/ci/e8_carry08_after_tail623_intake01_v1/profile_source_review.json", "sha256": "5346d7b80f59b058c0291e39b6ea920fba0e8a6ab54ad6691df4333cf7fbb69f", "bytes": 9116}}
TARGET_ORDER = ["P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement", "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"]
ACCEPTED_TARGET_ORDER = ["P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"]
PARENT_ANCESTRY = {"kind": "NATIVE_CONTINUATION_OF_FIXED_SCALAR_MOVING622_FOREST", "root_input": {"pairs": 622, "intake_path": "research/ci/e8_prefix_certificate_recovery/intake_scalar_moving_compatible622_v1.py", "intake_sha256": "c01c7b39ebd8a20db380bd589750236aef81a656a17be4a0e674acf6f934c231", "source_plan_sha256": "a63bd69ee52141fa6a506c0d31568ff20b2f517a70774c90a5c05ad9495e34e5", "intake_receipt_sha256": "ab3298da8211f9d563bfd006e77a0a1861a2bb323e437c41bac04eda1cfd79a3", "modules_sha256": "5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0", "composition_profile_sha256": "04ce96cb2051d03689327002e08f0d8a4ec06abff50e46ffc80f6f6bfcfb9cfb"}, "forest": {"kind": "FIXED_COMPATIBLE620_SCALAR618_EVIDENCE_FOREST", "base_forest": {"kind": "FIXED_EVEN_LOCAL_MASS_BOUNDARY_CHARGE_EVIDENCE_FOREST", "base_forest": {"composition_layers": 1, "kind": "FIXED_TWO_SIBLING_NATIVE_EVIDENCE_FOREST", "maximum_effective_ancestry_depth": 14, "maximum_original_chain_length": 13, "original_chain_lengths": {"even": 13, "local": 13}}, "base_effective_ancestry_depth": 14, "original_chain_lengths": {"mass": 14, "boundary": 14, "charge": 14}, "maximum_input_ancestry_depth": 14, "composition_layers": 1, "maximum_effective_ancestry_depth": 15}, "base_effective_ancestry_depth": 15, "original_chain_lengths": {"scalar": 14}, "maximum_input_ancestry_depth": 15, "composition_layers": 1, "maximum_effective_ancestry_depth": 16}, "serial_native_edges": 1, "maximum_effective_ancestry_depth": 17}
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


def resource_limits(phase):
    global DEADLINE
    wall_seconds = LIMITS["intake_wall_seconds"] if phase == "intake" else LIMITS["wall_seconds"]
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_AS, (LIMITS["address_space_bytes"],) * 2)
    resource.setrlimit(resource.RLIMIT_CPU, (LIMITS["cpu_seconds"],) * 2)
    DEADLINE = time.monotonic() + wall_seconds
    def timeout(signum, frame):
        signal.setitimer(signal.ITIMER_REAL, 0)
        raise TimeoutError("Metadata phase wall limit")
    signal.signal(signal.SIGALRM, timeout)
    signal.signal(signal.SIGTERM, timeout)
    signal.signal(signal.SIGINT, timeout)
    signal.setitimer(signal.ITIMER_REAL, wall_seconds)


def command(c, label, argv, cwd, timeout=180):
    need(re.fullmatch(r"[a-z][a-z0-9_-]{0,79}", label), "Invalid command label")
    prefix = c["evidence"] / (c["phase"] + "-" + label)
    started = time.monotonic()
    record = {"argv": [str(x) for x in argv], "cwd": str(cwd), "status": "STARTED"}
    write_json(prefix.with_suffix(".started.json"), record)
    child = None
    usage_before = resource.getrusage(resource.RUSAGE_CHILDREN)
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
        usage_after = resource.getrusage(resource.RUSAGE_CHILDREN)
        record["child_cpu_user_seconds"] = usage_after.ru_utime - usage_before.ru_utime
        record["child_cpu_system_seconds"] = usage_after.ru_stime - usage_before.ru_stime
        record["children_maxrss_platform_units_before"] = usage_before.ru_maxrss
        record["children_maxrss_platform_units_after"] = usage_after.ru_maxrss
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
        need(repo == controls / "e8-carry08-after-tail623-intake01-source", "Unexpected nested source checkout")
    pp = Path(a.plan).absolute()
    need(pp.is_relative_to(controls), "Plan must be inside controls checkout")
    need(sha(regular(controls, pp.relative_to(controls).as_posix())) == digest(a.plan_sha256),
         "Wrapper plan mismatch")
    p = read_json(pp)
    need(set(p) == PLAN_KEYS and p["schema"] == SCHEMA and p["binding_status"] == "FROZEN_READY",
         "Unexpected plan schema or state")
    for key, value in (("repository", REPO), ("branch", BRANCH), ("workflow_path", WORKFLOW),
            ("helpers", HELPERS), ("source", SOURCE_BINDING),
            ("original_intake", ORIGINAL_INTAKE), ("accepted_parent", PARENT), ("approvals", APPROVALS), ("limits", LIMITS)):
        need(p[key] == value, "Fixed original binding mismatch: " + key)
    need(p["runner"]["path"] == CONTROL_PREFIX + "/hosted_prefix_intake.py",
         "Runner publication path changed")
    need(pinned(controls, p["runner"]) == Path(__file__).resolve(), "Runner identity mismatch")
    for binding in HELPERS.values():
        pinned(controls, binding)
    result_contract(controls, p)
    carry_approval = read_json(pinned(controls, APPROVALS["carry"]))
    tail_approval = read_json(pinned(controls, APPROVALS["tail"]))
    profile_review = read_json(pinned(controls, APPROVALS["profile_source"]))
    need(carry_approval["schema"] == "p196.e8-carry08-root-passed-prefix-admission.v1" and
         carry_approval["status"] == "ACCEPTED_EXACT_ONE_MODULE_SIX_ENDPOINT_PREFIX" and
         carry_approval["check_count"] == len(carry_approval["checks"]) == 30 and
         all(item["result"] == "PASS" for item in carry_approval["checks"]) and
         carry_approval["accepted_module"] == ACCEPTED_TARGET_ORDER[0] and
         len(carry_approval["public_statements"]) == len(carry_approval["endpoint_axioms"]) == 6 and
         carry_approval["source_plan"]["sha256"] == SOURCE_PLAN_SHA and
         carry_approval["master"]["sha256"] == EXPECTED_RESULT["execution_sha256"] and
         carry_approval["input_contract"] == PARENT and
         carry_approval["accepted_input_map"]["sha256"] == PARENT["modules_sha256"] and
         carry_approval["accepted_source"]["sha256"] == "035f9cb52e701d01a47256ad7b77e82ab93c2a36dbe30ca771cf43bddc8432d8" and
         carry_approval["accepted_object"]["sha256"] == "034160461387a2c1f80057b9f20660889a85e5f5d2e5cb88c8c2acfbd9d6f48a" and
         carry_approval["target_receipt"]["sha256"] == "3510c21a9ca9640e4abbed9eac93907e20ef2a1fdf6ca229254225851c209ca5" and
         carry_approval["failed_successor"]["module"] == TARGET_ORDER[1] and
         carry_approval["failed_successor"]["status"] == "UNVERIFIED_STRICT_COMPILE_EXIT_MINUS9" and
         carry_approval["failed_successor"]["receipt"]["sha256"] == "9e9161c5d61d32f914e95be69aab75f88ef468f97eb4f20f2b5655fa324364ac",
         "Exact accepted Carry prefix approval changed")
    need(tail_approval["schema"] == "e8-tail623-actual-original-input-root-admission-v1" and
         tail_approval["status"] == "ACCEPTED_DISTINCT_TAIL623_ORIGINAL622_PLUS_PREVIOUSLY_ACCEPTED_TAIL" and
         tail_approval["actual_input"]["pairs"] == PARENT["pairs"] == 623 and
         tail_approval["actual_input"]["map"]["sha256"] == PARENT["modules_sha256"] and
         tail_approval["actual_input"]["intake"]["sha256"] == PARENT["intake_receipt_sha256"] and
         tail_approval["actual_input"]["source_plan"]["sha256"] == PARENT["source_plan_sha256"] and
         tail_approval["original_input"]["pairs"] == 622 and
         tail_approval["original_input"]["all_complete_records_unchanged"] is True and
         tail_approval["sole_added_module"]["module"] == "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction",
         "Exact distinct Tail623 parent approval changed")
    need(profile_review["schema"] == "e8-carry-tail624-profile-independent-source-review-v1" and
         profile_review["status"] == "PASS_EXACT_PROFILE_SOURCE_API_TREE_AND_COMPLETE_CUSTODY_ONLY_UNINVOKED" and
         profile_review["source"] == {"git_blob": "c6b42d5dfd25c7e5918db7cbe5920ff422b264eb", "sha256": "e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858", "bytes": 90387} and
         profile_review["source_packet"] == {"git_blob": "3e0fb5cea48249bab37c4b5e0f43d468d064e508", "sha256": "0500c430cff0032856ee165e0df81eb1747060ec9666d53beb46f73069628528", "bytes": 10192} and
         profile_review["result_plan"] == {"git_blob": "6d98dd6fbbe6418815f3b98af53808ae5a61f55a", "sha256": "17a50f90bc7066398aee6a5919c0117e07ce1c0e48a2d14861b59791ae6d9bff", "bytes": 3687} and
         profile_review["output_transport"] == {"git_blob": "7616c6ee75a99366641e653bddb7cc6bd848b454", "sha256": "484b6de37b1d756ff3831d89fb3bf15a6f3a7d4049209feaf9ac430e5f1546e2", "bytes": 15491} and
         profile_review["check_count"] == 449 and profile_review["all_checks_pass"] is True and
         profile_review["blockers"] == profile_review["source_changes_requested"] == [] and
         profile_review["metadata_program_executed"] is False and
         profile_review["actual_Carry_on_Tail624"] is None,
         "Exact current Tail623 profile source review changed")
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
        for name in ("inputs", "accepted623", "prefix_intake", "packed"):
            need(not os.path.lexists(root / name), "Preserve previous phase output")
        (root / "inputs").mkdir()
        write_json(evidence / "RUNNER_CONTEXT.json", identity)
    else:
        need(read_json(regular(root, "evidence/RUNNER_CONTEXT.json")) == identity,
             "Missing or different original runner context")
    return {"controls": controls, "source_repo": repo, "root": root,
            "evidence": evidence, "context": identity, "plan": p, "phase": a.phase}


def result_contract(controls, plan):
    """Validate required actual metadata; an unresolved template is never invocable."""
    need(set(plan["artifacts"]) == {"base", "delta", "original_result"}, "Artifact keys changed")
    for key in ("base", "delta"):
        need(plan["artifacts"][key] == ARTIFACTS[key], "Exact Tail623 transport changed")
    result = plan["artifacts"]["original_result"]
    need(result == RESULT_ARTIFACT, "Saved original result artifact schema or identities changed")
    pinned(controls, result["outer_manifest"])
    pinned(controls, result["directory"])
    archive = result["archive"]
    need(set(archive) == {"bytes", "sha256"} and type(archive["bytes"]) is int and
         0 < archive["bytes"] <= 2 * 1024**3, "Unbound or oversized original result")
    digest(archive["sha256"])
    need(result["file"] == ORIGINAL_RESULT_FILE and
         archive == {k: ORIGINAL_RESULT_FILE[k] for k in ("bytes", "sha256")},
         "Original published result identity changed")
    digest(result["file"]["git_blob"], 40)
    pinned(controls, {k: result["file"][k] for k in ("path", "sha256", "bytes")})
    intake = plan["result_intake"]
    need(set(intake) == set(RESULT_CONTROL) | {"plan"} and
         all(intake[k] == v for k, v in RESULT_CONTROL.items()), "Result validator changed")
    need(intake["plan"]["path"] == RESULT_PREFIX + "/source_pins.json", "Result intake plan path changed")
    pinned(controls, intake["plan"])
    expected = plan["expected_result"]
    need(set(expected) == EXPECTED_RESULT_KEYS and expected == EXPECTED_RESULT,
         "Result expectation schema or fixed bindings changed")
    n = expected["accepted_target_count"]
    need(type(n) is int and n == len(ACCEPTED_TARGET_ORDER) == 1 and
         TARGET_COUNTS["modules"] == 2 and expected["accepted_endpoint_count"] == 6,
         "Exact one-target Carry prefix from the original two-target batch is required")
    need(type(expected["pairs"]) is int and expected["pairs"] == PARENT["pairs"] + n and
         type(expected["reused_existing_pair_count"]) is int and
         expected["reused_existing_pair_count"] == PARENT["pairs"], "Prefix arithmetic changed")
    need(expected["parent_master_status"] == "failed", "Original failed master with accepted Carry prefix is required")
    for key in ("execution_sha256", "gate_manifest_sha256", "native_context_sha256"):
        digest(expected[key])
    need(expected["native_run_id"] == "e8-native-fixed-tail623-carry08sixth01-52122351257",
         "Original observed Carry08 run identity changed")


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
    need(old["runner_sha256"] == NATIVE_GATE and old["intake_sha256"] == PARENT_INTAKE and
         old["utility_sha256"] == UTILITY and old["native_input"] == PARENT and
         old["target_order"] == TARGET_ORDER and old["target_counts"] == TARGET_COUNTS and
         old["required_result_intake"] == {"path": RESULT_INTAKE_PATH, "sha256": RESULT_INTAKE, "bytes": 78898},
         "Original Carry08 batch control/input/profile mismatch")


def intake_plan(c):
    path = pinned(c["controls"], c["plan"]["result_intake"]["plan"])
    plan = read_json(path)
    need(set(plan) == set(RESULT_PLAN_CONTROL) | {"status", "transport_artifact"},
         "Result intake plan keys changed")
    need(all(plan[k] == value for k, value in RESULT_PLAN_CONTROL.items()),
         "Fixed after622 result intake controls/runtime/limits changed")
    need(plan["status"] == "ORIGINAL_CARRY08_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN",
         "Result intake plan is not the declared actual-evidence plan")
    need(plan["intake_path"] == RESULT_INTAKE_PATH and
         plan["intake_sha256"] == CURRENT_RESULT_INTAKE,
         "Current controller self identity mismatch")
    current = c["plan"]["result_intake"]
    need(current["controller_path"] == CURRENT_RESULT_INTAKE_PATH and
         current["controller_sha256"] == CURRENT_RESULT_INTAKE,
         "Current metadata controller is not separately pinned")
    pinned(c["controls"], {"path": current["controller_path"],
        "sha256": current["controller_sha256"], "bytes": current["controller_bytes"]})
    need(sha(regular(c["source_repo"], RESULT_INTAKE_PATH)) == RESULT_INTAKE,
         "Original proof-required result intake changed")
    for path_key, hash_key, wanted in (("utility_path", "utility_sha256", UTILITY),
            ("legacy_intake_path", "legacy_intake_sha256", LEGACY)):
        need(plan[hash_key] == wanted and sha(regular(c["source_repo"], plan[path_key])) == wanted,
             "Original intake control mismatch")
    artifact = plan["transport_artifact"]
    archive = c["plan"]["artifacts"]["original_result"]["archive"]
    expected = c["plan"]["expected_result"]
    for key, value in (("bytes", archive["bytes"]), ("sha256", archive["sha256"]),
            ("source_commit", SOURCE), ("source_tree", SOURCE_TREE), ("source_plan_sha256", SOURCE_PLAN_SHA),
            ("baseline_pair_count", PARENT["pairs"]),
            ("baseline_source_plan_sha256", PARENT["source_plan_sha256"]),
            ("baseline_intake_receipt_sha256", PARENT["intake_receipt_sha256"]),
            ("baseline_modules_sha256", PARENT["modules_sha256"]), ("baseline_intake_prefix", None),
            ("execution_sha256", expected["execution_sha256"]),
            ("gate_manifest_sha256", expected["gate_manifest_sha256"]),
            ("native_context_sha256", expected["native_context_sha256"]),
            ("native_run_id", expected["native_run_id"]), ("accepted_pair_count", expected["pairs"]),
            ("master_status", expected["parent_master_status"]), ("execution_mode", "native"),
            ("gate_prefix", "gate"), ("gate_manifest", "gate/artifact_files.json")):
        need(artifact[key] == value, "Original result transport mismatch: " + key)
    n = expected["accepted_target_count"]
    need(len(artifact["accepted_target_order"]) == len(set(artifact["accepted_target_order"])) == n,
         "Original complete prefix cardinality mismatch")
    proof = read_json(c["source_repo"] / SOURCE_PLAN_PATH)
    need(artifact["accepted_target_order"] == proof["target_order"][:n] == ACCEPTED_TARGET_ORDER,
         "Original passed Carry prefix changed")
    need(set(artifact["accepted_targets"]) == set(artifact["accepted_target_order"]),
         "Accepted target metadata differs from original prefix")
    for name in artifact["accepted_target_order"]:
        item = artifact["accepted_targets"][name]
        need(set(item) == {"source_sha256", "object_sha256", "receipt_sha256"} and
             item["source_sha256"] == proof["modules"][name]["sha256"], "Original target source mismatch")
        digest(item["object_sha256"]); digest(item["receipt_sha256"])
    return path, plan


def base_arguments(c):
    return ["--base-archive", str(c["root"] / "inputs/base243.zip"),
        "--base-archive-bytes", str(BASE_ZIP["bytes"]), "--base-archive-sha256", BASE_ZIP["sha256"],
        "--base-manifest-sha256", BASE_MANIFEST,
        "--base-helper", str(pinned(c["controls"], HELPERS["base_content"])),
        "--base-helper-sha256", BASE_HELPER]


def original_recovered(c, accepted):
    path = pinned(c["controls"], ORIGINAL_INTAKE["plan"])
    plan = read_json(path)
    need(plan["intake_sha256"] == PARENT_INTAKE and
         plan["intake_path"] == PARENT_INTAKE_PATH,
         "Exact Tail623 parent validator changed")
    need(sha(regular(accepted, "source_pins.json")) == PARENT["source_plan_sha256"] and
         read_json(accepted / "source_pins.json") == plan, "Exact Tail623 source plan changed")
    helper_path = regular(c["source_repo"], plan["intake_path"])
    need(sha(helper_path) == PARENT_INTAKE, "Exact Tail623 source mismatch")
    spec = importlib.util.spec_from_file_location("unchanged_original_tail623", helper_path)
    helper = importlib.util.module_from_spec(spec)
    cwd = Path.cwd()
    write_json(c["evidence"] / "ORIGINAL_RECOVERED_STARTED.json",
        {"controller_sha256": PARENT_INTAKE, "input": str(accepted), "context": c["context"]})
    try:
        os.chdir(c["source_repo"])
        with (c["evidence"] / "original-recovered.stdout.log").open("x") as out, \
             (c["evidence"] / "original-recovered.stderr.log").open("x") as err, \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            spec.loader.exec_module(helper)
            old_plan = helper.read_json(accepted / "source_pins.json")
            utility = helper.utility(c["source_repo"], old_plan)
            actual = helper.recovered(accepted, old_plan, utility)
        need(len(actual["modules"]) == PARENT["pairs"] and sha(actual["receipt_path"]) == PARENT["intake_receipt_sha256"],
             "Exact Tail623 parent validation mismatch")
        need(actual["forest_ancestry"] == actual["receipt"]["ancestry"] == PARENT_ANCESTRY and
             actual["forest_ancestry"]["serial_native_edges"] == 1 and
             actual["forest_ancestry"]["maximum_effective_ancestry_depth"] == 17 and
             "chain_length" not in actual["receipt"], "Exact Tail623 inherited forest changed")
        write_json(c["evidence"] / "ORIGINAL_RECOVERED.json",
            {"status": "PASS", "controller_sha256": PARENT_INTAKE, "accepted_parent": PARENT,
             "input": str(accepted), "context": c["context"], "proof_actions": 0})
    finally:
        os.chdir(cwd)


def restore(c):
    first_attempt(c)
    base = ARTIFACTS["base"]
    command(c, "base-parts", [sys.executable, str(pinned(c["controls"], HELPERS["base_parts"])),
        "--manifest", str(pinned(c["controls"], base["parts_manifest"])),
        "--manifest-sha256", base["parts_manifest"]["sha256"],
        "--output", str(c["root"] / "inputs/base243.zip"),
        "--receipt", str(c["evidence"] / "base-parts.json")], c["controls"], 90)
    exact_archive(c["root"] / "inputs/base243.zip", base["archive"])
    item = ARTIFACTS["delta"]
    delta = c["controls"] / DELTA_ARCHIVE_PATH
    need(not os.path.lexists(delta), "Preserve previous Tail623 reconstruction")
    command(c, "delta-parts", [sys.executable, str(pinned(c["controls"], HELPERS["delta_parts"])),
        "--repository-root", str(c["controls"]),
        "--manifest", str(pinned(c["controls"], item["parts_manifest"])),
        "--manifest-sha256", item["parts_manifest"]["sha256"],
        "--output", str(delta),
        "--receipt", str(c["evidence"] / "delta-parts.json")], c["controls"], 90)
    delta = regular(c["controls"], DELTA_ARCHIVE_PATH)
    exact_archive(delta, item["archive"])
    exact_native_bundle(c)
    intake_plan(c)
    command(c, "restore623", [sys.executable, str(pinned(c["controls"], HELPERS["delta_content"])),
        "restore", *base_arguments(c), "--delta-archive", str(delta),
        "--delta-archive-bytes", str(DELTA_ZIP["bytes"]), "--delta-archive-sha256", DELTA_ZIP["sha256"],
        "--delta-manifest-sha256", DELTA_MANIFEST, "--accepted-pairs", str(PARENT["pairs"]),
        "--source-plan-sha256", PARENT["source_plan_sha256"],
        "--intake-receipt-sha256", PARENT["intake_receipt_sha256"],
        "--modules-sha256", PARENT["modules_sha256"], "--output", str(c["root"] / "accepted623")],
        c["controls"], LIMITS["wall_seconds"])
    rec = read_json(c["root"] / "accepted623/RESTORATION_ACTION.json")
    need(rec["status"] == "EXACT_DELTA_CONTENT_TRANSPORT_RESTORE_PASS" and
         rec["accepted_input"] == PARENT and rec["producer_sha256"] == INPUT_TRANSPORT, "Original delta restore failed")
    original_recovered(c, c["root"] / "accepted623/intake")
    check_source(c, "restored-final")
    return {"status": "EXACT_SOURCE_AND_TAIL623_RESTORED", "accepted_parent": PARENT,
            "original_tail623_recovered_invoked": True, "original_receipts_rewritten": False}


def result_archive(c):
    """Read the fixed original published ZIP; no slicing, copying or recompression."""
    item = c["plan"]["artifacts"]["original_result"]
    binding = item["file"]
    result_zip = item["archive"]
    need(binding == ORIGINAL_RESULT_FILE and
         result_zip == {k: binding[k] for k in ("bytes", "sha256")},
         "Original published archive binding changed")
    path = regular(c["controls"], binding["path"])
    before = path.stat()
    need(before.st_size == binding["bytes"], "Original archive size mismatch")
    write_json(c["evidence"] / "DIRECT_ORIGINAL_RESULT_STARTED.json",
        {"original_file": binding, "original_archive": result_zip,
         "source": str(path), "recompression": False, "new_parts_created": False})
    whole = hashlib.sha256()
    git_blob = hashlib.sha1(("blob " + str(binding["bytes"]) + "\0").encode())
    count = 0
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(MIB), b""):
            count += len(block)
            need(count <= binding["bytes"], "Original archive overrun")
            whole.update(block); git_blob.update(block)
    after = path.stat()
    need((before.st_dev, before.st_ino, before.st_mode, before.st_size,
          before.st_mtime_ns, before.st_ctime_ns) ==
         (after.st_dev, after.st_ino, after.st_mode, after.st_size,
          after.st_mtime_ns, after.st_ctime_ns), "Original archive changed while reading")
    need(count == binding["bytes"] and whole.hexdigest() == binding["sha256"] and
         git_blob.hexdigest() == binding["git_blob"], "Original published archive bytes differ")
    exact_archive(path, result_zip)
    write_json(c["evidence"] / "DIRECT_ORIGINAL_RESULT_VERIFIED.json",
        {"status": "EXACT_ORIGINAL_PUBLISHED_RESULT_VERIFIED", "original_file": binding,
         "original_archive": result_zip, "recompression": False, "new_parts_created": False,
         "copied_or_rewritten": False})
    return path


def actual_intake(c):
    out = c["root"] / "prefix_intake"
    expected = c["plan"]["expected_result"]
    intake_sha = c["plan"]["result_intake"]["plan"]["sha256"]
    rec = read_json(out / "intake_receipt.json")
    modules = read_json(out / "modules.json")
    path, plan = intake_plan(c)
    need(rec["status"] == INTAKE_STATUS and rec["pairs"] == expected["pairs"] and len(modules) == expected["pairs"],
         "Original intake has not accepted the expected successor")
    need(rec["accepted_target_count"] == expected["accepted_target_count"] and
         rec["reused_existing_pair_count"] == PARENT["pairs"] and
         rec["parent_master_status"] == expected["parent_master_status"] and rec["new_mathematical_results_in_this_intake"] == 0,
         "Original accepted Carry prefix scope changed")
    need(rec["compilers_invoked"] == rec["checkers_invoked"] == rec["graph_queries_invoked"] == 0,
         "Unexpected proof/query activity")
    need(rec["source_plan_sha256"] == sha(out / "source_pins.json") == intake_sha and
         rec["modules_sha256"] == sha(out / "modules.json") and
         rec["parent_intake_receipt_sha256"] == PARENT["intake_receipt_sha256"],
         "Actual intake metadata binding mismatch")
    old_modules = read_json(c["root"] / "accepted623/intake/modules.json")
    names = set(plan["transport_artifact"]["accepted_target_order"])
    need(set(modules) == set(old_modules) | names and not set(old_modules) & names,
         "Successor membership differs from complete original prefix")
    need(all(modules[name] == item for name, item in old_modules.items()),
         "Complete accepted Tail623 records changed")
    parent_receipt = read_json(c["root"] / "accepted623/intake/intake_receipt.json")
    ancestry = rec["ancestry"]
    need(rec["schema"] == "e8-native-after-scalar-moving622-receipt-v1" and
         "chain_length" not in rec and ancestry["kind"] == "NATIVE_CONTINUATION_OF_FIXED_SCALAR_MOVING622_FOREST" and
         parent_receipt["ancestry"] == PARENT_ANCESTRY and
         ancestry["forest"] == parent_receipt["ancestry"]["forest"] and
         ancestry["serial_native_edges"] == 2 and ancestry["maximum_effective_ancestry_depth"] == 18,
         "Actual prefix forest ancestry changed")
    need(ancestry["root_input"] == parent_receipt["ancestry"]["root_input"],
         "Original fixed622 root identity changed")
    need(rec["unaccepted_objects_preserved_but_excluded"] == expected["unaccepted_objects"] == {} and
         expected["excluded_target_order"] == TARGET_ORDER[1:] and
         all(name not in modules for name in expected["excluded_target_order"]),
         "Failed Sixth exclusion changed")
    carry = modules[ACCEPTED_TARGET_ORDER[0]]
    accepted = plan["transport_artifact"]["accepted_targets"][ACCEPTED_TARGET_ORDER[0]]
    need(carry["source_sha256"] == accepted["source_sha256"] and
         carry["object_sha256"] == accepted["object_sha256"] and len(carry["endpoints"]) == 6 and
         carry["provenance"]["kind"] == "INDIVIDUAL_PASSED_TARGET_FROM_PINNED_NATIVE_BATCH" and
         carry["provenance"]["target_receipt_sha256"] == accepted["receipt_sha256"],
         "Accepted Carry source/object/prefix provenance changed")
    failed = regular(out, "proof_basis/target-1.json")
    need(sha(failed) == "9e9161c5d61d32f914e95be69aab75f88ef468f97eb4f20f2b5655fa324364ac" and
         read_json(failed)["status"] == "failed", "Original failed Sixth evidence changed")
    return {"pairs": expected["pairs"], "source_plan_sha256": intake_sha,
            "intake_receipt_sha256": sha(out / "intake_receipt.json"),
            "modules_sha256": sha(out / "modules.json")}


def intake(c):
    prior_phase(c, "restore", "EXACT_SOURCE_AND_TAIL623_RESTORED")
    check_source(c, "intake-source")
    archive = result_archive(c)
    path, plan = intake_plan(c)
    out = c["root"] / "prefix_intake"
    need(not os.path.lexists(out), "Preserve previous intake attempt")
    command(c, "fixed-after622", [sys.executable, str(regular(c["controls"], c["plan"]["result_intake"]["controller_path"])),
        "--artifact", str(archive), "--pins", str(path), "--pins-sha256", c["plan"]["result_intake"]["plan"]["sha256"],
        "--parent-intake", str(c["root"] / "accepted623/intake"), "--out", str(out)],
        c["source_repo"], LIMITS["intake_wall_seconds"])
    bindings = actual_intake(c)
    exact_archive(archive, c["plan"]["artifacts"]["original_result"]["archive"])
    check_source(c, "intake-final")
    write_json(c["evidence"] / "ACTUAL_INTAKE_BINDINGS.json", bindings)
    return {"status": "ORIGINAL_AFTER_TAIL623_CARRY08_PREFIX_INTAKE_PASS", "actual_intake": bindings,
            "accepted_target_count": c["plan"]["expected_result"]["accepted_target_count"],
            "original_master_status": c["plan"]["expected_result"]["parent_master_status"],
            "new_mathematical_results_in_this_intake": 0}


def pack(c):
    prior = prior_phase(c, "intake", "ORIGINAL_AFTER_TAIL623_CARRY08_PREFIX_INTAKE_PASS")
    check_source(c, "pack-source")
    bindings = actual_intake(c)
    need(bindings == prior["actual_intake"] == read_json(c["evidence"] / "ACTUAL_INTAKE_BINDINGS.json"),
         "Actual successful intake changed before packing")
    out = c["root"] / "packed"
    need(not os.path.lexists(out), "Preserve previous transport attempt")
    command(c, "fixed-after622-transport", [sys.executable, str(pinned(c["controls"], HELPERS["result_content"])),
        "pack", *base_arguments(c), "--input", str(c["root"] / "prefix_intake"),
        "--accepted-pairs", str(bindings["pairs"]), "--source-plan-sha256", bindings["source_plan_sha256"],
        "--intake-receipt-sha256", bindings["intake_receipt_sha256"],
        "--modules-sha256", bindings["modules_sha256"], "--output", str(out)],
        c["controls"], LIMITS["wall_seconds"])
    rec = read_json(out / "PACK_RECEIPT.json")
    need(rec["status"] == "EXACT_DELTA_CONTENT_TRANSPORT_PACK_PASS" and
         rec["accepted_input"] == bindings and rec["producer_sha256"] == OUTPUT_TRANSPORT,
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
        "original_master_status": c["plan"]["expected_result"]["parent_master_status"], "compiler_invocations": 0,
        "checker_invocations": 0, "query_invocations": 0}
    write_json(c["evidence"] / "SUCCESSOR_TRANSPORT_BINDINGS.json", record)
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("restore", "intake", "pack"))
    for name in ("controls", "plan", "plan-sha256", "root", "source-repo"):
        parser.add_argument("--" + name, required=True)
    args = parser.parse_args()
    resource_limits(args.phase)
    c = common(args)
    receipt = c["evidence"] / (args.phase + ".json")
    need(not os.path.lexists(receipt), "Preserve previous phase result")
    rec = {"status": "STARTED", "phase": args.phase, "context": c["context"], "limits": LIMITS,
           "effective_wall_seconds": LIMITS["intake_wall_seconds"] if args.phase == "intake" else LIMITS["wall_seconds"],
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




