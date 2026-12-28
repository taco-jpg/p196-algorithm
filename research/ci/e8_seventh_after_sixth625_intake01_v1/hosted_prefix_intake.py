#!/usr/bin/env python3
"""Metadata-only accepted Seventh continuation over exact Sixth625. No proof is invoked."""
from pathlib import Path, PurePosixPath
import argparse, contextlib, hashlib, importlib.util, json, os, re, resource
import shutil, signal, stat, subprocess, sys, time, urllib.parse, urllib.request
sys.dont_write_bytecode = True

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-seventh-after-sixth625-intake01"
WORKFLOW = ".github/workflows/research-e8-seventh-after-sixth625-intake01.yml"
SCHEMA = "e8-seventh-after-sixth625-original-results-intake-plan-v1"
BASE = "d788998ed6ac44d7ec5c3549ab48990e47ec417d"
BASE_TREE = "920207a90fd9c0209ec66ab9059bd149e27a532f"
SOURCE = "de1391886bf230a8d0f1cf59d439755e302df703"
SOURCE_TREE = "b69ca6c417ffdf37b42a642a1d393681e42d5b4e"
SOURCE_PLAN_PATH = "research/ci/e8_prefix_certificate_recovery/phase_nine_seventh_carry62502_source_pins.json"
SOURCE_PLAN_SHA = "5aa968087de74782095725031b8d78a993ff002fa50a808f2053e1ba02ea0652"
SOURCE_PLAN_BYTES = 296709
BUNDLE_SHA = "b8caae1544b63dba84d62d5f960e65ae6370016248984eb9b0b5b884b80b2021"
BUNDLE_BYTES = 5387490
B00 = "b00ded0f016cd8bf14b60db3b61597580caf707e00c4d7cff387ed5b037edd4d"
NATIVE_GATE = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
PARENT_INTAKE = "20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8"
PARENT_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py"
INPUT_TRANSPORT = "4dd778f369da4ca5c49975297f6c6430e3e0df6695bdb94ef7f5c187bd00f0d3"
RESULT_INTAKE = "20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8"
RESULT_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py"
CURRENT_RESULT_INTAKE = "20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8"
CURRENT_RESULT_INTAKE_PATH = "research/ci/e8_seventh_after_sixth625_intake01_v1/intake_after_scalar_moving622_reuse.py"
OUTPUT_TRANSPORT = "4dd778f369da4ca5c49975297f6c6430e3e0df6695bdb94ef7f5c187bd00f0d3"
UTILITY = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
LEGACY = "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"
DD5 = "dd5e2dd17d8c143638f5835a2f5cf7b3b495991baa64918123296fd43cac3e03"
BASE_HELPER = "fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8"
INTAKE_STATUS = "EXACT_AFTER_FIXED_SCALAR_MOVING622_NATIVE_RESULTS_RESTORED_NO_PROOF_EXECUTION"
CONTROL_PREFIX = "research/ci/e8_seventh_after_sixth625_intake01_v1"
RESULT_PREFIX = CONTROL_PREFIX + "/actual_result"
ORIGINAL_RESULT_FILE = {"path": "reports/research/EightPhaseNineSeventhCarry625Native02/52311659576/original_output/result_packet/native_result.zip", "sha256": "1f7508795964a98646cd656a30a5f897003b772a3eafbc28df94b5e8c662af55", "bytes": 26070502, "git_blob": "2dcd378d5566e66864063ac6360e7eb5e98bb411"}
MIB = 1048576
LIMITS = {"address_space_bytes": 8589934592, "cpu_affinity_count": 1, "cpu_seconds": 1200, "wall_seconds": 1260, "intake_wall_seconds": 3600}
PARENT = {"pairs": 625, "source_plan_sha256": "e25390cad5ff47af8b103e1b6cec7c4fe2ba94a7d286b717cbb79bb64e910bdc", "intake_receipt_sha256": "288f8466f079aab4f812508a0804dec2bfac6c77c40d80a699c38e7ebfc769ff", "modules_sha256": "82a575fce824a7e407d4755fc7e6094c60a23025587d47bbabc252ee80e86d6f"}
BASE_ZIP = {"bytes": 50903004, "sha256": "d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3"}
DELTA_ZIP = {"bytes": 321264118, "sha256": "f3833564f20da250981d7ee72fa8eb2c1c734a1f6f8e1b2967e29e4ac031c2f0"}
DELTA_ARCHIVE_PATH = "reports/research/EightSixthAfterCarry624Intake02/52231329807/original_output/packed/intake_delta_content.zip"
BASE_MANIFEST = "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2"
DELTA_MANIFEST = "943850c3becc87562f022b3635ee88023031cad93f9abfc3fefa3ba2c3784955"
HELPERS = {"base_content": {"bytes": 9720, "path": "research/ci/e8_hosted_native6_wrapper_v1/intake_content_transport_v2.py", "sha256": "fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8"}, "base_parts": {"bytes": 3696, "path": "research/ci/e8_hosted_native6_wrapper_v1/reassemble_intake_parts.py", "sha256": "c8b2331194550028fe042aa974f96f8a85f942d1526bacd0eb488fd678682218"}, "delta_content": {"path": "research/ci/e8_seventh_after_sixth625_intake01_v1/restore_sixth625.py", "sha256": "4dd778f369da4ca5c49975297f6c6430e3e0df6695bdb94ef7f5c187bd00f0d3", "bytes": 15491}, "delta_parts": {"path": "research/ci/e8_seventh_after_sixth625_intake01_v1/reassemble_sixth625.py", "sha256": "da3ca87265c0286f045c6118747c4935d3fa8938d8cbf0200b766fb76a722639", "bytes": 6108}, "result_content": {"path": "research/ci/e8_seventh_after_sixth625_intake01_v1/intake_delta_content_transport_after622_v1.py", "sha256": "4dd778f369da4ca5c49975297f6c6430e3e0df6695bdb94ef7f5c187bd00f0d3", "bytes": 15491}, "result_parts": {"path": "research/ci/e8_seventh_after_sixth625_intake01_v1/reassemble_seventh_original.py", "sha256": "b1b9df2805c7cff6940805a687adc9bbdf410456e42400f89f92bd4849001ef4", "bytes": 10345}, "historical_result_intake": {"path": "research/ci/e8_seventh_after_sixth625_intake01_v1/intake_after_scalar_moving622_c458_history.py", "sha256": "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26", "bytes": 78898}, "historical_parent_reuse_intake": {"path": "research/ci/e8_seventh_after_sixth625_intake01_v1/intake_after_scalar_moving622_c6b42d5_history.py", "sha256": "e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858", "bytes": 90387}}
ARTIFACTS = {"base": {"archive": {"bytes": 50903004, "sha256": "d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3"}, "manifest_sha256": "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2", "parts_manifest": {"bytes": 2393, "path": "research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/PARTS.json", "sha256": "6339a5832ef8eca343800c57ed0ee634876e08ed010c262e3d1f84de7b263a22"}}, "delta": {"archive": {"bytes": 321264118, "sha256": "f3833564f20da250981d7ee72fa8eb2c1c734a1f6f8e1b2967e29e4ac031c2f0"}, "manifest_sha256": "943850c3becc87562f022b3635ee88023031cad93f9abfc3fefa3ba2c3784955", "parts_manifest": {"path": "reports/research/EightSixthAfterCarry624Intake02/52231329807/original_member_parts/18025342376/packed/intake_delta_content.zip/PARTS.json", "sha256": "bf5dbb651927574437b00253804a4ffdc9c347a963736f164adfd9b86574ae97", "bytes": 32955}}}
SOURCE_BINDING = {"base_commit": "d788998ed6ac44d7ec5c3549ab48990e47ec417d", "base_tree": "920207a90fd9c0209ec66ab9059bd149e27a532f", "commit": "de1391886bf230a8d0f1cf59d439755e302df703", "tree": "b69ca6c417ffdf37b42a642a1d393681e42d5b4e", "bundle": {"path": "reports/research/EightPhaseNineSeventhCarry625Native02/52311659576/original_output/result_packet/native_source/native_source.bundle", "sha256": "b8caae1544b63dba84d62d5f960e65ae6370016248984eb9b0b5b884b80b2021", "bytes": 5387490}, "proof_plan_path": "research/ci/e8_prefix_certificate_recovery/phase_nine_seventh_carry62502_source_pins.json", "proof_plan_sha256": "5aa968087de74782095725031b8d78a993ff002fa50a808f2053e1ba02ea0652", "proof_plan_bytes": 296709}
ORIGINAL_INTAKE = {"controller_sha256": "20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8", "legacy_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95", "plan": {"path": "research/ci/e8_seventh_after_sixth625_intake01_v1/actual_parent/source_pins.json", "sha256": "e25390cad5ff47af8b103e1b6cec7c4fe2ba94a7d286b717cbb79bb64e910bdc", "bytes": 3656}, "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"}
RESULT_CONTROL = {"controller_path": "research/ci/e8_seventh_after_sixth625_intake01_v1/intake_after_scalar_moving622_reuse.py", "controller_sha256": "20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8", "controller_bytes": 95776, "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9", "legacy_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"}
RESULT_PLAN_CONTROL = {"schema": "e8-native-passed-prefix-intake-plan-v1", "execution_mode": "native_metadata_intake", "intake_path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py", "intake_sha256": "20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8", "legacy_intake_path": "research/ci/e8_prefix_certificate_recovery/intake127.py", "legacy_intake_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95", "utility_path": "research/ci/d13_spatial4_periodfree/gate.py", "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9", "runtime": {"lean_release": "leanprover/lean4:v4.19.0", "compiler_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023", "checker_sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9", "checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f", "checker_repository": "https://github.com/leanprover/lean4checker"}, "limits": {"cpu_affinity_count": 1, "threads": 1, "address_space_bytes": 8589934592, "proof_action_cpu_seconds": 1200, "proof_action_wall_seconds": 1210, "native_attempt_is_fresh": True}, "storage": {"mode": "FULL_CHAINS_IMMUTABLE_HARDLINK_OR_EXACT_COPY", "maximum_copy_bytes": 25598848712, "minimum_free_after_bytes": 268435456}}
TARGET_COUNTS = {"modules": 1, "restoration_modules": 0, "new_proof_modules": 1, "literal_data_modules": 0, "printed_endpoints": 2, "restored_endpoints": 0, "new_endpoints": 2}
PLAN_KEYS = {"schema", "binding_status", "repository", "branch", "workflow_path", "runner",
    "helpers", "artifacts", "source", "original_intake", "result_intake",
    "accepted_parent", "expected_result", "approvals", "limits"}
EXPECTED_RESULT = {"pairs": 626, "accepted_target_count": 1, "reused_existing_pair_count": 625, "parent_master_status": "passed", "execution_sha256": "963226808ff73950d010f7b2321414f7481aadaefdafaf0f7312b4c2150a982d", "gate_manifest_sha256": "ae73014e2c9057d7dddada3109f135c494d75c0bf8b54ac35c8c2ce27bc854e9", "native_context_sha256": "46c5598acf8e226a0f2482f385613b375dce2008a23968b1cdf09e1c9cbc9901", "native_run_id": "e8-native-fixed-carry625-phase_nine_seventh02-52311659576", "accepted_endpoint_count": 2, "excluded_target_order": [], "unaccepted_objects": {}}
EXPECTED_RESULT_KEYS = set(EXPECTED_RESULT)
RESULT_ARTIFACT = {"archive": {"bytes": 26070502, "sha256": "1f7508795964a98646cd656a30a5f897003b772a3eafbc28df94b5e8c662af55"}, "file": {"path": "reports/research/EightPhaseNineSeventhCarry625Native02/52311659576/original_output/result_packet/native_result.zip", "sha256": "1f7508795964a98646cd656a30a5f897003b772a3eafbc28df94b5e8c662af55", "bytes": 26070502, "git_blob": "2dcd378d5566e66864063ac6360e7eb5e98bb411"}, "outer_manifest": {"path": "reports/research/EightPhaseNineSeventhCarry625Native02/52311659576/original_archives/18059406111/PARTS.json", "sha256": "dedde12155b82197f55586dabef94b29a91f9b5857cc1d66ae02532eedac19dd", "bytes": 9681}, "directory": {"path": "research/ci/e8_seventh_after_sixth625_intake01_v1/ORIGINAL_ARCHIVE_DIRECTORY.json", "sha256": "be02bbf4ce35bf909dad3e7b33e166a9dc675b7900de2893cff16fa645e27cb5", "bytes": 652967}}
APPROVALS = {"seventh": {"path": "research/ci/e8_seventh_after_sixth625_intake01_v1/accepted_seventh_root.json", "sha256": "929d2aee405ccc0c240168207be7db68477b4acf10f4ec5eb3ba05e5f8869266", "bytes": 19898}, "sixth625": {"path": "research/ci/e8_seventh_after_sixth625_intake01_v1/accepted_sixth625_root.json", "sha256": "8ea3826eaf02d705f8e88f9b29e7c35293c7a549404c865291ad3bcafbb3ac06", "bytes": 11741}}
TARGET_ORDER = ["P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile"]
ACCEPTED_TARGET_ORDER = ["P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile"]
PARENT_ANCESTRY = {"kind": "NATIVE_CONTINUATION_OF_FIXED_SCALAR_MOVING622_FOREST", "root_input": {"composition_profile_sha256": "04ce96cb2051d03689327002e08f0d8a4ec06abff50e46ffc80f6f6bfcfb9cfb", "intake_path": "research/ci/e8_prefix_certificate_recovery/intake_scalar_moving_compatible622_v1.py", "intake_receipt_sha256": "ab3298da8211f9d563bfd006e77a0a1861a2bb323e437c41bac04eda1cfd79a3", "intake_sha256": "c01c7b39ebd8a20db380bd589750236aef81a656a17be4a0e674acf6f934c231", "modules_sha256": "5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0", "pairs": 622, "source_plan_sha256": "a63bd69ee52141fa6a506c0d31568ff20b2f517a70774c90a5c05ad9495e34e5"}, "forest": {"kind": "FIXED_COMPATIBLE620_SCALAR618_EVIDENCE_FOREST", "base_forest": {"kind": "FIXED_EVEN_LOCAL_MASS_BOUNDARY_CHARGE_EVIDENCE_FOREST", "base_forest": {"composition_layers": 1, "kind": "FIXED_TWO_SIBLING_NATIVE_EVIDENCE_FOREST", "maximum_effective_ancestry_depth": 14, "maximum_original_chain_length": 13, "original_chain_lengths": {"even": 13, "local": 13}}, "base_effective_ancestry_depth": 14, "original_chain_lengths": {"mass": 14, "boundary": 14, "charge": 14}, "maximum_input_ancestry_depth": 14, "composition_layers": 1, "maximum_effective_ancestry_depth": 15}, "base_effective_ancestry_depth": 15, "original_chain_lengths": {"scalar": 14}, "maximum_input_ancestry_depth": 15, "composition_layers": 1, "maximum_effective_ancestry_depth": 16}, "serial_native_edges": 3, "maximum_effective_ancestry_depth": 19}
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
        need(repo == controls / "e8-seventh-after-sixth625-intake01-source", "Unexpected nested source checkout")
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
    seventh_approval = read_json(pinned(controls, APPROVALS["seventh"]))
    sixth625_approval = read_json(pinned(controls, APPROVALS["sixth625"]))
    approved_targets = read_json(pinned(controls, p["result_intake"]["plan"]))["transport_artifact"]["accepted_targets"]
    need(set(approved_targets) == set(ACCEPTED_TARGET_ORDER) and
         approved_targets[ACCEPTED_TARGET_ORDER[0]] == {
             "source_sha256": seventh_approval["exact_tuple"]["source"]["sha256"],
             "object_sha256": seventh_approval["exact_tuple"]["object"]["sha256"],
             "receipt_sha256": seventh_approval["exact_tuple"]["target"]["sha256"]},
         "Accepted Seventh source/object/receipt differs from original result plan")
    need(seventh_approval["schema"] == "p196.e8.seventh-native02-original-root-proof-acceptance.v1" and
         seventh_approval["status"] == "ACCEPTED_ORIGINAL_STRICT_KERNEL_REPLAY_AND_IMPORTED_AXIOM_AUDIT" and
         seventh_approval["compiled"] is True and
         seventh_approval["new_accepted_modules"] == 1 and
         seventh_approval["new_accepted_endpoints"] == 2 and
         seventh_approval["new_accepted_runtime_maps"] == 0 and
         seventh_approval["exact_tuple"] == {"endpoints": ["NeutralNineCap.EightBulkPhaseNineSeventhProfile.returning_phase_nine_selected_seventh_profile", "NeutralNineCap.EightBulkPhaseNineSeventhProfile.returning_phase_nine_ten_thirteen_seventh_ge_ten"], "master": {"bytes": 1951929, "git_blob": "262fee625f7cde77a0b59483261a74b18d4dd464", "sha256": "963226808ff73950d010f7b2321414f7481aadaefdafaf0f7312b4c2150a982d"}, "module": "P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile", "object": {"bytes": 1145440, "git_blob": "e78e5d2a8fca3c172381b2c650f3fa819adac8a4", "sha256": "90ee55c0b91fd27847a5b17ee70aedc0d22039a520b6e5c98c529a021e279039"}, "source": {"bytes": 16578, "git_blob": "37f2a2803a6e5cb53371ad797a0b5671b7dd89cb", "sha256": "c2d86172c238c72770dfaf05ba969b1730410c9470e1418c8be6b48f0921417e"}, "target": {"bytes": 6388, "git_blob": "2e4c1915937e0c1224724b6f284133341896234e", "sha256": "03651afb58b56048366ebc12d425740360237301bcd6df160ea90803c474495e"}} and
         seventh_approval["accepted_input"]["pairs"] == PARENT["pairs"] and
         seventh_approval["accepted_input"]["required_record_count"] == 105 and
         seventh_approval["accepted_input"]["all_full_records_equal"] is True and
         seventh_approval["accepted_input"]["accepted_inputs_recompiled"] is False and
         seventh_approval["accepted_input"]["accepted_inputs_replayed"] is False and
         seventh_approval["accepted_input"]["map"]["sha256"] == PARENT["modules_sha256"] and
         seventh_approval["accepted_input"]["receipt"]["sha256"] == PARENT["intake_receipt_sha256"] and
         seventh_approval["accepted_input"]["plan"]["sha256"] == PARENT["source_plan_sha256"] and
         seventh_approval["accepted_input"]["admission"] == {"git_blob": "4c4f7cf43b6241a160b932460bf96300f943fcd4", "sha256": "8ea3826eaf02d705f8e88f9b29e7c35293c7a549404c865291ad3bcafbb3ac06", "bytes": 11741} and
         seventh_approval["producer"] == {"attempt": 1, "commit": "6943a54be7ce42ae67cb85a8715a9ad84e04de1d", "conclusion": "success", "job_id": 161783518394, "run_id": 52311659576, "status": "completed"} and
         seventh_approval["official_same_object_replay"] is True and
         seventh_approval["imported_axiom_audit"] is True and
         seventh_approval["imported_full_type_print"] is False and
         seventh_approval["original_proof_receipts"]["strict"] == {"bytes": 1572, "git_blob": "4e69ddcadbc59dfceba31df56a44efe8f59da35a", "sha256": "1436f812a566d741b442f73b532124d9e53e2addc8c15e7ab7837bacaaa33d10"} and
         seventh_approval["original_proof_receipts"]["replay"] == {"bytes": 1185, "git_blob": "1cf9869b0d223b1be3311580ffed876276a594c2", "sha256": "751b96b9b869e87037fd854a3f0018212fd20cec1710c8558e0a67bf1e24a809"} and
         seventh_approval["original_proof_receipts"]["imported_audit"] == {"bytes": 1326, "git_blob": "1aeeea2cbe3f02046eee0e01af450b484771e542", "sha256": "2732039143c98e5284ef0fa8c1fc93653f5a111fc71b38748f9a7e1bf925c0cb"} and
         seventh_approval["original_proof_receipts"]["all_exit_codes_zero"] is True and
         seventh_approval["original_proof_receipts"]["all_wall_timeouts_false"] is True and
         seventh_approval["original_proof_receipts"]["same_object"] is True and
         seventh_approval["original_proof_receipts"]["source_unchanged"] is True and
         seventh_approval["original_proof_receipts"]["axioms"] == {"NeutralNineCap.EightBulkPhaseNineSeventhProfile.returning_phase_nine_selected_seventh_profile": ["propext", "Classical.choice", "Quot.sound"], "NeutralNineCap.EightBulkPhaseNineSeventhProfile.returning_phase_nine_ten_thirteen_seventh_ge_ten": ["propext", "Classical.choice", "Quot.sound"]} and
         seventh_approval["runtime_successor_map"] is None and
         seventh_approval["root_passed"] == len(seventh_approval["root_bindings"]) == 33 and
         all(item["pass"] is True for item in seventh_approval["root_bindings"]),
         "Exact accepted Seventh approval changed")
    need(sixth625_approval["schema"] == "p196.e8.sixth-on-carry625-actual-input-root-admission.v1" and
         sixth625_approval["status"] == "ACCEPTED_EXACT_ACTUAL625_INPUT_EXTENDING_ACTUAL_CARRY624_WITH_PREVIOUSLY_ACCEPTED_SIXTH03" and
         sixth625_approval["verification"]["all_checks_pass"] is True and
         sixth625_approval["actual_input"]["kind"] == "ACTUAL_SIXTH_ON_CARRY625" and
         sixth625_approval["actual_input"]["pairs"] == PARENT["pairs"] and
         sixth625_approval["actual_input"]["map"]["sha256"] == PARENT["modules_sha256"] and
         sixth625_approval["actual_input"]["receipt"]["sha256"] == PARENT["intake_receipt_sha256"] and
         sixth625_approval["actual_input"]["plan"]["sha256"] == PARENT["source_plan_sha256"] and
         sixth625_approval["parent"]["all624_complete_records_unchanged"] is True and
         sixth625_approval["added"]["module"] == "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile" and
         sixth625_approval["added"]["proof_reused_without_recompilation"] is True and
         sixth625_approval["added"]["new_mathematical_credit"] == 0 and
         sixth625_approval["ancestry"]["serial_native_edges"] == 3 and
         sixth625_approval["ancestry"]["maximum_effective_ancestry_depth"] == 19,
         "Exact actual Sixth625 parent approval changed")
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
        for name in ("inputs", "accepted625", "prefix_intake", "packed"):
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
        need(plan["artifacts"][key] == ARTIFACTS[key], "Exact Sixth625 transport changed")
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
         TARGET_COUNTS["modules"] == 1 and expected["accepted_endpoint_count"] == 2,
         "Exact one-target passed Seventh batch is required")
    need(type(expected["pairs"]) is int and expected["pairs"] == PARENT["pairs"] + n and
         type(expected["reused_existing_pair_count"]) is int and
         expected["reused_existing_pair_count"] == PARENT["pairs"], "Prefix arithmetic changed")
    need(expected["parent_master_status"] == "passed", "Original successful Seventh master is required")
    for key in ("execution_sha256", "gate_manifest_sha256", "native_context_sha256"):
        digest(expected[key])
    need(expected["native_run_id"] == "e8-native-fixed-carry625-phase_nine_seventh02-52311659576",
         "Original observed Seventh run identity changed")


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
         old["required_result_intake"] == {"path": RESULT_INTAKE_PATH, "sha256": RESULT_INTAKE, "bytes": 95776},
         "Original Seventh batch control/input/profile mismatch")


def intake_plan(c):
    path = pinned(c["controls"], c["plan"]["result_intake"]["plan"])
    plan = read_json(path)
    need(set(plan) == set(RESULT_PLAN_CONTROL) | {"status", "transport_artifact"},
         "Result intake plan keys changed")
    need(all(plan[k] == value for k, value in RESULT_PLAN_CONTROL.items()),
         "Fixed after622 result intake controls/runtime/limits changed")
    need(plan["status"] == "ORIGINAL_SEVENTH_PASSED_NATIVE_BATCH_INPUT_PLAN",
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
         "Original passed Seventh prefix changed")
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
         "Exact Sixth625 parent validator changed")
    need(sha(regular(accepted, "source_pins.json")) == PARENT["source_plan_sha256"] and
         read_json(accepted / "source_pins.json") == plan, "Exact Sixth625 source plan changed")
    helper_path = regular(c["source_repo"], plan["intake_path"])
    need(sha(helper_path) == PARENT_INTAKE, "Exact Sixth625 source mismatch")
    spec = importlib.util.spec_from_file_location("unchanged_original_sixth625", helper_path)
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
             "Exact Sixth625 parent validation mismatch")
        need(actual["forest_ancestry"] == actual["receipt"]["ancestry"] == PARENT_ANCESTRY and
             actual["forest_ancestry"]["serial_native_edges"] == 3 and
             actual["forest_ancestry"]["maximum_effective_ancestry_depth"] == 19 and
             "chain_length" not in actual["receipt"], "Exact Sixth625 inherited forest changed")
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
    need(not os.path.lexists(delta), "Preserve previous Sixth625 reconstruction")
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
    command(c, "restore625", [sys.executable, str(pinned(c["controls"], HELPERS["delta_content"])),
        "restore", *base_arguments(c), "--delta-archive", str(delta),
        "--delta-archive-bytes", str(DELTA_ZIP["bytes"]), "--delta-archive-sha256", DELTA_ZIP["sha256"],
        "--delta-manifest-sha256", DELTA_MANIFEST, "--accepted-pairs", str(PARENT["pairs"]),
        "--source-plan-sha256", PARENT["source_plan_sha256"],
        "--intake-receipt-sha256", PARENT["intake_receipt_sha256"],
        "--modules-sha256", PARENT["modules_sha256"], "--output", str(c["root"] / "accepted625")],
        c["controls"], LIMITS["wall_seconds"])
    rec = read_json(c["root"] / "accepted625/RESTORATION_ACTION.json")
    need(rec["status"] == "EXACT_DELTA_CONTENT_TRANSPORT_RESTORE_PASS" and
         rec["accepted_input"] == PARENT and rec["producer_sha256"] == INPUT_TRANSPORT, "Original delta restore failed")
    original_recovered(c, c["root"] / "accepted625/intake")
    check_source(c, "restored-final")
    return {"status": "EXACT_SOURCE_AND_SIXTH625_RESTORED", "accepted_parent": PARENT,
            "original_sixth625_recovered_invoked": True, "original_receipts_rewritten": False}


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
         "Original accepted Seventh prefix scope changed")
    need(rec["compilers_invoked"] == rec["checkers_invoked"] == rec["graph_queries_invoked"] == 0,
         "Unexpected proof/query activity")
    need(rec["source_plan_sha256"] == sha(out / "source_pins.json") == intake_sha and
         rec["modules_sha256"] == sha(out / "modules.json") and
         rec["parent_intake_receipt_sha256"] == PARENT["intake_receipt_sha256"],
         "Actual intake metadata binding mismatch")
    old_modules = read_json(c["root"] / "accepted625/intake/modules.json")
    names = set(plan["transport_artifact"]["accepted_target_order"])
    need(set(modules) == set(old_modules) | names and not set(old_modules) & names,
         "Successor membership differs from complete original prefix")
    need(all(modules[name] == item for name, item in old_modules.items()),
         "Complete accepted Sixth625 records changed")
    parent_receipt = read_json(c["root"] / "accepted625/intake/intake_receipt.json")
    ancestry = rec["ancestry"]
    need(rec["schema"] == "e8-native-after-scalar-moving622-receipt-v1" and
         "chain_length" not in rec and ancestry["kind"] == "NATIVE_CONTINUATION_OF_FIXED_SCALAR_MOVING622_FOREST" and
         parent_receipt["ancestry"] == PARENT_ANCESTRY and
         ancestry["forest"] == parent_receipt["ancestry"]["forest"] and
         ancestry["serial_native_edges"] == 4 and ancestry["maximum_effective_ancestry_depth"] == 20,
         "Actual prefix forest ancestry changed")
    need(ancestry["root_input"] == parent_receipt["ancestry"]["root_input"],
         "Original fixed622 root identity changed")
    need(rec["unaccepted_objects_preserved_but_excluded"] == expected["unaccepted_objects"] == {} and
         expected["excluded_target_order"] == TARGET_ORDER[1:] and
         all(name not in modules for name in expected["excluded_target_order"]),
         "Successful Seventh batch has no excluded target")
    core = modules[ACCEPTED_TARGET_ORDER[0]]
    accepted = plan["transport_artifact"]["accepted_targets"][ACCEPTED_TARGET_ORDER[0]]
    need(core["source_sha256"] == accepted["source_sha256"] and
         core["object_sha256"] == accepted["object_sha256"] and core["endpoints"] == ["NeutralNineCap.EightBulkPhaseNineSeventhProfile.returning_phase_nine_selected_seventh_profile", "NeutralNineCap.EightBulkPhaseNineSeventhProfile.returning_phase_nine_ten_thirteen_seventh_ge_ten"] and
         core["provenance"]["kind"] == "INDIVIDUAL_PASSED_TARGET_FROM_PINNED_NATIVE_BATCH" and
         core["provenance"]["target_receipt_sha256"] == accepted["receipt_sha256"],
         "Accepted Seventh source/object/prefix provenance changed")
    passed = regular(out, "proof_basis/target-0.json")
    need(sha(passed) == "03651afb58b56048366ebc12d425740360237301bcd6df160ea90803c474495e" and
         read_json(passed)["status"] == "passed", "Original successful Seventh target evidence changed")
    return {"pairs": expected["pairs"], "source_plan_sha256": intake_sha,
            "intake_receipt_sha256": sha(out / "intake_receipt.json"),
            "modules_sha256": sha(out / "modules.json")}


def intake(c):
    prior_phase(c, "restore", "EXACT_SOURCE_AND_SIXTH625_RESTORED")
    check_source(c, "intake-source")
    archive = result_archive(c)
    path, plan = intake_plan(c)
    out = c["root"] / "prefix_intake"
    need(not os.path.lexists(out), "Preserve previous intake attempt")
    command(c, "fixed-after622", [sys.executable, str(regular(c["controls"], c["plan"]["result_intake"]["controller_path"])),
        "--artifact", str(archive), "--pins", str(path), "--pins-sha256", c["plan"]["result_intake"]["plan"]["sha256"],
        "--parent-intake", str(c["root"] / "accepted625/intake"), "--out", str(out)],
        c["source_repo"], LIMITS["intake_wall_seconds"])
    bindings = actual_intake(c)
    exact_archive(archive, c["plan"]["artifacts"]["original_result"]["archive"])
    check_source(c, "intake-final")
    write_json(c["evidence"] / "ACTUAL_INTAKE_BINDINGS.json", bindings)
    return {"status": "ORIGINAL_AFTER_SIXTH625_SEVENTH_INTAKE_PASS", "actual_intake": bindings,
            "accepted_target_count": c["plan"]["expected_result"]["accepted_target_count"],
            "original_master_status": c["plan"]["expected_result"]["parent_master_status"],
            "new_mathematical_results_in_this_intake": 0}


def pack(c):
    prior = prior_phase(c, "intake", "ORIGINAL_AFTER_SIXTH625_SEVENTH_INTAKE_PASS")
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




