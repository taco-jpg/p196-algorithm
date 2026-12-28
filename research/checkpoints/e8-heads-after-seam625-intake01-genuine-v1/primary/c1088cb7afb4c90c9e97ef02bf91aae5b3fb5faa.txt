#!/usr/bin/env python3
"""Metadata-only accepted Seam prefix continuation over exact LEFT624. No proof is invoked."""
from pathlib import Path, PurePosixPath
import argparse, contextlib, hashlib, importlib.util, json, os, re, resource
import shutil, signal, stat, subprocess, sys, time, urllib.parse, urllib.request
sys.dont_write_bytecode = True

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-seam-after-left624-intake02"
WORKFLOW = ".github/workflows/research-e8-seam-after-left624-intake02.yml"
SCHEMA = "e8-seam-after-left624-original-results-intake-plan-v1"
BASE = "d788998ed6ac44d7ec5c3549ab48990e47ec417d"
BASE_TREE = "920207a90fd9c0209ec66ab9059bd149e27a532f"
SOURCE = "1e6e20ed104b27a5ab38200f06ca4b4589b4a1cb"
SOURCE_TREE = "966b392b1dd92735f8afd145b89680b4096ea609"
SOURCE_PLAN_PATH = "research/ci/e8_prefix_certificate_recovery/seam_heads_left62401_source_pins.json"
SOURCE_PLAN_SHA = "41223209a9fe1993a06263f65413eb93b08b33c8e6b012354bf4ff0592603399"
SOURCE_PLAN_BYTES = 297078
BUNDLE_SHA = "6c1f86ad9dbba2f4324cca2234821ba597ec976692d023b5282945ecbe2c5429"
BUNDLE_BYTES = 5544730
B00 = "b00ded0f016cd8bf14b60db3b61597580caf707e00c4d7cff387ed5b037edd4d"
NATIVE_GATE = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
PARENT_INTAKE = "e0fb3da2de6fac53dd4f1ea218a8bd5f65ae8aeb88ed0918e0304c66cbdc2f55"
PARENT_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py"
INPUT_TRANSPORT = "b51dd0cbae426d540a62193ae5aa6e2a11b2aedef7b46258fe2ea918fd8e95d0"
RESULT_INTAKE = "e0fb3da2de6fac53dd4f1ea218a8bd5f65ae8aeb88ed0918e0304c66cbdc2f55"
RESULT_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py"
CURRENT_RESULT_INTAKE = "782c3f9d14f5e268dea7545cfb4caf7370e79fd90397372b510dbbe3577af8cd"
CURRENT_RESULT_INTAKE_PATH = "research/ci/e8_seam_after_left624_intake02_v1/intake_after_scalar_moving622_reuse.py"
OUTPUT_TRANSPORT = "f70d5b2973d09d7c20b4c95e259165fbee3bf14312a967f861c08bb249c38b93"
UTILITY = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
LEGACY = "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"
DD5 = "dd5e2dd17d8c143638f5835a2f5cf7b3b495991baa64918123296fd43cac3e03"
BASE_HELPER = "fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8"
INTAKE_STATUS = "EXACT_AFTER_FIXED_SCALAR_MOVING622_NATIVE_RESULTS_RESTORED_NO_PROOF_EXECUTION"
CONTROL_PREFIX = "research/ci/e8_seam_after_left624_intake02_v1"
RESULT_PREFIX = CONTROL_PREFIX + "/actual_result"
ORIGINAL_RESULT_FILE = {"path": "reports/research/EightSeamHeadsLEFT624Native01/52231191277/original_output/result_packet/native_result.zip", "sha256": "561d1dc53ea344b2e7d7aca226fe236385af47aaf116cdafd773e3b426c1882e", "bytes": 26165913, "git_blob": "2b5c045e650155a946e41eaa69f646ceda61aed9"}
MIB = 1048576
LIMITS = {"address_space_bytes": 8589934592, "cpu_affinity_count": 1, "cpu_seconds": 1200, "wall_seconds": 1260, "intake_wall_seconds": 3600}
PARENT = {"intake_receipt_sha256": "8330e33f6063b75725a5765a25bcd5b833586bd418b91e93240c4ebed14af8a8", "modules_sha256": "1fe73f71d12a83ec19532f6e30cf6080f4b253ce9b1cc12f2db93a245300b518", "pairs": 624, "source_plan_sha256": "eefbf9202c514eba621591e5fd97ccfdbabea65e3f3de630e79f2bbca398bc20"}
BASE_ZIP = {"bytes": 50903004, "sha256": "d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3"}
DELTA_ZIP = {"bytes": 276737673, "sha256": "c50593c360b572637715b3a6009968d7b9808f6214204ca9479416e56afb206d"}
DELTA_ARCHIVE_PATH = "reports/research/EightLeftAfterCrop623Intake01/52199351870/original_output/packed/intake_delta_content.zip"
BASE_MANIFEST = "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2"
DELTA_MANIFEST = "89e0098e678fd32a360be3edff525b6d865745038cd9bf51d2ce524fad0a4fc6"
HELPERS = {"base_content": {"bytes": 9720, "path": "research/ci/e8_hosted_native6_wrapper_v1/intake_content_transport_v2.py", "sha256": "fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8"}, "base_parts": {"bytes": 3696, "path": "research/ci/e8_hosted_native6_wrapper_v1/reassemble_intake_parts.py", "sha256": "c8b2331194550028fe042aa974f96f8a85f942d1526bacd0eb488fd678682218"}, "delta_content": {"path": "research/ci/e8_seam_after_left624_intake02_v1/restore_left624.py", "sha256": "b51dd0cbae426d540a62193ae5aa6e2a11b2aedef7b46258fe2ea918fd8e95d0", "bytes": 15491}, "delta_parts": {"path": "research/ci/e8_seam_after_left624_intake02_v1/reassemble_left624.py", "sha256": "bfed67662f98c2f5ff17e986db60eae6cd4c48cf62ed2ed99d809df10b5fc5f6", "bytes": 6090}, "result_content": {"path": "research/ci/e8_seam_after_left624_intake02_v1/intake_delta_content_transport_after622_v1.py", "sha256": "f70d5b2973d09d7c20b4c95e259165fbee3bf14312a967f861c08bb249c38b93", "bytes": 15491}, "result_parts": {"path": "research/ci/e8_seam_after_left624_intake02_v1/reassemble_seam_original.py", "sha256": "b8f555664ba3fadceef2675544e2341800c9ab53b45ce28f9523990a37cc24b2", "bytes": 10292}, "historical_result_intake": {"path": "research/ci/e8_seam_after_left624_intake02_v1/intake_after_scalar_moving622_c458_history.py", "sha256": "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26", "bytes": 78898}, "prior_result_intake": {"path": "research/ci/e8_seam_after_left624_intake02_v1/intake_after_scalar_moving622_df79_history.py", "sha256": "e0fb3da2de6fac53dd4f1ea218a8bd5f65ae8aeb88ed0918e0304c66cbdc2f55", "bytes": 89911}}
ARTIFACTS = {"base": {"archive": {"bytes": 50903004, "sha256": "d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3"}, "manifest_sha256": "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2", "parts_manifest": {"bytes": 2393, "path": "research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/PARTS.json", "sha256": "6339a5832ef8eca343800c57ed0ee634876e08ed010c262e3d1f84de7b263a22"}}, "delta": {"archive": {"bytes": 276737673, "sha256": "c50593c360b572637715b3a6009968d7b9808f6214204ca9479416e56afb206d"}, "manifest_sha256": "89e0098e678fd32a360be3edff525b6d865745038cd9bf51d2ce524fad0a4fc6", "parts_manifest": {"path": "reports/research/EightLeftAfterCrop623Intake01/52199351870/original_member_parts/18014335175/packed/intake_delta_content.zip/PARTS.json", "sha256": "0aa29f3a461e997ede4ec6ab1d559a5933c894a1b04b903f10ab16778580bf7e", "bytes": 28751}}}
SOURCE_BINDING = {"base_commit": "d788998ed6ac44d7ec5c3549ab48990e47ec417d", "base_tree": "920207a90fd9c0209ec66ab9059bd149e27a532f", "commit": "1e6e20ed104b27a5ab38200f06ca4b4589b4a1cb", "tree": "966b392b1dd92735f8afd145b89680b4096ea609", "bundle": {"path": "reports/research/EightSeamHeadsLEFT624Native01/52231191277/original_output/result_packet/native_source/native_source.bundle", "sha256": "6c1f86ad9dbba2f4324cca2234821ba597ec976692d023b5282945ecbe2c5429", "bytes": 5544730}, "proof_plan_path": "research/ci/e8_prefix_certificate_recovery/seam_heads_left62401_source_pins.json", "proof_plan_sha256": "41223209a9fe1993a06263f65413eb93b08b33c8e6b012354bf4ff0592603399", "proof_plan_bytes": 297078}
ORIGINAL_INTAKE = {"controller_sha256": "e0fb3da2de6fac53dd4f1ea218a8bd5f65ae8aeb88ed0918e0304c66cbdc2f55", "legacy_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95", "plan": {"path": "research/ci/e8_seam_after_left624_intake02_v1/actual_parent/source_pins.json", "sha256": "eefbf9202c514eba621591e5fd97ccfdbabea65e3f3de630e79f2bbca398bc20", "bytes": 3693}, "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"}
RESULT_CONTROL = {"controller_path": "research/ci/e8_seam_after_left624_intake02_v1/intake_after_scalar_moving622_reuse.py", "controller_sha256": "782c3f9d14f5e268dea7545cfb4caf7370e79fd90397372b510dbbe3577af8cd", "controller_bytes": 100759, "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9", "legacy_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"}
RESULT_PLAN_CONTROL = {"schema": "e8-native-passed-prefix-intake-plan-v1", "execution_mode": "native_metadata_intake", "intake_path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py", "intake_sha256": "782c3f9d14f5e268dea7545cfb4caf7370e79fd90397372b510dbbe3577af8cd", "legacy_intake_path": "research/ci/e8_prefix_certificate_recovery/intake127.py", "legacy_intake_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95", "utility_path": "research/ci/d13_spatial4_periodfree/gate.py", "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9", "runtime": {"lean_release": "leanprover/lean4:v4.19.0", "compiler_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023", "checker_sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9", "checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f", "checker_repository": "https://github.com/leanprover/lean4checker"}, "limits": {"cpu_affinity_count": 1, "threads": 1, "address_space_bytes": 8589934592, "proof_action_cpu_seconds": 1200, "proof_action_wall_seconds": 1210, "native_attempt_is_fresh": True}, "storage": {"mode": "FULL_CHAINS_IMMUTABLE_HARDLINK_OR_EXACT_COPY", "maximum_copy_bytes": 25598848712, "minimum_free_after_bytes": 268435456}}
TARGET_COUNTS = {"modules": 2, "restoration_modules": 0, "new_proof_modules": 2, "literal_data_modules": 0, "printed_endpoints": 6, "restored_endpoints": 0, "new_endpoints": 6}
PLAN_KEYS = {"schema", "binding_status", "repository", "branch", "workflow_path", "runner",
    "helpers", "artifacts", "source", "original_intake", "result_intake",
    "accepted_parent", "expected_result", "approvals", "limits"}
EXPECTED_RESULT = {"pairs": 625, "accepted_target_count": 1, "reused_existing_pair_count": 624, "parent_master_status": "failed", "execution_sha256": "db117eff10326a4531ae0ec302f60275ab2532aaf3dd69a50b097a72f0b8aa3e", "gate_manifest_sha256": "5452cf48c24987ed4d214d3146b5b5b997733058a81530c63e6201d6b89651f5", "native_context_sha256": "5e071419eabe54be37a2283318e1d2fcc7c0a33708e045592c751576c8aa6b64", "native_run_id": "e8-native-fixed-carry624-seam_heads-52231191277", "accepted_endpoint_count": 3, "excluded_target_order": ["P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions"], "unaccepted_objects": {}}
EXPECTED_RESULT_KEYS = set(EXPECTED_RESULT)
RESULT_ARTIFACT = {"archive": {"bytes": 26165913, "sha256": "561d1dc53ea344b2e7d7aca226fe236385af47aaf116cdafd773e3b426c1882e"}, "file": {"path": "reports/research/EightSeamHeadsLEFT624Native01/52231191277/original_output/result_packet/native_result.zip", "sha256": "561d1dc53ea344b2e7d7aca226fe236385af47aaf116cdafd773e3b426c1882e", "bytes": 26165913, "git_blob": "2b5c045e650155a946e41eaa69f646ceda61aed9"}, "outer_manifest": {"path": "reports/research/EightSeamHeadsLEFT624Native01/52231191277/original_archives/18024723114/PARTS.json", "sha256": "c9e1a2d5bc31b16091ebcce34e10a4b4657a4bbaefbe21795a45b22b785b3acd", "bytes": 9125}, "directory": {"path": "research/ci/e8_seam_after_left624_intake02_v1/ORIGINAL_ARCHIVE_DIRECTORY.json", "sha256": "cac7f722ba4c689710241701a867e45f4a970f4e2d84deb3c5480235ad03e8bf", "bytes": 635345}}
APPROVALS = {"seam": {"path": "research/ci/e8_seam_after_left624_intake02_v1/accepted_seam_root.json", "sha256": "609f2506eabcc88f30abf124d4cad35efd5fffbf329925067fd1fafab9f18fb6", "bytes": 11461}, "left": {"path": "research/ci/e8_seam_after_left624_intake02_v1/accepted_left_root.json", "sha256": "edc62df022db28843ff2e7117ea73aa8b53937d11b3a043ac2545234f4b42d67", "bytes": 14095}}
TARGET_ORDER = ["P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam", "P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions"]
ACCEPTED_TARGET_ORDER = ["P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam"]
PARENT_ANCESTRY = {"kind": "NATIVE_CONTINUATION_OF_FIXED_SCALAR_MOVING622_FOREST", "root_input": {"composition_profile_sha256": "04ce96cb2051d03689327002e08f0d8a4ec06abff50e46ffc80f6f6bfcfb9cfb", "intake_path": "research/ci/e8_prefix_certificate_recovery/intake_scalar_moving_compatible622_v1.py", "intake_receipt_sha256": "ab3298da8211f9d563bfd006e77a0a1861a2bb323e437c41bac04eda1cfd79a3", "intake_sha256": "c01c7b39ebd8a20db380bd589750236aef81a656a17be4a0e674acf6f934c231", "modules_sha256": "5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0", "pairs": 622, "source_plan_sha256": "a63bd69ee52141fa6a506c0d31568ff20b2f517a70774c90a5c05ad9495e34e5"}, "forest": {"kind": "FIXED_COMPATIBLE620_SCALAR618_EVIDENCE_FOREST", "base_forest": {"kind": "FIXED_EVEN_LOCAL_MASS_BOUNDARY_CHARGE_EVIDENCE_FOREST", "base_forest": {"composition_layers": 1, "kind": "FIXED_TWO_SIBLING_NATIVE_EVIDENCE_FOREST", "maximum_effective_ancestry_depth": 14, "maximum_original_chain_length": 13, "original_chain_lengths": {"even": 13, "local": 13}}, "base_effective_ancestry_depth": 14, "original_chain_lengths": {"mass": 14, "boundary": 14, "charge": 14}, "maximum_input_ancestry_depth": 14, "composition_layers": 1, "maximum_effective_ancestry_depth": 15}, "base_effective_ancestry_depth": 15, "original_chain_lengths": {"scalar": 14}, "maximum_input_ancestry_depth": 15, "composition_layers": 1, "maximum_effective_ancestry_depth": 16}, "serial_native_edges": 2, "maximum_effective_ancestry_depth": 18}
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
        need(repo == controls / "e8-seam-after-left624-intake02-source", "Unexpected nested source checkout")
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
    seam_approval = read_json(pinned(controls, APPROVALS["seam"]))
    left_approval = read_json(pinned(controls, APPROVALS["left"]))
    approved_targets = read_json(pinned(controls, p["result_intake"]["plan"]))["transport_artifact"]["accepted_targets"]
    need(set(approved_targets) == set(ACCEPTED_TARGET_ORDER) and
         approved_targets[ACCEPTED_TARGET_ORDER[0]] == {
             "source_sha256": seam_approval["source"]["sha256"],
             "object_sha256": seam_approval["object"]["sha256"],
             "receipt_sha256": seam_approval["target_receipt"]["sha256"]},
         "Accepted Seam source/object/receipt differs from original result plan")
    need(seam_approval["schema"] == "p196.e8.seam-native01-root-semantic-acceptance.v1" and
         seam_approval["status"] == "ACCEPTED_STRICT_SAME_OBJECT_REPLAY_AND_IMPORTED_ENDPOINT_AUDIT_SEAM_ONLY" and
         seam_approval["accepted_module_count"] == 1 and
         seam_approval["accepted_endpoint_count"] == 3 and
         seam_approval["module"] == ACCEPTED_TARGET_ORDER[0] and
         seam_approval["source"] == {"git_blob": "04b80472fd8a95540750b402ee73b41d583caea2", "sha256": "ee063ebc5b0a0c82d3d4ebfdc60ed29b8b2fd3248dfc17a43482f8d71c48a1c7", "bytes": 7330} and
         seam_approval["object"] == {"git_blob": "ef2733056b613cf142b622575656a4e0581bd13c", "sha256": "d99706e339ec850326f254898293c76a4521df20c23eb6c2332cbcd98bbd7672", "bytes": 406768} and
         seam_approval["endpoints"] == [{"name": "NeutralNineCap.EightBulkPhaseSevenLeftCropSeam.returning_phase_seven_crop_seam", "type": "theorem returning_phase_seven_crop_seam\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 0<(R 0).length) :\n    cell (fullRow k R 8) 7=0 ∧\n      cell (fullRow k R 8) 7=\n        (cell (fullRow k R 7) 8+\n          lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 8)%10+\n        (cell (fullRow k R 7) 8+\n          highAt (fullRow k R 7) (rightFrameAt 7).highIn 9)%10", "type_pin": {"git_blob": "6e3e62623bbc77241a3b2a66d3c3fde657ae6503", "sha256": "9a0992eb53c704de5518f95d8f21fc5502f85afc4a093c8e97d18764630766bb", "bytes": 422}}, {"name": "NeutralNineCap.EightBulkPhaseSevenLeftCropSeam.returning_phase_six_zero_first_cap", "type": "theorem returning_phase_six_zero_first_cap\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 0<(R 0).length) :\n    cell (fullRow k R 6) 8=0 ∧\n      cell (fullRow k R 7) 8=10 ∧\n      highAt (fullRow k R 7) (rightFrameAt 7).highIn 9=0", "type_pin": {"git_blob": "2361726d22be477e673060a9053706991d8cbc0d", "sha256": "9746d5b66099602259e9f8b1693f6e5e440be795d5a325f31752548c39ca884e", "bytes": 297}}, {"name": "NeutralNineCap.EightBulkPhaseSevenLeftCropSeam.returning_phase_two_seven_first_cap_zero_profile", "type": "theorem returning_phase_two_seven_first_cap_zero_profile\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 0<(R 0).length) :\n    cell (fullRow k R 2) 8=0 ∧\n      cell (fullRow k R 3) 8=10 ∧\n      cell (fullRow k R 4) 8=0 ∧\n      cell (fullRow k R 5) 8=10 ∧\n      cell (fullRow k R 6) 8=0 ∧\n      cell (fullRow k R 7) 8=10 ∧\n      highAt (fullRow k R 3) (rightFrameAt 3).highIn 9=0 ∧\n      highAt (fullRow k R 5) (rightFrameAt 5).highIn 9=0 ∧\n      highAt (fullRow k R 7) (rightFrameAt 7).highIn 9=0", "type_pin": {"git_blob": "4fcc131d4ec99c39e6667b0f9efec595f0b784a0", "sha256": "5e8522d6b0dbb80b589adcb084eba29b2cf7560ae660d822303f355d74031767", "bytes": 575}}] and
         seam_approval["exact_header"] == {"k": "Nat", "R": "Nat → List Nat", "hk": "0 < k", "h": "EightBulkMass.ReturningRightCaps (304*k) R", "hw": "0 < (R 0).length"} and
         seam_approval["accepted_inputs"]["root"] == {"git_blob": "8f03c497fb7a75ff5a88d42f7f7fced3ee7966ed", "sha256": "edc62df022db28843ff2e7117ea73aa8b53937d11b3a043ac2545234f4b42d67", "bytes": 14095} and
         seam_approval["accepted_inputs"]["map"]["sha256"] == PARENT["modules_sha256"] and
         seam_approval["accepted_inputs"]["receipt"]["sha256"] == PARENT["intake_receipt_sha256"] and
         seam_approval["accepted_inputs"]["plan"]["sha256"] == PARENT["source_plan_sha256"] and
         seam_approval["accepted_inputs"]["required101"] == {"git_blob": "0310ac3f9ba09bdcfab268e95ca1d852f6bbf1d3", "sha256": "cef6f1ea19c1e4caecd7b84572e8fc4027c50b0ba14de0be79d7586f72d1a5f6", "bytes": 150248} and
         seam_approval["native"] == {"head": "158193ee57fee4472df947fefac906bbdc97c206", "run_id": 52231191277, "attempt": 1, "branch": "research/e8-hosted-seam-heads-left624-01", "workflow": ".github/workflows/research-e8-hosted-seam-heads-left624-01.yml", "job_id": 161519185786, "overall_result": "FAILED_SECOND_HEADS_TARGET", "accepted_target_index": 0, "strict_seconds": 1.6271089560000291, "replay_seconds": 0.5246595259999367, "audit_seconds": 0.27442324999992707, "source_unchanged": True, "object_unchanged": True, "strict_object_and_replayed_object_identical": True} and
         seam_approval["master"]["sha256"] == EXPECTED_RESULT["execution_sha256"] and
         seam_approval["original_source_plan"]["sha256"] == SOURCE_PLAN_SHA and
         seam_approval["original_source_plan"]["bytes"] == SOURCE_PLAN_BYTES and
         seam_approval["target_receipt"] == {"git_blob": "87bcfc48b7c64731aeb6da5b3baa566a7ae46061", "sha256": "b95dd98ac788eb0d2212d97ea0bc58504dd89f033233f69a6dc2a63709b6584b", "bytes": 6406} and
         seam_approval["strict_receipt"] == {"git_blob": "d6867939f1d9d271e7933183dd0902f542fa5153", "sha256": "1d7702f70cb20789d4c54478609d89f55ed1d77d3b85853928b993e4cc1ad032", "bytes": 1471} and
         seam_approval["replay_receipt"] == {"git_blob": "2d27aa29c9665b2c73a88a9aad3e645b1591e16b", "sha256": "6b316b5aa9e058c32dc022fc8d776bd42cef8a9f09557ea1d0e03fc5c7176207", "bytes": 1119} and
         seam_approval["imported_audit_receipt"] == {"git_blob": "bc9f9a68c9692524b8c092ce0ad4cff870a5ed6a", "sha256": "b0f00166dbc65e59f6e72f6058a7608d9e3ec9cd08fe900d2562a6d242a0fc53", "bytes": 1243} and
         seam_approval["standard_axioms"] == {"NeutralNineCap.EightBulkPhaseSevenLeftCropSeam.returning_phase_seven_crop_seam": ["propext", "Quot.sound"], "NeutralNineCap.EightBulkPhaseSevenLeftCropSeam.returning_phase_six_zero_first_cap": ["propext", "Classical.choice", "Quot.sound"], "NeutralNineCap.EightBulkPhaseSevenLeftCropSeam.returning_phase_two_seven_first_cap_zero_profile": ["propext", "Classical.choice", "Quot.sound"]} and
         seam_approval["scope"]["failed_Heads_accepted"] is False and
         seam_approval["scope"]["repaired_Heads_accepted"] is False and
         seam_approval["actions"]["recompilation"] == seam_approval["actions"]["replay"] == 0 and
         seam_approval["new_derived_input_map"] is None,
         "Exact accepted Seam prefix approval changed")
    need(left_approval["schema"] == "p196.e8.root-actual-left-on-crop624-admission.v1" and
         left_approval["status"] == "ACCEPTED_ACTUAL624_EXACT_CROP623_PLUS_PREVIOUSLY_ACCEPTED_LEFT" and
         left_approval["actual"]["count"] == PARENT["pairs"] == 624 and
         left_approval["actual"]["map"]["sha256"] == PARENT["modules_sha256"] and
         left_approval["actual"]["receipt"]["sha256"] == PARENT["intake_receipt_sha256"] and
         left_approval["actual"]["plan"]["sha256"] == PARENT["source_plan_sha256"] and
         left_approval["actual"]["complete_existing_records_unchanged"] == 623 and
         left_approval["actual"]["added_module"] == "P196.NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts" and
         left_approval["actual"]["required101"] == seam_approval["accepted_inputs"]["required101"] and
         left_approval["verification"]["failed"] == 0 and
         left_approval["verification"]["all_original623_records_exact"] is True and
         left_approval["verification"]["current_accepted_LEFT_source_and_object_exact"] is True and
         left_approval["verification"]["required_accepted_closure_count"] == 101 and
         left_approval["verification"]["runtime_unchanged"] is True and
         left_approval["mathematical_credit"]["accepted_LEFT_rebuilds"] ==
             left_approval["mathematical_credit"]["accepted_LEFT_replays"] == 0,
         "Exact LEFT624 parent approval changed")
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
        for name in ("inputs", "accepted624", "prefix_intake", "packed"):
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
        need(plan["artifacts"][key] == ARTIFACTS[key], "Exact LEFT624 transport changed")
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
         TARGET_COUNTS["modules"] == 2 and expected["accepted_endpoint_count"] == 3,
         "Exact one-target Seam prefix from the original two-target batch is required")
    need(type(expected["pairs"]) is int and expected["pairs"] == PARENT["pairs"] + n and
         type(expected["reused_existing_pair_count"]) is int and
         expected["reused_existing_pair_count"] == PARENT["pairs"], "Prefix arithmetic changed")
    need(expected["parent_master_status"] == "failed", "Original failed master with accepted Seam prefix is required")
    for key in ("execution_sha256", "gate_manifest_sha256", "native_context_sha256"):
        digest(expected[key])
    need(expected["native_run_id"] == "e8-native-fixed-carry624-seam_heads-52231191277",
         "Original observed Seam/Heads run identity changed")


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
         old["required_result_intake"] == {"path": RESULT_INTAKE_PATH, "sha256": RESULT_INTAKE, "bytes": 89911},
         "Original Seam/Heads batch control/input/profile mismatch")


def intake_plan(c):
    path = pinned(c["controls"], c["plan"]["result_intake"]["plan"])
    plan = read_json(path)
    need(set(plan) == set(RESULT_PLAN_CONTROL) | {"status", "transport_artifact"},
         "Result intake plan keys changed")
    need(all(plan[k] == value for k, value in RESULT_PLAN_CONTROL.items()),
         "Fixed after622 result intake controls/runtime/limits changed")
    need(plan["status"] == "ORIGINAL_SEAM_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN",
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
         "Original passed Seam prefix changed")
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
         "Exact LEFT624 parent validator changed")
    need(sha(regular(accepted, "source_pins.json")) == PARENT["source_plan_sha256"] and
         read_json(accepted / "source_pins.json") == plan, "Exact LEFT624 source plan changed")
    helper_path = regular(c["source_repo"], plan["intake_path"])
    need(sha(helper_path) == PARENT_INTAKE, "Exact LEFT624 source mismatch")
    spec = importlib.util.spec_from_file_location("unchanged_original_left624", helper_path)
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
             "Exact LEFT624 parent validation mismatch")
        need(actual["forest_ancestry"] == actual["receipt"]["ancestry"] == PARENT_ANCESTRY and
             actual["forest_ancestry"]["serial_native_edges"] == 2 and
             actual["forest_ancestry"]["maximum_effective_ancestry_depth"] == 18 and
             "chain_length" not in actual["receipt"], "Exact LEFT624 inherited forest changed")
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
    need(not os.path.lexists(delta), "Preserve previous LEFT624 reconstruction")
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
    command(c, "restore624", [sys.executable, str(pinned(c["controls"], HELPERS["delta_content"])),
        "restore", *base_arguments(c), "--delta-archive", str(delta),
        "--delta-archive-bytes", str(DELTA_ZIP["bytes"]), "--delta-archive-sha256", DELTA_ZIP["sha256"],
        "--delta-manifest-sha256", DELTA_MANIFEST, "--accepted-pairs", str(PARENT["pairs"]),
        "--source-plan-sha256", PARENT["source_plan_sha256"],
        "--intake-receipt-sha256", PARENT["intake_receipt_sha256"],
        "--modules-sha256", PARENT["modules_sha256"], "--output", str(c["root"] / "accepted624")],
        c["controls"], LIMITS["wall_seconds"])
    rec = read_json(c["root"] / "accepted624/RESTORATION_ACTION.json")
    need(rec["status"] == "EXACT_DELTA_CONTENT_TRANSPORT_RESTORE_PASS" and
         rec["accepted_input"] == PARENT and rec["producer_sha256"] == INPUT_TRANSPORT, "Original delta restore failed")
    original_recovered(c, c["root"] / "accepted624/intake")
    check_source(c, "restored-final")
    return {"status": "EXACT_SOURCE_AND_LEFT624_RESTORED", "accepted_parent": PARENT,
            "original_left624_recovered_invoked": True, "original_receipts_rewritten": False}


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
         "Original accepted Seam prefix scope changed")
    need(rec["compilers_invoked"] == rec["checkers_invoked"] == rec["graph_queries_invoked"] == 0,
         "Unexpected proof/query activity")
    need(rec["source_plan_sha256"] == sha(out / "source_pins.json") == intake_sha and
         rec["modules_sha256"] == sha(out / "modules.json") and
         rec["parent_intake_receipt_sha256"] == PARENT["intake_receipt_sha256"],
         "Actual intake metadata binding mismatch")
    old_modules = read_json(c["root"] / "accepted624/intake/modules.json")
    names = set(plan["transport_artifact"]["accepted_target_order"])
    need(set(modules) == set(old_modules) | names and not set(old_modules) & names,
         "Successor membership differs from complete original prefix")
    need(all(modules[name] == item for name, item in old_modules.items()),
         "Complete accepted LEFT624 records changed")
    parent_receipt = read_json(c["root"] / "accepted624/intake/intake_receipt.json")
    ancestry = rec["ancestry"]
    need(rec["schema"] == "e8-native-after-scalar-moving622-receipt-v1" and
         "chain_length" not in rec and ancestry["kind"] == "NATIVE_CONTINUATION_OF_FIXED_SCALAR_MOVING622_FOREST" and
         parent_receipt["ancestry"] == PARENT_ANCESTRY and
         ancestry["forest"] == parent_receipt["ancestry"]["forest"] and
         ancestry["serial_native_edges"] == 3 and ancestry["maximum_effective_ancestry_depth"] == 19,
         "Actual prefix forest ancestry changed")
    need(ancestry["root_input"] == parent_receipt["ancestry"]["root_input"],
         "Original fixed622 root identity changed")
    need(rec["unaccepted_objects_preserved_but_excluded"] == expected["unaccepted_objects"] == {} and
         expected["excluded_target_order"] == TARGET_ORDER[1:] and
         all(name not in modules for name in expected["excluded_target_order"]),
         "Failed original Heads exclusion changed")
    core = modules[ACCEPTED_TARGET_ORDER[0]]
    accepted = plan["transport_artifact"]["accepted_targets"][ACCEPTED_TARGET_ORDER[0]]
    need(core["source_sha256"] == accepted["source_sha256"] and
         core["object_sha256"] == accepted["object_sha256"] and len(core["endpoints"]) == 3 and
         core["provenance"]["kind"] == "INDIVIDUAL_PASSED_TARGET_FROM_PINNED_NATIVE_BATCH" and
         core["provenance"]["target_receipt_sha256"] == accepted["receipt_sha256"],
         "Accepted Seam source/object/prefix provenance changed")
    failed = regular(out, "proof_basis/target-1.json")
    need(sha(failed) == "3bf1760dbeb0653eee21f8c6af7fefec25a90153c283a645c2a09c9aaa6d2a73" and
         read_json(failed)["status"] == "failed", "Original failed Heads evidence changed")
    return {"pairs": expected["pairs"], "source_plan_sha256": intake_sha,
            "intake_receipt_sha256": sha(out / "intake_receipt.json"),
            "modules_sha256": sha(out / "modules.json")}


def intake(c):
    prior_phase(c, "restore", "EXACT_SOURCE_AND_LEFT624_RESTORED")
    check_source(c, "intake-source")
    archive = result_archive(c)
    path, plan = intake_plan(c)
    out = c["root"] / "prefix_intake"
    need(not os.path.lexists(out), "Preserve previous intake attempt")
    command(c, "fixed-after622", [sys.executable, str(regular(c["controls"], c["plan"]["result_intake"]["controller_path"])),
        "--artifact", str(archive), "--pins", str(path), "--pins-sha256", c["plan"]["result_intake"]["plan"]["sha256"],
        "--parent-intake", str(c["root"] / "accepted624/intake"), "--out", str(out)],
        c["source_repo"], LIMITS["intake_wall_seconds"])
    bindings = actual_intake(c)
    exact_archive(archive, c["plan"]["artifacts"]["original_result"]["archive"])
    check_source(c, "intake-final")
    write_json(c["evidence"] / "ACTUAL_INTAKE_BINDINGS.json", bindings)
    return {"status": "ORIGINAL_AFTER_LEFT624_SEAM_PREFIX_INTAKE_PASS", "actual_intake": bindings,
            "accepted_target_count": c["plan"]["expected_result"]["accepted_target_count"],
            "original_master_status": c["plan"]["expected_result"]["parent_master_status"],
            "new_mathematical_results_in_this_intake": 0}


def pack(c):
    prior = prior_phase(c, "intake", "ORIGINAL_AFTER_LEFT624_SEAM_PREFIX_INTAKE_PASS")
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




