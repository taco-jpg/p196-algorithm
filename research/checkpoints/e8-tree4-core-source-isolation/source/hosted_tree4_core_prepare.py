#!/usr/bin/env python3
"""Freeze only the eight originally blocked D3 and Tree4 core sources from exact custody.
Metadata only: no Lean, checker, intake, source generator, graph, or predicate.
"""
from pathlib import Path, PurePosixPath
import argparse, ast, hashlib, json, os, re, resource, shutil, signal, stat
import subprocess, sys, time, urllib.parse, urllib.request
sys.dont_write_bytecode = True

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-tree4-core-source-prepare01"
WORKFLOW = ".github/workflows/research-e8-tree4-core-source-prepare01.yml"
BASE = "d788998ed6ac44d7ec5c3549ab48990e47ec417d"
BASE_TREE = "920207a90fd9c0209ec66ab9059bd149e27a532f"
SOURCE = "741334e977cc7304bdbd665e2e018a301e0b8d82"
SOURCE_TREE = "067636fc96b6ea46caa943d57412eb6baf66d801"
SOURCE_PLAN_PATH = "research/ci/e8_prefix_certificate_recovery/native11_source_pins.json"
SOURCE_PLAN_SHA = "9d16ab3a08ec9b2d248d70389a6ac60a5b834402a0a0ab36db40574dde3a3520"
SOURCE_PLAN_BYTES = 337323
SOURCE_BUNDLE = {
    "path":"reports/research/EightPrefixFoundation/51727449142/original_output/freeze/native11_source.bundle",
    "sha256":"55ac9300d6f4fc78246c776333c01c3e9ee1edc42ef2bb2b314da4e9b78a070d","bytes":4820343}
PARENT = json.loads(r'''{
  "pairs": 615,
  "source_plan_sha256": "becd910aacde9e42e8d50095a0ea4f68c898116790cd6d4de2e0d62292279a70",
  "intake_receipt_sha256": "a5429fb6976d464acd6d594f43f53a466dbb45988b36e272b10069d09992d48e",
  "modules_sha256": "5924819c47e00376677b0a242f183a72d2ab2a03f645a00d88ba8cbaf2b8f6ae"
}''')
ACCEPTED = json.loads(r'''{
  "pairs": 638,
  "source_plan_sha256": "88dda873ab77c02ea16e1a67bdccf552210dcabfd867cf64d40a48e7580f285a",
  "intake_receipt_sha256": "cdaa37a01ec670811f826312b3decd9f1710002e63d65d60daa6f63b3e9bff5a",
  "modules_sha256": "d114d6718a26f0d21a01bc65ffdf2221226f0d907f479b39ae5a9724052f1005"
}''')
INPUT_BINDINGS = json.loads(r'''{
  "accepted_map": {
    "path": "reports/research/EightPrefixIntake/51739934295/original_output/prefix_intake/modules.json",
    "sha256": "d114d6718a26f0d21a01bc65ffdf2221226f0d907f479b39ae5a9724052f1005",
    "bytes": 1883976
  },
  "accepted_receipt": {
    "path": "reports/research/EightPrefixIntake/51739934295/original_output/prefix_intake/intake_receipt.json",
    "sha256": "cdaa37a01ec670811f826312b3decd9f1710002e63d65d60daa6f63b3e9bff5a",
    "bytes": 570994
  },
  "accepted_input_plan": {
    "path": "reports/research/EightPrefixIntake/51739934295/original_output/prefix_intake/source_pins.json",
    "sha256": "88dda873ab77c02ea16e1a67bdccf552210dcabfd867cf64d40a48e7580f285a",
    "bytes": 12829
  },
  "parent_map": {
    "path": "reports/research/EightPrefixCertificateNative/e8-native-0010-51700350288/accepted615/modules.json",
    "sha256": "5924819c47e00376677b0a242f183a72d2ab2a03f645a00d88ba8cbaf2b8f6ae",
    "bytes": 1788830
  },
  "original_transport": {
    "path": "reports/research/EightPrefixCertificateNative/e8-native-depth4-partition-foundation11-51731625925/original_output/result_packet/transport_artifact.json",
    "sha256": "71ca453688ac59dcd1fe5eed8b240ce0ad5b10e34cf7ff0ad6917296d30664f4",
    "bytes": 11515
  },
  "blocked_master": {
    "path": "research/ci/e8_tree4_core_source_prepare_v1/original_failed_nine/execution.json",
    "sha256": "22ce75f3b51babe00734889c017b83dc52dc28bde9b00edb9c6522b26b351846",
    "bytes": 2035735
  },
  "blocked_source_plan": {
    "path": "research/ci/e8_tree4_core_source_prepare_v1/original_failed_nine/source_pins.json",
    "sha256": "e35ea7d8d6e5607834ab2b845728d185d4206a4c195d2a0f9b362e4ec9580143",
    "bytes": 310477
  },
  "blocked_compile_log": {
    "path": "research/ci/e8_tree4_core_source_prepare_v1/original_failed_nine/strict-build-0.log",
    "sha256": "db001348ecaad09b1c37d690dff703381480198a1841b4e373256fac83721390",
    "bytes": 6063
  }
}''')
MAP_BINDING = INPUT_BINDINGS["accepted_map"]
INTAKE_STATUS = "EXACT_PARTITIONED_DEPTH4_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION"
DED_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_depth4_partition_v2.py"
ORIGINAL_NATIVE_RUN = "e8-native-depth4-partition-foundation11-51731625925"
FAILED_MASTER_SHA = "593f918990a4eec496c61dfb2038d065b88ec9d2be81d14f3f37bbd58df1328a"
LITERAL_CLASS = "EXACT_RECOVERED_LITERAL_DATA_DEFINITIONS_PENDING_KERNEL"
GATE = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
B00 = "b00ded0f016cd8bf14b60db3b61597580caf707e00c4d7cff387ed5b037edd4d"
DED = "ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556"
UTILITY = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
TOOLS_TREE = "7a2212e642c70d6c13ef32511f0817390b646618"
SOURCE_AGENTS = {"path":"AGENTS.md","sha256":"7f51b34b7a31386131bbada4eb306b94879bd59814b3bc9a0af38432e606d60e","bytes":3169}
CATALOG_SHA = "63345cbe30796d954ae0979377c41a3af5cbfb14e4b9f593b590b3092e8d6d5a"
VERIFY_SHA = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
MIB = 1048576
LIMITS = {"cpu_affinity_count":1,"address_space_bytes":8*1024**3,
          "cpu_seconds":1200,"wall_seconds":1260}
REFERENCE = "P196.NeutralNineCap.EightBulkReferencePrefixWalk"
TREE4 = "P196.NeutralNineCap.RetainedTreeRecovered.Depth4"
TARGET_MODULES = json.loads(r'''[
  "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000000",
  "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000001",
  "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000002",
  "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000003",
  "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000004",
  "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource",
  "P196.NeutralNineCap.RetainedTreeRecovered.Depth4",
  "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4"
]''')
INHERITED_MODULES = json.loads(r'''[
  "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
  "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000000",
  "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000001",
  "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000002",
  "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000003",
  "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000004",
  "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource"
]''')
NEW_SOURCE_BINDINGS = json.loads(r'''{
  "P196.NeutralNineCap.RetainedTreeRecovered.Depth4": {
    "path": "research/ci/e8_tree4_reference_source_prepare_v1/sources/Tree4.repaired.lean",
    "sha256": "8ec28c76deaa3b71514458aefefe8ef1b4bbf9c0f512691a0a11bff93bfdf5a4",
    "bytes": 752940
  }
}''')
SOURCE_REVIEWS = json.loads(r'''{
  "P196.NeutralNineCap.RetainedTreeRecovered.Depth4": {
    "path": "research/ci/e8_tree4_reference_source_prepare_v1/reviews/tree4_source_review.json",
    "sha256": "d547bdffdf88df2fef0837fe4d850b67dd35e4309afb541b41a14f4673447d97",
    "bytes": 2758
  }
}''')
PROOF_PLAN_BINDING = json.loads(r'''{
  "path": "research/ci/e8_tree4_core_source_prepare_v1/tree4_core_source_pins.json",
  "sha256": "21b4b8b75785e14965a6df0bd105f3ef77681fad43e371193e2a0e09125d1395",
  "bytes": 310906
}''')
PRIOR_BLOCKED_COHORT = json.loads(r'''{
  "native_run_id": "e8-native-depth4-partition-tree4reference01-51749118214",
  "run_id": 51749118214,
  "job_id": 159977661234,
  "attempt": 1,
  "publication_commit": "1aaee1008bc6cc7c26f902c59e35b164916dba12",
  "source_commit": "abdb2152727f447b3f36be29de915a659eee79e6",
  "source_tree": "ffb5b38bd61af51bec409b7f27e055f375c871d5",
  "source_plan_sha256": "e35ea7d8d6e5607834ab2b845728d185d4206a4c195d2a0f9b362e4ec9580143",
  "source_bundle_sha256": "1dc5f661d6901b275ccb693bccd3d7703d796a2425c8c60affbc0e1f7010e48e",
  "native_context_sha256": "8c51f25036b14d6b7039e45d2233b6f1a23ebe2515244c5bc818beb34ebe5ea9",
  "master_status": "failed",
  "completed_targets": [],
  "failed_reference_sha256": "9119e880e1807f083d43935e686d143560559a1541803c2accd268439c0dfd25",
  "failed_stage": "strict_compile",
  "strict_exit_code": 1,
  "blocked_targets": [
    "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000000",
    "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000001",
    "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000002",
    "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000003",
    "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000004",
    "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource",
    "P196.NeutralNineCap.RetainedTreeRecovered.Depth4",
    "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4"
  ],
  "evidence": {
    "blocked_master": {
      "path": "research/ci/e8_tree4_core_source_prepare_v1/original_failed_nine/execution.json",
      "sha256": "22ce75f3b51babe00734889c017b83dc52dc28bde9b00edb9c6522b26b351846",
      "bytes": 2035735
    },
    "blocked_source_plan": {
      "path": "research/ci/e8_tree4_core_source_prepare_v1/original_failed_nine/source_pins.json",
      "sha256": "e35ea7d8d6e5607834ab2b845728d185d4206a4c195d2a0f9b362e4ec9580143",
      "bytes": 310477
    },
    "blocked_compile_log": {
      "path": "research/ci/e8_tree4_core_source_prepare_v1/original_failed_nine/strict-build-0.log",
      "sha256": "db001348ecaad09b1c37d690dff703381480198a1841b4e373256fac83721390",
      "bytes": 6063
    }
  }
}''')
SOURCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/sources/"
ORIGINAL_TREE_SHA = "090b257aee4ee528767279f6f1441d9721ad6e321d8979563c993517e47ac57f"
ORIGINAL_TREE_HISTORY = "research/checkpoints/e8-tree4-core-isolation/history/Depth4.original.lean"
NEW_PLAN = "research/ci/e8_prefix_certificate_recovery/tree4_core01_source_pins.json"
LOCAL_BRANCH = "e8-native-source/e8-tree4-core01"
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



def bundle_header(path, expected_commit, expected_ref):
    with path.open("rb") as stream:
        need(stream.readline(128) == b"# v2 git bundle\n", "Expected Git v2 bundle")
        lines = []
        for _ in range(128):
            line = stream.readline(65537)
            need(line and len(line)<=65536 and line.endswith(b"\n"), "Bounded bundle header")
            if line == b"\n":
                break
            lines.append(line[:-1].decode("utf-8"))
        else:
            raise ValueError("Unbounded bundle header")
    need([x[1:].split(" ",1)[0] for x in lines if x.startswith("-")] == [BASE], "Wrong prerequisite")
    need([x for x in lines if not x.startswith("-")] == [expected_commit+" "+expected_ref], "Wrong bundle head")


def actual_input(c,old):
    paths = {k:pinned(c["controls"],v) for k,v in INPUT_BINDINGS.items()}
    accepted = read_json(paths["accepted_map"])
    receipt = read_json(paths["accepted_receipt"])
    input_plan = read_json(paths["accepted_input_plan"])
    parent = read_json(paths["parent_map"])
    transport = read_json(paths["original_transport"])
    need(len(accepted)==638 and len(parent)==615,"Original accepted counts differ")
    need(all(name in accepted and accepted[name]==row for name,row in parent.items()),
         "An original615 source/object/provenance record changed")
    need(old["native_input"]==PARENT,"Original615 tuple differs")
    need(receipt["schema"]==2 and receipt["status"]==INTAKE_STATUS and receipt["pairs"]==638 and
         receipt["accepted_target_count"]==23 and receipt["reused_existing_pair_count"]==615 and
         receipt["chain_length"]==13,"Original ded638 receipt scope differs")
    need(receipt["source_plan_sha256"]==ACCEPTED["source_plan_sha256"] and
         receipt["modules_sha256"]==ACCEPTED["modules_sha256"] and
         receipt["parent_intake_receipt_sha256"]==PARENT["intake_receipt_sha256"],
         "Original intake content bindings differ")
    need(all(receipt[k]==0 for k in ("compilers_invoked","checkers_invoked","graph_queries_invoked",
         "new_mathematical_results_in_this_intake")) and receipt["all_original_bytes_unchanged"] is True,
         "Original literal intake provenance differs")
    need(receipt["parent_master_status"]=="failed" and receipt["artifact"]==transport==
         input_plan["transport_artifact"],"Original failed-master artifact changed")
    need(input_plan["intake_path"]==DED_PATH and input_plan["intake_sha256"]==DED and
         input_plan["utility_sha256"]==UTILITY and input_plan["runtime"]==old["runtime"] and
         input_plan["limits"]==old["limits"],"Original intake controls changed")
    need(transport["execution_sha256"]==FAILED_MASTER_SHA and
         transport["source_plan_sha256"]==SOURCE_PLAN_SHA and transport["source_commit"]==SOURCE and
         transport["source_tree"]==SOURCE_TREE and transport["native_run_id"]==ORIGINAL_NATIVE_RUN and
         transport["master_status"]=="failed","Original failed foundation identity differs")
    need(transport["baseline_pair_count"]==615 and transport["accepted_pair_count"]==638 and
         transport["baseline_source_plan_sha256"]==PARENT["source_plan_sha256"] and
         transport["baseline_intake_receipt_sha256"]==PARENT["intake_receipt_sha256"] and
         transport["baseline_modules_sha256"]==PARENT["modules_sha256"],"Original parent binding differs")
    need(transport["native_source_packet"]["bundle_sha256"]==SOURCE_BUNDLE["sha256"] and
         transport["native_source_packet"]["bundle_bytes"]==SOURCE_BUNDLE["bytes"],
         "Original source bundle binding differs")
    literal_order = old["target_order"][:23]
    need(transport["accepted_target_order"]==literal_order and
         set(transport["accepted_targets"])==set(literal_order) and
         set(accepted)-set(parent)==set(literal_order),"Complete original23 literal prefix required")
    for name in literal_order:
        row,origin,original = accepted[name],accepted[name]["provenance"],old["modules"][name]
        expected = transport["accepted_targets"][name]
        need(original["classification"]==LITERAL_CLASS and original["definition_only"] is True and
             original["new_mathematical_credit"] is False and original["endpoints"]==[],
             "Original literal classification differs")
        need(row["source_sha256"]==original["sha256"]==expected["source_sha256"] and
             row["object_sha256"]==expected["object_sha256"] and row["imports"]==original["imports"] and
             row["endpoints"]==original["endpoints"],"Original literal pair differs")
        need(origin["original_source_binding"]==original and
             origin["target_receipt_sha256"]==expected["receipt_sha256"] and
             origin["original_input_map_sha256"]==PARENT["modules_sha256"] and
             origin["master_sha256"]==FAILED_MASTER_SHA and origin["source_commit"]==SOURCE and
             origin["source_tree"]==SOURCE_TREE and origin["native_run_id"]==ORIGINAL_NATIVE_RUN and
             origin["native_context_sha256"]==transport["native_context_sha256"] and
             origin["definition_only"] is True and origin["new_mathematical_credit_in_original_batch"] is False,
             "Original literal provenance differs")
    return accepted,paths

def prior_blocked_cohort(c,paths,new):
    master = read_json(paths["blocked_master"])
    prior = read_json(paths["blocked_source_plan"])
    fixed = PRIOR_BLOCKED_COHORT
    need(master["schema"]=="e8-native-depth4-partitioned-literal-gate-v1" and
         master["execution_mode"]=="native" and master["status"]=="failed" and
         master["proof_gate_status"]=="failed","Original nine-target failure is required")
    need(master["native_run_id"]==fixed["native_run_id"] and
         master["source_commit"]==fixed["source_commit"] and
         master["source_tree"]==fixed["source_tree"] and
         master["source_plan_sha256"]==fixed["source_plan_sha256"] and
         master["native_context_sha256"]==fixed["native_context_sha256"],
         "Original failed cohort identity differs")
    context = master["native_context"]
    need(context["native_run_id"]==fixed["native_run_id"] and
         context["source_commit"]==fixed["source_commit"] and
         context["source_tree"]==fixed["source_tree"] and
         context["source_plan_sha256"]==fixed["source_plan_sha256"] and
         context["source_bundle_sha256"]==fixed["source_bundle_sha256"] and
         context["source_bundle_base_commit"]==BASE and context["controller_sha256"]==GATE,
         "Original failed context differs")
    need(master["native_input_contract"]==prior["native_input"]==ACCEPTED and
         master["reused_source_object_pairs"]==638 and
         master["input_intake_receipt_sha256"]==ACCEPTED["intake_receipt_sha256"] and
         master["existing_pairs_compilation"] is False and master["existing_pairs_replay"] is False,
         "Original failed cohort parent differs")
    need(prior["target_order"]==[REFERENCE,*TARGET_MODULES] and
         master["new_source_bindings"]==prior["modules"] and
         master["completed_targets"]==[] and master["blocked_targets"]==TARGET_MODULES and
         list(master["targets"])==[REFERENCE],"Exact original eight blocked targets required")
    failed = master["targets"][REFERENCE]
    need(failed["status"]=="failed" and failed["stage"]=="strict_compile" and
         failed["module"]==REFERENCE and
         failed["source_sha256"]==fixed["failed_reference_sha256"]==
             prior["modules"][REFERENCE]["sha256"] and
         failed["completed_predecessors"]==[] and failed["predecessor_objects"]=={},
         "Original first-target strict failure differs")
    action = failed["build"]
    need(master["actions"]==[action] and action["name"]=="strict-build-0" and
         action["status"]=="failed" and action["exit_code"]==1 and
         action["wall_timeout"] is False and
         action["log_sha256"]==INPUT_BINDINGS["blocked_compile_log"]["sha256"],
         "Original reference diagnostic binding differs")
    need(all(new["modules"][name]==prior["modules"][name] for name in TARGET_MODULES),
         "An originally blocked source record changed")
    need(prior["runner_sha256"]==new["runner_sha256"]==GATE and
         prior["intake_sha256"]==new["intake_sha256"]==DED and
         prior["utility_sha256"]==new["utility_sha256"]==UTILITY and
         prior["runtime"]==new["runtime"] and prior["limits"]==new["limits"],
         "Original core proof controls differ")
    need(new["tree4_core_isolation_staging"]["prior_failed_cohort"]==fixed,
         "Source plan does not preserve the original failed cohort")

def prepare_source(c):
    first_attempt(c)
    check_source(c,"original-base",BASE,BASE_TREE)
    need(git(c,"nonshallow",["rev-parse","--is-shallow-repository"]).strip()=="false","Nonshallow source required")
    bundle = pinned(c["controls"],SOURCE_BUNDLE)
    ref = "refs/heads/e8-native-source/e8-native-0011"
    bundle_header(bundle,SOURCE,ref)
    git(c,"bundle-verify",["bundle","verify",str(bundle)])
    need(git(c,"bundle-heads",["bundle","list-heads",str(bundle)]).strip()==SOURCE+" "+ref,"Bundle heads differ")
    git(c,"bundle-fetch",["-c","transfer.fsckObjects=true","-c","fetch.fsckObjects=true",
        "-c","protocol.file.allow=always","fetch","--no-tags","--no-recurse-submodules",
        "--no-write-fetch-head",str(bundle),ref])
    git(c,"source-checkout",["checkout","--detach",SOURCE])
    check_source(c,"original-source")
    old_path = pinned(c["source_repo"],{"path":SOURCE_PLAN_PATH,"sha256":SOURCE_PLAN_SHA,"bytes":SOURCE_PLAN_BYTES})
    old = read_json(old_path)
    p = c["plan"]
    new_path = pinned(c["controls"],p["proof_plan"])
    new = read_json(new_path)
    source_paths = {n:pinned(c["controls"],b) for n,b in p["sources"].items()}
    review_paths = {n:pinned(c["controls"],b) for n,b in p["source_reviews"].items()}
    accepted,input_paths = actual_input(c,old)
    prior_blocked_cohort(c,input_paths,new)
    need(new["native_input"]==ACCEPTED,"Actual638 tuple differs")
    need(old["runner_sha256"]==new["runner_sha256"]==GATE and
         old["intake_sha256"]==B00 and new["intake_sha256"]==DED and
         new["intake_path"]==DED_PATH and
         old["utility_sha256"]==new["utility_sha256"]==UTILITY,"Proof controls differ")
    need(new["required_result_intake"]==old["required_result_intake"] and
         new["required_result_intake"]["sha256"]==DED,"Result intake differs")
    need(new["actual_intake_control"]=={"status":INTAKE_STATUS,"pairs":638,"intake_source_sha256":DED,
         **{k:ACCEPTED[k] for k in ("source_plan_sha256","intake_receipt_sha256","modules_sha256")},
         "compiler_calls":0,"checker_calls":0,"graph_queries":0},"Actual638 control metadata differs")
    allowed = {"branch","proposal_parent_commit","target_order","modules","target_counts","scope",
               "intake_path","intake_sha256","actual_intake_control","native_input",
               "tree4_core_isolation_staging"}
    need(all(old.get(k)==new.get(k) for k in set(old)|set(new) if k not in allowed),"Unsupported proof-plan change")
    need(new["branch"]==LOCAL_BRANCH and new["proposal_parent_commit"]==SOURCE,"New source branch or parent differs")
    order = new["target_order"]
    need(order==TARGET_MODULES and len(order)==8 and set(new["modules"])==set(order),
         "Only the eight originally blocked ordered core targets are allowed")
    need(p["sources"]==NEW_SOURCE_BINDINGS and p["source_reviews"]==SOURCE_REVIEWS and
         set(source_paths)==set(review_paths)=={TREE4},"Changed source/review bindings differ")
    need(all(new["modules"][n]==old["modules"][n] for n in INHERITED_MODULES),
         "An inherited Production4 or D3 summary source record changed")
    need(not set(order).intersection(accepted),"Accepted source repetition is forbidden")
    need(new["tree4_core_isolation_staging"]["mathematical_source_reviews"]==p["source_reviews"],
         "Actual independent source reviews are not bound")
    ready,seen = set(accepted),set()
    endpoint_count = 0
    def visit(name):
        if name in seen:
            return
        need(name in accepted,"Dependency missing from actual638")
        seen.add(name)
        for child in accepted[name]["imports"]:
            if child.startswith("P196."):
                visit(child)
    def scoped_endpoints(text, expected, literal=False):
        ns = re.findall(r"^\s*namespace\s+([A-Za-z0-9_.]+)\s*$", text, re.M)
        ends = re.findall(r"^\s*end\s+([A-Za-z0-9_.]+)\s*$", text, re.M)
        assert len(ns) == 1 and ends == ns
        active, resolved = None, []
        for line in text.splitlines():
            begin = re.fullmatch(r"\s*namespace\s+([A-Za-z0-9_.]+)\s*", line)
            end = re.fullmatch(r"\s*end\s+([A-Za-z0-9_.]+)\s*", line)
            printed = re.fullmatch(r"\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*", line)
            if begin:
                assert active is None
                active = begin[1]
            elif end:
                assert active == end[1]
                active = None
            elif printed:
                assert active == ns[0]
                name = printed[1] if "." in printed[1] else active+"."+printed[1]
                assert name.startswith(active+".")
                assert re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*",name[len(active)+1:])
                resolved.append(name)
            elif re.match(r"^\s*#print\b",line):
                raise ValueError("Unsupported endpoint print")
        assert active is None and resolved == expected
        assert len(set(resolved)) == len(resolved)
        assert (len(resolved) == 0) is literal
    for name in order:
        item = new["modules"][name]
        src = source_paths[name] if name in source_paths else pinned(c["source_repo"],
            {k:item[k] for k in ("path","sha256","bytes")})
        expected_path = SOURCE_PREFIX+name.replace(".","/")+".lean"
        need(item["module"]==name and item["path"]==expected_path and
             item["sha256"]==sha(src) and item["bytes"]==src.stat().st_size,"New source binding differs")
        need(item["definition_only"] is False and len(item["endpoints"])>0 and
             item["classification"]=="NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE" and
             item["new_mathematical_credit"] is True,"New endpoint/classification scope differs")
        text = src.read_text(encoding="utf-8")
        need(re.findall(r"^import (\S+)$",text,re.M)==item["imports"],"Source imports differ")
        need(re.findall(r"^set_option .+$",text,re.M)==item["options"],"Source options differ")
        scoped_endpoints(text,item["endpoints"])
        need(not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b",text),"Unacceptable source token")
        for child in item["imports"]:
            need(child.startswith("P196.") and child in ready,"Import must be accepted or an earlier exact target")
            if child in accepted:
                visit(child)
        ready.add(name)
        endpoint_count += len(item["endpoints"])
    need(new["target_counts"]=={"modules":len(order),"restoration_modules":0,"new_proof_modules":len(order),
         "literal_data_modules":0,"printed_endpoints":endpoint_count,"restored_endpoints":0,
         "new_endpoints":endpoint_count},"Target counts differ")
    need(endpoint_count==14 and len(seen)==281==
         new["tree4_core_isolation_staging"]["accepted_dependency_count"],"Endpoint/dependency count differs")
    for b in old["evidence"]+old["support_files"]:
        pinned(c["source_repo"],{k:b[k] for k in ("path","sha256","bytes")})
    for path,key in ((new["runner_path"],"runner_sha256"),(new["intake_path"],"intake_sha256"),
                     (new["utility_path"],"utility_sha256")):
        need(sha(regular(c["source_repo"],path))==new[key],"Original control bytes changed")
    pinned(c["source_repo"],new["required_result_intake"])
    need(git(c,"tools-tree",["rev-parse",SOURCE+":tools"]).strip()==TOOLS_TREE,"Source tools tree changed")
    original_tree = pinned(c["source_repo"],{"path":old["modules"][TREE4]["path"],
        "sha256":ORIGINAL_TREE_SHA,"bytes":750760})
    need(old["modules"][TREE4]["sha256"]==ORIGINAL_TREE_SHA and
         old["modules"][TREE4]["bytes"]==750760,"Original failed Tree4 source differs")
    for path in (NEW_PLAN,ORIGINAL_TREE_HISTORY):
        need(not os.path.lexists(c["source_repo"]/relative(path)),"Preserve previous source preparation")
    temporary = original_tree.with_name(original_tree.name+".tree4-repair-new")
    need(not os.path.lexists(temporary),"Preserve previous Tree4 replacement temporary")
    for label,path in input_paths.items():
        copy_file(path,c["evidence"]/("ORIGINAL_"+label.upper()+".json"))
    for index,name in enumerate((TREE4,)):
        copy_file(review_paths[name],c["evidence"]/("MATHEMATICAL_SOURCE_REVIEW_"+str(index)+".json"))
    writes = []
    saved = copy_file(original_tree,c["source_repo"]/relative(ORIGINAL_TREE_HISTORY))
    writes.append({"path":ORIGINAL_TREE_HISTORY,**saved})
    write_json(c["evidence"]/"TREE4_REPLACEMENT_INTENT.json",{
        "status":"ORIGINAL_FAILED_SOURCE_PRESERVED_BEFORE_REPLACEMENT",
        "original":{"path":old["modules"][TREE4]["path"],"sha256":ORIGINAL_TREE_SHA,"bytes":750760},
        "historical_copy":ORIGINAL_TREE_HISTORY,"replacement":new["modules"][TREE4],
        "original_failed_master_sha256":FAILED_MASTER_SHA,"new_acceptance":False})
    saved = copy_file(source_paths[TREE4],temporary)
    os.chmod(temporary,stat.S_IMODE(original_tree.lstat().st_mode))
    need(sha(original_tree)==ORIGINAL_TREE_SHA,"Original Tree4 changed before replacement")
    os.replace(temporary,original_tree)
    fd = os.open(original_tree.parent,os.O_RDONLY|os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)
    need(sha(original_tree)==saved["sha256"] and original_tree.stat().st_size==saved["bytes"],
         "Exact Tree4 replacement differs")
    writes.append({"path":new["modules"][TREE4]["path"],**saved})
    saved = copy_file(new_path,c["source_repo"]/relative(NEW_PLAN))
    writes.append({"path":NEW_PLAN,**saved})
    expected_status = {x["path"]:"??" for x in writes}
    expected_status[new["modules"][TREE4]["path"]] = " M"
    need(git_status(c,"exact-staged-inputs")==expected_status,"Unexpected source changes")
    for name in INHERITED_MODULES:
        pinned(c["source_repo"],{k:new["modules"][name][k] for k in ("path","sha256","bytes")})
    write_json(c["evidence"]/"SOURCE_INPUTS.json",{"status":"REVIEWED_SOURCES_STAGED_NOT_COMPILED",
        "files":writes,"source_reviews":p["source_reviews"],"accepted_input":ACCEPTED,
        "accepted_dependency_count":len(seen),"accepted_dependency_bindings":{n:accepted[n] for n in sorted(seen)},
        "accepted_615_records_unchanged":True,"original_passed_literal_modules":23,
        "original_literal_mathematical_endpoints":0,"unchanged_pending_source_modules":INHERITED_MODULES,
        "original_foundation_run_untouched":51731625925,"original_failed_master_sha256":FAILED_MASTER_SHA,
        "prior_failed_cohort":PRIOR_BLOCKED_COHORT,"original_eight_source_records_unchanged":True,
        "new_acceptance":False})
    return new,writes


def maintain(c,writes):
    outputs = catalog_outputs(c)
    need(not set(outputs).intersection(x["path"] for x in writes),"Sources overlap generated catalog")
    limited_source_command(c,"catalog-write",["tools/research_catalog.py","--write"],512*MIB)
    limited_source_command(c,"catalog-check",["tools/research_catalog.py","--check"],512*MIB)
    stdout = limited_source_command(c,"changed-source-check",
        ["tools/verify.py","--changed",SOURCE],2*1024**3)
    need("0 new/changed Lean file(s), 0 removed module(s); building 0 module(s); auditing 0 project(s)" in stdout and
         "[axioms] 0 endpoints checked" in stdout and "ALL CHECKS PASSED (changed files only" in stdout,
         "Changed-only metadata scope differs; no mathematical acceptance")
    agents = pinned(c["source_repo"],SOURCE_AGENTS)
    later_audits = ("audit_checkpoints","audit_preservation")
    need(all("tools/"+name+".py" not in agents.read_text(encoding="utf-8") and
        not (c["source_repo"]/"tools"/(name+".py")).exists() for name in later_audits),
        "Frozen source instructions/tools differ; review their required audits")
    limited_source_command(c,"check-references",["tools/check_references.py","--check"],512*MIB)
    need(git(c,"unchanged-tools",["diff","--name-only",SOURCE,"--","tools"])=="","Original tools changed")
    changed = git_status(c,"maintained-changes")
    need(set(changed)<=set(outputs)|{x["path"] for x in writes},"Unexpected maintenance output")
    need({x["path"] for x in writes}<=set(changed),"A staged input disappeared")
    for b in writes:
        pinned(c["source_repo"],b)
    result = {"status":"SOURCE_MAINTENANCE_PASS_ZERO_PROOF_SCOPE","source_base":SOURCE,
        "catalog_outputs":list(outputs),"catalog_sha256":CATALOG_SHA,"verify_sha256":VERIFY_SHA,
        "original_tools_tree":TOOLS_TREE,"tool_changes":0,"new_tool_tests_required":False,
        "selected_proof_modules":0,"printed_endpoints":0,"new_mathematical_acceptance":False,
        "source_snapshot_instructions":SOURCE_AGENTS,"unavailable_later_snapshot_tools":list(later_audits),
        "current_main_publication_audits":"NOT_RUN_REQUIRED_SEPARATELY_BEFORE_MAIN_INTEGRATION"}
    write_json(c["evidence"]/"SOURCE_VALIDATION.json",result)
    return changed,result


def freeze_source(c,plan,changed,validation):
    out = c["root"]/"freeze"
    need(not os.path.lexists(out),"Preserve previous freeze")
    out.mkdir()
    rows = []
    for name in sorted(changed):
        b = copy_file(regular(c["source_repo"],name),out/"changed_files"/relative(name))
        rows.append({"path":name,**b,"status_before_stage":changed[name]})
    write_json(out/"CHANGED_FILES.json",{"status":"EXACT_SOURCE_DELTA_SAVED_BEFORE_GIT_MUTATION",
        "parent":SOURCE,"files":rows,"all_original_sources_preserved":True})
    copy_file(regular(c["source_repo"],NEW_PLAN),out/"tree4_core_source_pins.json")
    need(git(c,"branch-absent",["for-each-ref","--format=%(refname)","refs/heads/"+LOCAL_BRANCH])=="",
         "Preserve previous local branch")
    git(c,"branch-create",["checkout","-b",LOCAL_BRANCH])
    names = sorted(changed)
    for i in range(0,len(names),64):
        git(c,"stage-"+str(i//64),["add","--",*names[i:i+64]])
    staged = git(c,"staged-names",["diff","--cached","--name-only","-z",SOURCE]).split("\0")
    need({x for x in staged if x}==set(names),"Git staged source differs")
    need(git(c,"unstaged",["diff","--name-only","-z"])=="","Source changed after staging")
    for b in rows:
        pinned(c["source_repo"],{k:b[k] for k in ("path","sha256","bytes")})
    git(c,"staged-diff",["diff","--cached","--binary","--no-ext-diff","--no-textconv",
        "--output="+str(out/"SOURCE_DELTA.patch"),SOURCE,"--"])
    tree = digest(git(c,"candidate-tree",["write-tree"]).strip(),40)
    write_json(out/"COMMIT_INTENT.json",{"status":"VALIDATED_SOURCE_COMMIT_INTENT",
        "parent":SOURCE,"tree":tree,"local_branch":LOCAL_BRANCH,"validation":validation,
        "proof_plan_sha256":sha(out/"tree4_core_source_pins.json"),"new_acceptance":False})
    git(c,"commit",["-c","user.name=E8 source preparation","-c","user.email=e8-source@invalid.example",
        "-c","commit.gpgsign=false","commit","--no-gpg-sign","-m",
        "Preserve only the originally blocked D3 summaries and repaired Tree4 core"])
    commit = digest(git(c,"actual-commit",["rev-parse","HEAD"]).strip(),40)
    need(git(c,"actual-parent",["rev-parse","HEAD^"]).strip()==SOURCE,"Unexpected source parent")
    check_source(c,"frozen-source",commit,tree)
    write_json(out/"ACTUAL_SOURCE_COMMIT.json",{"status":"LOCAL_SOURCE_COMMIT_CREATED_NOT_COMPILED",
        "source_commit":commit,"source_tree":tree,"parent_commit":SOURCE,"local_branch":LOCAL_BRANCH,
        "remote_ref_mutations":0,"new_acceptance":False})
    bundle = out/"tree4_core_source.bundle"
    git(c,"new-bundle",["bundle","create",str(bundle),"refs/heads/"+LOCAL_BRANCH,"^"+BASE])
    bundle_header(bundle,commit,"refs/heads/"+LOCAL_BRANCH)
    git(c,"new-bundle-verify",["bundle","verify",str(bundle)])
    need(git(c,"new-bundle-heads",["bundle","list-heads",str(bundle)]).strip()==
         commit+" refs/heads/"+LOCAL_BRANCH,"Frozen bundle heads differ")
    check_source(c,"final-source",commit,tree)
    for b in rows:
        pinned(c["source_repo"],{k:b[k] for k in ("path","sha256","bytes")})
    result = {"schema":"e8-tree4-core-source-freeze-receipt-v1","status":"REVIEWED_SOURCES_FROZEN_NOT_COMPILED",
        "source_commit":commit,"source_tree":tree,"parent_commit":SOURCE,"bundle_base":BASE,
        "branch":LOCAL_BRANCH,"bundle":{"path":bundle.name,"sha256":sha(bundle),"bytes":bundle.stat().st_size},
        "source_plan":{"path":NEW_PLAN,"sha256":sha(out/"tree4_core_source_pins.json"),
            "bytes":(out/"tree4_core_source_pins.json").stat().st_size},
        "accepted_input":ACCEPTED,"source_reviews":c["plan"]["source_reviews"],
        "changed_files_sha256":sha(out/"CHANGED_FILES.json"),"source_delta_sha256":sha(out/"SOURCE_DELTA.patch"),
        "source_validation_sha256":sha(c["evidence"]/"SOURCE_VALIDATION.json"),
        "target_count":len(plan["target_order"]),
        "printed_endpoints":sum(len(x["endpoints"]) for x in plan["modules"].values()),
        "literal_modules":0,"proof_modules":len(plan["target_order"]),
        "new_lean_or_checker_calls":0,"intake_calls":0,"predicate_or_graph_queries":0,
        "remote_ref_mutations":0,"all_new_targets_uncompiled":True,"new_acceptance":False}
    write_json(out/"FREEZE_RECEIPT.json",result)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("controls","source-repo","root","plan","plan-sha256"):
        parser.add_argument("--"+name,required=True)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Python optimization is not permitted")
    resource_limits()
    controls,repo,root = (Path(x).absolute() for x in (args.controls,args.source_repo,args.root))
    need(controls==controls.resolve() and repo==repo.resolve() and root==root.resolve(),"Aliased root")
    need(controls.is_dir() and repo.is_dir() and root.is_dir(),"Missing workflow root")
    need(repo==controls/"e8-tree4-core-source","Unexpected isolated source checkout")
    need(not root.is_relative_to(controls) and not controls.is_relative_to(root),"Overlapping work roots")
    pp = Path(args.plan).absolute()
    need(pp.is_relative_to(controls) and sha(regular(controls,pp.relative_to(controls).as_posix()))==
         digest(args.plan_sha256),"Control plan mismatch")
    plan = read_json(pp)
    need(set(plan)=={"schema","binding_status","repository","branch","workflow_path","runner",
        "sources","proof_plan","source_reviews","source_bundle","accepted_map","accepted_receipt",
        "accepted_input_plan","parent_map","original_transport","blocked_master","blocked_source_plan",
        "blocked_compile_log","limits"},"Unexpected control fields")
    need(plan["schema"]=="e8-tree4-core-source-prepare-v1" and plan["binding_status"]=="FROZEN_READY","Unbound controls")
    need(plan["repository"]==REPO and plan["branch"]==BRANCH and plan["workflow_path"]==WORKFLOW,"Control lane mismatch")
    need(plan["source_bundle"]==SOURCE_BUNDLE and plan["proof_plan"]==PROOF_PLAN_BINDING and
         all(plan[k]==v for k,v in INPUT_BINDINGS.items()) and plan["limits"]==LIMITS,
         "Fixed original input, source or metadata limits differ")
    need(pinned(controls,plan["runner"])==Path(__file__).resolve(),"Runner identity differs")
    for key in ("proof_plan","source_bundle",*INPUT_BINDINGS):
        pinned(controls,plan[key])
    for key in ("sources","source_reviews"):
        expected = NEW_SOURCE_BINDINGS if key=="sources" else SOURCE_REVIEWS
        need(plan[key]==expected,"Fixed one-source/review mapping required")
        for binding in plan[key].values():
            pinned(controls,binding)
    need(os.environ.get("GITHUB_REPOSITORY")==REPO and os.environ.get("GITHUB_REF_NAME")==BRANCH and
         os.environ.get("GITHUB_RUN_ATTEMPT")=="1" and os.environ.get("GITHUB_EVENT_NAME")=="push" and
         os.environ.get("GITHUB_JOB")=="source-prepare","Wrong original workflow context")
    run = os.environ.get("GITHUB_RUN_ID","")
    need(re.fullmatch(r"[1-9][0-9]{0,19}",run),"Bad actual run ID")
    context = {"repository":REPO,"branch":BRANCH,"workflow_path":WORKFLOW,
        "workflow_source_commit":digest(os.environ.get("GITHUB_SHA",""),40),"run_id":run,"run_attempt":"1"}
    evidence = root/"evidence"
    need(evidence.is_dir() and evidence==evidence.resolve(),"Evidence root missing")
    preflight = read_json(regular(root,"evidence/JOB_STARTED.json"))
    need(preflight["wrapper_plan_sha256"]==args.plan_sha256 and preflight["context"]==context,"Preflight differs")
    c = {"controls":controls,"source_repo":repo,"root":root,"evidence":evidence,
         "context":{"context":context},"plan":plan,"phase":"freeze"}
    record = {"status":"STARTED_SOURCE_ONLY","context":context,"proof_calls":0,"intake_calls":0,
              "predicate_queries":0,"remote_ref_mutations":0}
    write_json(evidence/"EXECUTION.json",record)
    try:
        new,writes = prepare_source(c)
        changed,validation = maintain(c,writes)
        result = freeze_source(c,new,changed,validation)
        record.update(status="SOURCE_FREEZE_PASS_NOT_COMPILED",result=result)
    except BaseException as error:
        record.update(status="SOURCE_FREEZE_FAILED_PRESERVED",error_type=type(error).__name__,
                      error=str(error)[:1500])
        raise
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)
        write_json(evidence/"EXECUTION.json",record,replace=True)
        rows = inventory(evidence)
        write_json(root/"EVIDENCE_INVENTORY.json",{"files":rows,"source_only":True})
    print(json.dumps(result,sort_keys=True))


if __name__=="__main__":
    main()
