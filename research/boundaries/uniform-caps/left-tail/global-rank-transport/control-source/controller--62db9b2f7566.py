#!/usr/bin/env python3
"""One unchanged zero-entry global-rank transport source with separately adopted continuation authority.

SOURCE_ONLY_REVIEW_REQUIRED. No repository mutation is performed by this runner.
The prior recurrent-collar HTTP403 cause remains unresolved; its zero-entry sources remain excluded.
All existing providers are copied without compilation or replay, with their original qualifications.
Root alone may stage and activate this file.
"""
import base64
import gzip
import datetime
import email.utils
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import subprocess
import sys
import tarfile
import time
import urllib.error
import urllib.request
import urllib.parse
import zipfile
import zlib

REPO = "taco-jpg/p196-algorithm"
API = "https://api.github.com/repos/" + REPO
MANIFEST_PATH = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else Path(__file__).with_name("MANIFEST.json")
M = json.loads(MANIFEST_PATH.read_text())
PREFIX = "research/checkpoints/ffba-left-tail-verified52/root361-global-rank-transport-zero-entry-continuation"
BRANCH = "main"
RUN = os.environ["GITHUB_RUN_ID"]
HEAD = os.environ["GITHUB_SHA"]
TOKEN = os.environ["GITHUB_TOKEN"]
ROOT = Path(os.environ["RUNNER_TEMP"]) / ("ffba-global-rank-transport-zero-entry-continuation-" + RUN)
EVIDENCE = ROOT / "evidence"
CONTEXT = ROOT / "context"
PACKAGES = ROOT / "artifact_packages"
METADATA = ROOT / "compact_metadata"
for directory in (EVIDENCE, CONTEXT, PACKAGES, METADATA):
    directory.mkdir(parents=True, exist_ok=False)
PASS = "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
OWNER_ANCHOR = 8252230249
CLAIM_MARKER = "FFBA_GLOBAL_RANK_TRANSPORT_ZERO_ENTRY_CONTINUATION_HOSTED_RESERVED"
TARGET_SOURCES = ("b6f7f2f079dbc52acf95d6ee2f5681aff129c812",)
ACTIVATION_PATH = PREFIX + "/ACTIVATE.json"
RUNTIME_ROOT = None
CHECKER_PATH = None
CHECKER_BINARY_ID = None
STANDARD_FILES = []
CREATED_PROCESSES = {}
PINNED_RUNTIME = {
    "version": "4.19.0",
    "asset_url": "https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst",
    "lean_binary_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
}
PINNED_CHECKER = {
    "repository": "https://github.com/leanprover/lean4checker",
    "commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
    "tag": "v4.19.0",
}
PINNED_LIMITS = {"per_process_seconds": 1200, "address_space_bytes": 8589934592, "threads": 1}
UPLOADER_COMMIT = "ea165f8d65b6e75b540449e92b4886f43607fa02"
PROVIDER_PINS = {}
INITIAL_PROVIDER_MODULES = set()
TARGETS = []
CATALOG = None
PROVIDERS = None
OUTCOMES = {}
SOURCE_BYTES = {}
RECEIPT_CACHE = {}
NATIVE_INLINE_CACHE = {}
ARTIFACT_HISTORY = []
UPLOADER = None
CURRENT_RECORD = None
CURRENT_INDEX = None
NETWORK_BLOCKED = None
API_REQUESTS = 0
ACTIVE_PROCESS = None
STOP_SIGNAL = None
COHORT_STARTED = time.monotonic()
JOB_DEADLINE = 0
ENTRY_CUTOFF = 0
HTTP_METADATA_DEADLINE = None
SUMMARY = {
    "schema": "FFBA_TRANSPORT_ZERO_ENTRY_CONTINUATION_RESULT_V1",
    "run_id": RUN, "head": HEAD, "branch": BRANCH,
    "status": "PREPARING", "targets": [], "original_202_reentry": False, "accepted_provider_compiles": 0,
    "accepted_provider_replays": 0, "source_entry_claims_for_blocked_targets": 0,
    "original_layer15": "COLLECTED_ONCE_EXIT0_PASS_SUMMARY_OBJECT_RECEIPT_REVALIDATION_SEPARATE_NOT_REENTERED",
    "original_native61": "NOT_REENTERED",
    "local_refutation_does_not_establish_P196": True, "p196_impossibility_claims": 0,
}

PROVIDER_ROOTS = ("P196.CarrySwitchGlobalRank",)
EXCLUDED_PRIOR_SOURCES = ("ff757ba480beff4a76ad03a2d6b368e235f6de9e", "fa94213c3d10530f50330b157349c529443bee13", "47b6f6b82d4592663ee8cc3f77b71cac7a3880d3", "6ab2122ed38cae13d168bf7dceae145031444ab2", "8fb982b7b529e596c9efcbb042e1ebdc06c38f2a", "fe56594243e8da4d78bed368abf4e62a2c21c65b", "819d42ea27ccca785917dab9d58b7ce9973a7a41", "332ee5edce5b6a054738fc04c453872647254d3a", "dbe843ed77be6b1cf5a6aa39140c39296903728d", "14f2f968569289ecee9c3d7423af3b1202bdf4fe", "7698d0102016762e108876bf461522e678d01196", "b4308dea1e8d7f2cb9670c5a7fd265fa1108179b", "73569257c839bbec34b0392efc60f2dc3aa2ffc9", "9670e96b77b167c676142e515e626a68fd6b5786", "eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a", "f694969e11ab046c93140c2fe7fb4a35d78ff237", "97518ccec98b72862be055862778f7a678c2c05f")
ROOT_BINDINGS = {}
GLOBAL_ENTRY_PREFIX = "research/checkpoints/ffba-left-tail-verified52/original_source_entries"
CONTINUATION_PREFIX = "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations"
ROOT_ADMISSION_BEGIN = "<!-- FFBA_ROOT_TRANSPORT_ZERO_ENTRY_CONTINUATION_ADMISSIONS_V1 -->"
ROOT_ADMISSION_END = "<!-- /FFBA_ROOT_TRANSPORT_ZERO_ENTRY_CONTINUATION_ADMISSIONS_V1 -->"
ZERO_ENTRY_CONTROLLER_BYTES = None
ZERO_ENTRY_AUTHORITIES = {}
ZERO_ENTRY_POLICY = {
    "schema": "FFBA_TRANSPORT_ZERO_ENTRY_CONTINUATION_POLICY_V1",
    "original_run_id": 53017692821,
    "original_job_id": 164162847234,
    "original_head": "3c8457b3e3005fb1ef04e6aa990253a9e95f4642",
    "original_workflow_id": 475965870,
    "original_workflow_path": ".github/workflows/ffba-root361-global-rank-transport-artifact-only.yml",
    "original_job_name": "FFBA global rank transport artifact-only",
    "original_owner_anchor": 8252230249,
    "original_claim_marker": "FFBA_GLOBAL_RANK_TRANSPORT_ARTIFACT_ONLY_HOSTED_RESERVED",
    "original_binding_schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
    "original_admission_schema": "FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1",
    "original_admission_begin": "<!-- FFBA_ROOT_GLOBAL_RANK_CREATE_FILE_ADMISSIONS_V1 -->",
    "original_admission_end": "<!-- /FFBA_ROOT_GLOBAL_RANK_CREATE_FILE_ADMISSIONS_V1 -->",
    "continuation_binding_schema": "FFBA_ROOT_CONNECTOR_TRANSPORT_ZERO_ENTRY_CONTINUATION_FILE_V1",
    "continuation_admission_schema": "FFBA_ROOT_TRANSPORT_ZERO_ENTRY_CONTINUATION_ADMISSIONS_V1",
    "continuation_entry_schema": "FFBA_TRANSPORT_ZERO_ENTRY_CONTINUATION_NATIVE_ENTRY_V1",
    "continuation_receipt_schema": "FFBA_ROOT361_TRANSPORT_ZERO_ENTRY_CONTINUATION_TARGET_V1",
    "original_global_prefix": "research/checkpoints/ffba-left-tail-verified52/original_source_entries",
    "continuation_global_prefix": "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations",
    "maximum_total_selected_source_native_entries": 1,
    "recursive_continuation": False,
    "original_file_mutation": False,
    "source_identity_change": False,
    "pins": {
        "adoption": {
            "bytes": 4117,
            "sha256": "9269bc30d1542f1468b4184069b7ae76b45e5d29f430ffe6640d0cf8902a92d1",
            "git_blob": "8899251f284967e6593d12a4cd9144948c1548fb"
        },
        "original_controller": {
            "bytes": 146638,
            "sha256": "1aed54ec7c1d3a2cac99b602ae222f368a22cf43970a7565ef1bed992e794cc4",
            "git_blob": "080e4a8bddcb41c6bfa2d6cf36a93ab5cb8dc4be"
        },
        "original_manifest": {
            "bytes": 41033,
            "sha256": "0b6cd688750d6a08c0f591acab6e6882db299d2a7bac4ceacb6db5e3824b0ce1",
            "git_blob": "36652d9195f82f165c1744fe06afa5ebb198e935"
        },
        "original_custody": {
            "bytes": 56155,
            "sha256": "c61b8513830e9425f0573e1f6ffbac08565919843aef6d49d58220f096c0ec2d",
            "git_blob": "25008a792e6871f1aa0c1f9e9ed8bbd3841bb759"
        },
        "terminal_metadata": {
            "bytes": 21742,
            "sha256": "09c1ab250b62f1ed71237871ca70a81b494b415e7825cc38cfe9f5f34f6b0cb0",
            "git_blob": "ff8c4cdc4b28d53278517d06c06fc1f87c47ec48"
        },
        "terminal_summary": {
            "bytes": 9862,
            "sha256": "725631fa15540fc038c3b3c1f87b33dd10cf052f37a588860761d894c7728227",
            "git_blob": "d64150be87dfb0aac09c003bd34e87ef8047e607"
        },
        "failure_analysis": {
            "bytes": 19271,
            "sha256": "b454ed2666aab8e3f59ac6ba378184669c66d2cb0265bb1c85ae63091a14a7b5",
            "git_blob": "b1069f2d823b75921ffcacff6cf2ac0c54b204e0"
        }
    },
    "source_contracts": [
        {
            "module": "P196.CarrySwitchGlobalRankTransport",
            "source": {
                "bytes": 4525,
                "sha256": "7acd6230b532f85af7f4d43d6fd5219d77f28553d471cf6cfbe79862871a73ca",
                "git_blob": "b6f7f2f079dbc52acf95d6ee2f5681aff129c812"
            },
            "ordered_audits": [
                "N152CarrySeparation.CarrySwitchGlobalRankTransport.extends_reverse_of_rank_le",
                "N152CarrySeparation.CarrySwitchGlobalRankTransport.maximal_profile_of_rank_bound",
                "N152CarrySeparation.CarrySwitchGlobalRankTransport.global_rank_transport"
            ],
            "original_binding_identity": {
                "bytes": 3800,
                "sha256": "0e594f832f82334ce343943fbec960f2aab2dc216cefb3a408f94c8e84a926a5",
                "git_blob": "eb6d960e59a78500459a50296d87baa1a1c1c94b"
            },
            "original_binding_commit": "7a202b8ac0f0327632d82a1876a78ab3220d7a04",
            "original_global_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/b6f7f2f079dbc52acf95d6ee2f5681aff129c812.json",
            "original_binding_schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
            "original_run_id": 53017692821,
            "original_run_id_type": "JSON_NUMBER_PRESERVED_EXACTLY",
            "original_head": "3c8457b3e3005fb1ef04e6aa990253a9e95f4642",
            "original_manifest": {
                "bytes": 41033,
                "sha256": "0b6cd688750d6a08c0f591acab6e6882db299d2a7bac4ceacb6db5e3824b0ce1",
                "git_blob": "36652d9195f82f165c1744fe06afa5ebb198e935"
            },
            "proposed_once_only_continuation_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/b6f7f2f079dbc52acf95d6ee2f5681aff129c812.json"
        }
    ],
    "root_preparation_contract": {
        "unchanged_source": True,
        "unchanged_module": "P196.CarrySwitchGlobalRankTransport",
        "unchanged_audits": [
            "N152CarrySeparation.CarrySwitchGlobalRankTransport.extends_reverse_of_rank_le",
            "N152CarrySeparation.CarrySwitchGlobalRankTransport.maximal_profile_of_rank_bound",
            "N152CarrySeparation.CarrySwitchGlobalRankTransport.global_rank_transport"
        ],
        "unchanged_three_copied_providers": True,
        "unchanged_runtime_checker_limits_denial_rules": True,
        "old_original_files_immutable": True,
        "old_original_response_preserved": True,
        "new_global_create_only_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/b6f7f2f079dbc52acf95d6ee2f5681aff129c812.json",
        "path_selected_by_run_id": False,
        "new_push_attempt1_required": True,
        "new_probe_and_complete_context_required": True,
        "new_supported_create_file_original_response_required": True,
        "new_binding_and_admission_run_id_type": "string",
        "raw_JSON_only": True,
        "exact_old_evidence_and_current_authorities_revalidated_before_each_native_stage": True,
        "total_source_native_entry_maximum": 1,
        "old_job_rerun": False,
        "recursive_continuation": False,
        "source_churn": False,
        "existing_path_overwrite": False
    },
    "original_log": {
        "bytes": 90619,
        "sha256": "04401188b60f4c4bd493275ce1719ed151cb93c477b6c25106aef55dcf7a9ab5",
        "git_blob": "1568f15ddb2b825a7d68aae0e39d1884ef918c29"
    },
    "original_checkpoint": "f6779b40bb77ade724c14dd0f1eaf82ab0deb865",
    "per_native_guard_metadata_seconds": 60,
    "reused_continuation_controller": {
        "bytes": 133525,
        "sha256": "637dcc0d0e65653474e34e2388fc102e90d4999dcf48f792cc6f13072e02db1e",
        "git_blob": "f56e428d4114538c20b9a1a128307ccf980ed222"
    },
    "reused_continuation_peer": {
        "bytes": 63090,
        "sha256": "e44110d5984d4dfcd9578e83f6e8d62a73e096fd7336d4bbe10cebe111e87985",
        "git_blob": "0e285df07a4da8db557db7dfd85b2efd431dd7f2"
    },
    "reused_continuation_peer_API": {
        "bytes": 1415336,
        "sha256": "6133211b2c0d8344de94f50e556aa2d2e2e158191f37cf76c74b24b407793326",
        "git_blob": "b689ce10ec99eca6afe70e227f5e0c5fdebbe5c8"
    }
}
LIVE_ANCHOR_BODY = ""
RUN_METADATA = None
ACTUAL_JOB = None
CONTROL_STAGE = "INITIALIZATION"
FRAME_BYTES = 0
TARGET_SPECS = [
    {
        "module": "P196.CarrySwitchGlobalRankTransport",
        "source": {
            "bytes": 4525,
            "sha256": "7acd6230b532f85af7f4d43d6fd5219d77f28553d471cf6cfbe79862871a73ca",
            "git_blob": "b6f7f2f079dbc52acf95d6ee2f5681aff129c812"
        },
        "audits": [
            "N152CarrySeparation.CarrySwitchGlobalRankTransport.extends_reverse_of_rank_le",
            "N152CarrySeparation.CarrySwitchGlobalRankTransport.maximal_profile_of_rank_bound",
            "N152CarrySeparation.CarrySwitchGlobalRankTransport.global_rank_transport"
        ],
        "imports": [
            "P196.CarrySwitchGlobalRank"
        ],
        "verification_scope": "PUBLIC_THEOREM_AUDITS",
        "proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
        "predecessor": None
    }
]


def ident(data):
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }


def checked(data, expected, label):
    actual = ident(data)
    for k in ("bytes", "sha256", "git_blob"):
        if k in expected and actual[k] != expected[k]:
            raise RuntimeError(label + ": identity mismatch " + k)
    return actual


def write_json(name, value):
    path = EVIDENCE / name
    path.parent.mkdir(parents=True, exist_ok=True)
    data = (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()
    path.write_bytes(data)
    return ident(data)


def blob(sha):
    result = api("/git/blobs/" + sha)
    data = base64.b64decode(result["content"], validate=False)
    checked(data, {"git_blob": sha}, "Git blob")
    return data


def module_path(module, suffix):
    if not re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", module):
        raise RuntimeError("Invalid project module path")
    return CONTEXT.joinpath(*module.split(".")).with_suffix(suffix)


def limit_child():
    resource.setrlimit(resource.RLIMIT_AS, (M["limits"]["address_space_bytes"],) * 2)
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def required_run(label, argv, cwd, env, bounded=False):
    global NETWORK_BLOCKED
    r = run_process(label, argv, cwd, env, bounded)
    if r["exit_code"] != 0:
        logs = r["stdout"] + "\n" + r["stderr"]
        if re.search(r"\b(?:HTTP|status|error|response)\b[^\n]*\b(?:401|403|429)\b|rate limit exceeded|secondary rate limit", logs, re.I):
            NETWORK_BLOCKED = {"transport": "public_setup_process", "label": label,
                               "status": "LITERAL_AUTH_OR_RATE_TEXT_OBSERVED_NO_HTTP_CODE_INFERRED",
                               "action": "STOP_ALL_NETWORK_AND_NEW_SOURCE_ENTRIES_NO_RETRY",
                               "observed_at": time.time()}
            write_json("network_backoff.json", NETWORK_BLOCKED)
            print("FFBA_SETUP_TRANSPORT_BLOCK " + json.dumps(NETWORK_BLOCKED), flush=True)
        raise RuntimeError(label + " failed; see exact process receipt")
    return r


def literal_strings(value):
    if isinstance(value, str):
        yield value
    elif isinstance(value, dict):
        for v in value.values():
            yield from literal_strings(v)
    elif isinstance(value, list):
        for v in value:
            yield from literal_strings(v)


def audit_output(result, expected):
    reports = []
    text = result["stdout"] + "\n" + result["stderr"]
    pattern = r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for match in re.finditer(pattern, text, re.S):
        axioms = [] if match.group(2) is None else [x.strip() for x in match.group(2).split(",") if x.strip()]
        reports.append({"name": match.group(1), "axioms": axioms})
    passed = (
        result["exit_code"] == 0 and not result["wall_timeout"]
        and [r["name"] for r in reports] == expected
        and all(set(r["axioms"]) <= set(M["allowed_axioms"]) for r in reports)
    )
    return {"passed": passed, "reports": reports, "expected": expected}


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def download_public(url, destination, expected=None):
    network_allowed()
    safe_url = urllib.parse.urlsplit(url)
    context = {"method": "GET", "host": safe_url.hostname,
               "path": safe_url.path, "stage": CONTROL_STAGE, "token_forwarded": False}
    try:
        with HttpWallDeadline(300):
            with urllib.request.urlopen(urllib.request.Request(url, headers={
                "User-Agent": "FFBA-Root361-artifact-only-original-check"
            }), timeout=300) as response, destination.open("xb") as output:
                total = 0
                while True:
                    chunk = response.read(1024 * 1024)
                    if not chunk:
                        break
                    total += len(chunk)
                    limit = expected["bytes"] if expected else 1024 * 1024 * 1024
                    if total > limit:
                        raise RuntimeError("Public download exceeds its finite original size bound")
                    output.write(chunk)
    except urllib.error.HTTPError as exc:
        observe_http_failure(exc, context)
        raise
    if expected:
        actual_bytes = destination.stat().st_size
        h = hashlib.sha256()
        with destination.open("rb") as inp:
            for chunk in iter(lambda: inp.read(1024 * 1024), b""):
                h.update(chunk)
        if actual_bytes != expected["bytes"] or h.hexdigest() != expected["sha256"]:
            raise RuntimeError("Downloaded immutable artifact identity mismatch")


def run_process(label, argv, cwd, env, bounded=True):
    global ACTIVE_PROCESS
    start = time.monotonic()
    intent = {
        "label": label, "argv": [str(x) for x in argv], "cwd": str(cwd),
        "status": "ABOUT_TO_CREATE_PROCESS", "wall_time": time.time(),
        "limits": M["limits"] if bounded else {"seconds": 1200},
    }
    write_json("intents/" + label + ".json", intent)
    outpath, errpath = EVIDENCE / (label + ".stdout.txt"), EVIDENCE / (label + ".stderr.txt")
    timeout = False
    with outpath.open("xb") as out, errpath.open("xb") as err:
        p = subprocess.Popen([str(x) for x in argv], cwd=cwd, env=env, stdout=out, stderr=err,
            start_new_session=True, preexec_fn=limit_child if bounded else None)
        ACTIVE_PROCESS = p
        CREATED_PROCESSES[label] = {"pid": p.pid, "process_created": True}
        intent.update({"status": "PROCESS_CREATED_RESULT_UNCOLLECTED", "pid": p.pid})
        write_json("intents/" + label + ".json", intent)
        try:
            code = p.wait(timeout=1200)
        except subprocess.TimeoutExpired:
            timeout = True
            os.killpg(p.pid, signal.SIGKILL)
            code = p.wait(timeout=30)
    ACTIVE_PROCESS = None
    result = {
        "label": label, "argv": [str(x) for x in argv], "cwd": str(cwd), "pid": p.pid,
        "exit_code": code, "wall_timeout": timeout, "elapsed_seconds": time.monotonic() - start,
        "stdout": outpath.read_text(errors="replace"), "stderr": errpath.read_text(errors="replace"),
        "stdout_identity": ident(outpath.read_bytes()), "stderr_identity": ident(errpath.read_bytes()),
        "status": "COLLECTED", "process_created": True,
    }
    write_json("processes/" + label + ".json", result)
    return result


def assert_runtime_integrity():
    if RUNTIME_ROOT is None or len(STANDARD_FILES) != 1471:
        raise RuntimeError("Runtime identity inventory is unavailable")
    check_file(RUNTIME_ROOT / "bin" / "lean",
               {"sha256": PINNED_RUNTIME["lean_binary_sha256"]}, "Pinned Lean executable")
    seen = set()
    for item in STANDARD_FILES:
        relative = item["path"]
        if not relative.startswith("lib/lean/") or not relative.endswith(".olean") or ".." in relative.split("/") or relative in seen:
            raise RuntimeError("Invalid standard object identity path")
        seen.add(relative)
        check_file(RUNTIME_ROOT / relative, item, "Pinned standard object")
    if CHECKER_BINARY_ID is not None:
        check_file(CHECKER_PATH, CHECKER_BINARY_ID, "SAME official checker executable")
    return {"standard_object_count": len(seen), "standard_catalog": M["standard_object_catalog"],
            "lean_sha256": PINNED_RUNTIME["lean_binary_sha256"],
            "checker_identity": CHECKER_BINARY_ID, "status": "EXACT"}


def setup_runtime():
    global RUNTIME_ROOT, CHECKER_PATH, CHECKER_BINARY_ID
    archive = ROOT / "lean.tar.zst"
    download_public(M["runtime"]["asset_url"], archive)
    env = clean_environment()
    required_run("runtime-extract", ["tar", "--zstd", "-xf", archive, "-C", ROOT], ROOT, env)
    runtime = ROOT / "lean-4.19.0-linux"
    RUNTIME_ROOT = runtime
    assert_runtime_integrity()
    lean = runtime / "bin" / "lean"
    checked(lean.read_bytes(), {"sha256": M["runtime"]["lean_binary_sha256"]}, "Pinned Lean binary")
    env["PATH"] = str(runtime / "bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_PATH"] = str(CONTEXT) + os.pathsep + str(runtime / "lib" / "lean")
    version = required_run("runtime-version", [lean, "--version"], CONTEXT, env)
    if "version 4.19.0" not in version["stdout"]:
        raise RuntimeError("Wrong Lean version")
    checker_dir = ROOT / "lean4checker"
    required_run("checker-clone", ["git", "clone", "--quiet", "--depth", "1", "--branch",
        M["checker"]["tag"], M["checker"]["repository"], checker_dir], ROOT, env)
    pin = required_run("checker-pin", ["git", "rev-parse", "HEAD"], checker_dir, env)
    if pin["stdout"].strip() != M["checker"]["commit"]:
        raise RuntimeError("Wrong official checker commit")
    build_env = dict(env)
    build_env.pop("LEAN_PATH", None)
    required_run("checker-build", ["lake", "build", "lean4checker"], checker_dir, build_env)
    checker = checker_dir / ".lake" / "build" / "bin" / "lean4checker"
    if not checker.is_file():
        raise RuntimeError("Official checker binary absent")
    CHECKER_PATH = checker
    CHECKER_BINARY_ID = file_identity(checker)
    write_json("runtime_identity.json", {
        "lean": ident(lean.read_bytes()), "version": version["stdout"],
        "checker": ident(checker.read_bytes()), "checker_commit": M["checker"]["commit"],
        "runtime_archive": {"bytes": archive.stat().st_size},
        "standard_object_catalog": M["standard_object_catalog"],
        "standard_objects": 1471,
    })
    return lean, checker, env



def request_stop(signum, frame):
    global STOP_SIGNAL
    STOP_SIGNAL = signum
    if ACTIVE_PROCESS is not None:
        try:
            os.killpg(ACTIVE_PROCESS.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass

def live_claim():
    global LIVE_ANCHOR_BODY
    network_allowed()
    body = api("/issues/comments/" + str(OWNER_ANCHOR))["body"]
    if CLAIM_MARKER not in body or ident(MANIFEST_PATH.read_bytes())["git_blob"] not in body:
        raise RuntimeError("The exact live cohort reservation is no longer active")
    LIVE_ANCHOR_BODY = body


def pinned_json(pin, label):
    if not all(k in pin for k in ("git_blob", "bytes", "sha256")):
        raise RuntimeError(label + ": incomplete immutable pin")
    if pin["git_blob"] not in RECEIPT_CACHE:
        raw = blob(pin["git_blob"])
        checked(raw, pin, label)
        RECEIPT_CACHE[pin["git_blob"]] = (json.loads(raw), raw)
    value, raw = RECEIPT_CACHE[pin["git_blob"]]
    checked(raw, pin, label)
    return value, raw

def file_identity(path):
    count = path.stat().st_size
    sh = hashlib.sha256()
    gh = hashlib.sha1(b"blob " + str(count).encode() + b"\0")
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            sh.update(chunk)
            gh.update(chunk)
    return {"bytes": count, "sha256": sh.hexdigest(), "git_blob": gh.hexdigest()}

def check_file(path, expected, label):
    result = file_identity(path)
    for key in ("bytes", "sha256", "git_blob"):
        if key in expected and result[key] != expected[key]:
            raise RuntimeError(label + ": file identity mismatch " + key)
    return result

def clean_environment():
    env = dict(os.environ)
    for key in list(env):
        if key == "GITHUB_TOKEN" or key.startswith("ACTIONS_") or key.startswith("INPUT_"):
            env.pop(key, None)
        elif key.startswith("GIT_TRACE") or key in ("GIT_CURL_VERBOSE", "NODE_DEBUG", "RUNNER_DEBUG"):
            env.pop(key, None)
    return env


def install_provider(module, source, obj, source_expected, object_expected, imports, origin):
    si = checked(source, source_expected, module + " source")
    oi = checked(obj, object_expected, module + " object")
    if re.findall(r"^import\s+(\S+)\s*$", source.decode(), re.M) != imports:
        raise RuntimeError("Provider source import mismatch")
    sp, op = module_path(module, ".lean"), module_path(module, ".olean")
    if sp.exists() or op.exists() or module in PROVIDER_PINS:
        raise RuntimeError("Duplicate provider destination")
    sp.parent.mkdir(parents=True, exist_ok=True)
    sp.write_bytes(source)
    op.write_bytes(obj)
    PROVIDER_PINS[module] = {"source": si, "object": oi, "imports": imports, "origin": origin}
    INITIAL_PROVIDER_MODULES.add(module)
    return {"module": module, **PROVIDER_PINS[module]}

def assert_provider_integrity():
    for module, pin in PROVIDER_PINS.items():
        check_file(module_path(module, ".lean"), pin["source"], module + " source")
        check_file(module_path(module, ".olean"), pin["object"], module + " object")

def download_exact_donor(donor):
    global API_REQUESTS
    expected = donor["outer_archive"]
    metadata = api("/actions/artifacts/" + str(donor["artifact_id"]))
    if metadata["expired"] or metadata["size_in_bytes"] != expected["bytes"]:
        raise RuntimeError("Original donor unavailable or changed")
    if metadata.get("digest") != "sha256:" + expected["sha256"]:
        raise RuntimeError("Original donor digest mismatch")
    if metadata["workflow_run"]["id"] != donor["run"] or metadata["workflow_run"]["head_sha"] != donor["head"]:
        raise RuntimeError("Original donor run/head mismatch")
    if metadata["name"] != donor["artifact_name"]:
        raise RuntimeError("Original donor name mismatch")
    write_json("donors/" + donor["donor_id"] + ".json", metadata)
    network_allowed()
    if API_REQUESTS >= 750:
        raise RuntimeError("Finite read-only REST budget exhausted")
    API_REQUESTS += 1
    path = "/actions/artifacts/" + str(donor["artifact_id"]) + "/zip"
    context = {"sequence": API_REQUESTS, "method": "GET", "host": "api.github.com",
               "path": path, "stage": CONTROL_STAGE}
    request = urllib.request.Request(API + path, method="GET",
        headers={"Authorization": "Bearer " + TOKEN, "User-Agent": "FFBA-Root361-artifact-only-original-check"})
    location = None
    try:
        with HttpWallDeadline(120):
            urllib.request.build_opener(NoRedirect).open(request, timeout=120)
    except urllib.error.HTTPError as exc:
        if exc.code in (301, 302, 303, 307, 308):
            location = exc.headers.get("Location")
        else:
            observe_http_failure(exc, context)
            raise
    if not location or urllib.parse.urlsplit(location).scheme != "https":
        raise RuntimeError("Missing secure original donor redirect")
    destination = ROOT / ("donor-" + donor["donor_id"] + ".zip")
    download_public(location, destination, expected)
    return destination


def unique_zip_member(archive, suffix, expected, output=None):
    if suffix.startswith("/") or ".." in suffix.split("/"):
        raise RuntimeError("Unsafe immutable archive suffix")
    matches = [i for i in archive.infolist()
               if i.filename == suffix or i.filename.endswith("/" + suffix)]
    if len(matches) != 1:
        raise RuntimeError("Archive member is absent or nonunique: " + suffix)
    item = matches[0]
    mode = (item.external_attr >> 16) & 0o170000
    if item.is_dir() or mode not in (0, 0o100000) or item.file_size != expected["bytes"]:
        raise RuntimeError("Wrong archive member type or size")
    if output is None:
        data = archive.read(item)
        checked(data, expected, "Exact selected archive member")
        return data
    with archive.open(item) as inp, output.open("xb") as out:
        shutil.copyfileobj(inp, out, 1024 * 1024)
    check_file(output, expected, "Exact inner provider archive")
    return output

def identity_fields_match(actual, expected, label):
    for key in ("bytes", "sha256", "git_blob"):
        if key in expected and actual.get(key) != expected[key]:
            raise RuntimeError(label + ": literal identity differs")

def validate_old_audit(reports, names):
    if [r["name"] for r in reports] != names:
        raise RuntimeError("Original receipt ordered audit-name mismatch")
    for report in reports:
        axioms = report.get("axioms", report.get("axioms_in_reported_order"))
        if not isinstance(axioms, list) or not set(axioms) <= set(M["allowed_axioms"]):
            raise RuntimeError("Original receipt audit contains unapproved axioms")

def validate_root_file_owned_entry(provider, receipt, runtime):
    route, _ = pinned_json(provider["root_file_copy_route"], "Original V2 copy route")
    custody, _ = pinned_json(provider["root_creation_custody"], "Original Root create-file custody")
    terminal, _ = pinned_json(provider["original_terminal_metadata"], "Original terminal run metadata")
    original_manifest, _ = pinned_json(provider["original_manifest"], "Original V2 frozen manifest")
    binding, binding_raw = pinned_json(provider["original_binding_identity"], "Original V2 binding bytes")
    if (route["schema"] != "FFBA_ROOT_BOUND_ORIGINAL_OBJECT_COPY_ROUTE_V2"
            or route["status"] != "ORIGINAL_THREE_GATE_PASS_COPY_ONLY_NO_REPLAY"
            or route["module"] != provider["module"] or route["imports"] != provider["imports"]
            or route["receipt"] != provider["receipt"] or route["source"] != provider["source"]
            or route["object"] != provider["object"] or route["original_entry"] != receipt["original_entry"]
            or route["compile_carrier"] != receipt["compile_carrier"]
            or route["result_carrier"] != receipt["final_carrier"]
            or route["runtime_integrity_before"] != receipt["runtime_integrity_before"]
            or route["runtime_integrity_after"] != receipt["runtime_integrity_after"]
            or route["exact_ordered_audit_names"] != provider["exact_ordered_audit_names"]
            or route["inline_reports"] != provider["recorded_audit_reports"]
            or route["imported_reports"] != provider["recorded_imported_audit_reports"]
            or route["runtime_leaf"]["identity"] != provider["runtime_receipt"]
            or route["original_binding_file"]["identity"] != provider["original_binding_identity"]):
        raise RuntimeError("Original V2 source/object/receipt/copy route differs")
    original = route["original"]
    if (str(original["run_id"]) != str(provider["original_run_id"]) or original["attempt"] != 1
            or original["head"] != provider["original_head"]
            or original["job_id"] != provider["original_job_id"]
            or original["manifest"] != provider["original_manifest"]
            or original["controller"] != provider["original_controller"]
            or original["root_creation_custody"] != provider["root_creation_custody"]
            or original["root_terminal_metadata"] != provider["original_terminal_metadata"]):
        raise RuntimeError("Original V2 run and custody pins differ")
    if (original_manifest["status"] != "ROOT_FROZEN_FOR_ONE_EXECUTION"
            or original_manifest["runtime"] != PINNED_RUNTIME
            or original_manifest["checker"] != PINNED_CHECKER
            or original_manifest["limits"] != PINNED_LIMITS
            or original_manifest["standard_object_catalog"] != M["standard_object_catalog"]
            or original_manifest["controller_identity"] != provider["original_controller"]
            or original_manifest["source_catalog"] != original["source_catalog"]
            or original_manifest["provider_catalog"] != original["provider_catalog"]):
        raise RuntimeError("Original V2 frozen runtime/controller/catalog contract differs")
    entry = receipt["original_entry"]
    path = GLOBAL_ENTRY_PREFIX + "/" + provider["source"]["git_blob"] + ".json"
    if (binding != entry["binding"] or entry["binding_identity"] != provider["original_binding_identity"]
            or entry["binding_path"] != path or entry["commit"] != provider["original_binding_commit"]
            or binding["schema"] != "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2"
            or binding["status"] != "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT"
            or binding["repository"] != REPO or binding["branch"] != "main"
            or str(binding["run_id"]) != str(provider["original_run_id"]) or binding["run_attempt"] != 1
            or binding["head"] != provider["original_head"] or binding["job_id"] != provider["original_job_id"]
            or binding["manifest"] != provider["original_manifest"]
            or binding["controller"] != provider["original_controller"]
            or binding["source_catalog"] != original["source_catalog"]
            or binding["provider_catalog"] != original["provider_catalog"]
            or binding["module"] != provider["module"] or binding["source"] != provider["source"]
            or binding["ordered_audits"] != provider["exact_ordered_audit_names"]
            or binding["max_original_compiler_entries"] != 1 or binding["global_entry_path"] != path
            or binding["owner_anchor"] != 8252230249
            or binding["claim_marker"] != "FFBA_ORIGINAL_GLOBAL_RANK_ARTIFACT_ONLY_HOSTED_RESERVED"
            or binding["fresh_dependency_policy"] != "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN"):
        raise RuntimeError("Original V2 binding is not the exact original source/run authority")
    if (entry["created_by_this_controller"] is not False or entry["readback_complete"] is not True
            or entry["repository_write_by_runner"] is not False
            or entry["local_status"] != "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
            or entry["source_invocations"] != 0 or entry["once_only_claim_remains_held_on_any_failure"] is not True
            or receipt["root_original_binding_exists"] is not True
            or receipt["root_original_binding_validated"] is not True
            or receipt["local_exclusive_intent_created"] is not True
            or receipt["source_entry_claim_created_by_runner"] is not False
            or receipt["source_entry_claim_creation_authority"] != "ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT"):
        raise RuntimeError("Original V2 local-entry and Root-only creation authority differs")
    def captured(result):
        if result.get("isError") is not False:
            raise RuntimeError("Original captured connector operation was not successful")
        value = result["structuredContent"]
        return json.loads(value["content"]) if isinstance(value.get("content"), str) else value
    if (custody["schema"] != "FFBA_GLOBAL2_ROOT_ORIGINAL_ENTRY_CUSTODY_V2"
            or custody["repository"] != REPO or str(custody["run_id"]) != str(provider["original_run_id"])
            or custody["job_id"] != provider["original_job_id"] or custody["head"] != provider["original_head"]
            or custody["manifest"] != provider["original_manifest"] or custody["controller"] != provider["original_controller"]):
        raise RuntimeError("Original Root custody has a different run binding")
    matches = [item for item in custody["entries"] if item["source"] == provider["source"]["git_blob"]]
    if len(matches) != 1:
        raise RuntimeError("Original Root creation record is not unique")
    item = matches[0]
    args = item["arguments"]
    response = item["original_response"]
    if (set(args) != {"repository_full_name", "branch", "path", "message", "content"}
            or args["repository_full_name"] != REPO or args["branch"] != "main" or args["path"] != path
            or args["content"].encode() != binding_raw or item["binding_identity"] != provider["original_binding_identity"]
            or item["exact_binding"] != binding or response.get("isError") is not False
            or response["structuredContent"] != {"commit_sha": provider["original_binding_commit"]}
            or captured(item["exact_blob_readback"]) != binding):
        raise RuntimeError("Original missing-file create arguments/success response/bytes differ")
    commit = captured(item["original_creation_commit_readback"])
    files = commit.get("files", [])
    if (commit.get("sha") != provider["original_binding_commit"] or len(commit.get("parents", [])) != 1
            or len(files) != 1 or files[0].get("filename") != path or files[0].get("status") != "added"
            or files[0].get("sha") != provider["original_binding_identity"]["git_blob"]):
        raise RuntimeError("Original creation commit is not the one exact added binding file")
    block = custody["admission_block"]
    if (block["schema"] != "FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1" or block["repository"] != REPO
            or str(block["run_id"]) != str(provider["original_run_id"]) or block["run_attempt"] != 1
            or block["head"] != provider["original_head"] or block["manifest"] != provider["original_manifest"]):
        raise RuntimeError("Original V1 Root admission is not bound to this original V2 source file")
    admitted = [a for a in block["entries"] if a["source_git_blob"] == provider["source"]["git_blob"]]
    if len(admitted) != 1:
        raise RuntimeError("Original Root source admission is not unique")
    authority = entry["creation_authority"]
    expected_request = {"repository_full_name": REPO, "branch": "main", "path": path,
                        "content_identity": provider["original_binding_identity"], "sha_argument_supplied": False}
    if (admitted[0] != authority["original_connector_record"]
            or admitted[0]["tool"] != "mcp__codex_apps__github_create_file"
            or admitted[0]["request"] != expected_request
            or admitted[0]["response_disposition"] != "ORIGINAL_SUCCESS_RESULT_COLLECTED"
            or admitted[0]["response"] != {"commit_sha": provider["original_binding_commit"]}
            or authority["commit"] != provider["original_binding_commit"]
            or authority["single_added_file_commit_verified"] is not True
            or authority["creation_method_authority"] != "ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE"
            or authority["HTTP_status_not_exposed_by_connector"] is not True):
        raise RuntimeError("Original Root V1 admission and V2 creation authority differ")
    owner = captured(custody["exact_owner_admission_readback"])
    begin = "<!-- FFBA_ROOT_GLOBAL_RANK_CREATE_FILE_ADMISSIONS_V1 -->"
    end = "<!-- /FFBA_ROOT_GLOBAL_RANK_CREATE_FILE_ADMISSIONS_V1 -->"
    body = owner["body"]
    if owner["id"] != 8252230249 or body.count(begin) != 1 or body.count(end) != 1:
        raise RuntimeError("Original owner admission readback is not unique")
    start, stop = body.index(begin) + len(begin), body.index(end)
    if start >= stop or json.loads(body[start:stop].strip()) != block:
        raise RuntimeError("Original owner readback differs from the captured admission")
    pre_run = captured(custody["original_prebinding_run"])
    pre_jobs = captured(custody["original_prebinding_jobs"])["jobs"]
    pre_artifacts = captured(custody["original_prebinding_artifact_metadata"])["artifacts"]
    if (pre_run["id"] != int(provider["original_run_id"]) or pre_run["head_sha"] != provider["original_head"]
            or pre_run["run_attempt"] != 1 or pre_run["status"] != "in_progress"
            or pre_run["workflow_id"] != binding["workflow_id"] or pre_run["path"] != binding["workflow_path"]
            or pre_run["head_branch"] != "main" or len(pre_jobs) != 1
            or pre_jobs[0]["id"] != provider["original_job_id"] or pre_jobs[0]["name"] != binding["job_name"]
            or pre_jobs[0]["run_id"] != int(provider["original_run_id"]) or pre_jobs[0]["status"] != "in_progress"):
        raise RuntimeError("Original prebinding workflow and sole job differ")
    for key, binding_key, suffix in (("probe_artifact", "probe_artifact", "audit-probe"),
                                     ("initial_context_artifact", "initial_context_artifact", "initial-context-metadata")):
        marker = custody[key]
        found = [a for a in pre_artifacts if a["id"] == binding[binding_key]]
        expected_name = "ffba-original-global-rank-artifact-only-" + str(provider["original_run_id"]) + "-" + suffix
        if (len(found) != 1 or found[0] != marker or marker["id"] != binding[binding_key]
                or marker["name"] != expected_name or marker["expired"] is not False
                or marker["workflow_run"]["id"] != int(provider["original_run_id"])
                or marker["workflow_run"]["head_sha"] != provider["original_head"]):
            raise RuntimeError("Original initial-context/probe stage authority differs")
    if (terminal["schema"] != "FFBA_GLOBAL2_ROOT_TERMINAL_METADATA_V1"
            or terminal["repository"] != REPO or str(terminal["run_id"]) != str(provider["original_run_id"])
            or terminal["job_id"] != provider["original_job_id"] or terminal["head"] != provider["original_head"]
            or terminal["manifest"] != provider["original_manifest"]
            or terminal["controller"] != provider["original_controller"]
            or terminal["entry_custody"] != provider["root_creation_custody"]):
        raise RuntimeError("Original terminal metadata has a different binding")
    run = captured(terminal["original_run_response"])
    jobs = captured(terminal["original_jobs_response"])["jobs"]
    artifacts = captured(terminal["original_artifact_metadata"])["artifacts"]
    if (run["id"] != int(provider["original_run_id"]) or run["head_sha"] != provider["original_head"]
            or run["run_attempt"] != 1 or run["workflow_id"] != binding["workflow_id"]
            or run["status"] != "completed" or run["conclusion"] != "success"
            or len(jobs) != 1 or jobs[0]["id"] != provider["original_job_id"]
            or jobs[0]["run_id"] != int(provider["original_run_id"])
            or jobs[0]["name"] != binding["job_name"]
            or jobs[0]["status"] != "completed" or jobs[0]["conclusion"] != "success"):
        raise RuntimeError("Original V2 run and sole job did not finish successfully")
    matches = [o for o in terminal["outcomes"] if o["source"] == provider["source"]]
    if (len(matches) != 1 or matches[0]["object"] != provider["object"]
            or matches[0]["receipt"] != provider["receipt"] or matches[0]["status"] != PASS
            or matches[0]["audits"] != provider["recorded_audit_reports"]):
        raise RuntimeError("Original terminal source/object/audit outcome differs")
    for carrier in (receipt["compile_carrier"], receipt["final_carrier"]):
        matches = [a for a in artifacts if a["id"] == carrier["artifact_id"]]
        if len(matches) != 1:
            raise RuntimeError("Original successful carrier metadata is not unique")
        artifact = matches[0]
        if (artifact["name"] != carrier["artifact_name"] or artifact["expired"] is not False
                or artifact["workflow_run"]["id"] != int(provider["original_run_id"])
                or artifact["workflow_run"]["head_sha"] != provider["original_head"]
                or artifact["size_in_bytes"] != carrier["outer_archive"]["bytes"]
                or artifact["digest"] != "sha256:" + carrier["outer_archive"]["sha256"]
                or str(carrier["run"]) != str(provider["original_run_id"]) or carrier["head"] != provider["original_head"]):
            raise RuntimeError("Original terminal carrier metadata/run/head/outer digest differs")
    initial = {p["module"]: p for p in PROVIDERS["compiled_proof_providers"]}
    project_imports = [name for name in provider["imports"] if name.startswith("P196.")]
    expected_plan = [{"kind": "COPIED_EXACT_PROVIDER", "module": name,
                      "source": initial[name]["source"], "object": initial[name]["object"]}
                     for name in project_imports]
    if binding["direct_project_dependency_plan"] != expected_plan:
        raise RuntimeError("Original V2 copied dependency plan differs from the exact current copied closure")
    expected_resolved = [{**item, "resolution": "EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED"}
                         for item in expected_plan]
    if entry["resolved_project_providers_before_entry"] != expected_resolved:
        raise RuntimeError("Original V2 pre-entry resolved provider identities differ")
    script = receipt["imported_audit_source_utf8"]
    if script != provider["imported_audit_source_utf8"]:
        raise RuntimeError("Original V2 imported audit script differs")
    checked(script.encode(), provider["imported_audit_source_identity"], "Original V2 imported audit source")
    if (runtime["schema"] != "FFBA_DERIVED_ORIGINAL_RUNTIME_INTEGRITY_PAIR_V1"
            or runtime["receipt"] != provider["receipt"] or runtime["unchanged"] is not True
            or runtime["before"] != receipt["runtime_integrity_before"]
            or runtime["after"] != receipt["runtime_integrity_after"]
            or runtime["before"] != runtime["after"]
            or runtime["before"]["checker_identity"] != provider["original_checker_identity"]):
        raise RuntimeError("Original V2 derived runtime view differs from the exact final receipt")
    write_json("owned-original-pass/" + provider["source"]["git_blob"] + "-copy-route.json", route)
    write_json("owned-original-pass/" + provider["source"]["git_blob"] + "-creation-custody.json", custody)
    write_json("owned-original-pass/" + provider["source"]["git_blob"] + "-terminal-metadata.json", terminal)
    return runtime["before"]["checker_identity"]


def validate_owned_receipt(provider):
    allowed_originals = {
        "18a5ec572ebfc07795d10633a191837ed64d9813": ("P196.CarrySwitchCofinalProfile", "79576aa682bf324db0066975a8e5d3ff6d39abe1", 18327681587),
        "fbf74dda9d7c030696a5b3f0e2dae4d0e1409a36": ("P196.CarrySwitchCofinalMaximal", "fab06b1ebe18926a76d1830193a6a78cc9c3aafc", 18328086994),
        "f694969e11ab046c93140c2fe7fb4a35d78ff237": ("P196.CarrySwitchGlobalRank", "e23a75793856d2062f3a4fae8b2ed14e03f3f769", 18347819412),
    }
    expected = allowed_originals.get(provider["source"]["git_blob"])
    binding = (provider["module"], provider["receipt"]["git_blob"],
               provider["compile_artifact"]["artifact_id"])
    if expected is None or binding != expected:
        raise RuntimeError("Only the three exact original FULL PASS providers are permitted")
    receipt, _ = pinned_json(provider["receipt"], "Exact original complete PASS receipt")
    runtime, _ = pinned_json(provider["runtime_receipt"], "Exact original runtime receipt")
    if receipt["schema"] != "FFBA_ROOT361_ORIGINAL_TARGET_V1" or receipt["module"] != provider["module"]:
        raise RuntimeError("Original PASS schema or module differs")
    if (receipt["status"] != PASS or receipt["verification_status"] != PASS or receipt["invocations"] != 1
            or receipt["source_entry_claim_created"] is not True
            or receipt["compile_preserved_before_checker"] is not True
            or receipt["provider_source_objects_unchanged"] is not True
            or receipt["accepted_provider_compiles"] != 0 or receipt["accepted_provider_replays"] != 0):
        raise RuntimeError("Original provider lacks complete immutable three-gate PASS")
    for key, expected in (("source", provider["source"]), ("source_after", provider["source"]),
                          ("object", provider["object"]), ("input_manifest", provider["original_manifest"])):
        identity_fields_match(receipt[key], expected, "Original provider " + key)
    if receipt["imports"] != provider["imports"] or receipt["source_commit"] != provider["original_head"]:
        raise RuntimeError("Original provider imports or head differ")
    entry = receipt["original_entry"]
    root_file_v2 = provider["source"]["git_blob"] == "f694969e11ab046c93140c2fe7fb4a35d78ff237"
    if root_file_v2:
        original_checker = validate_root_file_owned_entry(provider, receipt, runtime)
    else:
        if (str(entry["run_id"]) != str(provider["original_run_id"]) or entry["attempt"] != 1
                or entry["head"] != provider["original_head"]
                or entry["claim_tag"] != "evidence/ffba-original-entry-" + provider["source"]["git_blob"]):
            raise RuntimeError("Original source-entry binding differs")
        identity_fields_match(entry["source"], provider["source"], "Original claimed source")
        identity_fields_match(entry["manifest"], provider["original_manifest"], "Original claimed manifest")
        if (runtime["lean"]["sha256"] != PINNED_RUNTIME["lean_binary_sha256"]
                or runtime["checker_commit"] != PINNED_CHECKER["commit"] or runtime["standard_objects"] != 1471
                or runtime["standard_object_catalog"] != M["standard_object_catalog"]):
            raise RuntimeError("Original provider runtime/checker/standard binding differs")
        original_checker = runtime["checker"]
    for key in ("runtime_integrity_before", "runtime_integrity_after"):
        bound = receipt[key]
        if (bound["status"] != "EXACT" or bound["standard_object_count"] != 1471
                or bound["standard_catalog"] != M["standard_object_catalog"]
                or bound["lean_sha256"] != PINNED_RUNTIME["lean_binary_sha256"]
                or bound["checker_identity"] != original_checker):
            raise RuntimeError("Original provider runtime integrity is incomplete")
    versions = receipt["object_versions"]
    if not versions or versions[0]["stage"] != "compile":
        raise RuntimeError("Original compiled object capture is absent")
    for version in versions:
        identity_fields_match(version["identity"], provider["object"], "Captured original object")
    if set(receipt["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}:
        raise RuntimeError("Original provider stages are incomplete")
    streams, outputs = {}, {}
    for key, stage in receipt["stages"].items():
        if (stage["exit_code"] != 0 or stage["wall_timeout"] or stage["status"] != "COLLECTED"
                or stage["process_created"] is not True):
            raise RuntimeError("Original provider stage failed: " + key)
        output = dict(stage)
        for stream in ("stdout", "stderr"):
            pin = stage[stream + "_identity"]
            if pin["git_blob"] not in streams:
                raw = blob(pin["git_blob"])
                checked(raw, pin, "Original stage " + stream)
                streams[pin["git_blob"]] = raw.decode()
            output[stream] = streams[pin["git_blob"]]
        outputs[key] = output
    if "replaying " + provider["module"] not in outputs["official_checker"]["stdout"]:
        raise RuntimeError("Original checker module output differs")
    inline_names = provider["exact_ordered_audit_names"]
    inline_reports = provider["recorded_audit_reports"]
    imported_names, imported_reports = inline_names, inline_reports
    canonical_original_apis = {
        "75326d41c3f3d568cc32e86bc9aa5cdeb5f3e49d": [
            "Agent109.normalize", "Agent109.norm", "Agent109.carryWord",
            "Agent109.normalize_eq_norm", "Agent109.norm_append", "Agent109.kOf",
            "Agent109.tOf", "Agent109.norm_band_tail", "Agent109.norm_band"],
        "c6e1403c609d9d4a4e7f5b9a59ea410be20a7c22": ["PaperThreeRun.three"],
        "605068b57b0772dc6afb2b677d14166c5d01e0ee": [
            "PaperThreeRun.runCount", "PaperThreeRun.runCount_cons", "PaperThreeRun.Run",
            "PaperThreeRun.Reduced", "PaperThreeRun.expand", "PaperThreeRun.reduced_exists",
            "PaperThreeRun.runCount_expand"],
    }
    exact_api_names = canonical_original_apis.get(provider["source"]["git_blob"])
    if exact_api_names is not None:
        canonical_source = receipt.get("exact_source_utf8")
        if canonical_source is None:
            canonical_source = blob(provider["source"]["git_blob"]).decode()
        checked(canonical_source.encode(), provider["source"], "Original canonical source audit scope")
        imported_names = provider["exact_ordered_imported_audit_names"]
        imported_reports = provider["recorded_imported_audit_reports"]
        expected_script = "import " + provider["module"] + "\n\n" + "\n\n".join(
            "#check @" + name + "\n#print axioms " + name for name in exact_api_names) + "\n"
        if (inline_names or inline_reports or imported_names != exact_api_names
                or provider["imported_type_check_names"] != exact_api_names
                or provider["source_inline_audit_count"] != 0
                or provider["existing_imported_api_audit_count"] != len(exact_api_names)
                or provider["canonical_new_mathematics_credit"] != 0
                or provider["verification_scope"] != "EXISTING_CANONICAL_SOURCE_VALIDATION"
                or receipt["verification_scope"] != "EXISTING_CANONICAL_SOURCE_VALIDATION"
                or receipt["canonical_new_mathematics_credit"] != 0
                or receipt["expected_public_theorem_audits"] != 0
                or receipt["expected_imported_axiom_reports"] != len(exact_api_names)
                or receipt["expected_existing_api_type_checks"] != exact_api_names
                or receipt["imported_api_type_checks"]["names"] != exact_api_names
                or receipt["imported_api_type_checks"]["passed"] is not True
                or provider["imported_audit_source_utf8"] != expected_script
                or receipt["imported_audit_source_utf8"] != expected_script
                or re.findall(r"^\s*#print\s+axioms\s+\S+\s*$", canonical_source, re.M)):
            raise RuntimeError("Exact original zero-inline and separate imported canonical API scope differs")
        checked(expected_script.encode(), provider["imported_audit_source_identity"], "Original canonical imported script")
        identity_fields_match(receipt["imported_api_type_checks"]["source"],
                              provider["imported_audit_source_identity"], "Original canonical type-check script")
    elif not inline_names:
        raise RuntimeError("An ordinary original theorem provider cannot silently omit its source audits")
    for key, stage, names, reports in (
            ("inline_axiom_audit", "compile", inline_names, inline_reports),
            ("imported_axiom_audit", "imported_axiom_audit", imported_names, imported_reports)):
        audit = receipt[key]
        actual = audit_output(outputs[stage], names)
        if (audit["passed"] is not True or not actual["passed"]
                or actual["reports"] != reports or audit["reports"] != actual["reports"]
                or audit["expected"] != names):
            raise RuntimeError("Original ordered provider audits differ")
        validate_old_audit(actual["reports"], names)
    carrier, donor = receipt["compile_carrier"], provider["compile_artifact"]
    if (carrier["artifact_id"] != donor["artifact_id"] or carrier["artifact_name"] != donor["artifact_name"]
            or str(carrier["run"]) != str(donor["run"]) or carrier["head"] != donor["head"]
            or carrier["outer_archive"] != donor["outer_archive"] or carrier["package"] != donor["inner_archive"]
            or carrier["package_member"] != donor["inner_archive_member_suffix"]):
        raise RuntimeError("Original emitted-object carrier differs")
    if not root_file_v2:
        initial = {p["module"]: p for p in PROVIDERS["accepted_pairs"] + PROVIDERS["compiled_proof_providers"] + PROVIDERS["native_inline_providers"]}
        direct = entry["direct_project_providers"]
        project_imports = {name for name in provider["imports"] if name.startswith("P196.")}
        if set(direct) != project_imports:
            raise RuntimeError("Original direct project dependency set differs")
        for module, binding in direct.items():
            current = initial[module]
            identity_fields_match(binding["source"], current["source"], "Original dependency source")
            identity_fields_match(binding["object"], current["object"], "Original dependency object")
            if binding["imports"] != current["imports"]:
                raise RuntimeError("Original dependency imports differ")
    write_json("owned-original-pass/" + provider["source"]["git_blob"] + "-final-receipt.json", receipt)
    write_json("owned-original-pass/" + provider["source"]["git_blob"] + "-runtime-receipt.json", runtime)
    return receipt

def original_compile_payload(provider, receipt, archive):
    expected_names = {provider["source_member"], provider["object_member"],
                      provider["compile_receipt_member"], provider["compile_stdout_member"],
                      provider["compile_stderr_member"]}
    members = archive.getmembers()
    if len(members) != 5 or {m.name for m in members} != expected_names:
        raise RuntimeError("Original compile package member set differs")
    if any(not m.isfile() or m.name.startswith("/") or ".." in m.name.split("/") for m in members):
        raise RuntimeError("Original compile package contains a nonregular or unsafe member")
    by_name = {m.name: m for m in members}
    def read_member(name, expected=None, maximum=None):
        member = by_name[name]
        if expected is not None and member.size != expected["bytes"]:
            raise RuntimeError("Original compile member size differs: " + name)
        if maximum is not None and member.size > maximum:
            raise RuntimeError("Original compile metadata exceeds its fixed bound")
        handle = archive.extractfile(member)
        if handle is None:
            raise RuntimeError("Original compile member cannot be read")
        with handle:
            data = handle.read(member.size + 1)
        if len(data) != member.size:
            raise RuntimeError("Original compile member length differs")
        if expected is not None:
            checked(data, expected, "Original compile member " + name)
        return data
    source = read_member(provider["source_member"], provider["source"])
    obj = read_member(provider["object_member"], provider["object"])
    captured = json.loads(read_member(provider["compile_receipt_member"], maximum=262144))
    if (captured["schema"] != receipt["schema"] or captured["module"] != provider["module"]
            or captured["status"] != "COMPILE_COLLECTED_AWAITING_CHECKS" or captured["invocations"] != 1
            or captured["source_commit"] != provider["original_head"] or captured["imports"] != provider["imports"]):
        raise RuntimeError("Preserved original compile receipt differs")
    for key, expected in (("source", provider["source"]), ("source_after", provider["source"]),
                          ("object", provider["object"]), ("input_manifest", provider["original_manifest"])):
        identity_fields_match(captured[key], expected, "Original compile " + key)
    original = receipt["stages"]["compile"]
    stage = captured["stages"]["compile"]
    for key, value in original.items():
        if stage.get(key) != value:
            raise RuntimeError("Preserved compile-stage field differs: " + key)
    stdout = read_member(provider["compile_stdout_member"], original["stdout_identity"]).decode()
    stderr = read_member(provider["compile_stderr_member"], original["stderr_identity"]).decode()
    if stage.get("stdout") != stdout or stage.get("stderr") != stderr:
        raise RuntimeError("Preserved original compile streams differ")
    audit = audit_output({**original, "stdout": stdout, "stderr": stderr}, provider["exact_ordered_audit_names"])
    if (not audit["passed"] or audit["reports"] != provider["recorded_audit_reports"]
            or captured["inline_axiom_audit"] != audit):
        raise RuntimeError("Preserved original compile audit differs")
    if captured["runtime_integrity_before"] != receipt["runtime_integrity_before"]:
        raise RuntimeError("Preserved original compile runtime differs")
    checked(captured["exact_source_utf8"].encode(), provider["source"], "Original compile source text")
    write_json("owned-original-pass/" + provider["source"]["git_blob"] + "-compile-receipt.json", captured)
    return source, obj


def validate_native_inline_provider(provider):
    """Read original Foundation compilation evidence; infer no later gate credit."""
    expected = (
        "P196.Foundations.LychrelDigitSums",
        "8a865176625283648a8a20dd2411ed77670eb0a2",
        "63f80c5d3211e3835241337b7622593246519fb3",
        "70e148b30dbec20262793ff71421e93ea1dc87a8",
        "fcffd9747cc55be4cafa7cc590e1558a33e8b40c",
        "d5a201c7e0d15f6f522e3f722c53236267468207",
        "2872ff56eb3ebb460810ea86a150f475adc8d97a",
        "8f0331adc0de9b0dc659e6511bba1b12c42bb38b",
    )
    actual = (provider["module"], provider["source"]["git_blob"], provider["object"]["git_blob"],
              provider["receipt"]["git_blob"], provider["runtime_receipt"]["git_blob"],
              provider["carrier_descriptor"]["git_blob"], provider["compressed"]["git_blob"],
              provider["custody"]["git_blob"])
    if actual != expected or provider["imports"] != ["Std"]:
        raise RuntimeError("Only the exact original Foundation native-inline provider is permitted")
    if (provider["verification_scope"] != "ORIGINAL_NATIVE_COMPILATION_AND_126_INLINE_AXIOMS_ONLY"
            or provider["separate_official_checker"] is not False
            or provider["independent_imported_audit"] is not False
            or provider["canonical_registry_acceptance_claim"] is not False):
        raise RuntimeError("Foundation provenance must not be promoted to absent verification stages")
    if NATIVE_INLINE_CACHE:
        cached = NATIVE_INLINE_CACHE[provider["module"]]
        if cached["provider"] != provider:
            raise RuntimeError("Original Foundation descriptor changed after validation")
        return cached["source"], cached["receipt"]
    receipt, _ = pinned_json(provider["receipt"], "Original Foundation native receipt")
    runtime, _ = pinned_json(provider["runtime_receipt"], "Original Foundation runtime")
    hydration, _ = pinned_json(provider["hydration_receipt"], "Original Foundation runtime hydration")
    process, _ = pinned_json(provider["process_receipt"], "Original Foundation process")
    custody, _ = pinned_json(provider["custody"], "Original Foundation custody")
    descriptor, _ = pinned_json(provider["carrier_descriptor"], "Original Foundation compressed carrier")
    if custody["original"] != provider["original"]:
        raise RuntimeError("Original Foundation run, job, attempt or head differs")
    for item, pin in (("source", provider["source"]), ("object", provider["object"]),
                      ("original_receipt", provider["receipt"]),
                      ("original_runtime", provider["runtime_receipt"]),
                      ("original_process", provider["process_receipt"]),
                      ("original_stdout", provider["compile_stdout"])):
        identity_fields_match(custody[item], pin, "Foundation custody " + item)
    if (receipt["status"] != "PASS" or receipt["role"] != "dependency_cache_rebuild"
            or receipt["usable_fresh_object"] is not True
            or receipt["fresh_receipt_scope"] != "NEW_ISOLATED_CACHE_BUILD_NOT_HISTORICAL_OBJECT_REPLAY"
            or receipt["historical_object_reused"] is not False
            or receipt["historical_registry_or_ledger_writes"] != 0):
        raise RuntimeError("Foundation original cache-build scope differs")
    original = receipt["original"]
    if (original["schema"] != "P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1"
            or original["module"] != provider["module"] or original["status"] != "PASS"
            or original["role"] != "dependency_cache_rebuild" or original["exit_code"] != 0
            or original["dependency_cache_compiler_invocations"] != 1
            or original["new_guard_source_compiler_invocations"] != 0
            or original["adoptable_object"] is not True
            or original["historical_object_reused"] is not False):
        raise RuntimeError("Foundation lacks its exact original native compilation")
    for value in (receipt["source"], original["source"], process["source"]):
        identity_fields_match(value, provider["source"], "Original Foundation source")
    identity_fields_match(original["candidate_object"], provider["object"], "Original Foundation object")
    identity_fields_match(receipt["historical_object_reference"], provider["object"], "Recorded Foundation object equality")
    if (process["module"] != provider["module"] or process["role"] != "dependency_cache_rebuild"
            or process["dependency_cache_compiler_invocations"] != 1
            or process["new_guard_source_compiler_invocations"] != 0):
        raise RuntimeError("Original Foundation process binding differs")
    if (runtime["executable"]["sha256"] != PINNED_RUNTIME["lean_binary_sha256"]
            or runtime["version_from_original"] != "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"
            or runtime["archive"]["sha256"] != "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"):
        raise RuntimeError("Original Foundation runtime differs from the pinned toolchain")
    identity_fields_match(runtime["hydration_receipt"], provider["hydration_receipt"], "Original Foundation hydration")
    identity_fields_match(hydration["executable"], runtime["executable"], "Hydrated Foundation executable")
    if hydration["archive"]["sha256"] != runtime["archive"]["sha256"]:
        raise RuntimeError("Foundation official runtime archive binding differs")
    if (descriptor["schema"] != "p196-exact-zlib-object-carrier-v1"
            or descriptor["algorithm"] != "zlib"
            or descriptor["original_path"] != "source_0/LychrelDigitSums.olean"):
        raise RuntimeError("Foundation carrier schema differs")
    identity_fields_match(descriptor["compressed"], provider["compressed"], "Foundation compressed object")
    identity_fields_match(descriptor["object"], provider["object"], "Foundation decoded object")
    source = blob(provider["source"]["git_blob"])
    checked(source, provider["source"], "Original Foundation source bytes")
    if re.findall(r"^import\s+(\S+)\s*$", source.decode(), re.M) != ["Std"]:
        raise RuntimeError("Foundation literal source imports differ")
    bindings = provider["audit_bindings"]
    directives = re.findall(r"^\s*#print\s+axioms\s+(\S+)\s*$", source.decode(), re.M)
    names = [b["resolved"] for b in bindings]
    if (len(bindings) != 126 or directives != [b["literal"] for b in bindings]
            or names != provider["exact_ordered_audit_names"]):
        raise RuntimeError("Foundation exact ordered source audit binding differs")
    lines = source.decode().splitlines()
    for binding in bindings:
        if not re.fullmatch(r"\s*#print\s+axioms\s+" + re.escape(binding["literal"]) + r"\s*",
                            lines[binding["line"] - 1]):
            raise RuntimeError("Foundation audit declaration line differs")
    stdout = blob(provider["compile_stdout"]["git_blob"])
    stderr = blob(provider["compile_stderr"]["git_blob"])
    checked(stdout, provider["compile_stdout"], "Original Foundation stdout")
    checked(stderr, provider["compile_stderr"], "Original Foundation stderr")
    checked(stdout, original["stdout"], "Native receipt Foundation stdout")
    checked(stderr, original["stderr"], "Native receipt Foundation stderr")
    audit = audit_output({"stdout": stdout.decode(), "stderr": stderr.decode(),
                          "exit_code": original["exit_code"], "wall_timeout": False}, names)
    recorded = [{"name": r["declaration"], "axioms": r["axioms"]} for r in original["printed_axioms"]]
    if not audit["passed"] or audit["reports"] != recorded or recorded != provider["recorded_audit_reports"]:
        raise RuntimeError("Foundation original126 inline audits differ")
    validate_old_audit(recorded, names)
    write_json("native-inline-original/foundation-receipt.json", receipt)
    write_json("native-inline-original/foundation-runtime.json", runtime)
    write_json("native-inline-original/foundation-process.json", process)
    write_json("native-inline-original/foundation-custody.json", custody)
    write_json("native-inline-original/foundation-carrier.json", descriptor)
    write_json("native-inline-original/foundation-verification.json", {
        "scope": provider["verification_scope"], "source": provider["source"], "object": provider["object"],
        "original": provider["original"], "ordered_inline_audits": 126,
        "separate_original_checker_claim": False, "independent_original_imported_audit_claim": False,
        "canonical_registry_acceptance_claim": False, "provider_compiles": 0, "provider_replays": 0})
    NATIVE_INLINE_CACHE[provider["module"]] = {"provider": provider, "source": source, "receipt": receipt}
    return source, receipt


def restore_native_inline_provider(provider):
    source, receipt = validate_native_inline_provider(provider)
    compressed = blob(provider["compressed"]["git_blob"])
    checked(compressed, provider["compressed"], "Exact original Foundation compressed bytes")
    if provider["compressed"]["bytes"] != 4623361 or provider["object"]["bytes"] != 13922984:
        raise RuntimeError("Foundation fixed decompression bounds differ")
    decoder = zlib.decompressobj()
    obj = decoder.decompress(compressed, provider["object"]["bytes"] + 1)
    if (len(obj) != provider["object"]["bytes"] or not decoder.eof
            or decoder.unused_data or decoder.unconsumed_tail):
        raise RuntimeError("Foundation zlib carrier is incomplete, oversized or has trailing data")
    checked(obj, provider["object"], "Exact original Foundation decoded object")
    installed = install_provider(
        provider["module"], source, obj, provider["source"], provider["object"], provider["imports"],
        {"kind": "UNCHANGED_ORIGINAL_NATIVE_AND_INLINE_AXIOMS_ONLY",
         "receipt": provider["receipt"], "runtime_receipt": provider["runtime_receipt"],
         "original": provider["original"], "carrier_descriptor": provider["carrier_descriptor"],
         "compressed": provider["compressed"], "ordered_inline_audits": 126,
         "separate_original_checker_claim": False, "independent_original_imported_audit_claim": False,
         "canonical_registry_acceptance_claim": False, "no_compile": True, "no_replay": True})
    write_json("native-inline-original/foundation-restored.json", {
        "compressed": ident(compressed), "object": ident(obj), "source": ident(source),
        "complete_zlib_stream": True, "trailing_bytes": 0, "provider_compiles": 0, "provider_replays": 0})
    return installed


def hydrate_providers():
    archives = {}
    restoration = []
    try:
        for donor in PROVIDERS["donors"]:
            outer_path = download_exact_donor(donor)
            with zipfile.ZipFile(outer_path) as outer:
                if donor["kind"] == "ACTIONS_OUTER_ZIP_CONTAINING_INNER_PROVIDER_ZIP":
                    inner_path = ROOT / ("inner-" + donor["donor_id"] + ".zip")
                    unique_zip_member(outer, donor["inner_archive_member_suffix"], donor["inner_archive"], inner_path)
                    archives[donor["donor_id"]] = zipfile.ZipFile(inner_path)
                elif donor["kind"] == "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ":
                    inner_path = ROOT / ("inner-" + donor["donor_id"] + ".tar.gz")
                    unique_zip_member(outer, donor["inner_archive_member_suffix"], donor["inner_archive"], inner_path)
                    archives[donor["donor_id"]] = tarfile.open(inner_path, "r:gz")
                else:
                    raise RuntimeError("Unsupported immutable original donor")
        for provider in PROVIDERS["accepted_pairs"]:
            archive = archives[provider["donor_id"]]
            source = unique_zip_member(archive, provider["source_member_suffix"], provider["source"])
            obj = unique_zip_member(archive, provider["object_member_suffix"], provider["object"])
            restoration.append(install_provider(
                provider["module"], source, obj, provider["source"], provider["object"], provider["imports"],
                {"kind": "UNCHANGED_ACCEPTED_PAIR", "authority": provider["accepted_authority"],
                 "donor_id": provider["donor_id"], "no_compile": True, "no_replay": True}))
        for provider in PROVIDERS["compiled_proof_providers"]:
            receipt = validate_owned_receipt(provider)
            source, obj = original_compile_payload(provider, receipt, archives[provider["donor_id"]])
            restoration.append(install_provider(
                provider["module"], source, obj, provider["source"], provider["object"], provider["imports"],
                {"kind": "UNCHANGED_ORIGINAL_THREE_GATE_PASS",
                 "receipt": provider["receipt"], "runtime_receipt": provider["runtime_receipt"],
                 "literal_recorded_status": provider["recorded_status"],
                 "compile_artifact": provider["compile_artifact"],
                 "official_checker_claim": provider["official_checker_claim"],
                 "verification_scope": provider.get("verification_scope", "PUBLIC_THEOREM_AUDITS"),
                 "source_inline_audit_count": len(provider["exact_ordered_audit_names"]),
                 "imported_api_type_checks": provider.get("imported_type_check_names", []),
                 "no_compile": True, "no_replay": True}))
        for provider in PROVIDERS["native_inline_providers"]:
            restoration.append(restore_native_inline_provider(provider))
    finally:
        for archive in archives.values():
            archive.close()
    if len(PROVIDER_PINS) != 3 or len(INITIAL_PROVIDER_MODULES) != 3:
        raise RuntimeError("Exact three original FULL PASS copied-provider context is incomplete")
    assert_provider_integrity()
    write_json("provider_context_index.json", {
        "schema": "FFBA_GLOBAL_RANK_RESTORED_PROVIDER_CONTEXT_V1",
        "accepted": 0, "owned_actual_PASS": 3, "native_inline_only": 0, "installed": restoration,
        "excluded_cache_pairs": "No cache donor is selected; only the three original compile artifacts are read.",
        "accepted_compiles": 0, "accepted_replays": 0,
        "owned_provider_compiles": 0, "owned_provider_replays": 0,
        "native_inline_provider_compiles": 0, "native_inline_provider_replays": 0,
        "foundation_original_checker_or_imported_audit_claim": False,
    })
    return restoration


def build_imported_audit(target):
    canonical = target["verification_scope"] == "EXISTING_CANONICAL_SOURCE_VALIDATION"
    bindings = target["imported_api_bindings"] if canonical else target["audit_bindings"]
    if len(bindings) != target["expected_imported_audit_count"]:
        raise RuntimeError("Imported audit binding count changed")
    if canonical and (target["audit_bindings"] or target["expected_audit_count"] != 0):
        raise RuntimeError("Canonical source inline audits must remain zero")
    lines = ["import " + target["module"]]
    if any(b["declaration_visibility"] == "private" for b in bindings):
        lines += ["import Lean.Elab.Print", "import Lean.PrivateName"]
    lines.append("")
    for binding in bindings:
        user = binding["user_qualified_name"]
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", user):
            raise RuntimeError("Unsupported literal audit identifier")
        if binding["declaration_visibility"] == "private":
            if canonical:
                raise RuntimeError("Canonical API audit must be an explicit public declaration")
            construction = binding["name_construction"]
            if (construction["api"] != "Lean.mkPrivateNameCore"
                    or construction["main_module"] != target["module"]
                    or construction["private_prefix_numeric_component"] != 0
                    or construction["user_name"] != user):
                raise RuntimeError("Changed private-name construction")
            expected = "_private." + target["module"] + ".0." + user
            command = binding["imported_command_name"]
            if not re.fullmatch(r"ffbaWholeCPrivateAudit[0-9]+_[0-9]+", command):
                raise RuntimeError("Invalid private audit command")

            lines += ['macro "' + command + '" : command => do',
                      "  let id := Lean.mkIdent (Lean.mkPrivateNameCore `" + target["module"] + " `" + user + ")",
                      "  `(#print axioms $id:ident)", command, ""]
        elif binding["declaration_visibility"] == "public":
            expected = user
            if canonical:
                if binding["type_check_command"] != "#check @" + expected:
                    raise RuntimeError("Changed canonical imported type check")
                lines.append("#check @" + expected)
            lines += ["#print axioms " + expected, ""]
        else:
            raise RuntimeError("Unresolved audit visibility")
        if binding["qualified_name"] != expected:
            raise RuntimeError("Changed resolved audit name")
    text = "\n".join(lines)
    if text != target["imported_audit_source_utf8"]:
        raise RuntimeError("Imported audit differs from the reviewed literal template")
    checked(text.encode(), target["imported_audit_source_identity"], "Pinned imported audit")
    if [b["qualified_name"] for b in bindings] != target["exact_ordered_imported_audit_names"]:
        raise RuntimeError("Resolved imported audit ordering changed")
    if canonical and target["imported_type_check_names"] != target["exact_ordered_imported_audit_names"]:
        raise RuntimeError("Canonical imported type checks differ from axiom endpoints")
    return text


class EntryBudgetReached(RuntimeError):
    pass

def configure_deadline():
    global JOB_DEADLINE, ENTRY_CUTOFF, ACTUAL_JOB
    jobs = api("/actions/runs/" + RUN + "/attempts/1/jobs?per_page=100")
    matches = [j for j in jobs["jobs"] if j["name"] == M["workflow_job_name"]]
    if len(matches) != 1 or not matches[0].get("started_at") or matches[0]["head_sha"] != HEAD:
        raise RuntimeError("Cannot bind the actual current job start")
    ACTUAL_JOB = matches[0]
    start = datetime.datetime.fromisoformat(ACTUAL_JOB["started_at"].replace("Z", "+00:00")).timestamp()
    if M["cohort_budget_seconds"] != 19800 or M["job_timeout_seconds"] != 21600:
        raise RuntimeError("Changed reviewed job and cohort wall budgets")
    JOB_DEADLINE = start + M["cohort_budget_seconds"]
    upload = M["preservation"]["transport_seconds"] + 110
    final_reserve = upload + 300
    target_reserve = 3 * 1200 + 2 * upload + 120 + 120
    ENTRY_CUTOFF = JOB_DEADLINE - target_reserve - final_reserve
    write_json("deadline.json", {
        "actual_job": ACTUAL_JOB["id"], "job_started_at": ACTUAL_JOB["started_at"],
        "cohort_deadline_epoch": JOB_DEADLINE, "source_entry_cutoff_epoch": ENTRY_CUTOFF,
        "target_reserve_seconds": target_reserve, "final_reserve_seconds": final_reserve,
        "per_native_process_seconds": 1200, "repository_publication_processes": 0,
        "root_binding_wait_seconds": 600, "root_binding_max_polls": 20,
        "per_metadata_transaction_seconds": 120,
    })


def require_entry_budget():
    network_allowed()
    if (STOP_SIGNAL is not None or time.time() >= ENTRY_CUTOFF
            or API_REQUESTS + 150 > 750):
        raise EntryBudgetReached("No source entry: insufficient complete-target and final-preservation budget")


def preflight():
    global CATALOG, PROVIDERS, TARGETS, STANDARD_FILES
    if (os.environ.get("GITHUB_EVENT_NAME") != "push"
            or os.environ.get("GITHUB_RUN_ATTEMPT") != "1"
            or os.environ.get("GITHUB_REPOSITORY") != REPO
            or os.environ.get("GITHUB_REF_NAME") != BRANCH):
        raise RuntimeError("Only the exact original main ACTIVATE push is permitted")
    if M["schema"] != "FFBA_TRANSPORT_ZERO_ENTRY_CONTINUATION_MANIFEST_V1" or M["status"] != "ROOT_FROZEN_FOR_ONE_EXECUTION":
        raise RuntimeError("Manifest is not the exact frozen authorization")
    if (M["repository"] != REPO or M["branch"] != BRANCH or M["prefix"] != PREFIX
            or M["owner_anchor"] != OWNER_ANCHOR or M["claim_marker"] != CLAIM_MARKER):
        raise RuntimeError("Manifest ownership boundary differs")
    if M["runtime"] != PINNED_RUNTIME or M["checker"] != PINNED_CHECKER or M["limits"] != PINNED_LIMITS:
        raise RuntimeError("Original runtime/checker/limit semantics changed")
    if M["allowed_axioms"] != ["propext", "Classical.choice", "Quot.sound"]:
        raise RuntimeError("Changed exact axiom allowlist")
    if (M["publication_transport"] != "OFFICIAL_IMMUTABLE_ARTIFACTS_ONLY_NO_REPOSITORY_MUTATIONS"
            or M["repository_api_mutations"] != 0 or M["maximum_artifacts"] != 10
            or M["root_binding_policy"] != "ROOT_CREATE_ONLY_TRANSPORT_ZERO_ENTRY_CONTINUATION_PRESERVING_ORIGINAL_V2_FILE"
            or M["root_binding_wait_seconds"] != 600 or M["root_binding_max_polls"] != 20):
        raise RuntimeError("Read-only source-entry/preservation policy differs")
    if (M["unentered_original_admissions"] != ZERO_ENTRY_POLICY["source_contracts"]
            or M["zero_entry_continuation_policy"] != ZERO_ENTRY_POLICY
            or tuple(M["excluded_prior_source_ids"]) != EXCLUDED_PRIOR_SOURCES
            or M["global_source_entry_prefix"] != GLOBAL_ENTRY_PREFIX
            or M["global_continuation_entry_prefix"] != CONTINUATION_PREFIX
            or M["prior_source_current_disposition"] != "EXACT_TRANSPORT_ZERO_ENTRY_ADOPTED_ONCE_ALL_OTHER_PRIOR_SOURCES_EXCLUDED"):
        raise RuntimeError("Only the separately adopted unchanged transport zero-entry exception is permitted")
    review = M["review_evidence"]
    if review["root_zero_entry_preparation_adoption"] != ZERO_ENTRY_POLICY["pins"]["adoption"]:
        raise RuntimeError("The exact separate Root zero-entry preparation adoption is not bound")
    for key in ("current_control_peer", "current_root_review"):
        pin = review.get(key)
        if (not isinstance(pin, dict) or set(pin) != {"bytes", "sha256", "git_blob"}
                or not isinstance(pin["bytes"], int) or pin["bytes"] <= 0
                or not re.fullmatch(r"[0-9a-f]{64}", pin["sha256"])
                or not re.fullmatch(r"[0-9a-f]{40}", pin["git_blob"])
                or pin["git_blob"] == "0" * 40):
            raise RuntimeError("Root freeze must bind both distinct CONTROL and Root review identities")
    checked(Path(__file__).read_bytes(), M["controller_identity"], "Reviewed controller")
    checked(Path(__file__).with_name("entry.js").read_bytes(), M["launcher_identity"], "Reviewed Node launcher")
    checked(Path(__file__).with_name("action.yml").read_bytes(), M["action_identity"], "Reviewed local action")
    if M["preservation"] != {"retention_days": 90, "retire_owned_branch": False,
                             "transport_seconds": 600, "upload_overwrite": False}:
        raise RuntimeError("Changed finite original artifact-preservation semantics")
    read_only_diagnostic_preflight()
    activation_raw = Path(__file__).with_name("ACTIVATE.json").read_bytes()
    activation = json.loads(activation_raw)
    if activation["schema"] != "FFBA_TRANSPORT_ZERO_ENTRY_CONTINUATION_ACTIVATE_ONLY_V1":
        raise RuntimeError("Wrong separate activation record")
    for key in ("manifest", "controller"):
        if not isinstance(activation[key], dict) or set(activation[key]) != {"bytes", "sha256", "git_blob"}:
            raise RuntimeError("Activation needs a complete exact identity")
    checked(MANIFEST_PATH.read_bytes(), activation["manifest"], "Exact activated manifest")
    checked(Path(__file__).read_bytes(), activation["controller"], "Exact activated controller")
    if tuple(activation["source_git_blobs"]) != TARGET_SOURCES or activation["owner_anchor"] != OWNER_ANCHOR:
        raise RuntimeError("Wrong activated source or owner")
    if not re.fullmatch(r"[0-9a-f]{40}", activation["staging_commit"]):
        raise RuntimeError("Missing exact immutable staging parent")
    head_info = api("/commits/" + HEAD)
    files = head_info.get("files", [])
    if ([p["sha"] for p in head_info["parents"]] != [activation["staging_commit"]]
            or len(files) != 1 or files[0]["filename"] != ACTIVATION_PATH
            or files[0]["status"] != "added" or files[0]["sha"] != ident(activation_raw)["git_blob"]):
        raise RuntimeError("Activation must be the exact one-file child of its staging parent")
    write_json("activation.json", {"activation": activation, "identity": ident(activation_raw),
                                 "commit": HEAD, "staging_parent": activation["staging_commit"]})
    live_claim()
    manifest_identity = ident(MANIFEST_PATH.read_bytes())
    CATALOG, catalog_bytes = pinned_json(M["source_catalog"], "Exact singleton global-rank transport catalog")
    PROVIDERS, provider_bytes = pinned_json(M["provider_catalog"], "Exact three original FULL PASS copied-provider catalog")
    if CATALOG["schema"] != "FFBA_TRANSPORT_ZERO_ENTRY_CONTINUATION_SOURCE_CATALOG_V1":
        raise RuntimeError("Wrong source catalog schema")
    TARGETS = CATALOG["sources"]
    if len(TARGETS) != 1:
        raise RuntimeError("Exactly the unchanged zero-entry rank-transport target is selected")
    accepted = PROVIDERS["accepted_pairs"]
    owned = PROVIDERS["compiled_proof_providers"]
    native = PROVIDERS["native_inline_providers"]
    if (PROVIDERS["schema"] != "FFBA_GLOBAL_RANK_TRANSPORT_PROVIDER_CATALOG_V1"
            or accepted != [] or len(owned) != 3 or native != []
            or len(PROVIDERS["donors"]) != 3 or PROVIDERS["count"] != 3
            or PROVIDERS["copy_only"] is not True
            or PROVIDERS["accepted_provider_compiles"] != 0
            or PROVIDERS["accepted_provider_replays"] != 0
            or PROVIDERS["owned_provider_compiles"] != 0
            or PROVIDERS["owned_provider_replays"] != 0
            or PROVIDERS["native_inline_provider_compiles"] != 0
            or PROVIDERS["native_inline_provider_replays"] != 0):
        raise RuntimeError("Only the exact three original FULL PASS copy-only providers are permitted")
    all_providers = accepted + owned + native
    available = {p["module"] for p in all_providers}
    if available != {"P196.CarrySwitchCofinalProfile", "P196.CarrySwitchCofinalMaximal",
                     "P196.CarrySwitchGlobalRank"}:
        raise RuntimeError("Exact three-module copied context differs")
    donors = {d["donor_id"]: d for d in PROVIDERS["donors"]}
    if (len(donors) != 3 or len({d["artifact_id"] for d in donors.values()}) != 3
            or any(d["kind"] != "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ"
                   for d in donors.values())):
        raise RuntimeError("Exact three original compile donor routes differ")
    for provider in owned:
        if donors.get(provider["donor_id"]) != provider["compile_artifact"]:
            raise RuntimeError("Original compile donor route differs from its provider descriptor")
        validate_owned_receipt(provider)
    for provider in native:
        validate_native_inline_provider(provider)
    for provider in all_providers:
        module_path(provider["module"], ".lean")
        if provider["module"] == "P196.UniformCapLeftTailDynamics.RootEightB581Row107FourSixPhaseTen":
            raise RuntimeError("Refuted033 provider is prohibited")
        if any(i.startswith("P196.") and i not in available for i in provider["imports"]):
            raise RuntimeError("The exact copied provider context is not closed")
    by_module = {p["module"]: p for p in all_providers}
    reached, active = set(), set()
    def visit(module):
        if not module.startswith("P196."):
            return
        if module in active:
            raise RuntimeError("Copied provider import cycle")
        if module in reached:
            return
        active.add(module)
        for dependency in by_module[module]["imports"]:
            visit(dependency)
        active.remove(module)
        reached.add(module)
    for root in PROVIDER_ROOTS:
        visit(root)
    if reached != available:
        raise RuntimeError("The copied context is not exactly the three-provider closure")
    standard, _ = pinned_json(M["standard_object_catalog"], "Pinned official standard objects")
    STANDARD_FILES = standard["files"]
    if standard["file_count"] != 1471 or len(STANDARD_FILES) != 1471:
        raise RuntimeError("Pinned standard-object inventory differs")
    snapshot_values = {}
    for name, pin in M["current_snapshots"].items():
        value, _ = pinned_json(pin, "Bounded exclusion authority " + name)
        snapshot_values[name] = set(literal_strings(value))
    protected = set(M["never_enter_source_ids"]) | set(M["legacy_unknown_source_ids"]) | set(EXCLUDED_PRIOR_SOURCES)
    protected |= {p["source"]["git_blob"] for p in all_providers}
    seen_modules, seen_sources = set(available), set()
    for index, (target, specification) in enumerate(zip(TARGETS, TARGET_SPECS), 1):
        module, source = target["module"], target["source_identity"]
        if (module != specification["module"] or source != specification["source"]
                or target["exact_ordered_audit_names"] != specification["audits"]
                or target["verification_scope"] != specification["verification_scope"]
                or target["proof_claim"] != specification["proof_claim"]
                or target["predecessor"] != specification["predecessor"] or target["original_catalog_sequence"] is not None
                or target["full_topological_sequence"] != index
                or target["zero_entry_adoption_contract"] != ZERO_ENTRY_POLICY["source_contracts"][index - 1]):
            raise RuntimeError("Exact fresh source/audit/scope/order changed")
        module_path(module, ".lean")
        if module in seen_modules or source["git_blob"] in seen_sources:
            raise RuntimeError("Duplicate target or provider shadowing")
        data = target["full_source_utf8"].encode()
        checked(data, source, module)
        if (target["relative_source"] != module.replace(".", "/") + ".lean"
                or target["imports"] != specification["imports"]
                or any(i.startswith("P196.") and i not in seen_modules for i in target["imports"])
                or re.findall(r"^import\s+(\S+)\s*$", target["full_source_utf8"], re.M) != target["imports"]):
            raise RuntimeError("The exact source path or ordered dependency closure differs")
        directives = re.findall(r"^\s*(#print\s+axioms\s+\S+)\s*$", target["full_source_utf8"], re.M)
        if (directives != target["literal_audit_directives"] or len(directives) != len(specification["audits"])
                or target["expected_audit_count"] != len(specification["audits"])
                or target["expected_imported_audit_count"] != len(specification["audits"])
                or target["exact_ordered_imported_audit_names"] != specification["audits"]
                or target["imported_api_bindings"] != [] or target["imported_type_check_names"] != []
                or len(target["audit_bindings"]) != len(specification["audits"])
                or any(b["declaration_visibility"] != "public" for b in target["audit_bindings"])):
            raise RuntimeError("Literal inline/imported public audit binding differs")
        if source["git_blob"] in protected or any(source["git_blob"] in v or source["sha256"] in v for v in snapshot_values.values()):
            raise RuntimeError("Selected source is consumed, held, accepted or already recorded")
        build_imported_audit(target)
        if re.search(r"\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b", target["full_source_utf8"]):
            raise RuntimeError("Forbidden executable source construct")
        if re.search(r"^\s*#(?:eval|reduce|check)\b", target["full_source_utf8"], re.M):
            raise RuntimeError("Unplanned evaluation/checking command")
        target.update(source=source, source_utf8=target["full_source_utf8"],
                      audits=target["exact_ordered_audit_names"],
                      imported_audits=target["exact_ordered_imported_audit_names"],
                      max_original_compiler_entries=1)
        SOURCE_BYTES[module] = data
        seen_modules.add(module)
        seen_sources.add(source["git_blob"])
    if tuple(t["source"]["git_blob"] for t in TARGETS) != TARGET_SOURCES:
        raise RuntimeError("Exact selected source sequence differs")
    if (CATALOG["selected_target_dependencies"] != []
            or CATALOG["audit_vector"] != [3]
            or CATALOG["ordered_inline_audits"] != [n for t in TARGETS for n in t["audits"]]
            or CATALOG["ordered_imported_audits"] != [n for t in TARGETS for n in t["imported_audits"]]
            or M["fresh_dependency_policy"] != "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN"):
        raise RuntimeError("Copied-only dependency scope or exact three audits differ")
    if not all(os.environ.get(k) for k in ("ACTIONS_RUNTIME_TOKEN", "ACTIONS_RESULTS_URL", "FFBA_NODE_BINARY")):
        raise RuntimeError("Reviewed Node-action artifact runtime is absent")
    validate_zero_entry_evidence()
    for target in TARGETS:
        read_original_zero_entry_authority(target)
    assert_continuation_paths_absent()
    configure_deadline()
    write_json("input_identity.json", {
        "manifest": manifest_identity, "controller": ident(Path(__file__).read_bytes()),
        "source_catalog": ident(catalog_bytes), "provider_catalog": ident(provider_bytes),
        "source_commit": HEAD, "targets": 1, "inline_audits": 3, "imported_audits": 3,
        "accepted": 0, "owned_PASS": 3, "native_inline_only": 0,
        "repository_api_mutations": 0, "excluded_prior_sources": list(EXCLUDED_PRIOR_SOURCES),
        "zero_entry_adoption": ZERO_ENTRY_POLICY["pins"]["adoption"],
        "original_run_id": ZERO_ENTRY_POLICY["original_run_id"], "original_source_native_entries": 0,
        "maximum_total_selected_source_native_entries": 1, "recursive_continuation": False,
        "p196_impossibility_claims": 0})


def redact_transport(text):
    replacements = 0
    secrets = [v for k, v in os.environ.items()
               if v and ("TOKEN" in k or k.endswith("_SECRET")) and len(v) >= 8]
    for secret in sorted(set(secrets), key=len, reverse=True):
        occurrences = text.count(secret)
        if occurrences:
            text = text.replace(secret, "[REDACTED_CREDENTIAL]")
            replacements += occurrences
    text, query_count = re.subn(r"https?://[^\s'\"<>?]+\?[^\s'\"<>]*",
                               "[REDACTED_SIGNED_OR_QUERY_URL]", text)
    return text, replacements + query_count

def public_exception(exc):
    message, redactions = redact_transport(str(exc))
    return {"type": type(exc).__name__, "message": message, "redactions": redactions}

def transport_environment():
    env = clean_environment()
    for key in ("ACTIONS_RUNTIME_TOKEN", "ACTIONS_RESULTS_URL", "ACTIONS_RUNTIME_URL"):
        if os.environ.get(key):
            env[key] = os.environ[key]
    env.pop("GITHUB_TOKEN", None)
    return env

def parse_action_outputs(path):
    if not path.is_file():
        raise RuntimeError("Uploader output file absent")
    lines = path.read_text().splitlines()
    result, index = {}, 0
    while index < len(lines):
        line = lines[index]
        index += 1
        if not line:
            continue
        if "<<" in line and ("=" not in line or line.index("<<") < line.index("=")):
            key, delimiter = line.split("<<", 1)
            chunks = []
            while index < len(lines) and lines[index] != delimiter:
                chunks.append(lines[index])
                index += 1
            if index == len(lines):
                raise RuntimeError("Unterminated action output")
            index += 1
            value = "\n".join(chunks)
        elif "=" in line:
            key, value = line.split("=", 1)
        else:
            raise RuntimeError("Unexpected action output format")
        if key in result:
            raise RuntimeError("Duplicate action output")
        result[key] = value
    return result


def setup_uploader():
    global UPLOADER
    folder = ROOT / "official-upload-artifact"
    env = clean_environment()
    required_run("uploader-init", ["git", "init", folder], ROOT, env)
    required_run("uploader-fetch", ["git", "fetch", "--depth", "1", "https://github.com/actions/upload-artifact", UPLOADER_COMMIT], folder, env)
    required_run("uploader-checkout", ["git", "checkout", "--detach", "FETCH_HEAD"], folder, env)
    pin = required_run("uploader-pin", ["git", "rev-parse", "HEAD"], folder, env)
    if pin["stdout"].strip() != UPLOADER_COMMIT:
        raise RuntimeError("Official artifact uploader commit mismatch")
    UPLOADER = folder / "dist" / "upload" / "index.js"
    if not UPLOADER.is_file():
        raise RuntimeError("Pinned official uploader entry absent")
    node = Path(os.environ["FFBA_NODE_BINARY"])
    version = required_run("uploader-node-version", [node, "--version"], ROOT, env)
    if not version["stdout"].strip().startswith("v24."):
        raise RuntimeError("The reviewed uploader requires the Node24 action runtime")
    write_json("uploader_identity.json", {
        "commit": UPLOADER_COMMIT, "entry": file_identity(UPLOADER),
        "node": file_identity(node), "version": version["stdout"],
        "overwrite": False, "credential_scope": "OFFICIAL_UPLOADER_ONLY",
    })

def package_files(label, paths):
    if not re.fullmatch(r"[a-z0-9-]+", label):
        raise RuntimeError("Unsafe artifact label")
    destination = PACKAGES / (label + ".tar.gz")
    if destination.exists():
        raise RuntimeError("Artifact package cannot be overwritten")
    with tarfile.open(destination, "x:gz") as archive:
        seen = set()
        for name, path in paths:
            if name in seen or name.startswith("/") or ".." in name.split("/"):
                raise RuntimeError("Invalid or duplicate package member")
            if not path.is_file() or path.is_symlink():
                raise RuntimeError("Only literal regular files enter object packages")
            seen.add(name)
            info = archive.gettarinfo(str(path), arcname=name)
            info.uid = info.gid = 0
            info.uname = info.gname = ""
            info.mtime = 0
            with path.open("rb") as stream:
                archive.addfile(info, stream)
    return destination, file_identity(destination)


def uploaded_artifact_metadata(artifact_id, label):
    deadline = time.monotonic() + 110
    observations = []
    delays = (2, 5)
    for attempt in range(3):
        network_allowed()
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise RuntimeError("Artifact metadata propagation deadline reached; upload is not repeated")
        try:
            result = api("/actions/artifacts/" + artifact_id, timeout=min(30, remaining))
            observations.append({"attempt": attempt + 1, "http_status": 200, "observed_at": time.time()})
            write_json("artifact_metadata_probes/" + label + ".json",
                       {"artifact_id": artifact_id, "observations": observations, "upload_retries": 0})
            return result
        except urllib.error.HTTPError as exc:
            observations.append({"attempt": attempt + 1, "http_status": exc.code, "observed_at": time.time()})
            write_json("artifact_metadata_probes/" + label + ".json",
                       {"artifact_id": artifact_id, "observations": observations, "upload_retries": 0})
            if exc.code != 404 or NETWORK_BLOCKED is not None or attempt == 2:
                raise
            if time.monotonic() + delays[attempt] >= deadline:
                raise
            time.sleep(delays[attempt])
    raise RuntimeError("No artifact metadata result")


def upload_package(label, paths):
    global NETWORK_BLOCKED
    network_allowed()
    if len(ARTIFACT_HISTORY) >= 9:
        raise RuntimeError("Finite nine controller artifacts exhausted; one separate fallback is reserved")
    package, package_id = package_files(label, paths)
    private = ROOT / "transport_private"
    private.mkdir(exist_ok=True)
    out_path, err_path = private / (label + ".out"), private / (label + ".err")
    output_path = private / (label + ".outputs")
    output_path.touch(mode=0o600, exist_ok=False)
    name = "ffba-global-rank-transport-zero-entry-continuation-" + RUN + "-" + label
    env = transport_environment()
    env.update({
        "INPUT_NAME": name, "INPUT_PATH": str(package),
        "INPUT_IF-NO-FILES-FOUND": "error", "INPUT_OVERWRITE": "false",
        "INPUT_COMPRESSION-LEVEL": "0", "INPUT_INCLUDE-HIDDEN-FILES": "false",
        "INPUT_RETENTION-DAYS": str(M["preservation"]["retention_days"]),
        "GITHUB_OUTPUT": str(output_path),
    })
    start = time.monotonic()
    timeout = False
    with out_path.open("xb") as out, err_path.open("xb") as err:
        network_allowed()
        process = subprocess.Popen([os.environ["FFBA_NODE_BINARY"], str(UPLOADER)],
            cwd=ROOT, env=env, stdout=out, stderr=err, start_new_session=True)
        try:
            code = process.wait(timeout=M["preservation"]["transport_seconds"])
        except subprocess.TimeoutExpired:
            timeout = True
            os.killpg(process.pid, signal.SIGKILL)
            code = process.wait(timeout=30)


    logs = {}
    network_log = ""
    for stream, path in (("stdout", out_path), ("stderr", err_path)):
        raw = path.read_bytes()
        cleaned, count = redact_transport(raw.decode(errors="replace"))
        network_log += cleaned + "\n"
        public_path = EVIDENCE / "transport" / (label + "." + stream + ".txt")
        public_path.parent.mkdir(parents=True, exist_ok=True)
        public_path.write_text(cleaned)
        public_frame("transport/" + label + "." + stream + ".txt", cleaned.encode())
        logs[stream] = {"original_identity": ident(raw), "published_identity": file_identity(public_path),
                        "redactions": count, "published_path": str(public_path.relative_to(EVIDENCE))}
        path.unlink()
    transport = {"label": label, "artifact_name": name, "package": package_id,
                 "exit_code": code, "wall_timeout": timeout,
                 "elapsed_seconds": time.monotonic() - start, "logs": logs}
    write_json("transport/" + label + ".json", transport)
    print("FFBA_TRANSPORT_RESULT " + json.dumps(transport, sort_keys=True), flush=True)
    if re.search(r"\b(?:HTTP|status|error|response)\b[^\n]*\b(?:401|403|429)\b|rate limit exceeded|secondary rate limit", network_log, re.I):
        NETWORK_BLOCKED = {"transport": "official_uploader", "label": label,
                           "status": "OBSERVED_AUTH_OR_RATE_BLOCK_NO_RETRY", "observed_at": time.time()}
        write_json("network_backoff.json", NETWORK_BLOCKED)
        raise RuntimeError("Uploader authorization/rate block; no further network publication")
    if code != 0 or timeout:
        raise RuntimeError("Evidence upload failed; source entries remain consumed")
    outputs = parse_action_outputs(output_path)
    output_path.unlink()
    if not re.fullmatch(r"[0-9]+", outputs.get("artifact-id", "")):
        raise RuntimeError("Uploader did not return an artifact id")
    digest = outputs.get("artifact-digest", "")
    if not re.fullmatch(r"[0-9a-f]{64}", digest):
        raise RuntimeError("Uploader did not return an exact outer-archive digest")
    write_json("artifact_upload_outputs/" + label + ".json", {
        "artifact_id": int(outputs["artifact-id"]), "artifact_name": name,
        "outer_archive_sha256": digest, "run": RUN, "head": HEAD,
        "official_upload_exit_code": code, "package": package_id,
        "metadata_status": "NOT_YET_OBSERVED", "upload_retries": 0})
    metadata = uploaded_artifact_metadata(outputs["artifact-id"], label)
    if metadata["expired"] or metadata["name"] != name or metadata.get("digest") != "sha256:" + digest:
        raise RuntimeError("Uploaded artifact metadata mismatch")
    run = metadata["workflow_run"]
    if str(run["id"]) != RUN or run["head_sha"] != HEAD:
        raise RuntimeError("Uploaded artifact belongs to a different run/head")
    result = {"artifact_id": metadata["id"], "artifact_name": name,
              "run": RUN, "head": HEAD, "outer_archive": {
                  "bytes": metadata["size_in_bytes"], "sha256": digest},
              "package": package_id, "package_member": package.name,
              "transport": transport, "immutable_overwrite": False}
    ARTIFACT_HISTORY.append(result)
    write_json("artifacts/" + label + ".json", result)
    print("FFBA_IMMUTABLE_ARTIFACT " + json.dumps(result, sort_keys=True), flush=True)
    return result


def network_allowed():
    if NETWORK_BLOCKED is not None:
        raise RuntimeError("Network publication blocked after an observed transport limit or authorization failure")

def current_summary():
    SUMMARY["targets"] = [
        {"module": t["module"], "source": t.get("source", t["source_identity"]),
         "status": OUTCOMES[t["module"]]["status"],
         "verification_status": OUTCOMES[t["module"]].get("verification_status"),
         "verification_scope": t["verification_scope"], "proof_claim": t["proof_claim"],
         "expected_public_theorem_audits": t["expected_audit_count"],
         "expected_imported_axiom_reports": t["expected_imported_audit_count"],
         "expected_existing_api_type_checks": t["imported_type_check_names"],
         "invocations": OUTCOMES[t["module"]].get("invocations", 0),
         "record_path": OUTCOMES[t["module"]].get("record_path"),
         "blocked_by": OUTCOMES[t["module"]].get("blocked_by", []),
         "original_entry": OUTCOMES[t["module"]].get("original_entry")}
        for t in TARGETS if t["module"] in OUTCOMES]
    SUMMARY["verified_public_theorem_audits"] = sum(
        t["expected_audit_count"] for t in TARGETS
        if OUTCOMES.get(t["module"], {}).get("verification_status") == PASS)
    SUMMARY["verified_existing_canonical_modules"] = sum(
        t["verification_scope"] == "EXISTING_CANONICAL_SOURCE_VALIDATION"
        and OUTCOMES.get(t["module"], {}).get("verification_status") == PASS
        for t in TARGETS)
    SUMMARY["verified_existing_imported_api_audits"] = sum(
        len(t["imported_type_check_names"]) for t in TARGETS
        if OUTCOMES.get(t["module"], {}).get("verification_status") == PASS)
    SUMMARY["canonical_new_mathematics_credit"] = 0
    SUMMARY["verified_local_predicate_refutation_modules"] = sum(
        t["verification_scope"] == "LOCAL_PREDICATE_REFUTATION"
        and OUTCOMES.get(t["module"], {}).get("verification_status") == PASS
        for t in TARGETS)
    SUMMARY["usable_provider_count"] = len(PROVIDER_PINS)
    SUMMARY["artifact_count"] = len(ARTIFACT_HISTORY)
    SUMMARY["repository_api_mutations"] = 0
    SUMMARY["repository_checkpoint_operations"] = 0
    SUMMARY["root_bindings"] = {key: value["commit"] for key, value in ROOT_BINDINGS.items()}
    SUMMARY["excluded_prior_sources"] = list(EXCLUDED_PRIOR_SOURCES)
    SUMMARY["root_binding_kind"] = "CURRENT_ZERO_ENTRY_CONTINUATION_AUTHORITY"
    SUMMARY["original_zero_entry_adoption"] = ZERO_ENTRY_POLICY["pins"]["adoption"]
    SUMMARY["original_run_id"] = ZERO_ENTRY_POLICY["original_run_id"]
    SUMMARY["original_zero_entry_evidence_validated"] = set(ZERO_ENTRY_AUTHORITIES) == set(TARGET_SOURCES)
    SUMMARY["original_source_binding_commits"] = {
        key: value["original_binding_commit"] for key, value in ZERO_ENTRY_AUTHORITIES.items()}
    SUMMARY["maximum_total_selected_source_native_entries"] = 1
    SUMMARY["recursive_continuation"] = False
    return SUMMARY



def preserve_compile_stage(index, record, source_path, object_path):
    paths = [("source/" + record["module"].replace(".", "/") + ".lean", source_path)]
    label = "target" + str(index).zfill(3)
    source_receipt = EVIDENCE / (label + "-compile.json")
    write_json(source_receipt.relative_to(EVIDENCE).as_posix(), record)
    paths.append(("compile_receipt.json", source_receipt))
    for stream in ("stdout", "stderr"):
        paths.append(("compile." + stream + ".txt", EVIDENCE / (label + "-compile." + stream + ".txt")))
    if object_path.is_file():
        paths.append(("object/" + record["module"].replace(".", "/") + ".olean", object_path))
    emit_target_evidence(label + "-compile", record)
    return upload_package(label + "-compile", paths)

def preserve_final_stage(index, record):
    label = "target" + str(index).zfill(3)
    receipt_path = EVIDENCE / (label + "-final.json")
    write_json(receipt_path.relative_to(EVIDENCE).as_posix(), record)
    paths = [("complete_receipt.json", receipt_path)]
    for stage in record.get("stages", {}).values():
        for stream in ("stdout", "stderr"):
            paths.append(("logs/" + stage["label"] + "." + stream + ".txt",
                          EVIDENCE / (stage["label"] + "." + stream + ".txt")))
    if record.get("imported_audit_path"):
        paths.append(("imported_audit.lean", Path(record["imported_audit_path"])))
    for item in record.get("object_versions", []):
        if item["stage"] != "compile":
            paths.append(("additional_emitted_objects/" + item["stage"] + ".olean", Path(item["path"])))
    emit_target_evidence(label + "-result", record)
    return upload_package(label + "-result", paths)


def audit_bridge_probe(lean, env):
    specification = M["audit_probe"]
    if (specification["source"]["git_blob"] != "5d8d9acf66a37874984e19fcd87ad61cd3abf377"
            or specification["audit"]["git_blob"] != "1bbf054bfff84c3c873335d831bec8f22d691ea0"):
        raise RuntimeError("Changed reviewed private-audit probe")
    folder = ROOT / "audit_probe"
    folder.mkdir()
    source = blob(specification["source"]["git_blob"])
    audit = blob(specification["audit"]["git_blob"])
    checked(source, specification["source"], "Probe source")
    checked(audit, specification["audit"], "Probe imported audit")
    sp, op = folder / "FFBAPrivateAuditProbe.lean", folder / "FFBAPrivateAuditProbe.olean"
    ap = folder / "ProbeImportedAudit.lean"
    sp.write_bytes(source)
    ap.write_bytes(audit)
    penv = dict(env)
    penv["LEAN_PATH"] = str(folder) + os.pathsep + str(lean.parent.parent / "lib" / "lean")
    expected = ["_private.FFBAPrivateAuditProbe.0.FFBAPrivateAuditProbeNS.outerValue",
                "_private.FFBAPrivateAuditProbe.0.FFBAPrivateAuditProbeNS.Inner.nestedValue"]
    cr = run_process("probe-compile", [lean, "-j1", "-o", op, sp.name], folder, penv)
    inline = audit_output(cr, expected)
    record = {"schema": "FFBA_NONPROJECT_PRIVATE_AUDIT_BRIDGE_V1",
              "source": ident(source), "audit_source": ident(audit),
              "compile": cr, "inline_audit": inline,
              "project_source_entries": 0, "status": "PROBE_REJECTED"}
    original = file_identity(op) if op.is_file() else None
    record["object"] = original
    if inline["passed"] and original is not None and all(r["axioms"] == [] for r in inline["reports"]):
        ar = run_process("probe-imported-audit", [lean, "-j1", ap.name], folder, penv)
        imported = audit_output(ar, expected)
        record["imported"] = ar
        record["imported_audit"] = imported
        if imported["passed"] and all(r["axioms"] == [] for r in imported["reports"]):
            check_file(op, original, "SAME probe object after imported audit")
            record["status"] = "PROBE_PASS_NO_P196_CREDIT"


    write_json("audit_probe.json", record)
    paths = [("FFBAPrivateAuditProbe.lean", sp), ("ProbeImportedAudit.lean", ap),
             ("audit_probe.json", EVIDENCE / "audit_probe.json")]
    for stage in (cr, record.get("imported")):
        if stage is not None:
            for stream in ("stdout", "stderr"):
                paths.append((stage["label"] + "." + stream + ".txt",
                              EVIDENCE / (stage["label"] + "." + stream + ".txt")))
    if op.is_file():
        paths.append(("FFBAPrivateAuditProbe.olean", op))
    record["carrier"] = upload_package("audit-probe", paths)
    SUMMARY["audit_probe"] = {"status": record["status"], "carrier": record["carrier"],
                              "project_source_entries": 0}
    write_json("audit_probe.json", record)
    public_frame("audit-probe/record.json", (EVIDENCE / "audit_probe.json").read_bytes())
    if record["status"] != "PROBE_PASS_NO_P196_CREDIT":
        raise RuntimeError("Private audit bridge failed; every P196 source remains unentered")
    return record

def preserve_initial_context():
    reference = {"kind": "EXACT_COPIED3_ORIGINAL_FULL_PASS_PROVIDER_REFERENCE",
                 "donors": PROVIDERS["donors"], "installed_provider_count": len(INITIAL_PROVIDER_MODULES),
                 "provider_context_index": file_identity(EVIDENCE / "provider_context_index.json"),
                 "new_provider_archive_uploaded": False,
                 "native_inline_qualification": PROVIDERS["provenance_qualification"]}
    write_json("initial_context_reference.json", reference)
    names = ("provider_context_index.json", "runtime_identity.json", "uploader_identity.json",
             "input_identity.json", "activation.json", "deadline.json", "read_only_diagnostic.json",
             "initial_context_reference.json",
             "original_zero_entry/adoption.json", "original_zero_entry/original_controller.py",
             "original_zero_entry/original_manifest.json", "original_zero_entry/original_custody.json",
             "original_zero_entry/terminal_metadata.json", "original_zero_entry/terminal_summary.json",
             "original_zero_entry/failure_analysis.json", "original_zero_entry/validated_authorities.json")
    carrier = upload_package("initial-context-metadata", [(name, EVIDENCE / name) for name in names])
    SUMMARY["initial_context_carrier"] = carrier
    print("FFBA_INITIAL_CONTEXT_VALIDATED " + json.dumps({
        "run_id": RUN, "head": HEAD, "accepted_providers": 0, "original_FULL_PASS_providers": 3,
        "original_native_126_inline_only_providers": 0,
        "artifact": carrier, "provider_compiles": 0, "provider_replays": 0}), flush=True)
    return carrier


def capture_emitted_object(record, path, stage):
    if not path.is_file():
        return None
    identity = file_identity(path)
    versions = record.setdefault("object_versions", [])
    for old in versions:
        if old["identity"] == identity:
            return old
    folder = ROOT / "quarantine" / record["source"]["git_blob"]
    folder.mkdir(parents=True, exist_ok=True)
    destination = folder / (stage + ".olean")
    shutil.copyfile(path, destination)
    check_file(destination, identity, "Captured emitted object")
    value = {"stage": stage, "identity": identity, "path": str(destination)}
    versions.append(value)
    return value

def check_target(index, target, lean, checker, env):
    global CURRENT_RECORD, CURRENT_INDEX
    name = "target" + str(index).zfill(3)
    sp, op = module_path(target["module"], ".lean"), module_path(target["module"], ".olean")
    if sp.exists() or op.exists():
        raise RuntimeError("Target destination already exists")
    assert_provider_integrity()
    live_claim()
    record = {"schema": ZERO_ENTRY_POLICY["continuation_receipt_schema"], "module": target["module"],
              "source": target["source"], "exact_source_utf8": target["source_utf8"],
              "verification_scope": target["verification_scope"], "proof_claim": target["proof_claim"],
              "expected_public_theorem_audits": len(target["audits"]),
              "expected_imported_axiom_reports": len(target["imported_audits"]),
              "expected_existing_api_type_checks": target["imported_type_check_names"],
              "canonical_new_mathematics_credit": 0,
              "source_catalog": M["source_catalog"], "source_catalog_index": index - 1,
              "input_manifest": ident(MANIFEST_PATH.read_bytes()), "source_commit": HEAD,
              "original_catalog_sequence": target["original_catalog_sequence"],
              "runtime_integrity_before": assert_runtime_integrity(),
              "record_path": "targets/" + name + ".json", "imports": target["imports"],
              "status": "UNENTERED", "stages": {}, "invocations": 0,
              "accepted_provider_compiles": 0, "accepted_provider_replays": 0}
    CURRENT_RECORD, CURRENT_INDEX = record, index
    OUTCOMES[target["module"]] = record


    sp.parent.mkdir(parents=True, exist_ok=True)
    sp.write_bytes(SOURCE_BYTES[target["module"]])
    record["source_entry_claim_created"] = False
    record["root_original_binding_exists"] = target["source"]["git_blob"] in ZERO_ENTRY_AUTHORITIES
    record["root_continuation_binding_exists"] = target["source"]["git_blob"] in ROOT_BINDINGS
    record["intended_source_entry_file"] = GLOBAL_ENTRY_PREFIX + "/" + target["source"]["git_blob"] + ".json"
    record["intended_continuation_file"] = CONTINUATION_PREFIX + "/" + target["source"]["git_blob"] + ".json"
    record["original_zero_entry_adoption"] = ZERO_ENTRY_POLICY["pins"]["adoption"]
    record["original_run_id"] = ZERO_ENTRY_POLICY["original_run_id"]
    record["original_run_source_native_entries"] = 0
    record["maximum_total_selected_source_native_entries"] = 1
    record["recursive_continuation"] = False
    record["original_entry"] = reserve_original(target)
    record["source_entry_claim_created"] = True
    record["source_entry_claim_created_by_runner"] = False
    record["source_entry_claim_creation_authority"] = "ROOT_CONTINUATION_CREATE_FILE_RESPONSE_PRESERVING_ORIGINAL_ZERO_ENTRY_AUTHORITY"
    record["root_original_binding_validated"] = True
    record["local_exclusive_intent_created"] = True
    record["status"] = "FIRST_NATIVE_ENTRY_CONTINUATION_CLAIMED_RESULT_UNCOLLECTED"
    write_json(name + ".json", record)
    revalidate_continuation_before_process(target, record, name + "-compile", "compile")
    result = run_process(name + "-compile", [lean, "-j1", "-o", op, sp.relative_to(CONTEXT)], CONTEXT, env)
    record["invocations"] = 1
    record["stages"]["compile"] = result
    record["inline_axiom_audit"] = audit_output(result, target["audits"])
    record["source_after"] = file_identity(sp)
    emitted = capture_emitted_object(record, op, "compile")
    if emitted is not None:
        record["object"] = emitted["identity"]
    clean_source = record["source_after"] == target["source"]
    compile_ok = (result["exit_code"] == 0 and not result["wall_timeout"] and clean_source
                  and emitted is not None and record["inline_axiom_audit"]["passed"])
    record["status"] = "COMPILE_COLLECTED_AWAITING_CHECKS" if compile_ok else "COMPILE_OR_INLINE_AUDIT_REJECTED"
    if not compile_ok:
        op.unlink(missing_ok=True)
    capture_path = Path(emitted["path"]) if emitted else ROOT / "no-emitted-object"
    record["compile_carrier"] = preserve_compile_stage(index, record, sp, capture_path)
    record["compile_preserved_before_checker"] = True
    write_json(name + ".json", record)
    if compile_ok and STOP_SIGNAL is None:
        revalidate_continuation_before_process(target, record, name + "-official-checker", "official_checker")
        kr = run_process(name + "-official-checker", [checker, "-v", target["module"]], CONTEXT, env)
        record["stages"]["official_checker"] = kr
        after_checker = capture_emitted_object(record, op, "after-checker")
        object_same = after_checker is not None and after_checker["identity"] == record["object"]
        record["status"] = "OFFICIAL_CHECKER_REJECTED"
        checker_ok = (kr["exit_code"] == 0 and not kr["wall_timeout"] and object_same
                      and ("replaying " + target["module"]) in kr["stdout"])


        if checker_ok and STOP_SIGNAL is None:
            audit_text = build_imported_audit(target)
            audit_path = ROOT / ("Audit" + str(index) + ".lean")
            audit_path.write_text(audit_text)
            record["imported_audit_path"] = str(audit_path)
            record["imported_audit_source_utf8"] = audit_text
            revalidate_continuation_before_process(target, record, name + "-imported-audit", "imported_audit")
            ar = run_process(name + "-imported-audit", [lean, "-j1", audit_path], CONTEXT, env)
            record["stages"]["imported_axiom_audit"] = ar
            record["imported_axiom_audit"] = audit_output(ar, target["imported_audits"])
            record["imported_api_type_checks"] = {
                "names": target["imported_type_check_names"],
                "command_template": "LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS",
                "passed": ar["exit_code"] == 0 and not ar["wall_timeout"],
                "source": ident(audit_text.encode())}
            after_audit = capture_emitted_object(record, op, "after-imported-audit")
            same = after_audit is not None and after_audit["identity"] == record["object"]
            record["status"] = PASS if same and record["imported_axiom_audit"]["passed"] else "IMPORTED_AXIOM_AUDIT_REJECTED"
    if STOP_SIGNAL is not None and record["status"] != PASS:
        record["status"] = "INTERRUPTED_AFTER_ORIGINAL_ENTRY"
    if file_identity(sp) != target["source"]:
        record["status"] = "SOURCE_IDENTITY_CHANGED_REJECTED"
    assert_provider_integrity()
    record["provider_source_objects_unchanged"] = True
    record["runtime_integrity_after"] = assert_runtime_integrity()
    record["verification_status"] = record["status"]
    if record["status"] != PASS:
        op.unlink(missing_ok=True)
    record["final_carrier"] = preserve_final_stage(index, record)
    record["transport_status"] = "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED"
    if record["status"] == PASS:
        PROVIDER_PINS[target["module"]] = {
            "source": target["source"], "object": record["object"], "imports": target["imports"],
            "origin": {"kind": "PRIOR_FULLY_CHECKED_PASS_THIS_COHORT",
                       "verification_scope": target["verification_scope"],
                       "source_inline_audits": len(target["audits"]),
                       "imported_api_type_checks": target["imported_type_check_names"],
                       "canonical_new_mathematics_credit": 0,
                       "root_binding_commit": record["original_entry"]["commit"],
                       "entry_schema": ZERO_ENTRY_POLICY["continuation_entry_schema"],
                       "original_binding_commit": record["original_entry"]["original_run_authority"]["original_binding_commit"],
                       "original_zero_entry_adoption": ZERO_ENTRY_POLICY["pins"]["adoption"],
                       "compile_carrier": record["compile_carrier"]["artifact_id"],
                       "final_carrier": record["final_carrier"]["artifact_id"]}}
    write_json(name + ".json", record)
    emit_target_evidence(name + "-complete", record)
    print("FFBA_ORIGINAL_TARGET_OUTCOME " + json.dumps({
        "run_id": RUN, "module": target["module"], "source": target["source"],
        "verification_status": record["verification_status"], "transport_status": record["transport_status"],
        "invocations": record["invocations"], "object": record.get("object"),
        "compile_artifact": record["compile_carrier"], "result_artifact": record["final_carrier"]}), flush=True)
    CURRENT_RECORD = None
    CURRENT_INDEX = None


def record_unentered(index, target, status, blockers=()):
    module = target["module"]
    source = target.get("source", target["source_identity"])
    roots = set()
    for name in blockers:
        prior = OUTCOMES.get(name, {})
        roots.update(prior.get("blocking_roots") or [name])
    record = {"schema": ZERO_ENTRY_POLICY["continuation_receipt_schema"],
              "original_zero_entry_adoption": ZERO_ENTRY_POLICY["pins"]["adoption"],
              "original_run_id": ZERO_ENTRY_POLICY["original_run_id"],
              "original_zero_entry_evidence_validated": source["git_blob"] in ZERO_ENTRY_AUTHORITIES,
              "module": module, "source": source, "status": status, "invocations": 0,
              "verification_scope": target["verification_scope"], "proof_claim": target["proof_claim"],
              "expected_public_theorem_audits": target["expected_audit_count"],
              "expected_imported_axiom_reports": target["expected_imported_audit_count"],
              "expected_existing_api_type_checks": target["imported_type_check_names"],
              "canonical_new_mathematics_credit": 0,
              "source_entry_claim_created": False,
              "root_original_binding_exists": source["git_blob"] in ZERO_ENTRY_AUTHORITIES,
              "root_continuation_binding_exists": source["git_blob"] in ROOT_BINDINGS,
              "root_binding_disposition": "HELD_ONCE_BOUND_NO_REENTRY" if source["git_blob"] in ROOT_BINDINGS else "NOT_OBSERVED",
              "blocked_by": list(blockers),
              "blocking_roots": sorted(roots),
              "record_path": "targets/target" + str(index).zfill(3) + ".json"}
    OUTCOMES[module] = record
    write_json(record["record_path"], record)
    return record

def finish_unentered(reason):
    records = []
    for index, target in enumerate(TARGETS, 1):
        if target["module"] in OUTCOMES:
            continue
        blockers = [i for i in target["imports"]
                    if i.startswith("P196.") and i not in PROVIDER_PINS]
        status = "UNENTERED_BLOCKED" if blockers else reason
        records.append(record_unentered(index, target, status, blockers))
    return records

def run_cohort(lean, checker, env):
    for index, target in enumerate(TARGETS, 1):
        if STOP_SIGNAL is not None:
            finish_unentered("UNENTERED_CANCELED")
            break
        if time.time() >= ENTRY_CUTOFF or API_REQUESTS + 150 > 750:
            finish_unentered("UNENTERED_TIME_OR_TRANSPORT_BUDGET")
            break
        blockers = [i for i in target["imports"] if i.startswith("P196.") and i not in PROVIDER_PINS]
        if blockers:
            record_unentered(index, target, "UNENTERED_BLOCKED", blockers)
            continue
        check_target(index, target, lean, checker, env)
    statuses = [OUTCOMES[t["module"]]["status"] for t in TARGETS]
    SUMMARY["status"] = "PASS" if all(s == PASS for s in statuses) else "COMPLETE_WITH_REJECTIONS_OR_UNENTERED"


def collect_incomplete_target(exc):
    if CURRENT_RECORD is None:
        return
    record = CURRENT_RECORD
    record["exception"] = public_exception(exc)
    name = "target" + str(CURRENT_INDEX).zfill(3)
    if isinstance(exc, EntryBudgetReached) and "original_entry" not in record:
        record.update(status="UNENTERED_TIME_BUDGET", invocations=0,
                      source_entry_claim_created=False, root_binding_disposition="RETAIN_ANY_ROOT_BINDING_NO_REENTRY")
        module_path(record["module"], ".lean").unlink(missing_ok=True)
        write_json(name + ".json", record)
        emit_target_evidence(name + "-incomplete", record)
        return
    record["last_stage_status_before_exception"] = record["status"]
    prior = record.get("verification_status")
    record["verification_status"] = prior if prior is not None else "INCOMPLETE_FINAL_INTEGRITY_NOT_ESTABLISHED"
    record["status"] = "PASS_TRANSPORT_PENDING" if prior == PASS else "INCOMPLETE_AFTER_BINDING_OR_ENTRY"
    record["transport_status"] = "PENDING_NO_SOURCE_REENTRY"
    intent = EVIDENCE / "intents" / (name + "-compile.json")
    if intent.is_file():
        observed = json.loads(intent.read_text())
        record["compiler_intent"] = observed
        if observed.get("status") == "PROCESS_CREATED_RESULT_UNCOLLECTED":
            record["invocations"] = 1
    if name + "-compile" in CREATED_PROCESSES:
        record["invocations"] = 1
        record["process_created_observation"] = CREATED_PROCESSES[name + "-compile"]
    elif record.get("local_exclusive_intent_created") and not record.get("invocations"):
        record["invocations"] = None
        record["source_entry_uncertain"] = True
    path = module_path(record["module"], ".olean")
    capture_emitted_object(record, path, "infrastructure-stop")
    path.unlink(missing_ok=True)
    write_json(name + ".json", record)
    emit_target_evidence(name + "-incomplete", record)


def final_evidence_artifact():
    write_json("summary.json", current_summary())
    paths = [(p.relative_to(EVIDENCE).as_posix(), p)
             for p in sorted(EVIDENCE.rglob("*")) if p.is_file()]
    if CURRENT_RECORD is not None:
        for item in CURRENT_RECORD.get("object_versions", []):
            paths.append(("current_emitted_objects/" + item["stage"] + ".olean", Path(item["path"])))
    carrier = upload_package("cohort-final", paths)
    SUMMARY["final_evidence_carrier"] = carrier
    return carrier

class HttpWallDeadline:
    """A real wall timer spans opening, reading and JSON decoding, not only open()."""
    def __init__(self, seconds):
        self.seconds = seconds
    def __enter__(self):
        if self.seconds <= 0:
            raise RuntimeError("No HTTP wall-time budget remains")
        self.prior_handler = signal.getsignal(signal.SIGALRM)
        self.prior_timer = signal.getitimer(signal.ITIMER_REAL)
        if self.prior_timer[0] != 0:
            raise RuntimeError("Unexpected nested HTTP wall timer")
        def expire(signum, frame):
            raise TimeoutError("Read-only HTTP aggregate wall deadline reached")
        signal.signal(signal.SIGALRM, expire)
        signal.setitimer(signal.ITIMER_REAL, self.seconds)
        return self
    def __exit__(self, exc_type, exc, tb):
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, self.prior_handler)
        return False


def public_frame(label, data):
    """Bounded exact public bytes, or explicitly qualified redacted/omitted bytes."""
    global FRAME_BYTES
    if not re.fullmatch(r"[A-Za-z0-9_./-]+", label):
        raise RuntimeError("Invalid public evidence frame label")
    cleaned, redactions = redact_transport(data.decode("utf-8", errors="replace"))
    emitted = cleaned.encode()
    descriptor = {"label": label, "original": ident(data), "published": ident(emitted),
                  "redactions": redactions, "exact": emitted == data}
    if len(emitted) > 4 * 1024 * 1024 or FRAME_BYTES + len(emitted) > 16 * 1024 * 1024:
        descriptor.update(status="BOUNDED_FRAME_OMITTED_ARTIFACT_REQUIRED")
        print("FFBA_EVIDENCE_FRAME " + json.dumps(descriptor, sort_keys=True), flush=True)
        return descriptor
    FRAME_BYTES += len(emitted)
    descriptor.update(status="BEGIN", encoding="base64", chunk_bytes=12288)
    print("FFBA_EVIDENCE_FRAME " + json.dumps(descriptor, sort_keys=True), flush=True)
    for offset in range(0, len(emitted), 12288):
        print("FFBA_EVIDENCE_CHUNK " + json.dumps({
            "label": label, "offset": offset,
            "base64": base64.b64encode(emitted[offset:offset + 12288]).decode("ascii")}), flush=True)
    print("FFBA_EVIDENCE_END " + json.dumps({"label": label, "published": ident(emitted)}), flush=True)
    return descriptor


def emit_target_evidence(label, record):
    public_frame(label + "/receipt.json", (json.dumps(record, ensure_ascii=False, indent=2) + "\n").encode())
    for stage in record.get("stages", {}).values():
        for stream in ("stdout", "stderr"):
            path = EVIDENCE / (stage["label"] + "." + stream + ".txt")
            if path.is_file():
                public_frame(label + "/" + path.name, path.read_bytes())


def observe_http_failure(exc, context=None):
    global NETWORK_BLOCKED
    headers = exc.headers or {}
    context = context or {}
    safe_headers = {key: headers.get(key) for key in (
        "Retry-After", "X-RateLimit-Reset", "X-RateLimit-Remaining",
        "X-RateLimit-Limit", "X-RateLimit-Resource", "X-GitHub-Request-Id")
        if headers.get(key) is not None}
    record = {"transport": "read_only_http", "http_status": exc.code,
              "observed_at": time.time(), "request": context, "headers": safe_headers,
              "response_body_captured": False,
              "response_body_qualification": "Not read: retain bounded original request failure without another network operation.",
              "current_module": CURRENT_RECORD.get("module") if CURRENT_RECORD else None,
              "current_invocations": CURRENT_RECORD.get("invocations") if CURRENT_RECORD else 0,
              "source_binding_ids": sorted(ROOT_BINDINGS),
              "active_process": ACTIVE_PROCESS.pid if ACTIVE_PROCESS is not None else None}
    if exc.code in (401, 403, 429) or headers.get("Retry-After"):
        record["action"] = "STOP_ALL_NETWORK_AND_NEW_SOURCE_ENTRIES_NO_RETRY"
        NETWORK_BLOCKED = record
        write_json("network_backoff.json", record)
    else:
        record["action"] = "PROPAGATE_FAILURE_NO_RETRY_EXCEPT_EXPLICIT_SAME_ID_404_WAIT"
    write_json("http_failures/" + str(API_REQUESTS).zfill(4) + ".json", record)
    print("FFBA_HTTP_FAILURE " + json.dumps(record, sort_keys=True), flush=True)


def api(path, method="GET", payload=None, timeout=120):
    global API_REQUESTS
    network_allowed()
    if method != "GET" or payload is not None:
        raise RuntimeError("Repository API mutations are absent from this controller")
    allowed = (
        re.fullmatch(r"/git/blobs/[0-9a-f]{40}", path)
        or re.fullmatch(r"/commits/[0-9a-f]{40}", path)
        or re.fullmatch(r"/contents/(?:" + re.escape(GLOBAL_ENTRY_PREFIX) + "|"
                        + re.escape(CONTINUATION_PREFIX) + r")/(?:" + "|".join(TARGET_SOURCES)
                        + r")\.json\?ref=main", path)
        or path == "/issues/comments/" + str(OWNER_ANCHOR)
        or path == "/actions/runs/" + RUN
        or path == "/actions/runs/" + RUN + "/attempts/1/jobs?per_page=100"
        or re.fullmatch(r"/actions/artifacts/[0-9]+", path))
    if not allowed:
        raise RuntimeError("Endpoint outside the finite read-only route")
    if API_REQUESTS >= 750:
        raise RuntimeError("Finite read-only REST budget exhausted")
    if HTTP_METADATA_DEADLINE is not None:
        timeout = min(timeout, HTTP_METADATA_DEADLINE - time.monotonic())
    API_REQUESTS += 1
    context = {"sequence": API_REQUESTS, "method": "GET", "host": "api.github.com",
               "path": path.split("?", 1)[0], "stage": CONTROL_STAGE}
    req = urllib.request.Request(API + path, method="GET", headers={
        "Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
        "User-Agent": "FFBA-Root361-artifact-only-original-check",
        "X-GitHub-Api-Version": "2022-11-28"})
    try:
        with HttpWallDeadline(timeout):
            with urllib.request.build_opener(NoRedirect).open(req, timeout=timeout) as response:
                status = response.status
                raw = response.read(8 * 1024 * 1024 + 1)
            if status != 200 or len(raw) > 8 * 1024 * 1024:
                raise RuntimeError("Read-only JSON response status or size is invalid")
            return json.loads(raw)
    except urllib.error.HTTPError as exc:
        observe_http_failure(exc, context)
        raise


def read_only_diagnostic_preflight():
    global RUN_METADATA
    run = api("/actions/runs/" + RUN)
    if (str(run["id"]) != RUN or run["run_attempt"] != 1 or run["head_sha"] != HEAD
            or run["event"] != "push" or run["head_branch"] != BRANCH
            or run["repository"]["full_name"] != REPO
            or run["path"] != M["workflow_path"]):
        raise RuntimeError("Actual original workflow/run binding differs")
    RUN_METADATA = run
    write_json("read_only_diagnostic.json", {
        "observed_run": {k: run[k] for k in ("id", "run_attempt", "head_sha", "workflow_id", "path", "event", "head_branch")},
        "repository_api_mutations": 0, "failed_git_data_checkpoint_endpoints_called": 0,
        "qualification": "A successful bounded run metadata read does not resolve or retry the earlier HTTP403."})
    print("FFBA_READ_ONLY_PREFLIGHT " + json.dumps({
        "run_id": RUN, "head": HEAD, "workflow_id": run["workflow_id"],
        "attempt": 1, "repository_api_mutations": 0}), flush=True)


def direct_dependency_plan(target):
    initial = {p["module"]: p for p in
               PROVIDERS["accepted_pairs"] + PROVIDERS["compiled_proof_providers"] + PROVIDERS["native_inline_providers"]}
    selected = {p["module"]: (index, p) for index, p in enumerate(TARGETS, 1)}
    target_index = selected[target["module"]][0]
    result = []
    for module in target["imports"]:
        if not module.startswith("P196."):
            continue
        if module in initial:
            provider = initial[module]
            result.append({"kind": "COPIED_EXACT_PROVIDER", "module": module,
                           "source": provider["source"], "object": provider["object"]})
        else:
            index, provider = selected[module]
            if index >= target_index:
                raise RuntimeError("A fresh dependency must precede its consumer")
            result.append({"kind": "PLANNED_EARLIER_FRESH_TARGET", "module": module,
                           "source": provider["source"], "target_index": index,
                           "ordered_audits": provider["audits"],
                           "verification_scope": provider["verification_scope"],
                           "required_status": "REQUIRE_FULL_PASS",
                           "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"})
    return result


def resolve_direct_dependencies(target):
    resolved = []
    for plan in direct_dependency_plan(target):
        module = plan["module"]
        pin = PROVIDER_PINS.get(module)
        if pin is None:
            raise RuntimeError("A direct dependency has no admitted object")
        if pin["source"] != plan["source"]:
            raise RuntimeError("A direct dependency source changed")
        check_file(module_path(module, ".lean"), pin["source"], "Direct provider source")
        check_file(module_path(module, ".olean"), pin["object"], "Direct provider object")
        if plan["kind"] == "COPIED_EXACT_PROVIDER":
            if pin["object"] != plan["object"] or module not in INITIAL_PROVIDER_MODULES:
                raise RuntimeError("A copied direct dependency differs from its original pinned object")
            resolved.append({**plan, "resolution": "EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED"})
            continue
        index = plan["target_index"]
        provider = TARGETS[index - 1]
        record = OUTCOMES.get(module)
        if (record is None or provider["module"] != module or provider["source"] != plan["source"]
                or record.get("status") != PASS or record.get("verification_status") != PASS
                or record.get("transport_status") != "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED"
                or record.get("invocations") != 1 or record.get("source_entry_claim_created") is not True
                or record.get("source_commit") != HEAD
                or record.get("input_manifest") != ident(MANIFEST_PATH.read_bytes())
                or record.get("source_catalog") != M["source_catalog"]
                or record.get("source_catalog_index") != index - 1
                or record.get("source") != provider["source"] or record.get("source_after") != provider["source"]
                or record.get("imports") != provider["imports"] or record.get("object") != pin["object"]
                or record.get("provider_source_objects_unchanged") is not True
                or record.get("compile_preserved_before_checker") is not True):
            raise RuntimeError("A planned dependency lacks the exact same-run durable FULL PASS")
        if set(record["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}:
            raise RuntimeError("A planned dependency is missing a verification stage")
        for stage in record["stages"].values():
            if (stage["status"] != "COLLECTED" or stage["process_created"] is not True
                    or stage["exit_code"] != 0 or stage["wall_timeout"]):
                raise RuntimeError("A planned dependency stage was not successfully collected")
            for stream in ("stdout", "stderr"):
                check_file(EVIDENCE / (stage["label"] + "." + stream + ".txt"),
                           stage[stream + "_identity"], "Fresh dependency original stage stream")
        if "replaying " + module not in record["stages"]["official_checker"]["stdout"]:
            raise RuntimeError("A planned dependency checker did not replay its exact module")
        for key, stage, names in (
                ("inline_axiom_audit", "compile", provider["audits"]),
                ("imported_axiom_audit", "imported_axiom_audit", provider["imported_audits"])):
            audit = audit_output(record["stages"][stage], names)
            if not audit["passed"] or audit != record[key]:
                raise RuntimeError("A planned dependency exact ordered audit changed")
        if (record["imported_audit_source_utf8"] != build_imported_audit(provider)
                or record["runtime_integrity_before"]["status"] != "EXACT"
                or record["runtime_integrity_after"] != assert_runtime_integrity()
                or not record.get("object_versions")
                or any(v["identity"] != pin["object"] for v in record["object_versions"])):
            raise RuntimeError("A planned dependency object, runtime or imported script changed")
        source = provider["source"]["git_blob"]
        if source not in ROOT_BINDINGS or record["original_entry"]["commit"] != ROOT_BINDINGS[source]["commit"]:
            raise RuntimeError("A planned dependency lacks its exact Root original creation authority")
        for key in ("compile_carrier", "final_carrier"):
            carrier = record[key]
            if (carrier not in ARTIFACT_HISTORY or carrier["run"] != RUN or carrier["head"] != HEAD
                    or carrier["immutable_overwrite"] is not False
                    or carrier["transport"]["exit_code"] != 0 or carrier["transport"]["wall_timeout"]):
                raise RuntimeError("A planned dependency lacks verified original artifact custody")
        origin = pin["origin"]
        if (origin["kind"] != "PRIOR_FULLY_CHECKED_PASS_THIS_COHORT"
                or origin["root_binding_commit"] != record["original_entry"]["commit"]
                or origin["compile_carrier"] != record["compile_carrier"]["artifact_id"]
                or origin["final_carrier"] != record["final_carrier"]["artifact_id"]):
            raise RuntimeError("A planned dependency provider admission is not its original FULL PASS")
        record_path = EVIDENCE / ("target" + str(index).zfill(3) + ".json")
        if json.loads(record_path.read_text()) != record:
            raise RuntimeError("A planned dependency's final local receipt changed")
        resolved.append({**plan, "object": pin["object"],
                         "resolution": "SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED",
                         "original_binding_commit": record["original_entry"]["commit"],
                         "final_local_receipt": file_identity(record_path),
                         "compile_carrier": record["compile_carrier"],
                         "final_carrier": record["final_carrier"]})
    return resolved


def validate_zero_entry_evidence():
    global ZERO_ENTRY_CONTROLLER_BYTES
    pins = ZERO_ENTRY_POLICY["pins"]
    values = {}
    for name, pin in pins.items():
        if name == "original_controller":
            if ZERO_ENTRY_CONTROLLER_BYTES is None:
                ZERO_ENTRY_CONTROLLER_BYTES = blob(pin["git_blob"])
            raw = ZERO_ENTRY_CONTROLLER_BYTES
            checked(raw, pin, "Original zero-entry controller")
        else:
            value, raw = pinned_json(pin, "Original transport zero-entry " + name)
            values[name] = json.loads(raw)
        path = EVIDENCE / "original_zero_entry" / (name + (".py" if name == "original_controller" else ".json"))
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    adoption = values["adoption"]
    original, summary = values["original_manifest"], values["terminal_summary"]
    custody, terminal = values["original_custody"], values["terminal_metadata"]
    analysis = values["failure_analysis"]
    old_run, old_head = ZERO_ENTRY_POLICY["original_run_id"], ZERO_ENTRY_POLICY["original_head"]
    old_job = ZERO_ENTRY_POLICY["original_job_id"]
    contract = ZERO_ENTRY_POLICY["source_contracts"][0]
    spec = TARGET_SPECS[0]
    source, module = spec["source"], spec["module"]
    if (len(TARGET_SPECS) != 1 or len(ZERO_ENTRY_POLICY["source_contracts"]) != 1
            or adoption["schema"] != "ROOT361_TRANSPORT_ZERO_ENTRY_PREPARATION_ADOPTION_V1"
            or adoption["status"] != "PREPARATION_ONLY_NOT_EXECUTION_AUTHORIZATION"
            or adoption["owner"] != "/root" or adoption["repository"] != REPO
            or adoption["prior_publication"] != ZERO_ENTRY_POLICY["original_checkpoint"]
            or adoption["prior_source"] != source["git_blob"]
            or adoption["prior_run_id"] != str(old_run) or adoption["prior_attempt"] != 1
            or adoption["prior_job_id"] != old_job or adoption["prior_head"] != old_head
            or adoption["preparation_contract"] != ZERO_ENTRY_POLICY["root_preparation_contract"]
            or adoption["held_original_file"]["path"] != contract["original_global_path"]
            or adoption["held_original_file"]["identity"] != contract["original_binding_identity"]
            or adoption["held_original_file"]["original_create_file_commit"] != contract["original_binding_commit"]):
        raise RuntimeError("No exact separate Root transport zero-entry preparation adoption")
    for key, name in (("original_controller", "original_controller"),
                      ("original_manifest", "original_manifest"),
                      ("original_summary", "terminal_summary"),
                      ("creation_custody", "original_custody"),
                      ("terminal_metadata", "terminal_metadata"),
                      ("failure_analysis", "failure_analysis")):
        if adoption[key] != pins[name]["git_blob"]:
            raise RuntimeError("Root preparation adoption changed an original evidence pin: " + key)
    if (adoption["original_log"] != ZERO_ENTRY_POLICY["original_log"]["git_blob"]
            or adoption["preparation_contract"]["new_global_create_only_path"] != contract["proposed_once_only_continuation_path"]
            or adoption["preparation_contract"]["total_source_native_entry_maximum"] != 1
            or adoption["evidence_basis"] != {
                "original_target_invocations": 0, "original_entry": None, "root_bindings": {},
                "exception_stage": "WAIT_FOR_ROOT_EXACT_ORIGINAL_RUN_BINDINGS",
                "original_target_compiler": False, "original_target_checker": False,
                "original_target_imported_audit": False, "original_log_fetch_count": 1,
                "source_unchanged": True}):
        raise RuntimeError("The separate adoption does not establish the exact unchanged first-entry scope")
    if (RUN == str(old_run) or HEAD == old_head
            or original["status"] != "ROOT_FROZEN_FOR_ONE_EXECUTION"
            or original["controller_identity"] != pins["original_controller"]
            or original["runtime"] != PINNED_RUNTIME or original["checker"] != PINNED_CHECKER
            or original["limits"] != PINNED_LIMITS or original["provider_catalog"] != M["provider_catalog"]
            or original["standard_object_catalog"] != M["standard_object_catalog"]
            or original["workflow_path"] != ZERO_ENTRY_POLICY["original_workflow_path"]
            or original["owner_anchor"] != ZERO_ENTRY_POLICY["original_owner_anchor"]
            or original["claim_marker"] != ZERO_ENTRY_POLICY["original_claim_marker"]
            or original["root_binding_details"]["failure_disposition"] != adoption["existing_policy"]):
        raise RuntimeError("Original frozen transport scope or separate-adoption policy differs")
    text = ZERO_ENTRY_CONTROLLER_BYTES.decode("utf-8")
    wait_call = "        await_root_bindings()\n"
    cohort_call = "        run_cohort(lean, checker, env)\n"
    wait_stage = 'CONTROL_STAGE = "WAIT_FOR_ROOT_EXACT_ORIGINAL_RUN_BINDINGS"'
    if (text.count(wait_call) != 1 or text.count(cohort_call) != 1 or text.count(wait_stage) != 1
            or not text.index(wait_stage) < text.index(wait_call) < text.index(cohort_call)
            or text.count("        check_target(index, target, lean, checker, env)\n") != 1
            or analysis["exact_read_binding_function"] not in text
            or analysis["exact_await_function"] not in text or analysis["exact_main"] not in text):
        raise RuntimeError("Pinned original wait no longer dominates the sole target-entry path")
    expected_exception = {
        "type": "RuntimeError",
        "message": "Global source file is already bound differently; no overwrite or entry is allowed",
        "redactions": 0}
    if (summary["schema"] != "FFBA_GLOBAL_RANK_ARTIFACT_ONLY_RESULT_V1"
            or summary["run_id"] != str(old_run) or summary["head"] != old_head
            or summary["branch"] != BRANCH or summary["status"] != "INCOMPLETE"
            or summary["exception_stage"] != "WAIT_FOR_ROOT_EXACT_ORIGINAL_RUN_BINDINGS"
            or summary["exception"] != expected_exception
            or summary["root_bindings"] != {} or len(summary["targets"]) != 1
            or summary["audit_probe"]["status"] != "PROBE_PASS_NO_P196_CREDIT"
            or summary["audit_probe"]["project_source_entries"] != 0
            or summary["usable_provider_count"] != 3 or summary["verified_public_theorem_audits"] != 0
            or summary["accepted_provider_compiles"] != 0 or summary["accepted_provider_replays"] != 0
            or summary["repository_api_mutations"] != 0 or summary["repository_checkpoint_operations"] != 0):
        raise RuntimeError("Original transport summary does not establish the exact pre-entry failure boundary")
    old_target = summary["targets"][0]
    if (old_target["source"] != source or old_target["module"] != module
            or old_target["status"] != "UNENTERED_INFRASTRUCTURE_STOP"
            or old_target["verification_status"] is not None
            or old_target["invocations"] != 0 or old_target["original_entry"] is not None
            or old_target["expected_public_theorem_audits"] != 3
            or old_target["expected_imported_axiom_reports"] != 3
            or old_target.get("object") is not None or old_target.get("stages")):
        raise RuntimeError("The unchanged transport source has entered or ambiguous original evidence")
    if (analysis["schema"] != "ROOT361_TRANSPORT_ZERO_ENTRY_FAILURE_ANALYSIS_V1"
            or analysis["status"] != "ORIGINAL_ZERO_ENTRY_INFRASTRUCTURE_FAILURE"
            or analysis["original_run"] != old_run or analysis["attempt"] != 1
            or analysis["job"] != old_job or analysis["head"] != old_head
            or analysis["controller"] != pins["original_controller"]
            or analysis["frozen_manifest"] != pins["original_manifest"]
            or analysis["original_job_log"] != ZERO_ENTRY_POLICY["original_log"]
            or analysis["terminal_summary"] != pins["terminal_summary"]
            or analysis["target"] != old_target or analysis["root_bindings"] != {}
            or analysis["exception_stage"] != summary["exception_stage"]
            or analysis["observed_exception"] != expected_exception
            or analysis["semantic_differences"] != [{
                "path": "binding.run_id", "expected": str(old_run), "actual": old_run}]):
        raise RuntimeError("Original numeric/string binding failure analysis differs")
    if (terminal["schema"] != "ROOT361_TRANSPORT_ORIGINAL_TERMINAL_METADATA_V1"
            or terminal["original_job_log_fetch_count"] != 1
            or terminal["artifact_payload_reacquisitions"] != 0
            or terminal["original_job_log_identity"] != ZERO_ENTRY_POLICY["original_log"]):
        raise RuntimeError("Original terminal capture provenance differs")
    run, jobs, artifacts = terminal["run"], terminal["jobs"]["jobs"], terminal["artifacts"]["artifacts"]
    if (run["id"] != old_run or run["run_attempt"] != 1 or run["head_sha"] != old_head
            or run["event"] != "push" or run["head_branch"] != BRANCH
            or run["repository"]["full_name"] != REPO or run["status"] != "completed"
            or run["conclusion"] != "failure" or run["workflow_id"] != ZERO_ENTRY_POLICY["original_workflow_id"]
            or run["path"] != ZERO_ENTRY_POLICY["original_workflow_path"]
            or len(jobs) != 1 or jobs[0]["id"] != old_job or jobs[0]["run_id"] != old_run
            or jobs[0]["status"] != "completed" or jobs[0]["conclusion"] != "failure"
            or jobs[0]["name"] != ZERO_ENTRY_POLICY["original_job_name"]):
        raise RuntimeError("Original terminal run and sole job are not the adopted failed transport attempt")
    carriers = [summary["audit_probe"]["carrier"], summary["initial_context_carrier"],
                summary["final_evidence_carrier"]]
    for carrier in carriers:
        matches = [a for a in artifacts if a["id"] == carrier["artifact_id"]]
        if len(matches) != 1:
            raise RuntimeError("Original terminal artifact metadata is missing or ambiguous")
        artifact = matches[0]
        if (artifact["name"] != carrier["artifact_name"]
                or artifact["workflow_run"]["id"] != old_run
                or artifact["workflow_run"]["head_sha"] != old_head
                or artifact["size_in_bytes"] != carrier["outer_archive"]["bytes"]
                or artifact["digest"] != "sha256:" + carrier["outer_archive"]["sha256"]):
            raise RuntimeError("Original public artifact identity differs")
    for carrier in carriers[:2]:
        matches = [a for a in terminal["original_probe_context_metadata"]["artifacts"]
                   if a["id"] == carrier["artifact_id"]]
        if (len(matches) != 1 or matches[0]["name"] != carrier["artifact_name"]
                or matches[0]["workflow_run"]["id"] != old_run
                or matches[0]["workflow_run"]["head_sha"] != old_head):
            raise RuntimeError("Original creation lacked the exact probe and copied-context stage witnesses")
    if (custody["schema"] != "ROOT361_TRANSPORT_ORIGINAL_ENTRY_CUSTODY_V1"
            or custody["run_id"] != old_run or custody["run_attempt"] != 1
            or custody["job_id"] != old_job or custody["head"] != old_head
            or custody["source"] != source["git_blob"]
            or custody["binding_identity"] != contract["original_binding_identity"]
            or custody["original_creation_commit"] != contract["original_binding_commit"]):
        raise RuntimeError("Original transport creation custody differs")
    old_selection = original["source_selection"]
    if (len(old_selection) != 1 or old_selection[0]["source"] != source
            or old_selection[0]["module"] != module or old_selection[0]["ordered_audits"] != spec["audits"]
            or old_selection[0]["imports"] != ["P196.CarrySwitchGlobalRank"]
            or old_selection[0]["verification_scope"] != spec["verification_scope"]
            or old_selection[0]["proof_claim"] != spec["proof_claim"]
            or contract["source"] != source or contract["module"] != module
            or contract["ordered_audits"] != spec["audits"]
            or contract["original_global_path"] != GLOBAL_ENTRY_PREFIX + "/" + source["git_blob"] + ".json"
            or contract["proposed_once_only_continuation_path"] != CONTINUATION_PREFIX + "/" + source["git_blob"] + ".json"):
        raise RuntimeError("Original frozen source/audit scope or unchanged continuation contract differs")
    args = custody["original_create_file_arguments"]
    if (set(args) != {"repository_full_name", "branch", "path", "message", "content"}
            or args["repository_full_name"] != REPO or args["branch"] != BRANCH
            or args["path"] != contract["original_global_path"]
            or not isinstance(args["message"], str) or not isinstance(args["content"], str)):
        raise RuntimeError("Original transport source file was not created by the exact missing-file tool contract")
    binding_raw = args["content"].encode("utf-8")
    checked(binding_raw, contract["original_binding_identity"], "Preserved numeric original V2 source-binding bytes")
    if custody["complete_binding_blob_readback"] != args["content"]:
        raise RuntimeError("Original binding full-byte readback differs")
    binding = json.loads(binding_raw)
    copied = next(p for p in PROVIDERS["compiled_proof_providers"] if p["module"] == "P196.CarrySwitchGlobalRank")
    direct = [{"kind": "COPIED_EXACT_PROVIDER", "module": copied["module"],
               "source": copied["source"], "object": copied["object"]}]
    if (binding != analysis["root_created_binding"]
            or binding["schema"] != ZERO_ENTRY_POLICY["original_binding_schema"]
            or binding["status"] != "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT"
            or binding["repository"] != REPO or binding["branch"] != BRANCH
            or type(binding["run_id"]) is not int or binding["run_id"] != old_run
            or binding["run_attempt"] != 1 or binding["head"] != old_head
            or binding["workflow_id"] != ZERO_ENTRY_POLICY["original_workflow_id"]
            or binding["workflow_path"] != ZERO_ENTRY_POLICY["original_workflow_path"]
            or binding["job_id"] != old_job or binding["job_name"] != ZERO_ENTRY_POLICY["original_job_name"]
            or binding["owner_anchor"] != ZERO_ENTRY_POLICY["original_owner_anchor"]
            or binding["claim_marker"] != ZERO_ENTRY_POLICY["original_claim_marker"]
            or binding["manifest"] != pins["original_manifest"] or binding["controller"] != pins["original_controller"]
            or binding["source_catalog"] != original["source_catalog"]
            or binding["provider_catalog"] != M["provider_catalog"]
            or binding["source"] != source or binding["module"] != module
            or binding["ordered_audits"] != spec["audits"]
            or binding["verification_scope"] != spec["verification_scope"]
            or binding["proof_claim"] != spec["proof_claim"]
            or binding["max_original_compiler_entries"] != 1
            or binding["direct_project_dependency_plan"] != direct
            or binding["fresh_dependency_policy"] != original["fresh_dependency_policy"]
            or binding["excluded_prior_sources"] != original["excluded_prior_source_ids"]
            or binding["probe_artifact"] != carriers[0]["artifact_id"]
            or binding["initial_context_artifact"] != carriers[1]["artifact_id"]
            or binding["global_entry_path"] != contract["original_global_path"]
            or binding["root_create_only_file_required"] is not True):
        raise RuntimeError("Original numeric V2 binding no longer matches its complete preserved authority")
    expected_old = dict(binding)
    expected_old["run_id"] = str(old_run)
    if expected_old != analysis["exact_requested_binding"]:
        raise RuntimeError("The preserved old numeric run_id is not the sole original binding discrepancy")
    response_capture = custody["original_success_response"]
    if (response_capture.get("isError") is not False
            or not isinstance(response_capture.get("structuredContent"), dict)):
        raise RuntimeError("Missing original successful transport create_file response")
    response = response_capture["structuredContent"]
    if set(response) != {"commit_sha"} or response["commit_sha"] != contract["original_binding_commit"]:
        raise RuntimeError("Original missing-file creation did not return the adopted commit")
    commit = custody["complete_creation_commit_readback"]
    files = commit.get("files", [])
    if (commit.get("sha") != response["commit_sha"]
            or [p["sha"] for p in commit.get("parents", [])] != [old_head]
            or len(files) != 1 or files[0].get("filename") != contract["original_global_path"]
            or files[0].get("status") != "added"
            or files[0].get("sha") != contract["original_binding_identity"]["git_blob"]):
        raise RuntimeError("Original creation commit is not the exact single added immutable source file")
    owner = custody["original_owner_full_readback"]
    body = owner["body"]
    begin, end = ZERO_ENTRY_POLICY["original_admission_begin"], ZERO_ENTRY_POLICY["original_admission_end"]
    if (owner["id"] != ZERO_ENTRY_POLICY["original_owner_anchor"]
            or body.count(begin) != 1 or body.count(end) != 1
            or body.index(begin) >= body.index(end)):
        raise RuntimeError("Original captured owner admission delimiters differ")
    admission = json.loads(body[body.index(begin) + len(begin):body.index(end)].strip())
    expected_record = {
        "source_git_blob": source["git_blob"], "tool": "mcp__codex_apps__github_create_file",
        "request": {"repository_full_name": REPO, "branch": BRANCH, "path": contract["original_global_path"],
                    "content_identity": contract["original_binding_identity"], "sha_argument_supplied": False},
        "response": response, "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED"}
    if (admission["schema"] != ZERO_ENTRY_POLICY["original_admission_schema"]
            or admission["repository"] != REPO or type(admission["run_id"]) is not int
            or admission["run_id"] != old_run or admission["run_attempt"] != 1
            or admission["head"] != old_head or admission["manifest"] != pins["original_manifest"]
            or admission["entries"] != [expected_record]):
        raise RuntimeError("Preserved numeric original owner record differs from the original creation response")
    authority = {
        "schema": "FFBA_PRESERVED_TRANSPORT_ZERO_ENTRY_ORIGINAL_AUTHORITY_V1",
        "source": source, "module": module, "ordered_audits": spec["audits"],
        "original_run_id": old_run, "original_job_id": old_job, "original_head": old_head,
        "original_binding_path": contract["original_global_path"],
        "original_binding_identity": contract["original_binding_identity"],
        "original_binding_commit": contract["original_binding_commit"], "original_binding": binding,
        "original_create_file_arguments": args, "original_create_file_response": response_capture,
        "original_single_added_file_commit": {
            "sha": commit["sha"], "parents": [p["sha"] for p in commit["parents"]],
            "file": {"filename": files[0]["filename"], "status": files[0]["status"], "sha": files[0]["sha"]}},
        "original_owner_admission": admission,
        "original_binding_run_id_preserved_as_number": True,
        "original_native_entries": 0, "zero_entry_evidence": pins,
        "zero_entry_control_flow": "EXACT_PINNED_WAIT_DOMINATES_SOLE_TARGET_ENTRY_PATH",
        "original_failure_status_preserved": True, "original_owner_block_was_not_valid_runtime_admission": True}
    validated = {source["git_blob"]: authority}
    if set(validated) != set(TARGET_SOURCES):
        raise RuntimeError("Zero-entry adoption contains a different source set")
    ZERO_ENTRY_AUTHORITIES.clear()
    ZERO_ENTRY_AUTHORITIES.update(validated)
    write_json("original_zero_entry/validated_authorities.json", validated)
    return validated


def read_original_zero_entry_authority(target):
    source = target["source"]["git_blob"]
    authority = validate_zero_entry_evidence()[source]
    path = authority["original_binding_path"]
    content = api("/contents/" + path + "?ref=main", timeout=15)
    if (content.get("type") != "file" or content.get("path") != path
            or content.get("encoding") != "base64"
            or content.get("sha") != authority["original_binding_identity"]["git_blob"]
            or content.get("size") != authority["original_binding_identity"]["bytes"]):
        raise RuntimeError("The preserved original source-binding file is missing or changed")
    raw = base64.b64decode(re.sub(r"\s+", "", content["content"]), validate=True)
    checked(raw, authority["original_binding_identity"], "Live preserved original source binding")
    if json.loads(raw) != authority["original_binding"]:
        raise RuntimeError("The original run authority was rewritten")
    return authority


def assert_continuation_paths_absent():
    for source in TARGET_SOURCES:
        path = CONTINUATION_PREFIX + "/" + source + ".json"
        try:
            api("/contents/" + path + "?ref=main", timeout=15)
        except urllib.error.HTTPError as exc:
            if exc.code == 404 and NETWORK_BLOCKED is None:
                continue
            raise
        raise RuntimeError("A globally fixed continuation path already exists; no new run or recursive continuation")
    SUMMARY["continuation_paths_absent_before_probe"] = list(TARGET_SOURCES)


def root_binding_expected(target):
    source = target["source"]["git_blob"]
    authority = validate_zero_entry_evidence()[source]
    return {
        "schema": ZERO_ENTRY_POLICY["continuation_binding_schema"],
        "status": "ROOT_CREATE_ONLY_ZERO_ENTRY_CONTINUATION_RESERVED_FOR_THIS_RUN_ATTEMPT",
        "repository": REPO, "branch": BRANCH, "run_id": RUN, "run_attempt": 1,
        "head": HEAD, "workflow_id": RUN_METADATA["workflow_id"],
        "workflow_path": M["workflow_path"], "job_id": ACTUAL_JOB["id"],
        "job_name": M["workflow_job_name"], "owner_anchor": OWNER_ANCHOR,
        "claim_marker": CLAIM_MARKER, "manifest": ident(MANIFEST_PATH.read_bytes()),
        "controller": M["controller_identity"], "source_catalog": M["source_catalog"],
        "provider_catalog": M["provider_catalog"], "module": target["module"],
        "source": target["source"], "ordered_audits": target["audits"],
        "verification_scope": target["verification_scope"],
        "proof_claim": target["proof_claim"], "max_original_compiler_entries": 1,
        "maximum_total_selected_source_native_entries": 1,
        "probe_artifact": SUMMARY["audit_probe"]["carrier"]["artifact_id"],
        "initial_context_artifact": SUMMARY["initial_context_carrier"]["artifact_id"],
        "direct_project_dependency_plan": direct_dependency_plan(target),
        "fresh_dependency_policy": "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",
        "original_run_authority": {
            "run_id": ZERO_ENTRY_POLICY["original_run_id"], "run_attempt": 1,
            "head": ZERO_ENTRY_POLICY["original_head"], "job_id": ZERO_ENTRY_POLICY["original_job_id"],
            "binding_path": authority["original_binding_path"],
            "binding_identity": authority["original_binding_identity"],
            "binding_commit": authority["original_binding_commit"],
            "binding_schema": ZERO_ENTRY_POLICY["original_binding_schema"],
            "evidence": ZERO_ENTRY_POLICY["pins"], "original_native_entries": 0,
            "status": "UNENTERED_INFRASTRUCTURE_STOP"},
        "excluded_prior_sources": list(EXCLUDED_PRIOR_SOURCES),
        "prior_http403_not_resolved_or_retried": True,
        "root_create_only_file_required": True, "recursive_continuation": False,
        "original_global_entry_path": authority["original_binding_path"],
        "continuation_entry_path": CONTINUATION_PREFIX + "/" + source + ".json",
    }


def root_file_creation_authority(target, binding_identity, allow_absent=False):
    begins, ends = LIVE_ANCHOR_BODY.count(ROOT_ADMISSION_BEGIN), LIVE_ANCHOR_BODY.count(ROOT_ADMISSION_END)
    if begins == 0 and ends == 0 and allow_absent:
        return None
    if begins != 1 or ends != 1:
        raise RuntimeError("No unique Root zero-entry continuation admission block exists")
    begin = LIVE_ANCHOR_BODY.index(ROOT_ADMISSION_BEGIN) + len(ROOT_ADMISSION_BEGIN)
    end = LIVE_ANCHOR_BODY.index(ROOT_ADMISSION_END)
    if begin >= end:
        raise RuntimeError("Root continuation admission delimiters are reversed")
    raw_block = LIVE_ANCHOR_BODY[begin:end].strip()
    if raw_block.startswith("```") or raw_block.endswith("```"):
        raise RuntimeError("Root continuation admission must be raw JSON without Markdown fences")
    block = json.loads(raw_block)
    if (block.get("schema") != ZERO_ENTRY_POLICY["continuation_admission_schema"]
            or block.get("repository") != REPO or block.get("run_id") != RUN
            or block.get("run_attempt") != 1 or block.get("head") != HEAD
            or block.get("manifest") != ident(MANIFEST_PATH.read_bytes())
            or block.get("zero_entry_adoption") != ZERO_ENTRY_POLICY["pins"]["adoption"]):
        raise RuntimeError("Root continuation creation admission belongs to a different authorized run")
    entries = block.get("entries", [])
    ids = [entry.get("source_git_blob") for entry in entries]
    if len(ids) > 1 or len(ids) != len(set(ids)) or any(source not in TARGET_SOURCES for source in ids):
        raise RuntimeError("Root continuation admission set differs")
    matches = [entry for entry in entries if entry["source_git_blob"] == target["source"]["git_blob"]]
    if not matches and allow_absent:
        return None
    if len(matches) != 1:
        raise RuntimeError("Missing exact Root continuation create_file response")
    entry = matches[0]
    path = CONTINUATION_PREFIX + "/" + target["source"]["git_blob"] + ".json"
    expected_request = {"repository_full_name": REPO, "branch": BRANCH, "path": path,
                        "content_identity": binding_identity, "sha_argument_supplied": False}
    if (entry.get("tool") != "mcp__codex_apps__github_create_file"
            or entry.get("request") != expected_request
            or entry.get("response_disposition") != "ORIGINAL_SUCCESS_RESULT_COLLECTED"):
        raise RuntimeError("Only the original supported create_file response authorizes this continuation")
    result = entry.get("response", {})
    if set(result) != {"commit_sha"} or not re.fullmatch(r"[0-9a-f]{40}", result.get("commit_sha", "")):
        raise RuntimeError("Continuation creation requires its original commit_sha response")
    commit = api("/commits/" + result["commit_sha"], timeout=15)
    files = commit.get("files", [])
    if (commit.get("sha") != result["commit_sha"] or len(commit.get("parents", [])) != 1
            or len(files) != 1 or files[0].get("filename") != path
            or files[0].get("status") != "added" or files[0].get("sha") != binding_identity["git_blob"]):
        raise RuntimeError("Continuation creation commit is not the exact single added immutable file")
    return {"original_connector_record": entry, "commit": result["commit_sha"],
            "single_added_file_commit_verified": True,
            "creation_method_authority": "ROOT_CURRENT_CONTINUATION_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE",
            "HTTP_status_not_exposed_by_connector": True}


def read_root_binding(target, allow_absent=False):
    source = target["source"]["git_blob"]
    path = CONTINUATION_PREFIX + "/" + source + ".json"
    try:
        content = api("/contents/" + path + "?ref=main", timeout=15)
    except urllib.error.HTTPError as exc:
        if allow_absent and exc.code == 404 and NETWORK_BLOCKED is None:
            return None
        raise
    if (content.get("type") != "file" or content.get("path") != path
            or content.get("encoding") != "base64"
            or not re.fullmatch(r"[0-9a-f]{40}", content.get("sha", ""))
            or not isinstance(content.get("size"), int) or not 0 < content["size"] <= 65536):
        raise RuntimeError("Global continuation path is not the expected bounded ordinary file")
    encoded = re.sub(r"\s+", "", content["content"])
    raw = base64.b64decode(encoded, validate=True)
    identity = checked(raw, {"bytes": content["size"], "git_blob": content["sha"]}, "Current continuation binding")
    binding = json.loads(raw)
    if binding != root_binding_expected(target):
        raise RuntimeError("Continuation file is already bound differently; no overwrite or recursive entry")
    authority = root_file_creation_authority(target, identity, allow_absent=allow_absent)
    if authority is None:
        return None
    original = validate_zero_entry_evidence()[source]
    result = {"schema": "FFBA_TRANSPORT_ZERO_ENTRY_CONTINUATION_READBACK_V1",
              "commit": authority["commit"], "binding_path": path,
              "binding_identity": identity, "binding": binding,
              "creation_authority": authority, "original_run_authority": original,
              "created_by_this_controller": False, "readback_complete": True, "observed_ref": BRANCH}
    prior = ROOT_BINDINGS.get(source)
    if prior is not None and (prior["commit"] != result["commit"]
                              or prior["binding_identity"] != result["binding_identity"]
                              or prior["original_run_authority"] != original):
        raise RuntimeError("An old or current authority changed; no process entry is authorized")
    write_json("root_bindings/" + source + ".json", result)
    return result


def await_root_bindings():
    global HTTP_METADATA_DEADLINE
    if SUMMARY.get("audit_probe", {}).get("status") != "PROBE_PASS_NO_P196_CREDIT":
        raise RuntimeError("Root source-binding wait requires a validated nonproject probe")
    if len(INITIAL_PROVIDER_MODULES) != 3:
        raise RuntimeError("Root source-binding wait requires the exact three-provider copied context")
    if (SUMMARY.get("continuation_paths_absent_before_probe") != list(TARGET_SOURCES)
            or set(ZERO_ENTRY_AUTHORITIES) != set(TARGET_SOURCES)):
        raise RuntimeError("Continuation wait lacks validated zero-entry evidence and initial absence")
    deadline = min(time.monotonic() + 600,
                   time.monotonic() + max(0, ENTRY_CUTOFF - time.time()))
    requests = {t["source"]["git_blob"]: root_binding_expected(t) for t in TARGETS}
    write_json("root_reservation_requests.json", requests)
    print("FFBA_ROOT_RESERVATION_REQUESTS " + json.dumps(requests, sort_keys=True), flush=True)
    HTTP_METADATA_DEADLINE = deadline
    try:
        for poll in range(20):
            require_entry_budget()
            live_claim()
            for target in TARGETS:
                source = target["source"]["git_blob"]
                if source in ROOT_BINDINGS:
                    continue
                result = read_root_binding(target, allow_absent=True)
                if result is not None:
                    ROOT_BINDINGS[source] = result
            if len(ROOT_BINDINGS) == len(TARGETS):
                print("FFBA_ROOT_BINDINGS_VALIDATED " + json.dumps({
                    "run_id": RUN, "attempt": 1, "head": HEAD,
                    "source_commits": {key: value["commit"] for key, value in ROOT_BINDINGS.items()}}), flush=True)
                return
            remaining = deadline - time.monotonic()
            if poll == 19 or remaining <= 15:
                break
            time.sleep(min(15, remaining))
    finally:
        HTTP_METADATA_DEADLINE = None
    raise EntryBudgetReached("No project process: exact Root zero-entry continuation bindings were not available within the finite wait")


def reserve_original(target):
    require_entry_budget()
    source = target["source"]["git_blob"]
    if source not in ROOT_BINDINGS or source in EXCLUDED_PRIOR_SOURCES:
        raise RuntimeError("No exact adopted continuation binding exists")
    original = read_original_zero_entry_authority(target)
    binding = read_root_binding(target)
    resolved = resolve_direct_dependencies(target)
    if any(p["kind"] != "COPIED_EXACT_PROVIDER" for p in resolved):
        raise RuntimeError("Transport continuation permits copied original providers only")
    if binding["original_run_authority"] != original:
        raise RuntimeError("Current continuation does not preserve the exact original authority")
    require_entry_budget()
    path = EVIDENCE / "local_source_entries" / (source + ".json")
    path.parent.mkdir(parents=True, exist_ok=True)
    entry = {**binding, "schema": ZERO_ENTRY_POLICY["continuation_entry_schema"],
             "readback_schema": binding["schema"], "local_status": "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN",
             "source_invocations": 0, "original_run_source_invocations": 0,
             "resolved_project_providers_before_entry": resolved,
             "maximum_total_selected_source_native_entries": 1, "repository_write_by_runner": False,
             "recursive_continuation": False, "once_only_claim_remains_held_on_any_failure": True}
    with path.open("xb") as stream:
        stream.write((json.dumps(entry, ensure_ascii=False, indent=2) + "\n").encode())
    public_frame("source-entry/" + source + ".json", path.read_bytes())
    return entry


def revalidate_continuation_before_process(target, record, label, stage):
    global HTTP_METADATA_DEADLINE
    if stage not in ("compile", "official_checker", "imported_audit"):
        raise RuntimeError("Unplanned target native stage")
    if label in CREATED_PROCESSES:
        raise RuntimeError("A target native stage was already created")
    if STOP_SIGNAL is not None:
        raise RuntimeError("Stop signal prevents a target process")
    network_allowed()
    prior_deadline = HTTP_METADATA_DEADLINE
    guard_deadline = time.monotonic() + ZERO_ENTRY_POLICY["per_native_guard_metadata_seconds"]
    if prior_deadline is not None:
        guard_deadline = min(guard_deadline, prior_deadline)
    HTTP_METADATA_DEADLINE = guard_deadline
    try:
        live_claim()
        original = read_original_zero_entry_authority(target)
        current = read_root_binding(target)
    finally:
        HTTP_METADATA_DEADLINE = prior_deadline
    if time.monotonic() >= guard_deadline:
        raise RuntimeError("Finite continuation authority revalidation budget exhausted")
    entry = record["original_entry"]
    source = target["source"]["git_blob"]
    local = EVIDENCE / "local_source_entries" / (source + ".json")
    if (not local.is_file() or local.is_symlink() or json.loads(local.read_bytes()) != entry
            or entry["schema"] != ZERO_ENTRY_POLICY["continuation_entry_schema"]
            or entry["readback_schema"] != current["schema"]
            or entry["original_run_authority"] != original
            or entry["source_invocations"] != 0 or entry["original_run_source_invocations"] != 0
            or entry["maximum_total_selected_source_native_entries"] != 1
            or entry["recursive_continuation"] is not False):
        raise RuntimeError("Exclusive local continuation intent or original zero-entry authority differs")
    for key in ("commit", "binding_path", "binding_identity", "binding", "creation_authority", "original_run_authority"):
        if entry[key] != current[key]:
            raise RuntimeError("A continuation authority changed immediately before native entry")
    check_file(module_path(target["module"], ".lean"), target["source"], "Exact continued source")
    assert_provider_integrity()
    runtime = assert_runtime_integrity()
    direct = direct_dependency_plan(target)
    resolved = resolve_direct_dependencies(target)
    if (any(p["kind"] != "COPIED_EXACT_PROVIDER" for p in direct)
            or direct != current["binding"]["direct_project_dependency_plan"]
            or direct != original["original_binding"]["direct_project_dependency_plan"]
            or resolved != entry["resolved_project_providers_before_entry"]):
        raise RuntimeError("Original and current exact copied provider plans or objects differ")
    if stage == "compile":
        if record["invocations"] != 0 or record["stages"]:
            raise RuntimeError("The adopted first compiler entry was already used")
        require_entry_budget()
    else:
        compiled = record["stages"].get("compile", {})
        if (record["invocations"] != 1 or compiled.get("exit_code") != 0 or compiled.get("wall_timeout")
                or not record.get("inline_axiom_audit", {}).get("passed")
                or not record.get("compile_preserved_before_checker")):
            raise RuntimeError("Later native gate requires the same original compiler PASS and durable carrier")
        check_file(module_path(target["module"], ".olean"), record["object"], "Same original emitted object")
        if stage == "imported_audit":
            checked_stage = record["stages"].get("official_checker", {})
            if (checked_stage.get("exit_code") != 0 or checked_stage.get("wall_timeout")
                    or ("replaying " + target["module"]) not in checked_stage.get("stdout", "")):
                raise RuntimeError("Imported audit requires the same object's official checker PASS")
    record.setdefault("continuation_authority_revalidations", {})[stage] = {
        "source": target["source"], "original_binding": original["original_binding_identity"],
        "original_binding_commit": original["original_binding_commit"],
        "zero_entry_adoption": ZERO_ENTRY_POLICY["pins"]["adoption"],
        "continuation_binding": current["binding_identity"], "continuation_commit": current["commit"],
        "runtime": runtime, "providers_unchanged": True, "local_exclusive_intent_unchanged": True,
        "current_run_id": RUN, "current_head": HEAD, "native_stage_label": label,
        "process_not_created_before_this_guard": True}
    write_json(record["record_path"], record)


def main():
    global CONTROL_STAGE
    signal.signal(signal.SIGTERM, request_stop)
    signal.signal(signal.SIGINT, request_stop)
    final_carrier = None
    try:
        CONTROL_STAGE = "READ_ONLY_PREFLIGHT"
        preflight()
        CONTROL_STAGE = "PINNED_RUNTIME_AND_OFFICIAL_CHECKER_SETUP"
        lean, checker, env = setup_runtime()
        CONTROL_STAGE = "OFFICIAL_ARTIFACT_RUNTIME_SETUP"
        setup_uploader()
        CONTROL_STAGE = "NONPROJECT_PRIVATE_AUDIT_PROBE"
        audit_bridge_probe(lean, env)
        CONTROL_STAGE = "EXACT_3_ORIGINAL_FULL_PASS_COPY_ONLY_HYDRATION"
        hydrate_providers()
        CONTROL_STAGE = "INITIAL_CONTEXT_METADATA_ARTIFACT"
        preserve_initial_context()
        CONTROL_STAGE = "WAIT_FOR_ROOT_TRANSPORT_ZERO_ENTRY_CONTINUATION_BINDINGS"
        await_root_bindings()
        CONTROL_STAGE = "ORIGINAL_SINGLE_RANK_TRANSPORT_SOURCE_CHECK"
        SUMMARY["status"] = "RUNNING_ADOPTED_TRANSPORT_FIRST_NATIVE_ENTRY"
        run_cohort(lean, checker, env)
    except Exception as exc:
        if ACTIVE_PROCESS is not None:
            request_stop(signal.SIGTERM, None)
            try:
                ACTIVE_PROCESS.wait(timeout=30)
            except subprocess.TimeoutExpired:
                pass
        SUMMARY["status"] = "INCOMPLETE"
        SUMMARY["exception"] = public_exception(exc)
        SUMMARY["exception_stage"] = CONTROL_STAGE
        print("FFBA_CONTROLLER_EXCEPTION " + json.dumps({
            "stage": CONTROL_STAGE, "exception": SUMMARY["exception"]}), flush=True)
        try:
            collect_incomplete_target(exc)
        except Exception as collection_error:
            SUMMARY["collection_error"] = public_exception(collection_error)
        finish_unentered("UNENTERED_INFRASTRUCTURE_STOP")
    finally:
        CONTROL_STAGE = "FINAL_ORIGINAL_EVIDENCE"
        write_json("summary.json", current_summary())
        public_frame("cohort/summary-before-final-artifact.json", (EVIDENCE / "summary.json").read_bytes())
        if UPLOADER is not None and NETWORK_BLOCKED is None:
            try:
                final_carrier = final_evidence_artifact()
            except Exception as preservation_error:
                SUMMARY["final_preservation_error"] = public_exception(preservation_error)
                print("FFBA_FINAL_PRESERVATION_ERROR " + json.dumps(
                    SUMMARY["final_preservation_error"]), flush=True)
                write_json("final_preservation_error.json", SUMMARY["final_preservation_error"])
        elif NETWORK_BLOCKED is not None:
            SUMMARY["final_transport_status"] = "STOPPED_AFTER_OBSERVED_DENIAL_NO_RETRY"
        else:
            SUMMARY["final_transport_status"] = "OFFICIAL_UPLOADER_NOT_INITIALIZED"
        write_json("summary.json", current_summary())
        public_frame("cohort/final-summary.json", (EVIDENCE / "summary.json").read_bytes())
    print("FFBA_ORIGINAL_COHORT_OUTCOME " + json.dumps({
        "status": SUMMARY["status"], "selected_sources": list(TARGET_SOURCES),
        "fully_checked_passes": sum(r.get("verification_status") == PASS for r in OUTCOMES.values()),
        "artifact_verified_passes": sum(r["status"] == PASS for r in OUTCOMES.values()),
        "unentered": sum(r["status"].startswith("UNENTERED") for r in OUTCOMES.values()),
        "rest_requests": API_REQUESTS, "repository_api_mutations": 0,
        "artifacts": len(ARTIFACT_HISTORY), "final_carrier": final_carrier,
        "prior_sources_excluded_from_this_cohort": list(EXCLUDED_PRIOR_SOURCES),
        "p196_impossibility_claims": 0}), flush=True)
    return 0 if SUMMARY["status"] == "PASS" and final_carrier is not None else 1


if __name__ == "__main__":
    sys.exit(main())
