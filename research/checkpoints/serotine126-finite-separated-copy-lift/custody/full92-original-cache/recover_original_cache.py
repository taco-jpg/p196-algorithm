"""Recover selected unchanged original cache bytes; never invoke Lean or a provider.

Derived from the successful Fourth53 original-cache extraction workflow at
f900e5749cd6e0aba38e1f34936fe3a3fb3d20a1. This case exports seven copy providers
plus the separately authorized Agent107TransducerDefs provider. Foundation is
checked as an existing compatibility anchor and is not exported.
"""
import base64
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import resource
import shutil
import stat
import subprocess
import sys
import tarfile
import urllib.error
import urllib.request

REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "research/serotine95-copy-room-original-cache-20261224"
PREFIX = "research/checkpoints/serotine126-finite-separated-copy-lift/custody/full92-original-cache"
WORKFLOW_PATH = ".github/workflows/research-serotine95-copy-room-original-cache.yml"
SOURCE = "92af573a93dc23479019fd189ca711318fb086a1"
ORIGINAL_RUN = 51571338698
ORIGINAL_JOB = 159390537147
CACHE_KEY = "lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-92af573a93dc23479019fd189ca711318fb086a1-51571338698-1"
TOOLCHAIN = "leanprover/lean4:v4.19.0"
TOOLCHAIN_SHA = "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea"
COMPILER = "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"
RECEIPT_BLOB = "fe957dc781a172e73ced728f21e2f10a62d5a337"
RECEIPT_SHA = "8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d"
RECEIPT_BYTES = 4009636
ORIGINAL_LOG_SHA = "9fd1b488e91c8068bff3150104b594df3f6bb189a47dd97e29d122ea493c6515"
VERIFY_SHA = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
SUPPORT_SHA = "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
MIB = 1024 * 1024
MAX_OBJECT = 64 * MIB
MAX_TRACE = MIB
MAX_SOURCE = MIB
MAX_LEDGER = 8 * MIB
MAX_TOTAL = 512 * MIB
OUT_NAME = "p196-copy-room-original-cache"
MODULES = {
    "P196.Drafts.Agent1CeilhalfVerification.PalindromeDigits": {
        "source_sha256": "e83d9f1015c1c2192665f14557c27978b9dcb003d72db981242b072bd45237cb",
        "source_git_blob": "fa35d38ec4d01f6830dbdbd20bd882c1724f163d",
        "source_bytes": 13011,
        "accepted_key": "3ac10098545ebe516db280643eb8457db46a48266989e574b55f2cdd7442f840",
        "reported_object_sha256": ""
    },
    "P196.X07GuardBridge.Digits": {
        "source_sha256": "78dce8b76e9de7e3802b9721928ff9cbda59b101834cdd52c3cd8fcce1b2476b",
        "source_git_blob": "858bd7066af881eeea843f82652cb93a30826277",
        "source_bytes": 4274,
        "accepted_key": "9f1ec1842663b2e55a9c69bbbf568ebb22ae01b8b792de9775c2717b40870145",
        "reported_object_sha256": ""
    },
    "P196.Agent101DigitSplit.Agent101DigitPairs": {
        "source_sha256": "5c76eae97efd2f30d1775650f7feca477c269419af1c02809800a95ca62821f8",
        "source_git_blob": "e6dfe3f19b39bcf16ee82c182c06b46d678b332f",
        "source_bytes": 4514,
        "accepted_key": "17953f808a13c3550cf1196530f1bc7908a60967ec4bad881be69e6336df4ebd",
        "reported_object_sha256": ""
    },
    "P196.Agent101DigitSplit.Agent101MultiplicityBounds": {
        "source_sha256": "56360d87a6bd428922ebe422c15c63c8480ee8f053016ab17f892d093a5b4210",
        "source_git_blob": "d7a3bcd096fad575102111362f6650ea8cbd2d17",
        "source_bytes": 3773,
        "accepted_key": "686c6764b7eb1ea60eb26ebda7c2eed30dca22eded7adde2192fe85d4362b070",
        "reported_object_sha256": ""
    },
    "P196.Agent101DigitSplit.Agent101SplitEnumeration": {
        "source_sha256": "558ef283746d7f6fe5fbf8d79a118d790873448661044b774c983be1f2364a15",
        "source_git_blob": "5a713dcc9d22a1557ff715b70abaa75fc63cac50",
        "source_bytes": 13353,
        "accepted_key": "8e19ab742a947f4837582ef9a37fd3d426dce29faf13b3dfbec2969b33a17cfd",
        "reported_object_sha256": ""
    },
    "P196.Agent101DigitSplit.Agent101NumericFibers": {
        "source_sha256": "ce32db6e1c04b2d1fa879bab1ffcbc3b80db4db86800aea2a9e5d5b5166fff02",
        "source_git_blob": "fe18e08d0f785fa571b5fe768d53c038e95737ac",
        "source_bytes": 17382,
        "accepted_key": "2d204ebd02473d091cfa2efc10ce7409d00093e24baefd8c3122ac53313037ed",
        "reported_object_sha256": ""
    },
    "P196.Agent105InverseBoundaries.Agent105WidthSupport9df76b": {
        "source_sha256": "a35179e152c7375aaa6c45aa420818efc61fd8914c3546f939efaeccd2bc35d1",
        "source_git_blob": "32e9748f652857ec3743b0f3ae034492cd9dea09",
        "source_bytes": 4031,
        "accepted_key": "d85971feee92094648b71431e524129062279b550d6d03422fcfa72697a528d8",
        "reported_object_sha256": ""
    },
    "P196.Agent107FoldedTransducer.Agent107TransducerDefs": {
        "source_sha256": "2407ee442323da96f3fe9d6d6ebb317f7085058f57d2d71aedd87290b61f2014",
        "source_git_blob": "7742b0b922e0e2de96fa9fba46253f11d211bac2",
        "source_bytes": 3209,
        "accepted_key": "b9d2a77fc72041cae63204ffe9067debb8e524045e0b64fe9a8f3775ae783686",
        "reported_object_sha256": "b0f7c8a144ea417f0bd96fbd95446117e9a61844a6902e4396506fc61c7b8878"
    }
}

FOUNDATION = {
    "module": "P196.Foundations.LychrelDigitSums",
    "source_sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "source_git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2",
    "source_bytes": 218799,
    "accepted_key": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
    "object_bytes": 13922984,
    "object_sha256": "a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4",
    "trace_bytes": 24198,
    "trace_sha256": "9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea",
}
EXPECTED_IMPORTS = {
    "P196.Drafts.Agent1CeilhalfVerification.PalindromeDigits": ["P196.Foundations.LychrelDigitSums"],
    "P196.X07GuardBridge.Digits": ["P196.Drafts.Agent1CeilhalfVerification.PalindromeDigits"],
    "P196.Agent101DigitSplit.Agent101DigitPairs": ["Std"],
    "P196.Agent101DigitSplit.Agent101MultiplicityBounds": ["P196.Agent101DigitSplit.Agent101DigitPairs"],
    "P196.Agent101DigitSplit.Agent101SplitEnumeration": ["P196.Agent101DigitSplit.Agent101MultiplicityBounds"],
    "P196.Agent101DigitSplit.Agent101NumericFibers": ["P196.Foundations.LychrelDigitSums", "P196.Agent101DigitSplit.Agent101SplitEnumeration"],
    "P196.Agent105InverseBoundaries.Agent105WidthSupport9df76b": ["P196.Agent101DigitSplit.Agent101NumericFibers"],
    "P196.Agent107FoldedTransducer.Agent107TransducerDefs": ["P196.Foundations.LychrelDigitSums"],
    "P196.Foundations.LychrelDigitSums": ["Std"],
}

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()

def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def json_value(raw):
    return json.loads(raw, object_pairs_hook=unique_object)

def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8")

def regular(path, limit):
    path = Path(path)
    for parent in (path, *path.parents):
        require(not parent.is_symlink(), "Symlink rejected: " + str(parent))
    before = path.stat(follow_symlinks=False)
    require(stat.S_ISREG(before.st_mode), "Nonregular file rejected: " + str(path))
    require(0 <= before.st_size <= limit, "File-size bound exceeded: " + str(path))
    with path.open("rb") as stream:
        raw = stream.read(limit + 1)
        after = os.fstat(stream.fileno())
    require(len(raw) == before.st_size <= limit, "File changed or exceeded bound: " + str(path))
    require((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns) ==
            (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns),
            "File changed while reading: " + str(path))
    return raw

def output_dir():
    temporary = Path(os.environ["RUNNER_TEMP"])
    require(temporary.is_absolute() and not temporary.is_symlink(), "Invalid runner temporary directory")
    out = temporary / OUT_NAME
    require(not out.is_symlink(), "Output symlink rejected")
    out.mkdir(mode=0o700, parents=False, exist_ok=True)
    require(out.resolve().parent == temporary.resolve(), "Output escaped runner temporary directory")
    return out

def write_new(out, name, raw):
    parts = Path(name).parts
    require(parts and not Path(name).is_absolute() and all(p not in ("", ".", "..") for p in parts),
            "Unsafe output member")
    target = out / name
    target.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    for parent in (target, *target.parents):
        require(not parent.is_symlink(), "Output symlink rejected")
    require(target.resolve().is_relative_to(out.resolve()), "Output escaped its owned directory")
    with target.open("xb") as stream:
        stream.write(raw)
    require(regular(target, len(raw)) == raw, "Written-byte verification failed")

def pin(raw):
    return {"bytes": len(raw), "sha256": digest(raw), "git_blob_sha1": git_blob(raw)}

def check_pin(raw, expected, label):
    require(pin(raw) == {k: expected[k] for k in ("bytes", "sha256", "git_blob_sha1")},
            "Pinned bytes mismatch: " + label)

def git_read(arguments):
    completed = subprocess.run(["git", *arguments], check=True, capture_output=True,
                               text=True, timeout=30)
    require(len(completed.stdout) <= 8192 and len(completed.stderr) <= 8192,
            "Unexpected Git response size")
    return completed.stdout.strip()

class RejectRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        raise RuntimeError("Unexpected GitHub API redirect rejected")

def api(path):
    allowed = {
        "actions/runs/" + str(ORIGINAL_RUN),
        "actions/jobs/" + str(ORIGINAL_JOB),
        "git/blobs/" + RECEIPT_BLOB,
    }
    require(path in allowed, "Unapproved API path")
    url = "https://api.github.com/repos/" + REPOSITORY + "/" + path
    request = urllib.request.Request(url, headers={
        "Authorization": "Bearer " + os.environ["GH_TOKEN"],
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "p196-original-cache-custody",
    })
    opener = urllib.request.build_opener(RejectRedirect())
    with opener.open(request, timeout=30) as response:
        require(response.geturl() == url, "API URL changed")
        raw = response.read(8 * MIB + 1)
    require(len(raw) <= 8 * MIB, "API response bound exceeded")
    return json_value(raw)

def environment():
    require(os.environ["GITHUB_REPOSITORY"] == REPOSITORY, "Wrong repository")
    require(os.environ["GITHUB_EVENT_NAME"] == "push", "Wrong event")
    require(os.environ["GITHUB_REF"] == "refs/heads/" + BRANCH, "Wrong activation branch")
    require(os.environ["GITHUB_RUN_ATTEMPT"] == "1", "Unexpected retry attempt")
    require(os.environ["ORIGINAL_CACHE_KEY"] == CACHE_KEY, "Workflow cache key mismatch")
    require(re.fullmatch(r"[0-9a-f]{40}", os.environ["GITHUB_SHA"]) is not None,
            "Invalid activation commit")

def bound_state(out):
    request_raw = regular(out / "REQUEST.json", 128 * 1024)
    bound = json_value(regular(out / "CONTROL_BINDING.json", 128 * 1024))
    require(digest(request_raw) == bound["request_sha256"], "Frozen request changed")
    require(digest(regular(Path(__file__), MIB)) == bound["controller_sha256"],
            "Reviewed controller changed")
    require(bound["activation_commit"] == os.environ["GITHUB_SHA"], "Activation identity changed")
    return json_value(request_raw), bound


def preflight(out):
    require(git_read(["rev-parse", "HEAD"]) == os.environ["GITHUB_SHA"],
            "Activation checkout mismatch")
    request_raw = regular(PREFIX + "/REQUEST.json", 128 * 1024)
    request = json_value(request_raw)
    require(request["schema"] == "p196-copy7-room1-custody-request-v1", "Wrong request schema")
    require(request["status"] == "FROZEN", "Custody request is not frozen")
    require(request["activation_branch"] == BRANCH, "Request branch mismatch")
    require(request["original_source_commit"] == SOURCE, "Request source mismatch")
    require(request["original_cache_key"] == CACHE_KEY, "Request cache mismatch")
    require(request["selected_modules"] == list(MODULES), "Selected provider set changed")
    require(request["selected_provider_count"] == 8, "Wrong selected provider count")
    require(request["foundation_exported"] is False, "Foundation export is outside scope")
    require(request["lean_provider_invocations"] == [], "Native work is outside custody scope")
    require(request["other_matching_workflows"] == [], "Other branch workflows remain unreviewed")
    for field in ("source_snapshot", "activation_base"):
        require(isinstance(request[field], str) and re.fullmatch(r"[0-9a-f]{40}", request[field]),
                "Missing genuine " + field)
    parents = git_read(["rev-list", "--parents", "-n", "1", "HEAD"]).split()
    require(parents == [os.environ["GITHUB_SHA"], request["activation_base"]],
            "Activation does not have the single reviewed parent")
    controller_raw = regular(Path(__file__), MIB)
    check_pin(controller_raw, request["controller"], "controller")
    require(request["controller"]["path"] == PREFIX + "/recover_original_cache.py",
            "Wrong controller path")
    template_raw = regular(PREFIX + "/research-serotine95-copy-room-original-cache.yml.txt", MIB)
    check_pin(template_raw, request["workflow_template"], "workflow template")
    require(request["workflow_template"]["path"] == PREFIX + "/research-serotine95-copy-room-original-cache.yml.txt",
            "Wrong workflow template path")
    require(regular(WORKFLOW_PATH, MIB) == template_raw, "Active workflow differs from reviewed template")
    review_pin = request["root_control_review"]
    require(isinstance(review_pin, dict), "Root control review is unbound")
    require(review_pin["path"] == PREFIX + "/ROOT_CONTROL_REVIEW.json", "Wrong root review path")
    review_raw = regular(review_pin["path"], MIB)
    check_pin(review_raw, review_pin, "root control review")
    review = json_value(review_raw)
    require(review["status"] == "PASS" and review["checks_failed"] == 0 and review["blockers"] == [],
            "Root control review did not pass")
    require(review["source_snapshot"] == request["source_snapshot"], "Review source snapshot mismatch")
    require(review["original_cache_key"] == CACHE_KEY, "Review cache mismatch")
    require(review["selected_modules"] == list(MODULES), "Review selected scope mismatch")
    require(review["other_matching_workflows"] == [], "Root workflow-scope review is incomplete")
    require(review["controller_sha256"] == digest(controller_raw), "Review controller pin mismatch")
    require(review["workflow_template_sha256"] == digest(template_raw), "Review workflow pin mismatch")
    require(not os.path.lexists("lean/.lake"), "Activation checkout already contains a cache")
    require(shutil.disk_usage(Path.cwd()).free >= 16 * 1024 * MIB,
            "Insufficient free disk for the original cache restore")
    original_log = regular(PREFIX + "/ORIGINAL_JOB.log", 128 * 1024)
    require(len(original_log) == 25827 and digest(original_log) == ORIGINAL_LOG_SHA,
            "Original cache-save log bytes mismatch")
    require(("Cache saved with key: " + CACHE_KEY).encode("utf-8") in original_log,
            "The pinned log does not record the exact cache save")
    write_new(out, "ORIGINAL_JOB.log", original_log)
    write_new(out, "REQUEST.json", request_raw)
    write_new(out, "ROOT_CONTROL_REVIEW.json", review_raw)
    write_new(out, "controller.py", controller_raw)
    write_new(out, "workflow.yml", template_raw)
    write_new(out, "CONTROL_BINDING.json", json_bytes({
        "schema": "p196-copy7-room1-custody-control-binding-v1",
        "status": "REVIEWED_EXACT_CUSTODY_INPUTS_BOUND",
        "activation_commit": os.environ["GITHUB_SHA"],
        "activation_base": request["activation_base"],
        "source_snapshot": request["source_snapshot"],
        "request_sha256": digest(request_raw),
        "original_cache_save_log_sha256": ORIGINAL_LOG_SHA,
        "controller_sha256": digest(controller_raw),
        "workflow_sha256": digest(template_raw),
        "root_control_review": pin(review_raw),
        "selected_modules": list(MODULES),
        "lean_provider_invocations": [],
    }))
    print("Bound the reviewed exact-cache custody inputs; no Lean/provider execution.")

def authenticate_original(out):
    _, control = bound_state(out)
    require(git_read(["rev-parse", "HEAD"]) == SOURCE, "Original source checkout mismatch")
    require(not os.path.lexists("lean/.lake"), "Cache was present before exact restore")
    run = api("actions/runs/" + str(ORIGINAL_RUN))
    job = api("actions/jobs/" + str(ORIGINAL_JOB))
    require(run["id"] == ORIGINAL_RUN and run["head_sha"] == SOURCE, "Original run identity mismatch")
    require(run["head_branch"] == "main" and run["event"] == "push", "Original run scope mismatch")
    require(run["run_attempt"] == 1 and run["status"] == "completed" and run["conclusion"] == "failure",
            "Original overall outcome mismatch")
    require(job["id"] == ORIGINAL_JOB and job["run_id"] == ORIGINAL_RUN and job["head_sha"] == SOURCE,
            "Original verify job identity mismatch")
    require(job["status"] == "completed" and job["conclusion"] == "success",
            "Original verify job did not pass")
    observed = {step["number"]: step for step in job["steps"]}
    for number, name in {
        6: "Verify",
        7: "Save active verification evidence",
        8: "Save built modules (also after a failure or timeout, so progress is kept)",
    }.items():
        require(observed[number]["name"] == name, "Original stage name mismatch")
        require(observed[number]["status"] == "completed" and observed[number]["conclusion"] == "success",
                "Original required stage did not pass")
    encoded = api("git/blobs/" + RECEIPT_BLOB)
    require(encoded["sha"] == RECEIPT_BLOB and encoded["encoding"] == "base64",
            "Original receipt blob mismatch")
    raw = base64.b64decode("".join(encoded["content"].split()), validate=True)
    require(len(raw) == RECEIPT_BYTES and digest(raw) == RECEIPT_SHA and git_blob(raw) == RECEIPT_BLOB,
            "Original full92 receipt bytes mismatch")
    receipt = json_value(raw)
    require(receipt["source_commit"] == SOURCE and receipt["status"] == "passed" and receipt["errors"] == [],
            "Original full92 receipt did not pass")
    require(receipt["mode"] == "full" and receipt["base"] is None, "Original full-mode scope mismatch")
    require(receipt["toolchain"] == TOOLCHAIN and receipt["compiler_version"] == COMPILER,
            "Original runtime version mismatch")
    require(set(receipt["allowed_axioms"]) == {"propext", "Quot.sound", "Classical.choice"},
            "Original permitted axioms mismatch")
    for name in ("build", "kernel_replay", "axioms", "rules"):
        require(receipt["phases"][name]["status"] == "passed", "Original phase did not pass")
    require(receipt["phases"]["build"]["returncode"] == 0 and
            receipt["phases"]["build"]["selected_module_count"] == 6784, "Original build scope mismatch")
    kernel = receipt["phases"]["kernel_replay"]
    require(kernel["module_count"] == 6784 and kernel["accepted_unchanged_count"] == 6321 and
            kernel["requested_replay_count"] == 463 and kernel["incomplete_count"] == 0 and
            kernel["errors"] == [], "Original replay scope mismatch")
    require(receipt["phases"]["axioms"]["endpoint_entries_checked"] == 12031,
            "Original endpoint audit scope mismatch")
    require(len(receipt["requested_build_modules"]) == 6784 and len(receipt["requested_audit_projects"]) == 542,
            "Original requested scope mismatch")
    require(receipt["verification_script_sha256"] == VERIFY_SHA and
            receipt["verification_support_sha256"]["lean_source.py"] == SUPPORT_SHA,
            "Original verifier identities mismatch")
    require(digest(regular("tools/verify.py", MIB)) == VERIFY_SHA and
            digest(regular("tools/lean_source.py", MIB)) == SUPPORT_SHA, "Original verifier source changed")
    toolchain_raw = regular("lean/lean-toolchain", 4096)
    require(digest(toolchain_raw) == TOOLCHAIN_SHA and toolchain_raw.decode().strip() == TOOLCHAIN,
            "Original toolchain bytes mismatch")
    all_specs = {**MODULES, FOUNDATION["module"]: FOUNDATION}
    source_records = {}
    for module, spec in all_specs.items():
        source_path = "lean/" + module.replace(".", "/") + ".lean"
        source_raw = regular(source_path, MAX_SOURCE)
        require(digest(source_raw) == spec["source_sha256"] == receipt["source_modules_sha256"][module],
                "Original selected source mismatch: " + module)
        require(git_blob(source_raw) == spec["source_git_blob"] and len(source_raw) == spec["source_bytes"],
                "Original selected Git source mismatch: " + module)
        require(kernel["accepted_module_keys"][module] == spec["accepted_key"],
                "Original accepted key mismatch: " + module)
        imports = re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$", source_raw.decode("utf-8"), re.M)
        require(imports == EXPECTED_IMPORTS[module], "Source import closure changed: " + module)
        source_records[module] = {"path": source_path, **pin(source_raw), "imports": imports}
    write_new(out, "original-verification.json", raw)
    write_new(out, "original-run.json", json_bytes(run))
    write_new(out, "original-job.json", json_bytes(job))
    write_new(out, "binding.json", json_bytes({
        "schema": "p196-copy7-room1-original-cache-binding-v1",
        "status": "ORIGINAL_FULL92_ACCEPTANCE_AUTHENTICATED",
        "original_source_commit": SOURCE,
        "original_run_id": ORIGINAL_RUN,
        "original_job_id": ORIGINAL_JOB,
        "original_attempt": 1,
        "original_head_branch": "main",
        "original_run_conclusion": "failure",
        "original_verify_job_conclusion": "success",
        "original_mathematical_stages": "passed",
        "receipt_git_blob": RECEIPT_BLOB,
        "receipt_sha256": RECEIPT_SHA,
        "toolchain": TOOLCHAIN,
        "compiler_version": COMPILER,
        "original_compiler_executable_sha256": None,
        "selected_sources": source_records,
        "selected_keys": {module: spec["accepted_key"] for module, spec in MODULES.items()},
        "foundation_anchor_key": FOUNDATION["accepted_key"],
        "extraction_workflow_source": control["activation_commit"],
        "extraction_run_id": int(os.environ["GITHUB_RUN_ID"]),
        "per_module_fresh_or_reused": "Not assigned: original report records only aggregate 6321/463 counts.",
        "lean_provider_invocations": [],
    }))
    print("Authenticated the original full92 receipt and eight selected source/key identities.")

def cache_status(out):
    bound_state(out)
    status = {
        "schema": "p196-exact-original-cache-restore-status-v1",
        "expected_key": CACHE_KEY,
        "cache_hit": os.environ.get("CACHE_HIT", ""),
        "primary_key": os.environ.get("CACHE_PRIMARY_KEY", ""),
        "matched_key": os.environ.get("CACHE_MATCHED_KEY", ""),
        "binding_step_outcome": os.environ.get("BINDING_OUTCOME", ""),
        "restore_action_outcome": os.environ.get("RESTORE_OUTCOME", ""),
        "original_cache_scope": "refs/heads/main",
        "extraction_scope": "refs/heads/" + BRANCH,
        "extraction_run_id": os.environ["GITHUB_RUN_ID"],
        "alternative_key_fallback": False,
    }
    write_new(out, "cache-status.json", json_bytes(status))
    print(json.dumps(status, sort_keys=True))
    require(status["binding_step_outcome"] == "success" and status["restore_action_outcome"] == "success" and
            status["cache_hit"] == "true" and status["primary_key"] == status["matched_key"] == CACHE_KEY,
            "The exact original cache was not restored; no fallback or rebuild is permitted.")


def export_selected(out):
    request, control = bound_state(out)
    binding_raw = regular(out / "binding.json", MIB)
    binding = json_value(binding_raw)
    hit_raw = regular(out / "cache-status.json", 128 * 1024)
    hit = json_value(hit_raw)
    require(hit["cache_hit"] == "true" and hit["primary_key"] == hit["matched_key"] == CACHE_KEY,
            "Exact original cache hit is absent")
    receipt_raw = regular(out / "original-verification.json", RECEIPT_BYTES)
    require(digest(receipt_raw) == RECEIPT_SHA, "Original report changed")
    receipt = json_value(receipt_raw)
    require(git_read(["rev-parse", "HEAD"]) == SOURCE, "Original source checkout changed")
    ledger_path = "lean/.lake/kernel-replay-ok.json"
    ledger_raw = regular(ledger_path, MAX_LEDGER)
    ledger = json_value(ledger_raw)
    require(isinstance(ledger, dict) and all(isinstance(k, str) and isinstance(v, str)
            and re.fullmatch(r"[0-9a-f]{64}", v) for k, v in ledger.items()),
            "Invalid original replay ledger")
    toolchain_raw = regular("lean/lean-toolchain", 4096)
    require(digest(toolchain_raw) == TOOLCHAIN_SHA and toolchain_raw.decode().strip() == TOOLCHAIN,
            "Toolchain changed")
    members = {"lean/lean-toolchain": toolchain_raw,
               "lean/.lake/kernel-replay-ok.json": ledger_raw}
    observed = {}
    original_inputs = {ledger_path: ledger_raw, "lean/lean-toolchain": toolchain_raw}
    for module, spec in MODULES.items():
        stem = "lean/.lake/build/lib/lean/" + module.replace(".", "/")
        source_path = "lean/" + module.replace(".", "/") + ".lean"
        source = regular(source_path, MAX_SOURCE)
        obj = regular(stem + ".olean", MAX_OBJECT)
        trace = regular(stem + ".trace", MAX_TRACE)
        require(obj and trace, "Empty original object or trace: " + module)
        require(isinstance(json_value(trace), dict), "Original Lake trace is not a JSON object")
        require(digest(source) == spec["source_sha256"] == receipt["source_modules_sha256"][module],
                "Source changed: " + module)
        require(pin(source) == {k: binding["selected_sources"][module][k]
                               for k in ("bytes", "sha256", "git_blob_sha1")},
                "Bound source changed: " + module)
        actual_key = digest(TOOLCHAIN.encode("utf-8") + obj + trace)
        require(actual_key == spec["accepted_key"] == ledger.get(module) ==
                receipt["phases"]["kernel_replay"]["accepted_module_keys"][module],
                "Original object/trace/ledger key mismatch: " + module)
        if spec["reported_object_sha256"]:
            require(digest(obj) == spec["reported_object_sha256"],
                    "Retained original object identity mismatch: " + module)
        for name, raw in ((source_path, source), (stem + ".olean", obj), (stem + ".trace", trace)):
            require(name not in members, "Duplicate export member")
            members[name] = raw
            original_inputs[name] = raw
        observed[module] = {
            "source": {"path": source_path, **pin(source)},
            "object": {"path": stem + ".olean", **pin(obj)},
            "trace": {"path": stem + ".trace", **pin(trace)},
            "actual_object_key": actual_key,
            "original_receipt_key": spec["accepted_key"],
            "actual_original_ledger_key": ledger[module],
            "reported_object_hash_constraint_present": bool(spec["reported_object_sha256"]),
        }
    module = FOUNDATION["module"]
    stem = "lean/.lake/build/lib/lean/" + module.replace(".", "/")
    source_path = "lean/" + module.replace(".", "/") + ".lean"
    foundation_source = regular(source_path, MAX_SOURCE)
    foundation_object = regular(stem + ".olean", MAX_OBJECT)
    foundation_trace = regular(stem + ".trace", MAX_TRACE)
    require(digest(foundation_source) == FOUNDATION["source_sha256"], "Foundation source changed")
    require(len(foundation_object) == FOUNDATION["object_bytes"] and
            digest(foundation_object) == FOUNDATION["object_sha256"],
            "The original cache Foundation object differs from the already retained anchor")
    require(len(foundation_trace) == FOUNDATION["trace_bytes"] and
            digest(foundation_trace) == FOUNDATION["trace_sha256"],
            "The original cache Foundation trace differs from the already retained anchor")
    foundation_key = digest(TOOLCHAIN.encode("utf-8") + foundation_object + foundation_trace)
    require(foundation_key == FOUNDATION["accepted_key"] == ledger.get(module) ==
            receipt["phases"]["kernel_replay"]["accepted_module_keys"][module],
            "Foundation accepted-key mismatch")
    original_inputs[source_path] = foundation_source
    original_inputs[stem + ".olean"] = foundation_object
    original_inputs[stem + ".trace"] = foundation_trace
    foundation_check = {
        "module": module,
        "source": pin(foundation_source),
        "object": pin(foundation_object),
        "trace": pin(foundation_trace),
        "actual_object_key": foundation_key,
        "matches_existing_retained_anchor": True,
        "exported": False,
        "existing_anchor_commit": "37e939127d4b814595dfe62a9826050ade0133ec",
        "existing_anchor_path": "research/checkpoints/serotine92-incoming-predecessor-prefix/evidence/run-51660194844-1/actual-evidence.tar.gz",
    }
    records = {
        "schema": "p196-copy7-room1-original-provider-records-v1",
        "status": "ORIGINAL_SOURCE_OBJECT_TRACE_AND_KEYS_MATCH",
        "original_source_commit": SOURCE,
        "original_run_id": ORIGINAL_RUN,
        "original_job_id": ORIGINAL_JOB,
        "cache_key": CACHE_KEY,
        "provider_count": 8,
        "providers": observed,
        "foundation_compatibility_anchor": foundation_check,
        "original_toolchain": TOOLCHAIN,
        "original_compiler_version": COMPILER,
        "original_compiler_executable_sha256": None,
        "new_native_runtime_requirement": "A later proof gate must retain its independently pinned official Lean4.19 runtime; no executable was run or authenticated by this custody extraction.",
        "original_ledger": {"path": ledger_path, **pin(ledger_raw), "entry_count": len(ledger),
                            "bytes_unchanged": True, "entries_synthesized": False},
        "original_report": {"path": "evidence/original-verification.json", **pin(receipt_raw)},
        "lean_provider_invocations": [],
        "new_mathematical_acceptance_claimed": False,
        "lake_build_cache_completeness_claimed": False,
    }
    records_raw = json_bytes(records)
    write_new(out, "PROVIDER_RECORDS.json", records_raw)
    evidence = {
        "evidence/original-verification.json": receipt_raw,
        "evidence/original-cache-save-job.log": regular(out / "ORIGINAL_JOB.log", 128 * 1024),
        "evidence/original-run.json": regular(out / "original-run.json", MIB),
        "evidence/original-job.json": regular(out / "original-job.json", MIB),
        "evidence/binding.json": binding_raw,
        "evidence/cache-status.json": hit_raw,
        "evidence/CONTROL_BINDING.json": regular(out / "CONTROL_BINDING.json", 128 * 1024),
        "evidence/REQUEST.json": regular(out / "REQUEST.json", 128 * 1024),
        "evidence/ROOT_CONTROL_REVIEW.json": regular(out / "ROOT_CONTROL_REVIEW.json", MIB),
        "evidence/PROVIDER_RECORDS.json": records_raw,
    }
    members.update(evidence)
    require(len(members) == 8 * 3 + 2 + len(evidence), "Export member count changed")
    require(sum(len(raw) for raw in members.values()) <= MAX_TOTAL, "Selected export exceeds size cap")
    allowed_sources = {"lean/" + m.replace(".", "/") + ".lean" for m in MODULES}
    allowed_objects = {"lean/.lake/build/lib/lean/" + m.replace(".", "/") + suffix
                       for m in MODULES for suffix in (".olean", ".trace")}
    require(set(members) == allowed_sources | allowed_objects |
            {"lean/lean-toolchain", ledger_path} | set(evidence), "Export scope widened")
    buffer = io.BytesIO()
    with gzip.GzipFile(fileobj=buffer, mode="wb", filename="", mtime=0) as zipped:
        with tarfile.open(fileobj=zipped, mode="w", format=tarfile.USTAR_FORMAT) as archive:
            for name, raw in sorted(members.items()):
                require(not Path(name).is_absolute() and ".." not in Path(name).parts,
                        "Unsafe archive member")
                info = tarfile.TarInfo(name)
                info.size = len(raw)
                info.mode = 0o644
                info.mtime = 0
                archive.addfile(info, io.BytesIO(raw))
    archive_raw = buffer.getvalue()
    require(len(archive_raw) <= MAX_TOTAL, "Archive exceeds size cap")
    archive_name = "selected-original-cache-members.tar.gz"
    write_new(out, archive_name, archive_raw)
    with tarfile.open(fileobj=io.BytesIO(archive_raw), mode="r:gz") as archive:
        infos = archive.getmembers()
        require(len(infos) == len(members) and len({i.name for i in infos}) == len(members),
                "Packaged archive contains duplicates")
        require({i.name for i in infos} == set(members), "Packaged archive member set changed")
        for info in infos:
            require(info.isfile() and not info.issym() and not info.islnk() and
                    info.size == len(members[info.name]), "Invalid packaged member")
            stream = archive.extractfile(info)
            require(stream is not None and stream.read(info.size + 1) == members[info.name],
                    "Packaged bytes changed")
    for name, raw in original_inputs.items():
        require(regular(name, max(MAX_OBJECT, MAX_LEDGER)) == raw,
                "An original cache/source input changed during extraction")
    manifest = {
        "schema": "p196-copy7-room1-original-cache-extraction-v1",
        "status": "ORIGINAL_SELECTED_CACHE_BYTES_RECOVERED",
        "source_commit": SOURCE,
        "original_run_id": ORIGINAL_RUN,
        "original_job_id": ORIGINAL_JOB,
        "original_run_conclusion": "failure",
        "original_verify_job_conclusion": "success",
        "original_receipt_sha256": RECEIPT_SHA,
        "extraction_workflow_source": control["activation_commit"],
        "extraction_source_snapshot": request["source_snapshot"],
        "extraction_run_id": int(os.environ["GITHUB_RUN_ID"]),
        "cache_key": CACHE_KEY,
        "exact_cache_hit": True,
        "alternative_key_fallback": False,
        "selected_providers": list(MODULES),
        "provider_count": 8,
        "source_object_trace_count": 24,
        "archive": {"path": archive_name, **pin(archive_raw)},
        "files": [{"path": name, **pin(raw)} for name, raw in sorted(members.items())],
        "archive_kind": "new-packaging-of-authentic-original-cache-members",
        "foundation_compatibility_anchor": foundation_check,
        "lean_provider_invocations": [],
        "cache_files_modified": False,
        "cache_saved": False,
        "ledger_entries_synthesized": False,
        "new_mathematical_acceptance_claimed": False,
        "all_other_cached_objects_excluded": True,
    }
    write_new(out, "extraction.json", json_bytes(manifest))
    print(json.dumps({"status": manifest["status"], "provider_count": 8,
                      "archive_bytes": len(archive_raw), "archive_sha256": digest(archive_raw),
                      "lean_provider_invocations": []}, sort_keys=True))

def main():
    require(len(sys.argv) == 2 and sys.argv[1] in ("preflight", "bind", "status", "export"),
            "Unknown custody mode")
    environment()
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024 * MIB, 8 * 1024 * MIB))
    resource.setrlimit(resource.RLIMIT_CPU, (600, 600))
    available = os.sched_getaffinity(0)
    require(available, "No available CPU")
    os.sched_setaffinity(0, {min(available)})
    out = output_dir()
    mode = sys.argv[1]
    try:
        {"preflight": preflight, "bind": authenticate_original,
         "status": cache_status, "export": export_selected}[mode](out)
    except Exception as exc:
        record = {"schema": "p196-original-cache-custody-failure-v1",
                  "mode": mode, "error_type": type(exc).__name__, "message": str(exc),
                  "lean_provider_invocations": [], "cache_saved": False,
                  "new_mathematical_acceptance_claimed": False}
        write_new(out, "FAILURE-" + mode + ".json", json_bytes(record))
        raise

if __name__ == "__main__":
    main()
