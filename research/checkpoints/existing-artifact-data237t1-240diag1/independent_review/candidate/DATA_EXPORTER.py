#!/usr/bin/env python3
"""Read only the fixed failed237t1 and240diag1 artifacts; no Lean, provider execution, or Git writes."""
import ast, base64, hashlib, io, json, os, pathlib, re, resource, stat, time
import urllib.error, urllib.parse, urllib.request, zipfile
REPO = "taco-jpg/p196-algorithm"
BRANCH = "p196-custody/f86-v163-recovery"
MAX = 32 * 1024 * 1024
START = time.monotonic()
TOKEN = os.environ.get("P196_DATA_TOKEN", "")
SCOPE = os.environ.get("P196_DATA_SCOPE", "")
API = "https://api.github.com/repos/" + REPO
SPECS = {
  "237t1": {
    "run_id": 52618671470,
    "head": "3b86a5fb569b01c85449776013f1083ad9d43652",
    "job_id": 162827244351,
    "artifact_id": 18186756242,
    "artifact_bytes": 1562333,
    "artifact_sha256": "5534080291d401c2966259d34038649b517f8348448e70675b83a175dab449ea",
    "workflow_path": ".github/workflows/p196-thirteen-complete-successor-core.yml",
    "runner_sha256": "6ff274f1739e64ddf99b1f747f214ee45c05763f12a8214789389dac20b5bec9",
    "native_workflow_sha256": "f2a6890a950d6aac7ec019e8295a3a1a208c5c59f1038c40ec9ade3fda608941",
    "targets": [
      "OneEightLow111ThirteenCompleteSuccessor"
    ],
    "conclusion": "failure",
    "diagnostic_only": False,
    "extra_public_log": {
      "path": "logs/01_OneEightLow111ThirteenCompleteSuccessor_compile.log",
      "expected_kind": "compile",
      "expected_returncode": 1,
      "expected_bytes": 3420,
      "source_log_bytes_read": 3420,
      "rendered_prefix_characters": 3409,
      "known_rendered_hook_prefix": "OneEightLow111ThirteenCompleteSuccessor.lean:115:6: error: type mismatch, term\n  emission\nafter simplification has type\n  U j = 5 + nextBase : Prop\nbut is expected to have type\n  U (i + 1) = 5 + nextColumns (nextColumns (nextColumns U L) L) L i / 8 + nextBase : Prop\nOneEightLow111ThirteenCompleteSuccessor.lean:120:4: error: type mismatch, term\n  uSeven\nafter simplification has type\n  U i = 7 : Prop\nbut is expected to have type\n  U i = 7 + nextColumns (nextColumns (nextColumns U L) L) L i / 8 : Prop\nOneEightLow111ThirteenCompleteSuccessor.lean:121:4: error: type mismatch, term\n  matchedFive\nafter simplification has type\n  Matched P W i 5 : Prop\nbut is expected to have type\n  Matched P W i (5 + nextColumns (nextColumns (nextColumns U L) L) L i / 8) : Prop\nOneEightLow111ThirteenCompleteSuccessor.lean:144:6: error: type mismatch, term\n  emission\nafter simplification has type\n  U j = 6 + nextBase : Prop\nbut is expected to have type\n  U (i + 1) = 5 + nextColumns (nextColumns (nextColumns U L) L) L i / 8 + nextBase : Prop\nOneEightLow111ThirteenCompleteSuccessor.lean:149:4: error: type mismatch, term\n  uEight\nafter simplification has type\n  U i = 8 : Prop\nbut is expected to have type\n  U i = 7 + nextColumns (nextColumns (nextColumns U L) L) L i / 8 : Prop\nOneEightLow111ThirteenCompleteSuccessor.lean:150:4: error: type mismatch, term\n  matchedSix\nafter simplification has type\n  Matched P W i 6 : Prop\nbut is expected to have type\n  Matched P W i (5 + nextColumns (nextColumns (nextColumns U L) L) L i / 8) : Prop\nOneEightLow111ThirteenCompleteSuccessor.lean:183:8: error: type mismatch, term\n  emission\nafter simplification has type\n  U j = 7 + nextBase : Prop\nbut is expected to have type\n  U (i + 1) = 5 + nextColumns (nextColumns (nextColumns U L) L) L i / 8 + nextBase : Prop\nOneEightLow111ThirteenCompleteSuccessor.lean:192:4: error: type mismatch, term\n  uNine\nafter simplification has type\n  U i = 9 : Prop\nbut is expected to have type\n  U i = 7 + nextColumns (nextColumns (nextColumns U L) L) L i / 8 : Prop\nOneEightLow111ThirteenCompleteSuccessor.lean:193:4: error: type mismatch, term\n  matchedSeven\nafter simplification has type\n  Matched P W i 7 : Prop\nbut is expected to have type\n  Matched P W i (5 + nextColumns (nextColumns (nextColumns U L) L) L i / 8) : Prop\nOneEightLow111ThirteenCompleteSuccessor.lean:259:6: error: type mismatch, term\n  emission\nafter simplification has type\n  U (i + 1) = 5 + nextColumns (nextColumns (nextColumns U L) L) L i / 8 : Prop\nbut is expected to have type\n  U (i + 1) = 7 : Prop\nP196.Research.OneEightLow111ThirteenCompleteSuccessor.same_small_low110_thirteen_complete_successor (P U : Nat → Nat)\n  (W L i : Nat) (hP : Admissible W P) (hU : Admissible L U) (hT : Admissible L (nextColumns U L))\n  (hR : Admissible L (nextColumns (nextColumns U L) L)) (hLW : L = W + 1) (hGrowP : carry P W = 1)\n  (hPU : ∀ (s : Nat), s < W + 1 → nextColumns P W s = U s) (hP0 : P 0 = 10) (hcU : carry U L = 0)\n  (hcT : carry (nextColumns U L) L = 0) (hcR : carry (nextColumns (nextColumns U L) L) L = 0)\n  (state : SmallLow110SurvivingEntry P U W L i) :\n  SmallLow110NextSupport P U W L i ∧\n    (nextColumns (nextColumns (nextColumns U L) L) L i = 13 → Q13CompleteSuccessorSupport P U W L i)\n'P196.Research.OneEightLow111ThirteenCompleteSuccessor.same_small_low110_thirteen_complete_successor' depends on axioms: [propext,\n sorryAx,\n Classical.choice,\n Quot.sound]"
    }
  },
  "240diag1": {
    "run_id": 52618464383,
    "head": "e9d558c9ba48f9d9205361f96c452b5e532ed654",
    "job_id": 162826537054,
    "artifact_id": 18183879998,
    "artifact_bytes": 1640858,
    "artifact_sha256": "c0903321f7c63386d6f345b1be0cab723101567aee12f2b37ba032c9f83db7db",
    "workflow_path": ".github/workflows/p196-four-middle-declaration-diagnostic240diag1.yml",
    "runner_sha256": "39c799e0cb876c752e1c004c6f591d14643ed1162970202676d9ec86bed8a943",
    "native_workflow_sha256": "54ceb06b20344fd88336005fa30815cf8bd6292f85b93d117fc3d2e36f33c63a",
    "targets": [
      "OneEightLow111FourMiddleSuccessor"
    ],
    "conclusion": "failure",
    "diagnostic_only": True,
    "extra_public_log": {
      "path": "logs/01_OneEightLow111FourMiddleSuccessor_diagnostic_compile.log",
      "expected_kind": "diagnostic_compile",
      "expected_returncode": -15,
      "expected_bytes": 0,
      "source_log_bytes_read": 0,
      "rendered_prefix_characters": 0,
      "known_rendered_hook_prefix": ""
    },
    "extra_diagnostic": {
      "marker_path": "diagnostic/P196_FOUR_MIDDLE_240_DECLARATION_PROGRESS.jsonl",
      "marker_pin": {
        "bytes": 2696,
        "sha256": "a049ea3e5540886408c9dae80aea7496fbddc8f917c1246ce098288420ce4ca4",
        "git_blob_sha1": "0e4f44c88457ab75c41489b1092b73b7369a8294"
      },
      "progress_capture_path": "diagnostic/PROGRESS_CAPTURE.json",
      "progress_capture_maximum_bytes": 16384,
      "expected_capture": {
        "actual_record_count": 34,
        "admission": False,
        "exact_expected_prefix": True,
        "expected_records": 41,
        "last_complete_record": {
          "declaration": "same_four_middle_low011_support",
          "phase": "BEFORE_DECLARATION",
          "sequence": 33
        },
        "leaf_started": True,
        "marker_file": {
          "bytes": 2696,
          "git_blob_sha1": "0e4f44c88457ab75c41489b1092b73b7369a8294",
          "path": "diagnostic/P196_FOUR_MIDDLE_240_DECLARATION_PROGRESS.jsonl",
          "permissions": 420,
          "sha256": "a049ea3e5540886408c9dae80aea7496fbddc8f917c1246ce098288420ce4ca4"
        },
        "records": [
          {
            "declaration": "OneEightLow111SmallSurvivorSuccessor",
            "phase": "AFTER_IMPORTS",
            "sequence": 0
          },
          {
            "declaration": "row_bit",
            "phase": "BEFORE_DECLARATION",
            "sequence": 1
          },
          {
            "declaration": "row_bit",
            "phase": "AFTER_DECLARATION",
            "sequence": 2
          },
          {
            "declaration": "row_high",
            "phase": "BEFORE_DECLARATION",
            "sequence": 3
          },
          {
            "declaration": "row_high",
            "phase": "AFTER_DECLARATION",
            "sequence": 4
          },
          {
            "declaration": "row_low",
            "phase": "BEFORE_DECLARATION",
            "sequence": 5
          },
          {
            "declaration": "row_low",
            "phase": "AFTER_DECLARATION",
            "sequence": 6
          },
          {
            "declaration": "row_ng",
            "phase": "BEFORE_DECLARATION",
            "sequence": 7
          },
          {
            "declaration": "row_ng",
            "phase": "AFTER_DECLARATION",
            "sequence": 8
          },
          {
            "declaration": "room_after_nonhead",
            "phase": "BEFORE_DECLARATION",
            "sequence": 9
          },
          {
            "declaration": "room_after_nonhead",
            "phase": "AFTER_DECLARATION",
            "sequence": 10
          },
          {
            "declaration": "head_ten_next_low_zero",
            "phase": "BEFORE_DECLARATION",
            "sequence": 11
          },
          {
            "declaration": "head_ten_next_low_zero",
            "phase": "AFTER_DECLARATION",
            "sequence": 12
          },
          {
            "declaration": "reflected_eleven_low01_range",
            "phase": "BEFORE_DECLARATION",
            "sequence": 13
          },
          {
            "declaration": "reflected_eleven_low01_range",
            "phase": "AFTER_DECLARATION",
            "sequence": 14
          },
          {
            "declaration": "five_six_low011_scalar",
            "phase": "BEFORE_DECLARATION",
            "sequence": 15
          },
          {
            "declaration": "five_six_low011_scalar",
            "phase": "AFTER_DECLARATION",
            "sequence": 16
          },
          {
            "declaration": "low010_high000_at_least_two",
            "phase": "BEFORE_DECLARATION",
            "sequence": 17
          },
          {
            "declaration": "low010_high000_at_least_two",
            "phase": "AFTER_DECLARATION",
            "sequence": 18
          },
          {
            "declaration": "low010_high110_bounded",
            "phase": "BEFORE_DECLARATION",
            "sequence": 19
          },
          {
            "declaration": "low010_high110_bounded",
            "phase": "AFTER_DECLARATION",
            "sequence": 20
          },
          {
            "declaration": "FourMiddleLow011Entry",
            "phase": "BEFORE_DECLARATION",
            "sequence": 21
          },
          {
            "declaration": "FourMiddleLow011Entry",
            "phase": "AFTER_DECLARATION",
            "sequence": 22
          },
          {
            "declaration": "FourMiddleNextRows",
            "phase": "BEFORE_DECLARATION",
            "sequence": 23
          },
          {
            "declaration": "FourMiddleNextRows",
            "phase": "AFTER_DECLARATION",
            "sequence": 24
          },
          {
            "declaration": "FourMiddleNextPhase",
            "phase": "BEFORE_DECLARATION",
            "sequence": 25
          },
          {
            "declaration": "FourMiddleNextPhase",
            "phase": "AFTER_DECLARATION",
            "sequence": 26
          },
          {
            "declaration": "FourMiddleMinimum",
            "phase": "BEFORE_DECLARATION",
            "sequence": 27
          },
          {
            "declaration": "FourMiddleMinimum",
            "phase": "AFTER_DECLARATION",
            "sequence": 28
          },
          {
            "declaration": "FourMiddleMaximum",
            "phase": "BEFORE_DECLARATION",
            "sequence": 29
          },
          {
            "declaration": "FourMiddleMaximum",
            "phase": "AFTER_DECLARATION",
            "sequence": 30
          },
          {
            "declaration": "FourMiddleSupport",
            "phase": "BEFORE_DECLARATION",
            "sequence": 31
          },
          {
            "declaration": "FourMiddleSupport",
            "phase": "AFTER_DECLARATION",
            "sequence": 32
          },
          {
            "declaration": "same_four_middle_low011_support",
            "phase": "BEFORE_DECLARATION",
            "sequence": 33
          }
        ],
        "status": "PARTIAL",
        "trailing_partial_record_bytes": 0
      }
    }
  }
}
HELPER_SHA256 = "8ad6dd0ebf3f35571492f8942f0e88b3ff19e8020734906d6b05fec3f53487ac"

def require(value, label):
    if not value:
        raise ValueError(label)

def digest(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()}

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

AUTH = urllib.request.build_opener(NoRedirect())

def get_api(path):
    require(time.monotonic() - START < 180, "DATA_DEADLINE")
    require(path.startswith("/") and "?" not in path and ".." not in path, "FIXED_API_PATH")
    req = urllib.request.Request(API + path, headers={
        "Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "P196-existing-artifact-DATA237T1-240DIAG1"})
    with AUTH.open(req, timeout=30) as response:
        raw = response.read(MAX + 1)
    require(len(raw) <= MAX, "API_SIZE")
    return json.loads(raw)

def archive_bytes(spec):
    require(time.monotonic() - START < 180, "DATA_DEADLINE")
    request = urllib.request.Request(API + "/actions/artifacts/" + str(spec["artifact_id"]) + "/zip",
        headers={"Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
                 "User-Agent": "P196-existing-artifact-DATA237T1-240DIAG1"})
    try:
        with AUTH.open(request, timeout=30) as response:
            data = response.read(spec["artifact_bytes"] + 1)
    except urllib.error.HTTPError as error:
        if error.code not in (301, 302, 303, 307, 308):
            raise
        location = error.headers["Location"]
        parsed = urllib.parse.urlsplit(location)
        require(parsed.scheme == "https" and parsed.hostname and
                parsed.username is None and parsed.password is None, "HTTPS_ARTIFACT_REDIRECT")
        # Send no GitHub authorization to the signed artifact storage endpoint.
        redirected = urllib.request.Request(location, headers={"User-Agent": "P196-existing-artifact-DATA237T1-240DIAG1"})
        with urllib.request.urlopen(redirected, timeout=40) as response:
            data = response.read(spec["artifact_bytes"] + 1)
    require(len(data) == spec["artifact_bytes"] and
            hashlib.sha256(data).hexdigest() == spec["artifact_sha256"], "ORIGINAL_ZIP_IDENTITY")
    return data

def main():
    require(os.environ.get("GITHUB_REPOSITORY") == REPO and
            os.environ.get("GITHUB_REF_NAME") == BRANCH and
            os.environ.get("GITHUB_EVENT_NAME") == "push" and
            os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "CURRENT_OWNED_SINGLE_RUN")
    require(SCOPE in SPECS and TOKEN, "FIXED_SCOPE_AND_READ_TOKEN")
    require(ACTIVATION["enabled"] is True and
            ACTIVATION["status"] == "ROOT_APPROVED_EXISTING_ARTIFACT_DATA237T1_240DIAG1" and
            ACTIVATION["scopes"] == ["237t1", "240diag1"] and
            ACTIVATION["exact_original_specs"] == SPECS and
            ACTIVATION["native_runs"] == 0 and ACTIVATION["git_writes"] == 0, "CURRENT_DATA_ACTIVATION")
    task = ACTIVATION["task"]
    require(isinstance(task.get("taskId"), str) and bool(task["taskId"].strip()) and
            isinstance(ACTIVATION.get("approved_task_id"), str) and
            bool(ACTIVATION["approved_task_id"].strip()), "NONEMPTY_CURRENT_DATA_TASK_ID")
    require(task["agentNumber"] == 797 and task["owner"] == "bowen" and
            task["status"] == "active" and task["resultEventId"] is None and
            type(task["fence"]) is int and task["fence"] >= 1 and
            task["taskId"] == ACTIVATION["approved_task_id"] and
            time.time() * 1000 < task["expiresAt"], "CURRENT_DATA_CLAIM")
    require(hashlib.sha256(HELPER_SOURCE).hexdigest() == HELPER_SHA256, "REVIEWED_HELPER_IDENTITY")
    resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (120, 120))
    resource.setrlimit(resource.RLIMIT_FSIZE, (64 * 1024**2, 64 * 1024**2))
    spec = SPECS[SCOPE]
    run = get_api("/actions/runs/" + str(spec["run_id"]))
    require(run["head_sha"] == spec["head"] and run["head_branch"] == BRANCH and
            run["status"] == "completed" and run["conclusion"] == spec["conclusion"] and
            run["run_attempt"] == 1 and run["path"] == spec["workflow_path"], "ORIGINAL_RUN_BINDING")
    job = get_api("/actions/jobs/" + str(spec["job_id"]))
    require(job["id"] == spec["job_id"] and job["run_id"] == spec["run_id"] and
            job["head_sha"] == spec["head"] and job["status"] == "completed" and
            job["conclusion"] == spec["conclusion"], "ORIGINAL_JOB_BINDING")
    metadata = get_api("/actions/artifacts/" + str(spec["artifact_id"]))
    require(metadata["workflow_run"]["id"] == spec["run_id"] and
            metadata["workflow_run"]["head_sha"] == spec["head"] and
            metadata["size_in_bytes"] == spec["artifact_bytes"] and
            metadata["digest"] == "sha256:" + spec["artifact_sha256"] and
            metadata["expired"] is False, "ORIGINAL_ARTIFACT_BINDING")
    archive = archive_bytes(spec)
    root = pathlib.Path(os.environ["RUNNER_TEMP"]) / ("p196-data237t1-240diag1-" + SCOPE)
    root.mkdir(mode=0o700, exist_ok=False)
    evidence = root / "evidence"
    evidence.mkdir(mode=0o700)
    members, total = {}, 0
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        require(len(z.infolist()) <= 256, "ZIP_MEMBER_LIMIT")
        for item in z.infolist():
            path = pathlib.PurePosixPath(item.filename.rstrip("/") if item.is_dir() else item.filename)
            require(re.fullmatch(r"[A-Za-z0-9_./-]+", str(path)) and path.parts and
                    not path.is_absolute() and ".." not in path.parts and
                    str(path) == (item.filename.rstrip("/") if item.is_dir() else item.filename),
                    "ZIP_PATH")
            mode = item.external_attr >> 16
            if item.is_dir():
                require(item.file_size == 0 and stat.S_IFMT(mode) in (0, stat.S_IFDIR), "ZIP_DIRECTORY")
                continue
            require(stat.S_IFMT(mode) in (0, stat.S_IFREG) and str(path) not in members, "ZIP_REGULAR_UNIQUE")
            require(item.file_size <= MAX and total + item.file_size <= MAX, "ZIP_RAW_LIMIT")
            data = z.read(item)
            require(len(data) == item.file_size, "ZIP_MEMBER_SIZE")
            total += len(data)
            members[str(path)] = data
            target = evidence.joinpath(*path.parts)
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as output:
                output.write(data)
            target.chmod(stat.S_IMODE(mode) or 0o644)
    original = members["LEAN_VERIFICATION.json"]
    report = json.loads(original)
    require(report["github"]["GITHUB_SHA"] == spec["head"] and
            report["github"]["GITHUB_RUN_ID"] == str(spec["run_id"]) and
            report["github"]["GITHUB_RUN_ATTEMPT"] == "1" and
            report["target_order"] == spec["targets"] and report["canonical_pool_admission"] is False,
            "ORIGINAL_RECEIPT_BINDING")
    require(report["accepted_modules"] == [] and report["component_verified_prefix"] == [],
            "FAILED_SCOPE_HAS_NO_ACCEPTED_COMPONENT")
    require(report.get("diagnostic_only", False) is spec["diagnostic_only"],
            "EXACT_NATIVE_OR_DIAGNOSTIC_SCOPE")
    if spec["diagnostic_only"]:
        require(report["maximum_diagnostic_admissions"] == 0 and
                report["diagnostic_object_admission"] is False and
                report["diagnostic_compile_attempts"] == 1 and
                report["diagnostic_default_replay"] == "NOT_REQUESTED" and
                report["diagnostic_full_literal_audit"] == "NOT_REQUESTED",
                "ORIGINAL_DIAGNOSTIC_ZERO_ADMISSION")
    native_source = members["control/HOSTED_RUNNER.py"]
    require(hashlib.sha256(native_source).hexdigest() == spec["runner_sha256"], "ORIGINAL_RUNNER_BINDING")
    native_workflow = members["control/WORKFLOW.yml"]
    require(hashlib.sha256(native_workflow).hexdigest() == spec["native_workflow_sha256"],
            "ORIGINAL_NATIVE_WORKFLOW_BINDING")
    # Parse the authenticated original data literal; never execute the original runner.
    tree = ast.parse(native_source.decode("utf-8"))
    nodes = [n.value for n in tree.body if isinstance(n, ast.Assign) and
             len(n.targets) == 1 and isinstance(n.targets[0], ast.Name) and n.targets[0].id == "TARGETS"]
    require(len(nodes) == 1, "SINGLE_TARGET_LITERAL")
    targets = ast.literal_eval(nodes[0])
    require([row["module"] for row in targets] == spec["targets"], "ORIGINAL_TARGETS")
    closure = json.loads(members["control/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"])
    provider_modules = [row["module"] for row in closure["objects"]]
    require(not (set(spec["targets"]) & set(provider_modules)), "NO_PROVIDER_EXPORT")
    helper_scope = {"__name__": "p196_reviewed_optional_export"}
    exec(compile(HELPER_SOURCE, "REVIEWED_PUBLIC_EVIDENCE_EXPORT.py", "exec"), helper_scope)
    print("P196_DATA237T1240DIAG1_BOUND " + json.dumps({
        "scope": SCOPE, "native_run_id": spec["run_id"], "native_job_id": spec["job_id"],
        "native_head": spec["head"],
        "artifact_id": spec["artifact_id"], "original_archive": digest(archive),
        "original_receipt": digest(original), "original_runner": digest(native_source),
        "original_native_workflow": digest(native_workflow),
        "native_calls": 0, "provider_calls": 0, "git_writes": 0}, sort_keys=True), flush=True)
    helper_scope["emit_public_admitted_evidence"](evidence, targets, provider_modules)
    if "extra_public_log" in spec:
        row = spec["extra_public_log"]
        extra = members[row["path"]]
        matching = [stage for stage in report["stages"] if
                    stage.get("log", {}).get("path") == row["path"]]
        require(len(matching) == 1 and matching[0]["role"] == "leaf" and
                matching[0]["kind"] == row["expected_kind"] and
                type(matching[0]["returncode"]) is int and
                matching[0]["returncode"] == row["expected_returncode"],
                "ORIGINAL_FAILED_LOG_STAGE")
        identity = digest(extra)
        require(all(identity[key] == matching[0]["log"][key]
                    for key in ("bytes", "sha256")) and
                identity["bytes"] == row["expected_bytes"], "ORIGINAL_FAILED_LOG_IDENTITY")
        # Raw bytes are bound above; this independent comparison is rendered hook text.
        require(row["source_log_bytes_read"] == row["expected_bytes"] and
                0 <= row["source_log_bytes_read"] <= 16 * 1024 and
                len(row["known_rendered_hook_prefix"]) == row["rendered_prefix_characters"],
                "ACTUAL_COMPLETE_FAILED_LOG_BOUNDARY")
        text = extra[:row["source_log_bytes_read"]].decode("utf-8", errors="replace")
        safe_lines = []
        for line in text.splitlines():
            if re.search(r"(?i)(authorization|bearer|BEGIN .*PRIVATE KEY|"
                         r"(?:password|passwd|credentials?|secret|token|cookie|"
                         r"access[_ -]?key|private[_ -]?key)\s*[:=]|"
                         r"gh[pousr]_[A-Za-z0-9]|github_pat_|AKIA[0-9A-Z]{16})", line):
                safe_lines.append("[REDACTED_SENSITIVE_LINE]")
            else:
                safe_lines.append(re.sub(r"(?i)[a-z][a-z0-9+.-]*://\S+",
                                         "[REDACTED_URL]", line))
        safe_text = "\n".join(safe_lines)
        require(safe_text == row["known_rendered_hook_prefix"],
                "KNOWN_COMPLETE_RENDERED_FAILED_LOG")
        print("P196_DATA237T1240DIAG1_EXTRA " + json.dumps({
            "scope": SCOPE, "role": "complete_raw_compiler_log",
            "path": row["path"], **identity,
            "base64": base64.b64encode(extra).decode("ascii")}, sort_keys=True), flush=True)
    if "extra_diagnostic" in spec:
        row = spec["extra_diagnostic"]
        marker = members[row["marker_path"]]
        marker_identity = digest(marker)
        require(marker_identity == row["marker_pin"], "ORIGINAL_DIAGNOSTIC_MARKER_IDENTITY")
        capture_raw = members[row["progress_capture_path"]]
        require(0 < len(capture_raw) <= row["progress_capture_maximum_bytes"],
                "BOUNDED_ORIGINAL_PROGRESS_CAPTURE")
        def unique_capture_pairs(pairs):
            result = {}
            for key, value in pairs:
                require(key not in result, "DUPLICATE_PROGRESS_CAPTURE_KEY")
                result[key] = value
            return result
        capture = json.loads(capture_raw.decode("utf-8", errors="strict"),
                             object_pairs_hook=unique_capture_pairs)
        encode = lambda value: json.dumps(value, ensure_ascii=True, sort_keys=True,
                                           separators=(",", ":"))
        require(encode(capture) == encode(report["diagnostic_progress"]) ==
                encode(row["expected_capture"]), "EXACT_ORIGINAL_PROGRESS_CAPTURE")
        marker_records = [json.loads(line, object_pairs_hook=unique_capture_pairs)
                          for line in marker.decode("utf-8", errors="strict").splitlines()]
        require(marker.endswith(b"\n") and
                marker.count(b"\n") == 34 and
                encode(marker_records) == encode(capture["records"]) and
                capture["actual_record_count"] == 34 and capture["expected_records"] == 41 and
                capture["exact_expected_prefix"] is True and
                capture["status"] == "PARTIAL" and capture["admission"] is False and
                capture["trailing_partial_record_bytes"] == 0,
                "EXACT34_OF41_DIAGNOSTIC_MARKERS")
        require(capture["marker_file"]["path"] == row["marker_path"] and
                all(capture["marker_file"][key] == marker_identity[key]
                    for key in ("bytes", "sha256", "git_blob_sha1")),
                "PROGRESS_CAPTURE_MARKER_JOIN")
        for path, data, role in (
            (row["marker_path"], marker, "complete_raw_diagnostic_markers"),
            (row["progress_capture_path"], capture_raw, "complete_raw_progress_capture")
        ):
            print("P196_DATA237T1240DIAG1_EXTRA " + json.dumps({
                "scope": SCOPE, "role": role, "path": path, **digest(data),
                "base64": base64.b64encode(data).decode("ascii")}, sort_keys=True), flush=True)
    print("P196_DATA237T1240DIAG1_DONE " + json.dumps({
        "scope": SCOPE, "transport_elapsed_seconds": format(time.monotonic() - START, ".9f"),
        "native_calls": 0, "provider_calls": 0, "git_writes": 0,
        "component_admission": False}, sort_keys=True), flush=True)

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        safe = {"scope": SCOPE if SCOPE in SPECS else None,
                "status": "DATA_EXPORT_FAILED_NO_NATIVE", "error_type": type(error).__name__}
        if isinstance(error, urllib.error.HTTPError):
            safe["http_status"] = error.code
            safe["rate_limit_remaining"] = error.headers.get("X-RateLimit-Remaining")
            safe["rate_limit_reset"] = error.headers.get("X-RateLimit-Reset")
        print("P196_DATA237T1240DIAG1_FAILED " + json.dumps(safe, sort_keys=True), flush=True)
        raise SystemExit(1)
