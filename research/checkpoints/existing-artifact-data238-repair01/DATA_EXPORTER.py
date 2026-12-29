#!/usr/bin/env python3
"""Read the one fixed failed238r1 artifact; no Lean, provider execution, or Git writes."""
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
  "238r1": {
    "run_id": 52591169876,
    "head": "90501beeab0702a211afa0b629094c1ea2caf885",
    "job_id": 162732785661,
    "artifact_id": 18175445023,
    "artifact_bytes": 1507834,
    "artifact_sha256": "3e917fe558ca394d2f9206b2a8d88855e64d3b53518094cc96af9e2674570f23",
    "workflow_path": ".github/workflows/p196-twelve-middle-successor-repair01-core.yml",
    "runner_sha256": "22bc1fbd7f9fb0c745ecccd114a0b11761d4e18c6f8117eb58f5d732d33c4d7c",
    "targets": [
      "OneEightLow111TwelveMiddleSuccessor"
    ],
    "conclusion": "failure",
    "extra_public_log": {
      "path": "logs/01_OneEightLow111TwelveMiddleSuccessor_compile.log",
      "expected_bytes": 5510,
      "source_log_bytes_read": 5510,
      "rendered_prefix_characters": 5277,
      "known_rendered_hook_prefix": "OneEightLow111TwelveMiddleSuccessor.lean:270:5: error: unused variable `bit`\nnote: this linter can be disabled with `set_option linter.unusedVariables false`\nOneEightLow111TwelveMiddleSuccessor.lean:321:5: error: unused variable `choices`\nnote: this linter can be disabled with `set_option linter.unusedVariables false`\nOneEightLow111TwelveMiddleSuccessor.lean:646:60: error: application type mismatch\n  le_of_le_of_eq (Int.sub_nonneg_of_le (Lean.Omega.Int.ofNat_le_of_le _upper))\n    (Eq.trans\n      (Lean.Omega.Int.sub_congr (id (Eq.refl ↑5))\n        (Eq.trans (id (Eq.refl ↑returnedBase))\n          (Eq.symm\n            (Lean.Omega.LinearCombo.coordinate_eval 14\n              (Lean.Omega.Coeffs.ofList\n                [↑L, ↑W, ↑(carry P W), ↑(P 0), ↑(carry U L), ↑(carry (nextColumns U L) L),\n                  ↑(carry (nextColumns (nextColumns U L) L) L), ↑(Q i), ↑i, ↑(U i), ↑base, ↑(carry U i),\n                  ↑(carry (nextColumns U L) i), ↑(carry (nextColumns (nextColumns U L) L) i), ↑returnedBase, ↑(U j),\n                  ↑(Exists.choose _fvar.198241), ↑(U (i + 1)),\n                  ↑(nextColumns (nextColumns (nextColumns U L) L) L i)])))))\n      (Eq.symm\n        (Lean.Omega.LinearCombo.sub_eval { const := 5 } { coeffs := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] }\n          (Lean.Omega.Coeffs.ofList\n            [↑L, ↑W, ↑(carry P W), ↑(P 0), ↑(carry U L), ↑(carry (nextColumns U L) L),\n              ↑(carry (nextColumns (nextColumns U L) L) L), ↑(Q i), ↑i, ↑(U i), ↑base, ↑(carry U i),\n              ↑(carry (nextColumns U L) i), ↑(carry (nextColumns (nextColumns U L) L) i), ↑returnedBase, ↑(U j),\n              ↑(Exists.choose _fvar.198241), ↑(U (i + 1)), ↑(nextColumns (nextColumns (nextColumns U L) L) L i)]))))\nargument\n  Eq.trans\n    (Lean.Omega.Int.sub_congr (id (Eq.refl ↑5))\n      (Eq.trans (id (Eq.refl ↑returnedBase))\n        (Eq.symm\n          (Lean.Omega.LinearCombo.coordinate_eval 14\n            (Lean.Omega.Coeffs.ofList\n              [↑L, ↑W, ↑(carry P W), ↑(P 0), ↑(carry U L), ↑(carry (nextColumns U L) L),\n                ↑(carry (nextColumns (nextColumns U L) L) L), ↑(Q i), ↑i, ↑(U i), ↑base, ↑(carry U i),\n                ↑(carry (nextColumns U L) i), ↑(carry (nextColumns (nextColumns U L) L) i), ↑returnedBase, ↑(U j),\n                ↑(Exists.choose _fvar.198241), ↑(U (i + 1)), ↑(nextColumns (nextColumns (nextColumns U L) L) L i)])))))\n    (Eq.symm\n      (Lean.Omega.LinearCombo.sub_eval { const := 5 } { coeffs := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] }\n        (Lean.Omega.Coeffs.ofList\n          [↑L, ↑W, ↑(carry P W), ↑(P 0), ↑(carry U L), ↑(carry (nextColumns U L) L),\n            ↑(carry (nextColumns (nextColumns U L) L) L), ↑(Q i), ↑i, ↑(U i), ↑base, ↑(carry U i),\n            ↑(carry (nextColumns U L) i), ↑(carry (nextColumns (nextColumns U L) L) i), ↑returnedBase, ↑(U j),\n            ↑(Exists.choose _fvar.198241), ↑(U (i + 1)), ↑(nextColumns (nextColumns (nextColumns U L) L) L i)])))\nhas type\n  ↑5 - ↑returnedBase =\n    ({ const := 5 } - { coeffs := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] }).eval\n      (Lean.Omega.Coeffs.ofList\n        [↑L, ↑W, ↑(carry P W), ↑(P 0), ↑(carry U L), ↑(carry (nextColumns U L) L),\n          ↑(carry (nextColumns (nextColumns U L) L) L), ↑(Q i), ↑i, ↑(U i), ↑base, ↑(carry U i),\n          ↑(carry (nextColumns U L) i), ↑(carry (nextColumns (nextColumns U L) L) i), ↑returnedBase, ↑(U j),\n          ↑(Exists.choose _fvar.198241), ↑(U (i + 1)), ↑(nextColumns (nextColumns (nextColumns U L) L) L i)]) : Prop\nbut is expected to have type\n  ↑5 - ↑returnedBase = ?c : Prop\nP196.Research.OneEightLow111TwelveMiddleSuccessor.same_twelve_middle_low011_support (P U : Nat → Nat) (W L i base : Nat)\n  (hP : Admissible W P) (hU : Admissible L U) (hT : Admissible L (nextColumns U L))\n  (hR : Admissible L (nextColumns (nextColumns U L) L)) (hLW : L = W + 1) (hGrowP : carry P W = 1)\n  (hPU : ∀ (s : Nat), s < W + 1 → nextColumns P W s = U s) (hP0 : P 0 = 10) (hcU : carry U L = 0)\n  (hcT : carry (nextColumns U L) L = 0) (hcR : carry (nextColumns (nextColumns U L) L) L = 0)\n  (state : TwelveMiddleLow011Entry P U W L i base) : TwelveMiddleSupport P U W L i base\n'P196.Research.OneEightLow111TwelveMiddleSuccessor.same_twelve_middle_low011_support' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\nP196.Research.OneEightLow111TwelveMiddleSuccessor.same_small_low110_twelve_middle_reduction (P U : Nat → Nat)\n  (W L i : Nat) (hP : Admissible W P) (hU : Admissible L U) (hT : Admissible L (nextColumns U L))\n  (hR : Admissible L (nextColumns (nextColumns U L) L)) (hLW : L = W + 1) (hGrowP : carry P W = 1)\n  (hPU : ∀ (s : Nat), s < W + 1 → nextColumns P W s = U s) (hP0 : P 0 = 10) (hcU : carry U L = 0)\n  (hcT : carry (nextColumns U L) L = 0) (hcR : carry (nextColumns (nextColumns U L) L) L = 0)\n  (state : SmallLow110SurvivingEntry P U W L i) :\n  SmallLow110NextSupport P U W L i ∧\n    (nextColumns (nextColumns (nextColumns U L) L) L i = 12 →\n      U (i + 1) = 5 ∨ U (i + 1) = 6 →\n        ∃ returnedBase, (returnedBase = 3 ∨ returnedBase = 4) ∧ TwelveMiddleSupport P U W L (i + 1) returnedBase)\n'P196.Research.OneEightLow111TwelveMiddleSuccessor.same_small_low110_twelve_middle_reduction' depends on axioms: [propext,\n sorryAx,\n Classical.choice,\n Quot.sound]"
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
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "P196-existing-artifact-DATA238R1"})
    with AUTH.open(req, timeout=30) as response:
        raw = response.read(MAX + 1)
    require(len(raw) <= MAX, "API_SIZE")
    return json.loads(raw)

def archive_bytes(spec):
    require(time.monotonic() - START < 180, "DATA_DEADLINE")
    request = urllib.request.Request(API + "/actions/artifacts/" + str(spec["artifact_id"]) + "/zip",
        headers={"Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
                 "User-Agent": "P196-existing-artifact-DATA238R1"})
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
        redirected = urllib.request.Request(location, headers={"User-Agent": "P196-existing-artifact-DATA238R1"})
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
            ACTIVATION["status"] == "ROOT_APPROVED_EXISTING_ARTIFACT_DATA238R1" and
            ACTIVATION["scopes"] == ["238r1"] and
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
    metadata = get_api("/actions/artifacts/" + str(spec["artifact_id"]))
    require(metadata["workflow_run"]["id"] == spec["run_id"] and
            metadata["workflow_run"]["head_sha"] == spec["head"] and
            metadata["size_in_bytes"] == spec["artifact_bytes"] and
            metadata["digest"] == "sha256:" + spec["artifact_sha256"] and
            metadata["expired"] is False, "ORIGINAL_ARTIFACT_BINDING")
    archive = archive_bytes(spec)
    root = pathlib.Path(os.environ["RUNNER_TEMP"]) / ("p196-data238-repair01-" + SCOPE)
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
    native_source = members["control/HOSTED_RUNNER.py"]
    require(hashlib.sha256(native_source).hexdigest() == spec["runner_sha256"], "ORIGINAL_RUNNER_BINDING")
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
    print("P196_DATA238R1_BOUND " + json.dumps({
        "scope": SCOPE, "native_run_id": spec["run_id"], "native_head": spec["head"],
        "artifact_id": spec["artifact_id"], "original_archive": digest(archive),
        "original_receipt": digest(original), "original_runner": digest(native_source),
        "native_calls": 0, "provider_calls": 0, "git_writes": 0}, sort_keys=True), flush=True)
    helper_scope["emit_public_admitted_evidence"](evidence, targets, provider_modules)
    if "extra_public_log" in spec:
        row = spec["extra_public_log"]
        extra = members[row["path"]]
        matching = [stage for stage in report["stages"] if
                    stage.get("log", {}).get("path") == row["path"]]
        require(len(matching) == 1 and matching[0]["kind"] == "compile" and
                matching[0]["returncode"] == 1, "ORIGINAL_FAILED_LOG_STAGE")
        identity = digest(extra)
        require(all(identity[key] == matching[0]["log"][key]
                    for key in ("bytes", "sha256")) and
                identity["bytes"] == row["expected_bytes"], "ORIGINAL_FAILED_LOG_IDENTITY")
        # Raw bytes are bound above; this independent comparison is rendered hook text.
        require(row["source_log_bytes_read"] == 5510 and
                row["expected_bytes"] == row["source_log_bytes_read"] and
                0 < row["source_log_bytes_read"] <= 16 * 1024 and
                row["rendered_prefix_characters"] == len(row["known_rendered_hook_prefix"]) and
                row["rendered_prefix_characters"] == 5277,
                "ACTUAL_COMPLETE_RENDERED_HOOK_BOUNDARY")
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
        print("P196_DATA238R1_EXTRA " + json.dumps({
            "scope": SCOPE, "path": row["path"], **identity,
            "base64": base64.b64encode(extra).decode("ascii")}, sort_keys=True), flush=True)
    print("P196_DATA238R1_DONE " + json.dumps({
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
        print("P196_DATA238R1_FAILED " + json.dumps(safe, sort_keys=True), flush=True)
        raise SystemExit(1)
