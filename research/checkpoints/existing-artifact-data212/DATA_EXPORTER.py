#!/usr/bin/env python3
"""Read three fixed completed artifacts in separate jobs; no Lean or Git writes."""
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
  "206": {
    "run_id": 52475966317,
    "head": "54749afdea4099073565b499b1f3bf062859dcb2",
    "job_id": 162338663708,
    "artifact_id": 18125701757,
    "artifact_bytes": 4267396,
    "artifact_sha256": "436a3c048862315ba4fcc7bdc88318cbff14887ef99a464dd5e7be94dfd1abdb",
    "workflow_path": ".github/workflows/p196-positive-four-named-equality-accepted.yml",
    "runner_sha256": "02ac82ada6ff5cac5dea55d40c97aa628365d94b5c43c73f9f3fba1d9386d47b",
    "targets": [
      "OneEightLow111ZeroPositiveMatchedReturn",
      "OneEightLow111FourReturn"
    ],
    "conclusion": "failure",
    "extra_public_log": {
      "path": "logs/02_OneEightLow111FourReturn_compile.log",
      "bytes": 564,
      "sha256": "b1865573c69e2dba6326d954a56131f6c7c2619243aa0f71905db64803d7feae",
      "git_blob_sha1": "c16e995ef5289d2a1f7cb2450fa44d999a073b35",
      "mode": "100644"
    }
  },
  "207": {
    "run_id": 52473423821,
    "head": "366f9c93b344be0de08dde90dcf1388d94e76855",
    "job_id": 162330314125,
    "artifact_id": 18123459595,
    "artifact_bytes": 2643347,
    "artifact_sha256": "0e4aaf2e33171f530e3d0a95421057bc367629276852d6c74f98bf83d9817900",
    "workflow_path": ".github/workflows/p196-fifteen-repeat-repair207-accepted.yml",
    "runner_sha256": "a091af0124ceef3607800510fe833e6834c42fcd7b9b3e41b673fdeae00e0044",
    "targets": [
      "OneEightLow111FifteenNineRepeatLower"
    ],
    "conclusion": "success"
  },
  "208": {
    "run_id": 52475836893,
    "head": "9be014b06d2844b0184202c7912ad41a7501c76c",
    "job_id": 162338235433,
    "artifact_id": 18126370480,
    "artifact_bytes": 2780967,
    "artifact_sha256": "bba3b3e1040ee93d2260cb27942c6866a3f2374c918d3e197a8a061318074aa0",
    "workflow_path": ".github/workflows/p196-zero-nine-finite-retry208.yml",
    "runner_sha256": "1777c2dc022dde938efa768197ac5b6afa67c19719d622a64f418386a615799d",
    "targets": [
      "OneEightLow111ZeroNineFiniteRun"
    ],
    "conclusion": "success"
  }
}
HELPER_SHA256 = "bb5273209469b8e408225d4610775b7ef85ca478383b5b022bef16ab65c4b3b6"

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
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "P196-existing-artifact-DATA212"})
    with AUTH.open(req, timeout=30) as response:
        raw = response.read(MAX + 1)
    require(len(raw) <= MAX, "API_SIZE")
    return json.loads(raw)

def archive_bytes(spec):
    require(time.monotonic() - START < 180, "DATA_DEADLINE")
    request = urllib.request.Request(API + "/actions/artifacts/" + str(spec["artifact_id"]) + "/zip",
        headers={"Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
                 "User-Agent": "P196-existing-artifact-DATA212"})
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
        redirected = urllib.request.Request(location, headers={"User-Agent": "P196-existing-artifact-DATA212"})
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
            ACTIVATION["status"] == "ROOT_APPROVED_EXISTING_ARTIFACT_DATA212" and
            ACTIVATION["scopes"] == ["207", "208", "206"] and
            ACTIVATION["native_runs"] == 0 and ACTIVATION["git_writes"] == 0, "CURRENT_DATA_ACTIVATION")
    task = ACTIVATION["task"]
    require(isinstance(task.get("taskId"), str) and bool(task["taskId"].strip()) and
            isinstance(ACTIVATION.get("approved_task_id"), str) and
            bool(ACTIVATION["approved_task_id"].strip()), "NONEMPTY_CURRENT_DATA_TASK_ID")
    require(task["agentNumber"] == 516 and task["owner"] == "bowen" and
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
    root = pathlib.Path(os.environ["RUNNER_TEMP"]) / ("p196-data212-" + SCOPE)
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
    print("P196_DATA212_BOUND " + json.dumps({
        "scope": SCOPE, "native_run_id": spec["run_id"], "native_head": spec["head"],
        "artifact_id": spec["artifact_id"], "original_archive": digest(archive),
        "original_receipt": digest(original), "original_runner": digest(native_source),
        "native_calls": 0, "provider_calls": 0, "git_writes": 0}, sort_keys=True), flush=True)
    helper_scope["emit_public_admitted_evidence"](evidence, targets, provider_modules)
    if "extra_public_log" in spec:
        row = spec["extra_public_log"]
        extra = members[row["path"]]
        identity = digest(extra)
        if all(identity[key] == row[key] for key in ("bytes", "sha256", "git_blob_sha1")):
            print("P196_DATA212_EXTRA " + json.dumps({
                "scope": SCOPE, "path": row["path"], **identity,
                "base64": base64.b64encode(extra).decode("ascii")}, sort_keys=True), flush=True)
        else:
            print("P196_DATA212_EXTRA_UNAVAILABLE", flush=True)
    print("P196_DATA212_DONE " + json.dumps({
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
        print("P196_DATA212_FAILED " + json.dumps(safe, sort_keys=True), flush=True)
        raise SystemExit(1)
