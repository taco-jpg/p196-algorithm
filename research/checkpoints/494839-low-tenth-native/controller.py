#!/usr/bin/env python3
"""One isolated Std-only compile, imported-object audit, and owned Git retention."""
import ast, base64, email.utils, hashlib, json, math, os, pathlib, re, resource
import subprocess, sys, time, traceback, urllib.error, urllib.request
from pathlib import Path

REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "ci/494839-low-tenth-scalars"
WORKFLOW = ".github/workflows/ci-494839-low-tenth-scalars.yml"
GATE = "research/checkpoints/494839-low-tenth-native"
MODULE = "P196.W20ScalarT240.Terminal16LowTenthSupport"
TOOLCHAIN = "leanprover/lean4:v4.19.0"
MEMORY = 6442450944
WALL = 1200
ROOT = OUT = None
B = {}
FILES = {}
START = time.monotonic()
RATE = {"last_mutation": 0.0, "not_before": 0.0, "remaining": None, "reset": None, "waited": 0.0}
ALLOWED_HEADERS = ("Retry-After", "X-RateLimit-Limit", "X-RateLimit-Remaining",
                   "X-RateLimit-Used", "X-RateLimit-Reset", "X-RateLimit-Resource",
                   "X-GitHub-Request-Id", "X-Accepted-GitHub-Permissions", "Date")
API = "https://api.github.com/repos/" + REPOSITORY
TOKEN = OWNED_REF = PUBLISHED_COMMIT = None

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def pin(data):
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}

def encoded(value):
    return (json.dumps(value,indent=2,sort_keys=True)+"\n").encode()

def safe(name):
    need(isinstance(name,str) and name and "\\" not in name and "\x00" not in name,
         "invalid archive path")
    path=pathlib.PurePosixPath(name)
    need(not path.is_absolute() and ".." not in path.parts and str(path)==name,
         "unsafe archive path")
    return path

def retain(name,data):
    relative=safe(name)
    need(name not in FILES,"duplicate retention path")
    path=OUT.joinpath(*relative.parts)
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)
    FILES[name]=pin(data)
    return FILES[name]

def save(name, value):
    (ROOT / name).write_bytes(encoded(value))

def selected_headers(headers):
    return {key: headers[key] for key in ALLOWED_HEADERS if headers.get(key) is not None}

def observe_headers(headers):
    selected = selected_headers(headers)
    if "X-RateLimit-Remaining" in selected:
        RATE["remaining"] = int(selected["X-RateLimit-Remaining"])
    if "X-RateLimit-Reset" in selected:
        RATE["reset"] = float(selected["X-RateLimit-Reset"])
    if "Retry-After" in selected:
        value = selected["Retry-After"]
        try:
            end = time.time() + float(value)
        except ValueError:
            end = email.utils.parsedate_to_datetime(value).timestamp()
        RATE["not_before"] = max(RATE["not_before"], end)
    if RATE["remaining"] == 0 and RATE["reset"] is not None:
        RATE["not_before"] = max(RATE["not_before"], RATE["reset"] + 1)
    save("LAST_RATE_HEADERS.json", selected)
    return selected

def bounded_wait(until, reason):
    delay = max(0.0, until - time.time())
    need(RATE["waited"] + delay <= B["maximum_rate_wait_seconds"],
         "observed API backoff exceeds the fixed recovery wait allowance")
    need(time.monotonic() - START + delay + 60 < B["command_wall_limit_seconds"],
         "observed API backoff exceeds the fixed recovery wall allowance")
    if delay:
        record = {"reason": reason, "resume_after_epoch": until, "wait_seconds": delay,
                  "previous_wait_seconds": RATE["waited"]}
        save("RATE_WAIT.json", record)
        print("RECOVERY_RATE_WAIT " + json.dumps(record, sort_keys=True), flush=True)
        RATE["waited"] += delay
        while time.time() < until:
            time.sleep(min(30, max(0.0, until - time.time())))

def before_request(method):
    need(time.monotonic() - START < B["command_wall_limit_seconds"] - 30,
         "recovery command wall allowance exhausted")
    bounded_wait(RATE["not_before"], "observed Retry-After or exhausted-core reset")
    if method == "POST":
        delay = B["minimum_mutation_interval_seconds"] - (time.monotonic() - RATE["last_mutation"])
        if delay > 0:
            time.sleep(delay)
        RATE["last_mutation"] = time.monotonic()

def ensure_budget(required):
    need(isinstance(required, int) and required > 0, "invalid API request reserve")
    for attempt in range(2):
        response = api("/rate_limit", global_endpoint=True)
        core = response["resources"]["core"]
        need(required <= core["limit"], "remaining publication exceeds the actual core limit")
        remaining = int(core["remaining"])
        if RATE["remaining"] is not None:
            remaining = min(remaining, RATE["remaining"])
        receipt = {"required": required, "available": remaining, "core": core,
                   "attempt": attempt, "automatic_http_error_retry": False}
        save("RATE_PREFLIGHT.json", receipt)
        print("RECOVERY_RATE_PREFLIGHT " + json.dumps(receipt, sort_keys=True), flush=True)
        if remaining >= required:
            return
        need(attempt == 0, "core allowance remains insufficient after its observed reset")
        bounded_wait(float(core["reset"]) + 1, "insufficient publication allowance at actual core reset")
    raise RuntimeError("API allowance unavailable")

def git_blob(expected):
    response=api("/git/blobs/"+expected["git_blob"])
    need(response["encoding"]=="base64" and response["sha"]==expected["git_blob"],
         "Git blob response differs")
    data=base64.b64decode(response["content"])
    need(pin(data)==expected,"immutable Git bytes differ")
    return data

def upload_blob(data,expected):
    need(pin(data)==expected,"local bytes changed before upload")
    saved=api("/git/blobs","POST",{"content":base64.b64encode(data).decode(),"encoding":"base64"})
    need(saved["sha"]==expected["git_blob"],"created Git blob differs")
    need(git_blob(expected)==data,"created Git blob readback differs")

def subtree(tree,path):
    for segment in pathlib.PurePosixPath(path).parts:
        rows=api("/git/trees/"+tree)["tree"]
        match=[row for row in rows if row["path"]==segment]
        if not match:
            return None
        need(len(match)==1 and match[0]["type"]=="tree","retention directory is not a tree")
        tree=match[0]["sha"]
    return tree


def exclusive_json(path, value):
    with path.open("xb") as stream:
        stream.write(encoded(value))

def limited_child():
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))

def command(name, argv, cwd, seconds, env=None):
    need(re.fullmatch(r"[a-z0-9-]+", name) is not None, "invalid command label")
    folder = ROOT / "commands"
    folder.mkdir(exist_ok=True)
    stdout, stderr = folder / (name + ".stdout"), folder / (name + ".stderr")
    actual = ["/usr/bin/timeout", "--signal=TERM", "--kill-after=10s", str(seconds) + "s"] + argv
    began = time.monotonic()
    with stdout.open("xb") as out, stderr.open("xb") as err:
        result = subprocess.run(actual, cwd=cwd, env=env, stdout=out, stderr=err, preexec_fn=limited_child)
    record = {"argv": actual, "returncode": result.returncode,
              "elapsed_seconds": time.monotonic() - began,
              "virtual_memory_limit_bytes": MEMORY, "wall_limit_seconds": seconds,
              "stdout": retain("logs/" + name + ".stdout", stdout.read_bytes()),
              "stderr": retain("logs/" + name + ".stderr", stderr.read_bytes()),
              "complete_capture": True, "capture_truncated": False}
    retain("commands/" + name + ".json", encoded(record))
    return record, stdout.read_bytes(), stderr.read_bytes()

def require_success(result, label):
    need(result["returncode"] == 0, label + " failed; full capture is retained")

def load_inputs():
    global B, ROOT, OUT
    need(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "repository differs")
    need(os.environ.get("GITHUB_EVENT_NAME") == "push" and os.environ.get("GITHUB_REF_NAME") == BRANCH, "push branch differs")
    need(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "native reruns are forbidden")
    need(re.fullmatch(r"[1-9][0-9]*", os.environ.get("GITHUB_RUN_ID", "")) is not None, "run id differs")
    need(re.fullmatch(r"[0-9a-f]{40}", os.environ.get("GITHUB_SHA", "")) is not None, "commit id differs")
    need(os.environ.get("GITHUB_WORKFLOW_REF", "").split("@", 1)[0] == REPOSITORY + "/" + WORKFLOW, "workflow differs")
    repo = Path(os.environ["GITHUB_WORKSPACE"])
    need(repo.is_absolute() and repo.resolve() == Path.cwd().resolve(), "checkout root differs")
    temp = Path(os.environ["RUNNER_TEMP"])
    need(temp.is_absolute() and not temp.is_symlink() and temp.resolve() == temp
         and not temp.is_relative_to(repo.resolve()), "output must be confined RUNNER_TEMP")
    ROOT, OUT = temp / "494839-low-tenth-native", temp / "494839-low-tenth-native/retained"
    raw = (repo / GATE / "INPUTS.json").read_bytes()
    need(hashlib.sha256(raw).hexdigest() == os.environ["INPUTS_SHA256"], "INPUTS differs")
    B = json.loads(raw)
    need(B["schema"] == "p196-low-tenth-isolated-native-v1" and B["ready"] is True, "gate is inert or schema differs")
    need(B["base_commit"] == "f8478cceec55fee37a738bb62deaefa8b5946aa1", "fixed CP98 base differs")
    need(B["repository"] == REPOSITORY and B["branch"] == BRANCH and B["workflow"] == WORKFLOW
         and B["gate_root"] == GATE and B["module"] == MODULE and B["toolchain"] == TOOLCHAIN, "scope differs")
    need(B["native_memory_limit_bytes"] == MEMORY and B["native_wall_limit_seconds"] == WALL
         and B["lean_num_threads"] == 1, "native limits differ")
    need(B["maximum_rate_wait_seconds"] == 120 and B["command_wall_limit_seconds"] == 540
         and B["minimum_mutation_interval_seconds"] == 1 and B["publication_tree_batch_size"] == 100,
         "publication bounds differ")
    need(set(B["support_files"]) == {"controller.py", "subject.lean.txt", "audit.lean.txt", "SOURCE_CONTRACT.json"},
         "support file set differs")
    for name, expected in B["support_files"].items():
        path = repo / GATE / name
        need(path.is_file() and not path.is_symlink() and pin(path.read_bytes()) == expected, "support differs: " + name)
    need(Path(__file__).resolve() == (repo / GATE / "controller.py").resolve(), "controller path differs")
    return repo, raw


def preflight(repo):
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    need(head == os.environ["GITHUB_SHA"], "checkout commit differs")
    subprocess.run(["git", "merge-base", "--is-ancestor", B["base_commit"], head], cwd=repo, check=True, timeout=30)
    changed = subprocess.check_output(["git", "diff", "--name-status", B["base_commit"], head],
                                     cwd=repo, text=True, timeout=30).splitlines()
    expected = {GATE + "/" + name for name in B["support_files"]} | {GATE + "/INPUTS.json", WORKFLOW}
    actual = {}
    for line in changed:
        fields = line.split("\t")
        need(len(fields) == 2 and fields[0] == "A", "base boundary contains a modification or rename")
        actual[fields[1]] = fields[0]
    need(set(actual) == expected and len(changed) == len(expected), "isolated six-file addition boundary differs")
    toolchain_raw = (repo / "lean/lean-toolchain").read_bytes()
    need(toolchain_raw == (TOOLCHAIN + "\n").encode()
         and hashlib.sha256(toolchain_raw).hexdigest() == B["toolchain_sha256"], "pinned toolchain differs")
    contract = json.loads((repo / GATE / "SOURCE_CONTRACT.json").read_bytes())
    source = (repo / GATE / "subject.lean.txt").read_bytes()
    text = source.decode("utf-8")
    need(contract["module"] == MODULE and contract["source"] == pin(source)
         and contract["endpoint_count"] == 3 and len(contract["endpoints"]) == 3
         and contract["imports"] == ["Std"] and contract["expected_axioms"] == []
         and contract["finite_coefficient_bound"] == 19 and contract["finite_carry_bound"] == 2,
         "finite source contract differs")
    need(re.findall(r"(?m)^import ([^\n]+)$", text) == ["Std"], "only Std may be imported")
    need(re.findall(r"(?m)^theorem ([A-Za-z0-9_]+)", text)
         == [d["name"] for d in contract["endpoints"]], "endpoint declarations differ")
    need(not re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe|opaque)\b", text), "forbidden source construct")
    need(text.count(":= by decide +kernel") == 3 and text.count("#print axioms ") == 3,
         "finite kernel-proof or axiom-print count differs")
    need("set_option maxHeartbeats 2000000" in text and "set_option maxRecDepth 10000" in text, "source options differ")
    ast.parse((repo / GATE / "controller.py").read_text(), filename="controller.py")
    return contract, toolchain_raw, actual

def no_axioms(raw, contract):
    text = raw.decode("utf-8")
    events = re.findall(r"'([^']+)' (does not depend on any axioms|depends on axioms:\s*\[[\s\S]*?\])", text)
    need(len(events) == 3 and {name for name, _ in events} == {d["full_name"] for d in contract["endpoints"]},
         "three exact axiom audit records are required")
    result = {}
    for name, value in events:
        need(value == "does not depend on any axioms"
             or re.fullmatch(r"depends on axioms:\s*\[\s*\]", value) is not None,
             "the finite lemma has a nonempty axiom set")
        result[name] = []
    return result


def run_native():
    repo, inputs_raw = load_inputs()
    ROOT.mkdir(exist_ok=False)
    OUT.mkdir()
    result = {"schema": "p196-low-tenth-isolated-native-result-v1", "status": "FAILED",
              "source_commit": os.environ["GITHUB_SHA"], "run_id": int(os.environ["GITHUB_RUN_ID"]),
              "run_attempt": 1, "inputs": pin(inputs_raw), "target_compile_started": False,
              "target_compile_completed": False, "imported_audit_started": False,
              "imported_audit_completed": False, "official191_adoption": False,
              "canonical_replays": 0, "old_foundation_compilations": 0,
              "old_cache_or_ledger_accessed": False, "original_artifacts_accessed": False}
    try:
        retain("INPUTS.json", inputs_raw)
        for name in B["support_files"]:
            retain("inputs/" + name, (repo / GATE / name).read_bytes())
        retain("workflow.yml", (repo / WORKFLOW).read_bytes())
        contract, toolchain_raw, boundary = preflight(repo)
        retain("lean-toolchain.txt", toolchain_raw)
        retain("PREFLIGHT.json", encoded({"status": "PASSED", "base_commit": B["base_commit"],
               "source_commit": os.environ["GITHUB_SHA"], "exact_additions": boundary,
               "old_source_or_registry_changes": 0, "subject": contract["source"]}))
        installer = ROOT / "elan-init.sh"
        rec, _, _ = command("fetch-launcher", [
            "curl", "--fail", "--show-error", "--silent", "--location", "--retry", "3",
            "--retry-delay", "2", "--connect-timeout", "20", "--max-time", "60",
            "https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh",
            "--output", str(installer)], repo, 240)
        require_success(rec, "launcher acquisition")
        need(installer.is_file() and not installer.is_symlink() and installer.stat().st_size > 0, "launcher unavailable")
        retain("elan-init.sh", installer.read_bytes())
        rec, _, _ = command("install-launcher", ["sh", str(installer), "-y", "--default-toolchain", "none"], repo, 240)
        require_success(rec, "launcher install")
        elan = Path.home() / ".elan/bin/elan"
        need(elan.is_file(), "installed launcher unavailable")
        rec, _, _ = command("install-toolchain", [str(elan), "toolchain", "install", TOOLCHAIN], repo, 600)
        require_success(rec, "pinned toolchain install")
        env = dict(os.environ)
        env.pop("LEAN_SYSROOT", None)
        library = ROOT / "work/lib/lean"
        library.mkdir(parents=True)
        env["LEAN_PATH"], env["LEAN_NUM_THREADS"] = str(library), "1"
        prefix = [str(elan), "run", TOOLCHAIN, "lean"]
        rec, version, _ = command("lean-version", prefix + ["--version"], repo, 120, env)
        require_success(rec, "Lean version")
        need(b"version 4.19.0" in version and b"6caaee842e94" in version, "reported pinned Lean version differs")

        resolver = (
            "import hashlib,json,pathlib,shutil; "
            "p=pathlib.Path(shutil.which('lean')).resolve(); b=p.read_bytes(); "
            "print(json.dumps({'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()},sort_keys=True))")
        rec, compiler_raw, _ = command("compiler-provenance",
            [str(elan), "run", TOOLCHAIN, "python3", "-c", resolver], repo, 120, env)
        require_success(rec, "installed compiler provenance")
        compiler = json.loads(compiler_raw)
        compiler_path = Path(compiler["path"])
        need(compiler_path.name == "lean"
             and compiler_path.is_relative_to((Path.home() / ".elan/toolchains").resolve()),
             "compiler is not from the installed pinned toolchain")
        compiler_before = pin(compiler_path.read_bytes())
        need(compiler_before["bytes"] == compiler["bytes"] and compiler_before["sha256"] == compiler["sha256"],
             "installed compiler bytes differ")
        retain("COMPILER_PROVENANCE.json", encoded({
            "toolchain": TOOLCHAIN, "toolchain_file": pin(toolchain_raw),
            "installer": FILES["elan-init.sh"], "version_stdout": FILES["logs/lean-version.stdout"],
            "compiler": compiler_before, "compiler_path": str(compiler_path),
            "installed_via_retained_official_elan_launcher": True,
            "runner_os": os.environ.get("RUNNER_OS"), "runner_arch": os.environ.get("RUNNER_ARCH"),
            "runner_image_os": os.environ.get("ImageOS"), "runner_image_version": os.environ.get("ImageVersion"),
            "lean_path": str(library), "project_cache_restored": False}))

        source = ROOT / "work/src/P196/W20ScalarT240/Terminal16LowTenthSupport.lean"
        source.parent.mkdir(parents=True)
        source.write_bytes((repo / GATE / "subject.lean.txt").read_bytes())
        need(pin(source.read_bytes()) == contract["source"], "isolated source differs")
        output = library / "P196/W20ScalarT240/Terminal16LowTenthSupport.olean"
        output.parent.mkdir(parents=True)
        need(not output.exists(), "subject output already exists")
        exclusive_json(ROOT / "NATIVE_STARTED.json", {"source": contract["source"], "invocation": 1})
        result["target_compile_started"] = True
        rec, stdout, _ = command("subject-compile", prefix + ["-j1", "-o", str(output), str(source)],
                                ROOT / "work/src", WALL, env)
        result["target_compile"] = rec
        if output.is_file():
            need(not output.is_symlink() and output.stat().st_size <= 16 * 1024 * 1024, "subject object oversized")
            result["subject_object"] = retain("object/Terminal16LowTenthSupport.olean", output.read_bytes())
        require_success(rec, "subject compilation")
        need(output.is_file() and pin(source.read_bytes()) == contract["source"], "output or source identity differs")
        result["target_compile_completed"] = True
        result["compile_axioms"] = no_axioms(stdout, contract)
        audit = ROOT / "work/src/ImportedTypeAxiomAudit.lean"
        audit.write_bytes((repo / GATE / "audit.lean.txt").read_bytes())
        need(pin(audit.read_bytes()) == B["support_files"]["audit.lean.txt"], "audit copy differs")
        before = pin(output.read_bytes())
        exclusive_json(ROOT / "AUDIT_STARTED.json", {"subject_object": before, "target_recompilation": False})
        result["imported_audit_started"] = True
        rec, stdout, _ = command("imported-audit", prefix + ["-j1", str(audit)], ROOT / "work/src", WALL, env)
        result["imported_audit"] = rec
        require_success(rec, "same-object imported type/axiom audit")
        need(pin(output.read_bytes()) == before == result["subject_object"], "same-object audit changed output")
        need(pin(source.read_bytes()) == contract["source"], "source changed during audit")
        need(pin(compiler_path.read_bytes()) == compiler_before, "installed compiler changed during native checks")
        result["audit_axioms"] = no_axioms(stdout, contract)
        result["imported_audit_completed"] = True
        result["status"] = "ISOLATED_THREE_FINITE_LEMMAS_KERNEL_CHECK_PASSED"
    except Exception as error:
        result["failure_type"], result["failure"] = type(error).__name__, str(error)
        retain("failure-traceback.txt", traceback.format_exc().encode())
    result["files_before_result"] = dict(sorted(FILES.items()))
    retain("RUN_RESULT.json", encoded(result))
    save("RETAINED_FILES.json", dict(sorted(FILES.items())))
    print(json.dumps({"status": result["status"], "result": FILES["RUN_RESULT.json"]}, sort_keys=True), flush=True)
    return 0 if result["status"] == "ISOLATED_THREE_FINITE_LEMMAS_KERNEL_CHECK_PASSED" else 1


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def http_failure(error, method, path):
    body = error.read(131073)
    record = {"method": method, "repository_path": path, "http_status": error.code,
              "response_body": body[:131072].decode("utf-8", errors="replace"),
              "response_body_truncated": len(body) > 131072,
              "response_headers": selected_headers(error.headers),
              "automatic_retry": False, "further_api_requests_allowed": False,
              "context": "isolated-scalar-permanent-retention"}
    save("HTTP_ERROR.json", record)
    print("RETENTION_HTTP_ERROR " + json.dumps(record, sort_keys=True), flush=True)
    raise RuntimeError("GitHub HTTP " + str(error.code) + "; stopped with response evidence") from None

def api(path, method="GET", value=None, global_endpoint=False):
    need(method in ("GET", "POST") and path.startswith("/") and "://" not in path, "invalid API request")
    if global_endpoint:
        need(path == "/rate_limit" and method == "GET", "unapproved global endpoint")
        url = "https://api.github.com/rate_limit"
    else:
        allowed_get = (re.fullmatch(r"/git/(?:blobs|commits)/[0-9a-f]{40}", path)
                       or re.fullmatch(r"/git/trees/[0-9a-f]{40}(?:\?recursive=1)?", path)
                       or path == "/git/matching-refs/" + OWNED_REF.removeprefix("refs/")
                       or path == "/git/ref/" + OWNED_REF.removeprefix("refs/"))
        need((method == "GET" and allowed_get) or
             (method == "POST" and path in ("/git/blobs", "/git/trees", "/git/commits", "/git/refs")),
             "unapproved Git endpoint")
        if method == "POST" and path == "/git/refs":
            need(value == {"ref": OWNED_REF, "sha": PUBLISHED_COMMIT}
                 and re.fullmatch(r"refs/heads/retained/494839-low-tenth-[1-9][0-9]*", OWNED_REF),
                 "only the one new owned retention ref may be created")
        url = API + path
    before_request(method)
    request = urllib.request.Request(url, data=None if value is None else encoded(value), method=method,
        headers={"Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
                 "Content-Type": "application/json", "X-GitHub-Api-Version": "2022-11-28",
                 "User-Agent": "p196-isolated-low-tenth-retention"})
    try:
        with urllib.request.build_opener(NoRedirect).open(request, timeout=60) as reply:
            observe_headers(reply.headers)
            raw = reply.read(67108865)
            need(len(raw) <= 67108864, "Git response exceeds the fixed64MiB bound")
            return json.loads(raw)
    except urllib.error.HTTPError as error:
        http_failure(error, method, path)
    except urllib.error.URLError as error:
        save("NETWORK_ERROR.json", {"path": path, "error": str(error), "automatic_retry": False})
        raise RuntimeError("Git request failed; stopped without retry") from None


def recover_incomplete_capture():
    """Retain an interrupted controller's owned files without invoking Lean."""
    for path in sorted(OUT.rglob("*")):
        need(not path.is_symlink(), "retained path is a symlink")
        if path.is_file():
            name = path.relative_to(OUT).as_posix()
            need(path.stat().st_size <= 32 * 1024 * 1024, "retained file exceeds32MiB")
            FILES[name] = pin(path.read_bytes())
    for path in sorted((ROOT / "commands").glob("*")):
        need(path.is_file() and not path.is_symlink() and path.stat().st_size <= 32 * 1024 * 1024,
             "interrupted capture is not a bounded regular file")
        retain("interrupted-command-captures/" + path.name, path.read_bytes())
    output = ROOT / "work/lib/lean/P196/W20ScalarT240/Terminal16LowTenthSupport.olean"
    if output.is_file():
        need(not output.is_symlink() and output.stat().st_size <= 16 * 1024 * 1024, "interrupted object oversized")
        retain("interrupted-subject.olean", output.read_bytes())
    if "RUN_RESULT.json" not in FILES:
        retain("RUN_RESULT.json", encoded({
            "schema": "p196-low-tenth-isolated-native-result-v1",
            "status": "INCOMPLETE_CONTROLLER_RECORD_NO_PASS_CLAIM",
            "source_commit": os.environ["GITHUB_SHA"], "run_id": int(os.environ["GITHUB_RUN_ID"]),
            "run_attempt": 1, "target_compile_started": (ROOT / "NATIVE_STARTED.json").exists(),
            "target_compile_completed": False, "imported_audit_started": (ROOT / "AUDIT_STARTED.json").exists(),
            "imported_audit_completed": False, "official191_adoption": False,
            "controller_rerun": False, "compiler_invoked_by_recovery": False}))
    save("RETAINED_FILES.json", dict(sorted(FILES.items())))

def publish():
    global TOKEN, OWNED_REF, PUBLISHED_COMMIT
    repo, inputs_raw = load_inputs()
    need(ROOT.is_dir() and not ROOT.is_symlink() and OUT.is_dir() and not OUT.is_symlink(), "owned capture unavailable")
    exclusive_json(ROOT / "PUBLISH_STARTED.json", {"run_id": os.environ["GITHUB_RUN_ID"], "native_rerun": False})
    TOKEN = os.environ["GH_TOKEN"]
    need(bool(TOKEN), "publisher token is absent")
    OWNED_REF = "refs/heads/retained/494839-low-tenth-" + os.environ["GITHUB_RUN_ID"]
    index = ROOT / "RETAINED_FILES.json"
    if not index.exists():
        recover_incomplete_capture()
    else:
        FILES.update(json.loads(index.read_bytes()))
    actual = {}
    for path in sorted(OUT.rglob("*")):
        need(not path.is_symlink(), "retained path is a symlink")
        if path.is_file():
            need(path.stat().st_size <= 32 * 1024 * 1024, "retained file exceeds32MiB")
            actual[path.relative_to(OUT).as_posix()] = pin(path.read_bytes())
    need(actual == FILES and len(FILES) <= 80 and sum(p["bytes"] for p in FILES.values()) <= 64 * 1024 * 1024,
         "complete bounded retained file map differs")
    result = json.loads((OUT / "RUN_RESULT.json").read_bytes())
    need(result["source_commit"] == os.environ["GITHUB_SHA"] and result["run_id"] == int(os.environ["GITHUB_RUN_ID"])
         and result["run_attempt"] == 1, "native result identity differs")
    destination = GATE + "/retained/" + os.environ["GITHUB_RUN_ID"]
    manifest = {"schema": "p196-low-tenth-permanent-retention-v1",
                "status": result["status"], "source_commit": os.environ["GITHUB_SHA"],
                "run_id": int(os.environ["GITHUB_RUN_ID"]), "run_attempt": 1,
                "inputs": pin(inputs_raw), "owned_retention_ref": OWNED_REF,
                "retention_root": destination, "files": dict(sorted(FILES.items())),
                "official191_adoption": False, "old_cache_or_ledger_change": False,
                "publisher_native_invocations": 0}
    manifest_pin = retain("RETENTION.json", encoded(manifest))
    save("RETENTION_MANIFEST_READY.json", {"manifest": manifest_pin, "root": destination,
                                         "files": len(FILES), "owned_ref": OWNED_REF})
    print("RETENTION_MANIFEST_READY " + json.dumps({"manifest": manifest_pin, "ref": OWNED_REF}, sort_keys=True), flush=True)
    ensure_budget(2 * len(FILES) + 40)
    need(api("/git/matching-refs/" + OWNED_REF.removeprefix("refs/")) == [], "owned retention ref already exists")
    source_commit = api("/git/commits/" + os.environ["GITHUB_SHA"])
    source_tree = source_commit["tree"]["sha"]
    need(subtree(source_tree, destination) is None, "retention destination already exists")
    elements = []
    for name, expected in sorted(FILES.items()):
        data = OUT.joinpath(*safe(name).parts).read_bytes()
        upload_blob(data, expected)
        elements.append({"path": destination + "/" + name, "mode": "100644", "type": "blob", "sha": expected["git_blob"]})
    need(0 < len(elements) <= 100, "single bounded tree batch differs")
    tree = api("/git/trees", "POST", {"base_tree": source_tree, "tree": elements})["sha"]
    owned_tree = subtree(tree, destination)
    need(owned_tree is not None, "new retention subtree is absent")
    listing = api("/git/trees/" + owned_tree + "?recursive=1")
    need(listing.get("truncated") is False, "retention tree listing truncated")
    rows = {r["path"]: r for r in listing["tree"] if r["type"] == "blob"}
    need(set(rows) == set(FILES), "committed retention set differs")
    for name, expected in FILES.items():
        need(rows[name]["sha"] == expected["git_blob"] and rows[name]["size"] == expected["bytes"]
             and rows[name]["mode"] == "100644", "committed retained pin differs")

    created = api("/git/commits", "POST", {
        "message": "[skip ci] Retain isolated LowTenth scalar run " + os.environ["GITHUB_RUN_ID"],
        "tree": tree, "parents": [os.environ["GITHUB_SHA"]]})
    commit = created["sha"]
    need(re.fullmatch(r"[0-9a-f]{40}", commit) is not None, "created commit differs")
    checked = api("/git/commits/" + commit)
    need(checked["sha"] == commit and checked["tree"]["sha"] == tree
         and [p["sha"] for p in checked["parents"]] == [os.environ["GITHUB_SHA"]],
         "retention commit ancestry differs")
    PUBLISHED_COMMIT = commit
    publication = {"schema": "p196-low-tenth-permanent-publication-v1",
                   "status": "COMMIT_READY_REF_NOT_YET_CREATED",
                   "source_commit": os.environ["GITHUB_SHA"],
                   "run_id": int(os.environ["GITHUB_RUN_ID"]), "run_attempt": 1,
                   "commit": commit, "tree": tree, "owned_tree": owned_tree,
                   "ref": OWNED_REF, "retention_root": destination,
                   "manifest": manifest_pin, "files": len(FILES),
                   "native_status": result["status"],
                   "all_blob_bytes_read_back": True, "all_tree_pins_checked": True,
                   "native_invocations_by_publisher": 0, "official191_adoption": False}
    save("COMMIT_READY.json", publication)
    print("RETENTION_COMMIT_READY " + json.dumps(publication, sort_keys=True), flush=True)
    response = api("/git/refs", "POST", {"ref": OWNED_REF, "sha": commit})
    need(response["ref"] == OWNED_REF and response["object"]["sha"] == commit,
         "new owned retention ref response differs")
    observed = api("/git/ref/" + OWNED_REF.removeprefix("refs/"))
    need(observed["ref"] == OWNED_REF and observed["object"]["sha"] == commit,
         "new owned retention ref readback differs")
    publication["status"] = "PERMANENT_RETAINED"
    publication["ref_readback_exact"] = True
    save("PUBLICATION.json", publication)
    print("PERMANENT_RETENTION " + json.dumps(publication, sort_keys=True), flush=True)
    return 0

def finish():
    load_inputs()
    result = json.loads((OUT / "RUN_RESULT.json").read_bytes())
    publication = json.loads((ROOT / "PUBLICATION.json").read_bytes())
    need(result["status"] == "ISOLATED_THREE_FINITE_LEMMAS_KERNEL_CHECK_PASSED"
         and result["target_compile_completed"] is True and result["imported_audit_completed"] is True,
         "the original compile and imported audit did not both pass")
    need(publication["status"] == "PERMANENT_RETAINED" and publication["ref_readback_exact"] is True
         and publication["source_commit"] == os.environ["GITHUB_SHA"]
         and publication["run_id"] == int(os.environ["GITHUB_RUN_ID"]),
         "permanent same-run retention is incomplete")
    print(json.dumps({"status": result["status"], "retention_commit": publication["commit"],
                      "retention_ref": publication["ref"], "official191_adoption": False}, sort_keys=True))
    return 0

def main():
    need(len(sys.argv) == 2 and sys.argv[1] in ("run", "publish", "finish"), "expected run, publish, or finish")
    try:
        return {"run": run_native, "publish": publish, "finish": finish}[sys.argv[1]]()
    except Exception as error:
        failure = {"mode": sys.argv[1], "exception": type(error).__name__, "message": str(error),
                   "native_rerun_performed": False, "traceback": traceback.format_exc()}
        if ROOT is not None and ROOT.is_dir():
            save("CONTROLLER_" + sys.argv[1].upper() + "_FAILURE.json", failure)
        print(json.dumps(failure, sort_keys=True), file=sys.stderr, flush=True)
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
