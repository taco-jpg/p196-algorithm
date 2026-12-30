#!/usr/bin/env python3
"""Check one new Direct196Nongrowth module against exact accepted objects.

This controller never compiles or replays a P196 provider. It records each new
native attempt and preserves its emitted object even if a later gate fails.
"""
import base64
import datetime
import gzip
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import resource
import shutil
import signal
import subprocess
import sys
import time
import traceback
import urllib.error
import urllib.parse
import urllib.request

REPO = "taco-jpg/p196-algorithm"
BRANCH = "refs/heads/checkpoint/manager529-20261228"
SCHEMA = "p196-direct196-prebuilt-native-v1"
INTAKE_PATH = "research/checkpoints/manager599-direct196-native/intake.json"
LEAN_URL = "https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst"
LEAN_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_REF = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
CHECKER_URL = "https://codeload.github.com/leanprover/lean4checker/tar.gz/" + CHECKER_REF
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
NAME_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")
OUT = Path("p196-native-output").resolve()
WORK = Path(os.environ["RUNNER_TEMP"]) / ("p196-prebuilt-" + os.environ["GITHUB_RUN_ID"] + "-" + os.environ["GITHUB_RUN_ATTEMPT"])
NEW = OUT / "new"
PROVIDERS = WORK / "providers"
STAGES = OUT / "stages"
TOKEN = os.environ.get("P196_API_TOKEN", "")
RESULT = {
    "schema": SCHEMA, "status": "STARTED", "provider_native_calls": 0,
    "new_native_calls": [], "stages": [], "limitations": [
        "Only the named new module is compiled and replayed.",
        "Accepted imports are restored by exact identities, not rebuilt or replayed.",
        "This job does not claim a whole-repository or P196-conjecture proof."
    ]
}
PROVIDER_RECEIPTS = []
NATIVE_ENV = None
LEAN = None
CHECKER = None

def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()

def dump(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    temporary.replace(path)

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def read_http(url, limit, authenticated=False):
    headers = {"User-Agent": "p196-prebuilt-native", "Accept": "application/vnd.github+json"}
    if authenticated:
        require(url.startswith("https://api.github.com/"), "Token destination is not GitHub API")
        if TOKEN:
            headers["Authorization"] = "Bearer " + TOKEN
        headers["X-GitHub-Api-Version"] = "2022-11-28"
    last = None
    for attempt in range(3):
        try:
            request = urllib.request.Request(url, headers=headers)
            with urllib.request.urlopen(request, timeout=60) as response:
                data = response.read(limit + 1)
            require(len(data) <= limit, "HTTP body exceeds explicit bound")
            return data
        except (OSError, urllib.error.URLError) as exc:
            last = exc
            if attempt < 2:
                time.sleep(2 * (attempt + 1))
    raise RuntimeError("HTTP fetch failed: " + url) from last

def get_blob(identity):
    require(re.fullmatch("[0-9a-f]{40}", identity or "") is not None, "Invalid Git blob identity")
    response = json.loads(read_http("https://api.github.com/repos/" + REPO + "/git/blobs/" + identity, 64 * 1024 * 1024, True))
    require(response.get("sha") == identity and response.get("encoding") == "base64", "Blob identity or encoding mismatch")
    data = base64.b64decode(re.sub(r"\s+", "", response["content"]), validate=True)
    require(len(data) == response.get("size"), "Blob byte count mismatch")
    require(git_blob(data) == identity, "Git blob digest mismatch")
    return data

def get_pin(pin):
    require(isinstance(pin, dict), "Invalid file pin")
    require(re.fullmatch("[0-9a-f]{64}", pin.get("sha256", "")) is not None, "Missing SHA256 pin")
    raw = get_blob(pin["git_blob"])
    require(sha(raw) == pin["sha256"], "Carrier SHA256 mismatch")
    if "bytes" in pin:
        require(len(raw) == pin["bytes"], "Pinned carrier byte count mismatch")
    encoding = pin.get("encoding", "raw")
    if encoding == "raw":
        data = raw
    elif encoding == "gzip":
        require(re.fullmatch("[0-9a-f]{64}", pin.get("decoded_sha256", "")) is not None, "Missing decoded SHA256")
        import io
        with gzip.GzipFile(fileobj=io.BytesIO(raw)) as stream:
            data = stream.read(32 * 1024 * 1024 + 1)
        require(len(data) <= 32 * 1024 * 1024, "Decoded object exceeds explicit bound")
        require(sha(data) == pin["decoded_sha256"], "Decoded SHA256 mismatch")
        if "decoded_git_blob" in pin:
            require(git_blob(data) == pin["decoded_git_blob"], "Decoded Git blob identity mismatch")
        if "decoded_bytes" in pin:
            require(len(data) == pin["decoded_bytes"], "Decoded byte count mismatch")
    else:
        raise RuntimeError("Unsupported explicit carrier encoding")
    return data, {"pin": pin, "materialized_bytes": len(data), "materialized_sha256": sha(data), "materialized_git_blob": git_blob(data)}

def lean_code(text):
    """Remove nested comments and strings before inspecting command keywords."""
    out, index, depth, quoted = [], 0, 0, False
    while index < len(text):
        pair = text[index:index + 2]
        char = text[index]
        if depth:
            if pair == "/-":
                depth += 1
                index += 2
            elif pair == "-/":
                depth -= 1
                index += 2
            else:
                out.append("\n" if char == "\n" else " ")
                index += 1
        elif quoted:
            if char == "\\":
                out.extend("  ")
                index += 2
            else:
                quoted = char != '"'
                out.append("\n" if char == "\n" else " ")
                index += 1
        elif pair == "/-":
            depth = 1
            out.extend("  ")
            index += 2
        elif pair == "--":
            end = text.find("\n", index)
            if end < 0:
                out.extend(" " * (len(text) - index))
                index = len(text)
            else:
                out.extend(" " * (end - index))
                index = end
        elif char == '"':
            quoted = True
            out.append(" ")
            index += 1
        else:
            out.append(char)
            index += 1
    require(depth == 0 and not quoted, "Unterminated Lean comment or string")
    return "".join(out)

def imports(data):
    code = lean_code(data.decode("utf-8"))
    found = []
    for match in re.finditer(r"^\s*import[ \t]+([^\n]+)", code, re.M):
        for name in match.group(1).split():
            require(NAME_RE.fullmatch(name) is not None, "Unsupported import syntax")
            found.append(name)
    return found

def inspect_new_source(data, label):
    code = lean_code(data.decode("utf-8"))
    blocked = r"\b(?:sorry|sorryAx|admit|axiom|native_decide|unsafe|run_cmd|initialize|implemented_by|extern)\b|#\s*(?:eval|run)\b|debug\.skipKernelTC"
    require(re.search(blocked, code) is None, "Forbidden source command in " + label)
    return code

def module_path(name):
    require(NAME_RE.fullmatch(name) is not None, "Invalid module name")
    return Path(*name.split("."))

def save_result():
    RESULT["updated_at"] = now()
    dump(OUT / "RESULT.json", RESULT)

def run_stage(name, argv, cwd, env, cpu=180, wall=210, native=None):
    record = {"name": name, "argv": list(map(str, argv)), "cwd": str(cwd), "started_at": now(),
              "limits": {"cpu_seconds": cpu, "wall_seconds": wall, "address_space_bytes": 8 * 1024 ** 3, "stack_bytes": 64 * 1024 ** 2},
              "native_scope": native}
    dump(STAGES / (name + ".started.json"), record)
    print("STAGE_START", name, flush=True)
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    started = time.monotonic()
    timed_out = False
    def limits():
        resource.setrlimit(resource.RLIMIT_CPU, (cpu, cpu + 5))
        resource.setrlimit(resource.RLIMIT_AS, (8 * 1024 ** 3, 8 * 1024 ** 3))
        resource.setrlimit(resource.RLIMIT_STACK, (64 * 1024 ** 2, 64 * 1024 ** 2))
    with (STAGES / (name + ".log")).open("wb") as log:
        process = subprocess.Popen(list(map(str, argv)), cwd=str(cwd), env=env, stdout=log, stderr=subprocess.STDOUT, start_new_session=True, preexec_fn=limits)
        try:
            return_code = process.wait(timeout=wall)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid, signal.SIGKILL)
            return_code = process.wait()
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    record.update({"finished_at": now(), "wall_seconds": time.monotonic() - started, "return_code": return_code,
                   "enforced_wall_timeout": timed_out,
                   "user_seconds": after.ru_utime - before.ru_utime,
                   "system_seconds": after.ru_stime - before.ru_stime,
                   "children_peak_rss_so_far_kib": after.ru_maxrss,
                   "log_sha256": sha((STAGES / (name + ".log")).read_bytes())})
    if timed_out:
        record["termination"] = "WALL_TIMEOUT_ENFORCED"
    elif return_code < 0:
        record["termination"] = "SIGNAL_" + signal.Signals(-return_code).name
        if return_code == -signal.SIGKILL:
            record["termination_note"] = "SIGKILL observed; cause is not inferred."
    else:
        record["termination"] = "EXIT"
    dump(STAGES / (name + ".json"), record)
    RESULT["stages"].append(record)
    if native:
        RESULT["new_native_calls"].append({"stage": name, "kind": native})
    save_result()
    print("STAGE_RESULT", json.dumps(record, sort_keys=True), flush=True)
    if return_code:
        print((STAGES / (name + ".log")).read_text(encoding="utf-8", errors="replace")[-16000:], flush=True)
        raise RuntimeError("Stage failed: " + name)
    return record

def download_archive(url, destination, maximum):
    print("DOWNLOAD", url, flush=True)
    request = urllib.request.Request(url, headers={"User-Agent": "p196-prebuilt-native"})
    total, digest = 0, hashlib.sha256()
    with urllib.request.urlopen(request, timeout=120) as response, destination.open("wb") as output:
        while True:
            block = response.read(1024 * 1024)
            if not block:
                break
            total += len(block)
            require(total <= maximum, "Archive exceeds explicit size bound")
            output.write(block)
            digest.update(block)
    return {"url": url, "bytes": total, "sha256": digest.hexdigest()}

def identity_snapshot():
    rows = []
    for item in PROVIDER_RECEIPTS:
        for kind, suffix in [("source", ".lean"), ("object", ".olean")]:
            path = PROVIDERS / module_path(item["module"]).with_suffix(suffix)
            expected = item[kind]["materialized_sha256"]
            require(path.is_file() and sha(path.read_bytes()) == expected, "Accepted provider changed: " + str(path))
            rows.append({"module": item["module"], "kind": kind, "sha256": expected})
    return rows

def restore_intake():
    commit = os.environ["GITHUB_SHA"]
    require(re.fullmatch("[0-9a-f]{40}", commit) is not None, "Invalid workflow commit")
    url = "https://api.github.com/repos/" + REPO + "/contents/" + INTAKE_PATH + "?ref=" + commit
    meta = json.loads(read_http(url, 1024 * 1024, True))
    require(meta.get("type") == "file", "Intake is not a file")
    data = get_blob(meta["sha"])
    require(len(data) <= 256000, "Intake is too large")
    (OUT / "intake.json").write_bytes(data)
    RESULT["intake"] = {"commit": commit, "path": INTAKE_PATH, "git_blob": meta["sha"], "sha256": sha(data)}
    intake = json.loads(data)
    require(intake.get("schema") == SCHEMA, "Intake schema mismatch")
    require(isinstance(intake.get("attempt_id"), str) and re.fullmatch("[A-Za-z0-9_-]{1,80}", intake["attempt_id"]), "Invalid attempt identifier")
    RESULT["attempt_id"] = intake["attempt_id"]
    return intake

def restore_providers(intake):
    entries = intake["providers"]
    require(1 <= len(entries) <= 16, "Provider count out of scope")
    names = [entry["module"] for entry in entries]
    require(len(set(names)) == len(names), "Duplicate provider")
    graph = {}
    for entry in entries:
        name = entry["module"]
        require(name.startswith("P196."), "Provider is not in P196")
        relative = module_path(name)
        source, source_receipt = get_pin(entry["source"])
        obj, object_receipt = get_pin(entry["object"])
        graph[name] = imports(source)
        require(graph[name] == entry["imports"], "Provider import list differs from immutable source")
        for suffix, data in [(".lean", source), (".olean", obj)]:
            path = PROVIDERS / relative.with_suffix(suffix)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        saved_source = OUT / "provider-sources" / relative.with_suffix(".lean.in")
        saved_source.parent.mkdir(parents=True, exist_ok=True)
        saved_source.write_bytes(source)
        receipt = {"module": name, "imports": graph[name], "source": source_receipt, "object": object_receipt, "native_calls": 0}
        PROVIDER_RECEIPTS.append(receipt)
        dump(OUT / "providers.json", PROVIDER_RECEIPTS)
        print("RESTORED_PROVIDER", name, object_receipt["materialized_sha256"], flush=True)
    for name, dependencies in graph.items():
        for dependency in dependencies:
            require(dependency in graph or dependency.split(".")[0] in {"Init", "Std", "Lean"}, "Missing accepted import: " + dependency)
    return graph

def install_tools():
    global LEAN, CHECKER, NATIVE_ENV
    toolchain, checker_root = WORK / "toolchain", WORK / "checker"
    toolchain.mkdir()
    checker_root.mkdir()
    clean_env = dict(os.environ)
    for key in ("P196_API_TOKEN", "GITHUB_TOKEN", "GH_TOKEN", "LEAN_PATH", "LEAN_SYSROOT"):
        clean_env.pop(key, None)
    lean_archive, checker_archive = WORK / "lean.tar.zst", WORK / "checker.tar.gz"
    info = {"lean_release": download_archive(LEAN_URL, lean_archive, 700 * 1024 * 1024),
            "checker_commit": CHECKER_REF}
    dump(OUT / "toolchain.json", info)
    run_stage("00_extract_lean", ["tar", "--zstd", "-xf", lean_archive, "--strip-components=1", "-C", toolchain], WORK, clean_env, cpu=180, wall=240)
    LEAN = toolchain / "bin/lean"
    require(sha(LEAN.read_bytes()) == LEAN_SHA, "Lean executable differs from the accepted 4.19.0 binary")
    clean_env["PATH"] = str(toolchain / "bin") + os.pathsep + clean_env["PATH"]
    clean_env["LEAN_SYSROOT"] = str(toolchain)
    clean_env["LEAN_NUM_THREADS"] = "1"
    run_stage("01_lean_version", [LEAN, "--version"], WORK, clean_env, cpu=20, wall=30)
    require("version 4.19.0" in (STAGES / "01_lean_version.log").read_text(), "Lean version mismatch")
    info["lean_executable_sha256"] = sha(LEAN.read_bytes())
    info["checker_archive"] = download_archive(CHECKER_URL, checker_archive, 16 * 1024 * 1024)
    dump(OUT / "toolchain.json", info)
    run_stage("02_extract_checker", ["tar", "-xzf", checker_archive, "--strip-components=1", "-C", checker_root], WORK, clean_env, cpu=30, wall=45)
    require((checker_root / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.19.0", "Official checker toolchain mismatch")
    run_stage("03_build_official_checker", [toolchain / "bin/lake", "build", "Lean4Checker", "lean4checker"], checker_root, clean_env, cpu=600, wall=660)
    CHECKER = checker_root / ".lake/build/bin/lean4checker"
    require(CHECKER.is_file(), "Checker build emitted no executable")
    info["checker_executable_sha256"] = sha(CHECKER.read_bytes())
    info["checker_lakefile_sha256"] = sha((checker_root / "lakefile.toml").read_bytes())
    info["native_path"] = str(NEW) + os.pathsep + str(PROVIDERS)
    dump(OUT / "toolchain.json", info)
    NATIVE_ENV = dict(clean_env)
    NATIVE_ENV["LEAN_PATH"] = info["native_path"]

def run_new(intake, graph):
    target = intake["target"]
    name = target["module"]
    require(name.startswith("P196.Direct196Nongrowth.") and NAME_RE.fullmatch(name), "New target is outside the assigned module namespace")
    require(name not in graph, "Target would overwrite an accepted provider")
    source, source_receipt = get_pin(target["source"])
    audit, audit_receipt = get_pin(target["audit"])
    source_code = inspect_new_source(source, "new module")
    audit_code = inspect_new_source(audit, "literal audit")
    target_imports = imports(source)
    require(target_imports == target["imports"], "Target import list mismatch")
    require(imports(audit) == [name], "Audit must import exactly the new module")
    reached = set()
    def visit(dependency):
        if dependency in reached:
            return
        if dependency.split(".")[0] in {"Init", "Std", "Lean"}:
            return
        require(dependency in graph, "Target requests an unaccepted import")
        reached.add(dependency)
        for parent in graph[dependency]:
            visit(parent)
    for dependency in target_imports:
        visit(dependency)
    require(reached == set(graph), "Provider manifest contains missing or unused modules")
    declarations = target["declarations"]
    require(1 <= len(declarations) <= 16 and len(set(declarations)) == len(declarations), "Invalid public declaration set")
    require(all(NAME_RE.fullmatch(decl) and decl.startswith(name + ".") for decl in declarations), "Public declaration outside the target namespace")
    prints = re.findall(r"^\s*#print[ \t]+axioms[ \t]+([A-Za-z_][A-Za-z0-9_.]*)[ \t]*$", audit_code, re.M)
    require(prints == declarations, "Axiom audit declarations do not exactly match the manifest")
    require(len(re.findall(r"^\s*example\b", audit_code, re.M)) >= len(declarations), "Missing literal contract examples")
    relative = module_path(name).with_suffix(".lean")
    source_path, object_path = NEW / relative, NEW / relative.with_suffix(".olean")
    source_path.parent.mkdir(parents=True, exist_ok=True)
    require(not object_path.exists(), "New target object already exists before compilation")
    source_path.write_bytes(source)
    audit_path = NEW / "ImportedContractAudit.lean"
    audit_path.write_bytes(audit)
    RESULT["target"] = {"module": name, "imports": target_imports, "source": source_receipt, "audit": audit_receipt, "declarations": declarations}
    RESULT["provider_identity_before"] = identity_snapshot()
    save_result()
    try:
        RESULT["status"] = "COMPILING_NEW_MODULE"
        run_stage("10_compile_new", [LEAN, "-j1", "-s65536", "-o", relative.with_suffix(".olean"), relative], NEW, NATIVE_ENV, native="compile")
    finally:
        if object_path.exists():
            data = object_path.read_bytes()
            RESULT["emitted_object"] = {"path": str(object_path.relative_to(OUT)), "bytes": len(data), "sha256": sha(data), "git_blob": git_blob(data)}
        RESULT["provider_identity_after_compile"] = identity_snapshot()
        save_result()
    require(object_path.is_file(), "Successful compile emitted no target object")
    object_sha = RESULT["emitted_object"]["sha256"]
    RESULT["status"] = "REPLAYING_SAME_NEW_OBJECT"
    run_stage("11_replay_same_object", [CHECKER, name], NEW, NATIVE_ENV, native="official_checker_replay")
    require(sha(object_path.read_bytes()) == object_sha, "Target object changed during replay")
    RESULT["provider_identity_after_replay"] = identity_snapshot()
    RESULT["status"] = "AUDITING_LITERAL_PUBLIC_CONTRACTS"
    run_stage("12_literal_imported_audit", [LEAN, "-j1", "-s65536", audit_path.name], NEW, NATIVE_ENV, native="literal_imported_audit")
    text = (STAGES / "12_literal_imported_audit.log").read_text(encoding="utf-8")
    pattern = r"'([A-Za-z0-9_.]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    rows = re.findall(pattern, text)
    require([decl for decl, _ in rows] == declarations, "Missing, duplicate, or unexpected axiom audit result")
    axioms = {decl: sorted({item.strip() for item in values.split(",") if item.strip()}) for decl, values in rows}
    require(all(set(values) <= ALLOWED_AXIOMS for values in axioms.values()), "Unapproved axiom dependency")
    require(sha(object_path.read_bytes()) == object_sha, "Target object changed during imported audit")
    require(sha(source_path.read_bytes()) == source_receipt["materialized_sha256"], "Target source changed")
    require(sha(audit_path.read_bytes()) == audit_receipt["materialized_sha256"], "Audit source changed")
    RESULT["provider_identity_after_audit"] = identity_snapshot()
    RESULT["axioms"] = axioms
    RESULT["status"] = "NEW_MODULE_COMPILE_REPLAY_LITERAL_AUDIT_PASS"

def main():
    OUT.mkdir(parents=True, exist_ok=True)
    STAGES.mkdir(exist_ok=True)
    NEW.mkdir(exist_ok=True)
    require(os.environ.get("GITHUB_REPOSITORY") == REPO, "Wrong repository")
    require(os.environ.get("GITHUB_REF") == BRANCH, "Wrong branch")
    require(os.environ.get("GITHUB_EVENT_NAME") in {"push", "workflow_dispatch"}, "Unexpected trigger")
    require(not WORK.exists(), "Work directory is not fresh")
    WORK.mkdir(parents=True)
    PROVIDERS.mkdir()
    RESULT["started_at"] = now()
    RESULT["environment"] = {key: os.environ.get(key) for key in ["GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_REF", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_EVENT_NAME", "RUNNER_OS", "RUNNER_ARCH", "ImageOS", "ImageVersion"]}
    RESULT["platform"] = {"python": sys.version, "machine": platform.machine(), "platform": platform.platform()}
    save_result()
    intake = restore_intake()
    graph = restore_providers(intake)
    install_tools()
    run_new(intake, graph)

def create_immutable_blob(data):
    """Publish bytes only. No tree, commit, branch, or ref endpoint is used."""
    require(bool(TOKEN), "A genuine runner token is required for blob publication")
    expected = git_blob(data)
    payload = json.dumps({"content": base64.b64encode(data).decode("ascii"), "encoding": "base64"}).encode("utf-8")
    request = urllib.request.Request(
        "https://api.github.com/repos/" + REPO + "/git/blobs",
        data=payload, method="POST",
        headers={"User-Agent": "p196-prebuilt-native", "Accept": "application/vnd.github+json",
                 "Authorization": "Bearer " + TOKEN, "Content-Type": "application/json",
                 "X-GitHub-Api-Version": "2022-11-28"})
    try:
        with urllib.request.urlopen(request, timeout=60) as response:
            result = json.loads(response.read(1024 * 1024))
        require(result.get("sha") == expected, "Published blob identity mismatch")
    except (OSError, urllib.error.URLError):
        # A timed-out content-addressed POST may have succeeded. Inspect the
        # exact expected immutable object instead of repeating the write.
        require(get_blob(expected) == data, "No exact blob found after uncertain POST")
    require(get_blob(expected) == data, "Published blob readback differs")
    return expected

def publish_outputs():
    require(os.environ.get("GITHUB_REPOSITORY") == REPO and os.environ.get("GITHUB_REF") == BRANCH, "Blob publication is outside the assigned branch context")
    manifest = {"schema": "p196-native-immutable-output-manifest-v1",
                "repository": REPO, "workflow_commit": os.environ.get("GITHUB_SHA"),
                "run_id": os.environ.get("GITHUB_RUN_ID"),
                "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
                "native_status": RESULT["status"], "attempt_id": RESULT.get("attempt_id"),
                "accepted_provider_uploads": 0, "ref_mutations": 0,
                "files": []}
    target = RESULT.get("target", {})
    known_inputs = {}
    if target:
        known_inputs["new/" + str(module_path(target["module"]).with_suffix(".lean"))] = target["source"]["materialized_git_blob"]
        known_inputs["new/ImportedContractAudit.lean"] = target["audit"]["materialized_git_blob"]
    selected = []
    for path in sorted(OUT.rglob("*")):
        if not path.is_file():
            continue
        relative = str(path.relative_to(OUT))
        if relative.startswith("stages/") and path.suffix in {".json", ".log"}:
            selected.append(path)
        elif relative in {"RESULT.json", "intake.json", "providers.json", "toolchain.json", "bootstrap.json", "controller-error.log"}:
            selected.append(path)
        elif relative.startswith("new/") and (path.suffix == ".lean" or path.name.endswith(".olean.gz")):
            selected.append(path)
    for path in selected:
        data = path.read_bytes()
        relative = str(path.relative_to(OUT))
        if relative in known_inputs:
            identity = known_inputs[relative]
            require(git_blob(data) == identity and get_blob(identity) == data, "Existing input blob readback differs")
            custody = "existing_exact_input_blob"
        else:
            identity = create_immutable_blob(data)
            custody = "created_and_read_back_exactly"
        row = {"path": relative, "git_blob": identity, "bytes": len(data), "sha256": sha(data), "custody": custody}
        manifest["files"].append(row)
        dump(OUT / "REMOTE_BLOBS.partial.json", manifest)
        print("REMOTE_BLOB", json.dumps(row, sort_keys=True), flush=True)
    manifest_data = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode("utf-8")
    manifest_identity = create_immutable_blob(manifest_data)
    (OUT / "REMOTE_BLOBS.json").write_bytes(manifest_data)
    receipt = {"status": "EXACT_READBACK_COMPLETE", "manifest_git_blob": manifest_identity,
               "manifest_sha256": sha(manifest_data), "file_count": len(manifest["files"]),
               "accepted_provider_uploads": 0, "ref_mutations": 0}
    dump(OUT / "REMOTE_PUBLICATION.json", receipt)
    print("REMOTE_MANIFEST", json.dumps(receipt, sort_keys=True), flush=True)


try:
    main()
except BaseException as exc:
    RESULT["failed_during_status"] = RESULT.get("status")
    RESULT["status"] = "FAILED"
    RESULT["error_type"] = type(exc).__name__
    RESULT["error"] = str(exc)
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "controller-error.log").write_text(traceback.format_exc(), encoding="utf-8")
    print(traceback.format_exc(), flush=True)
finally:
    save_result()
    for path in (sorted(NEW.rglob("*.olean")) if NEW.exists() else []):
        data = path.read_bytes()
        compressed = gzip.compress(data, mtime=0)
        path.with_suffix(".olean.gz").write_bytes(compressed)
        RESULT["emitted_object_gzip"] = {"path": str(path.with_suffix(".olean.gz").relative_to(OUT)), "bytes": len(compressed), "sha256": sha(compressed), "git_blob": git_blob(compressed)}
    save_result()
    try:
        publish_outputs()
    except BaseException as publication_error:
        dump(OUT / "REMOTE_PUBLICATION.json", {"status": "INCOMPLETE_ARTIFACT_FALLBACK",
             "error_type": type(publication_error).__name__, "error": str(publication_error),
             "partial_receipt": "REMOTE_BLOBS.partial.json"})
        (OUT / "remote-publication-error.log").write_text(traceback.format_exc(), encoding="utf-8")
        print("REMOTE_PUBLICATION_INCOMPLETE", str(publication_error), flush=True)
    files = []
    for path in sorted(OUT.rglob("*")):
        if path.is_file() and path.name != "SHA256SUMS.json":
            data = path.read_bytes()
            files.append({"path": str(path.relative_to(OUT)), "bytes": len(data), "sha256": sha(data)})
    dump(OUT / "SHA256SUMS.json", files)
    print("FINAL_STATUS", RESULT["status"], flush=True)
sys.exit(0 if RESULT["status"] == "NEW_MODULE_COMPILE_REPLAY_LITERAL_AUDIT_PASS" else 1)
