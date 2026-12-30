#!/usr/bin/env python3
"""One separately reserved stock-Lean original; no project-provider restoration."""
import base64, hashlib, json, os, pathlib, re, resource, shutil, signal
import subprocess, sys, tarfile, time, urllib.error, urllib.request

CONFIG_PIN = {"git_blob":"2562779f881338a9ba3ab95363df752711a9bf14","bytes":3890,"sha256":"9468aac1256c25a90d9a45aed4c48434bba7de53f0bd63c09dd5292f274f0f67"}
PLAN_STATUS = "AUTHOR_DISABLED_STD3_STOCK_SOURCE_AND_AXIOM_ORIGINAL"
REPOSITORY = "taco-jpg/p196-algorithm"
RESULT_CLASS = "STOCK_LEAN_SOURCE_AND_AXIOM_VERIFICATION_ONLY"
TASK = "root494839-std3-35ab02b-original1"
HERE = pathlib.Path(__file__).resolve().parent
OUT = pathlib.Path(os.environ["RUNNER_TEMP"]) / ("p196-root494839-std3-" + os.environ["GITHUB_RUN_ID"])
SOURCE_ENTERED = False
REMOTE = {}
TOKEN = os.environ.get("GITHUB_TOKEN", "")

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def identity(data):
    return {"git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
            "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}

def checked(data, pin, label):
    actual = identity(data)
    require(all(actual[k] == v for k, v in pin.items() if k in actual), label + " identity")
    return data

def save(name, value):
    raw = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    path = OUT / name
    with path.open("xb") as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())
    return raw

def api(method, path, payload=None):
    require(TOKEN and path.startswith("/repos/" + REPOSITORY + "/git/blobs"), "Repository blob API scope")
    headers = {"Accept": "application/vnd.github+json",
               "Authorization": "Bearer " + TOKEN, "User-Agent": TASK,
               "X-GitHub-Api-Version": "2022-11-28"}
    body = None if payload is None else json.dumps(payload).encode()
    req = urllib.request.Request("https://api.github.com" + path, data=body, headers=headers, method=method)
    with urllib.request.urlopen(req, timeout=120) as response:
        return json.load(response)

def publish(name, data):
    require(len(data) <= 64 * 1024**2, "Bounded evidence blob")
    pin = identity(data)
    print("P196_STOCK_BLOB_PLAN " + json.dumps({"path": name, **pin}), flush=True)
    if pin["git_blob"] not in REMOTE:
        path = "/repos/" + REPOSITORY + "/git/blobs/" + pin["git_blob"]
        try:
            result = api("GET", path)
        except urllib.error.HTTPError as exc:
            if exc.code != 404:
                raise
            result = api("POST", "/repos/" + REPOSITORY + "/git/blobs",
                         {"content": base64.b64encode(data).decode(), "encoding": "base64"})
            require(result.get("sha") == pin["git_blob"], "Created immutable blob identity")
            result = api("GET", path)
        require(result.get("sha") == pin["git_blob"] and result.get("encoding") == "base64",
                "Remote evidence blob metadata")
        received = base64.b64decode("".join(result["content"].split()), validate=True)
        checked(received, pin, "Remote evidence readback")
        REMOTE[pin["git_blob"]] = pin
    return {"path": name, **pin}

def download_runtime(runtime):
    archive = OUT / "runtime.tar.zst"
    req = urllib.request.Request(runtime["official_url"], headers={"User-Agent": TASK})
    total, h = 0, hashlib.sha256()
    with urllib.request.urlopen(req, timeout=120) as response, archive.open("xb") as f:
        while True:
            block = response.read(1024 * 1024)
            if not block:
                break
            total += len(block)
            require(total <= runtime["archive"]["bytes"], "Runtime download bound")
            h.update(block)
            f.write(block)
        f.flush()
        os.fsync(f.fileno())
    require(total == runtime["archive"]["bytes"] and h.hexdigest() == runtime["archive"]["sha256"],
            "Exact official Lean archive")
    dest = OUT / "runtime"
    dest.mkdir()
    p = subprocess.Popen(["zstd", "-d", "-q", "-c", str(archive)], stdout=subprocess.PIPE)
    try:
        with tarfile.open(fileobj=p.stdout, mode="r|") as tf:
            tf.extractall(dest, filter="data")
    finally:
        p.stdout.close()
    require(p.wait() == 0, "Runtime decompression")
    lean = dest / "lean-4.19.0-linux/bin/lean"
    checked(lean.read_bytes(), runtime["executable"], "Official Lean executable")
    require((dest / "lean-4.19.0-linux/lib/lean/Lean.olean").is_file(), "Official Lean module")
    archive.unlink()
    return lean

def parse_axioms(text, expected):
    pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", re.S)
    rows = []
    for match in pattern.finditer(text):
        axioms = [] if match.group(2) is None else [x.strip() for x in match.group(2).split(",") if x.strip()]
        rows.append({"declaration": match.group(1), "axioms": axioms})
    require([x["declaration"] for x in rows] == expected, "Complete ordered axiom reports")
    require(all(set(x["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"} for x in rows),
            "No unapproved axiom")
    require("sorryAx" not in text, "No admitted proof")
    return rows

def main():
    global SOURCE_ENTERED
    OUT.mkdir(exist_ok=False)
    require(PLAN_STATUS == "ROOT_FROZEN_STD3_STOCK_SOURCE_AND_AXIOM_ORIGINAL",
            "Unactivated Std3 template requires the exact Root freeze")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Repository identity")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "No job reentry")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push" and os.environ.get("GITHUB_REF") == "refs/heads/main",
            "Exact activation event")
    require(sys.version_info >= (3, 12) and shutil.which("zstd"), "Required runtime tools")
    raw_config = checked((HERE / "CONFIG.json").read_bytes(), CONFIG_PIN, "Frozen config")
    cfg = json.loads(raw_config)
    require(cfg["result_class"] == RESULT_CLASS and cfg["limits"] ==
            {"timeout_seconds": 1200, "address_space_bytes": 6442450944, "jobs": 1}, "Frozen scope and limits")
    require(cfg["schema"] == "P196_ROOT494839_STD3_FROZEN_CONFIG_V1", "Exact Std3 config schema")
    target = cfg["subject"]
    intake_raw = checked((HERE / "INTAKE.json").read_bytes(), cfg["intake"], "Original one-source intake")
    intake = json.loads(intake_raw)
    require(intake["schema"] == "p196-single-original-stock-lean-intake-v1" and
            intake["target"]["source"] == target["source"] and
            intake["target"]["module"] == target["module"] and
            intake["expected_ordered_in_source_axiom_reports"] == target["audits"] and
            intake["result_scope"] == RESULT_CLASS and
            intake["project_provider_count"] == 0 and intake["project_import_edges"] == 0,
            "Exact unchanged zero-provider pilot")
    peer_raw = checked((HERE / "SOURCE_PEER_INDEX.json").read_bytes(), cfg["source_peer"], "Original source peer")
    peer = json.loads(peer_raw)
    peer_report_raw = checked((HERE / "SOURCE_PEER_REPORT.json").read_bytes(),
                              cfg["source_peer_report"], "Exact source peer report")
    peer_report = json.loads(peer_report_raw)
    require(peer["schema"] == "p196.x15-seven.distinct-peer-packet.v1" and
            peer["status"] == "PASS_SOURCE_API_NATIVE_PENDING" and
            peer["checks"]["failed"] == 0 and
            peer_report["schema"] == "p196.x15-seven.distinct-whole-source-peer.v1" and
            peer_report["status"] == "PASS_SOURCE_API_NATIVE_PENDING" and
            peer_report["open_findings"] == [] and
            peer_report["selected"]["scalar_four"] == target["source"] and
            any(x["git_blob"] == cfg["source_peer_report"]["git_blob"] for x in peer["files"]),
            "Closed distinct peer binds exact scalar")
    activation = json.loads((HERE / "ACTIVATE.json").read_bytes())
    expected_activation = {"task": TASK, "scope": RESULT_CLASS, "config": CONFIG_PIN,
                           "controller": identity(pathlib.Path(__file__).read_bytes()),
                           "source": target["source"], "automatic_retry_allowed": False}
    require(activation == expected_activation, "Exact Root activation")
    ledger_raw = checked((HERE / "CONSUMPTION683.json").read_bytes(), cfg["prior_consumption"], "Prior consumption")
    ledger = json.loads(ledger_raw)
    consumed = ledger["consumed_source_ids"]
    require(ledger["schema"] == cfg["prior_consumption_schema"] and
            len(consumed) == len(set(consumed)) == cfg["prior_consumption_count"] == 683,
            "Exact original58 plus two separate Std consumptions")
    require("4120c9b0507c991ef4415faae2899b0d029738ab" in consumed and
            "97af87b772b78410a0cd1ca659eb70d946dffd1e" in consumed,
            "Both previous stock originals remain consumed")
    require(target["source"]["git_blob"] not in consumed, "Fresh source identity")
    source = checked((HERE / "SOURCE.lean.txt").read_bytes(), target["source"], "Exact reserved source")
    imports = [w for line in source.decode().splitlines() if line.startswith("import ") for w in line[7:].split()]
    require(imports == target["imports"] == ["Lean"], "Zero project imports")
    require(target["source"]["git_blob"] == "35ab02b75ea18b46ba0f939174518c887eaa3151",
            "Only the unchanged reviewed original pilot")
    require(source.decode() == intake["target"]["complete_source"], "Intake whole source equality")
    require(target["module"] == "P196.Direct196Overflow.SelectedHighSeventhFlatScalar" and
            target["relative_source"] == "P196/Direct196Overflow/SelectedHighSeventhFlatScalar.lean",
            "Exact module and physical source path")
    require(not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b", source.decode(), re.M),
            "No proof bypass")
    require(target["audits"] == ["Direct196Overflow.SelectedHighSeventhFlatScalar.four_flat_high_seventh_scalar"],
            "Exact single public audit")
    for name, data in (("SOURCE.lean.txt", source), ("CONFIG.json", raw_config),
                       ("CONSUMPTION683.json", ledger_raw),
                       ("INTAKE.json", intake_raw),
                       ("SOURCE_PEER_INDEX.json", peer_raw),
                       ("SOURCE_PEER_REPORT.json", peer_report_raw),
                       ("ACTIVATE.json", (HERE / "ACTIVATE.json").read_bytes()),
                       ("CONTROLLER.py.txt", pathlib.Path(__file__).read_bytes())):
        with (OUT / name).open("xb") as f:
            f.write(data)
            f.flush()
            os.fsync(f.fileno())
    lean = download_runtime(cfg["runtime"])
    runtime_raw = save("RUNTIME.json", {"official_archive": cfg["runtime"]["archive"],
        "official_executable": cfg["runtime"]["executable"], "version": cfg["runtime"]["version"],
        "version_basis": "Exact authenticated official archive/executable and original version observation",
        "version_probe_invocations": 0, "project_provider_restorations": 0})
    work = OUT / "work"
    path = work / target["relative_source"]
    path.parent.mkdir(parents=True)
    path.write_bytes(source)
    empty_imports = OUT / "empty-project-imports"
    empty_imports.mkdir()
    obj = OUT / (target["module"].split(".")[-1] + ".olean")
    command = [str(lean), "-j", "1", "-o", str(obj), target["relative_source"]]
    env = dict(os.environ)
    for key in ("LEAN_PATH", "LEAN_SYSROOT", "LEAN_SRC_PATH", "GITHUB_TOKEN", "GH_TOKEN"):
        env.pop(key, None)
    env["LEAN_PATH"] = str(empty_imports)
    env["LEAN_NUM_THREADS"] = "1"
    marker = save("SOURCE_CONSUMED.json", {"status": "CONSUMED_BEFORE_PROCESS_ENTRY",
        "target": target, "command": command, "limits": cfg["limits"], "result_class": RESULT_CLASS,
        "run_id": int(os.environ["GITHUB_RUN_ID"]), "run_attempt": 1, "head": os.environ["GITHUB_SHA"],
        "automatic_retry_allowed": False, "unknown_outcome_requires_preservation": True})
    initial = [publish("SOURCE_CONSUMED.json", marker), publish("SOURCE.lean.txt", source),
               publish("CONFIG.json", raw_config), publish("RUNTIME.json", runtime_raw)]
    def constrain():
        resource.setrlimit(resource.RLIMIT_AS, (6442450944, 6442450944))
    started, timed_out = time.monotonic(), False
    SOURCE_ENTERED = True
    with (OUT / "STDOUT.txt").open("xb") as out, (OUT / "STDERR.txt").open("xb") as err:
        p = subprocess.Popen(command, cwd=work, env=env, stdout=out, stderr=err,
                             preexec_fn=constrain, start_new_session=True)
        try:
            code = p.wait(timeout=1200)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(p.pid, signal.SIGKILL)
            code = p.wait()
    stdout, stderr = (OUT / "STDOUT.txt").read_bytes(), (OUT / "STDERR.txt").read_bytes()
    receipt = {"schema": "P196_SEPARATE_STD_ORIGINAL_V1", "result_class": RESULT_CLASS,
        "module": target["module"], "source": target["source"], "command": command,
        "status": "TIMEOUT" if timed_out else "REJECTED", "exit_code": code,
        "elapsed_seconds": time.monotonic() - started, "original_invocations": 1,
        "accepted_provider_invocations": 0, "project_provider_restorations": 0,
        "limits": cfg["limits"], "stdout": identity(stdout), "stderr": identity(stderr),
        "adoptable_within_stock_scope": False, "separate_replay_or_imported_type_acceptance": False}
    if obj.is_file():
        receipt["candidate_object"] = identity(obj.read_bytes())
    if code == 0 and not timed_out and obj.is_file():
        try:
            receipt["printed_axioms"] = parse_axioms(stdout.decode("utf-8"), target["audits"])
            receipt["status"] = "PASS"
            receipt["adoptable_within_stock_scope"] = True
        except RuntimeError as exc:
            receipt["audit_error"] = str(exc)
    result_raw = save("RECEIPT.json", receipt)
    published = initial + [publish("STDOUT.txt", stdout), publish("STDERR.txt", stderr),
                           publish("RECEIPT.json", result_raw)]
    if obj.is_file():
        published.append(publish(obj.name, obj.read_bytes()))
    publication = save("PUBLICATION.json", {"schema": "P196_STD3_COMPLETE_PUBLICATION_V1",
        "run_id": int(os.environ["GITHUB_RUN_ID"]), "head": os.environ["GITHUB_SHA"],
        "receipt_status": receipt["status"], "result_class": RESULT_CLASS, "files": published,
        "original_invocations": 1, "automatic_retry_allowed": False})
    pin = publish("PUBLICATION.json", publication)
    print("P196_STOCK_PUBLICATION " + json.dumps(pin, sort_keys=True), flush=True)
    print("P196_STOCK_RESULT " + json.dumps(receipt, sort_keys=True), flush=True)
    return 0 if receipt["status"] == "PASS" else 1

if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        failure = {"status": "CONTROLLER_FAILURE", "error_type": type(exc).__name__,
                   "message": str(exc), "source_process_entry_attempted": SOURCE_ENTERED,
                   "automatic_retry_allowed": False}
        if OUT.exists() and not (OUT / "CONTROLLER_FAILURE.json").exists():
            raw = save("CONTROLLER_FAILURE.json", failure)
            print("P196_STOCK_FAILURE " + json.dumps({**failure, "evidence": identity(raw)}), flush=True)
            try:
                print("P196_STOCK_FAILURE_BLOB " + json.dumps(publish("CONTROLLER_FAILURE.json", raw)), flush=True)
            except Exception:
                print("Failure evidence remains in the original artifact; no source retry.", flush=True)
        raise
