#!/usr/bin/env python3
"""One separately reserved stock-Lean original; no project-provider restoration."""
import base64, hashlib, json, os, pathlib, re, resource, shutil, signal
import subprocess, sys, tarfile, time, urllib.error, urllib.request

CONFIG_PIN = {"git_blob":"e60c1be00e6b5869217b18655ee35aac5694e404","bytes":6639,"sha256":"0066985f3381dbb4555ba9ee2e017a19d73b1902cb2c11acab776376a6ced219"}
PLAN_STATUS = "UNACTIVATED_STD4_STOCK_SOURCE_AND_AXIOM_ORIGINAL"
REPOSITORY = "taco-jpg/p196-algorithm"
RESULT_CLASS = "STOCK_LEAN_SOURCE_AND_AXIOM_VERIFICATION_ONLY"
TASK = "root494839-std4-ca6c3b8-original1"
HERE = pathlib.Path(__file__).resolve().parent
OUT = pathlib.Path(os.environ["RUNNER_TEMP"]) / ("p196-root494839-std4-" + os.environ["GITHUB_RUN_ID"])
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
    require(PLAN_STATUS == "ROOT_FROZEN_STD4_STOCK_SOURCE_AND_AXIOM_ORIGINAL",
            "Unactivated Std4 template requires the exact Root freeze")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Repository identity")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "No job reentry")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push" and os.environ.get("GITHUB_REF") == "refs/heads/main",
            "Exact activation event")
    require(sys.version_info >= (3, 12) and shutil.which("zstd"), "Required runtime tools")
    raw_config = checked((HERE / "CONFIG.json").read_bytes(), CONFIG_PIN, "Frozen config")
    cfg = json.loads(raw_config)
    require(cfg["result_class"] == RESULT_CLASS and cfg["limits"] ==
            {"timeout_seconds": 1200, "address_space_bytes": 6442450944, "jobs": 1}, "Frozen scope and limits")
    require(cfg["schema"] == "P196_ROOT494839_STD4_FROZEN_CONFIG_V1", "Exact Std4 config schema")
    target = cfg["subject"]
    intake_raw = checked((HERE / "INTAKE.json").read_bytes(), cfg["intake"], "Original one-source intake")
    intake = json.loads(intake_raw)
    require(intake["schema"] == "p196-single-original-stock-lean-intake-v1" and
            intake["target"]["source"] == target["source"] and
            intake["target"]["module"] == target["module"] and
            intake["expected_ordered_in_source_axiom_reports"] == target["audits"] and
            intake["result_scope"] == RESULT_CLASS and
            intake["project_provider_count"] == 0 and intake["project_import_edges"] == 0,
            "Exact fresh measured zero-provider repair")
    peer_raw = checked((HERE / "SOURCE_PEER_INDEX.json").read_bytes(), cfg["source_peer"], "Original source peer")
    peer = json.loads(peer_raw)
    peer_report_raw = checked((HERE / "SOURCE_PEER_REPORT.json").read_bytes(),
                              cfg["source_peer_report"], "Exact source peer report")
    peer_report = json.loads(peer_report_raw)
    require(peer["schema"] == "P196_STD4_ROOT_SOURCE_PEER_INDEX_V1" and
            peer["status"] == "CLOSED_SOURCE_REVIEW_COMPILATION_PENDING" and
            peer["checks"] == 6 and peer["findings"] == 0 and
            peer["source"] == target["source"] and
            peer["original_source"] == cfg["original_source"] and
            peer["report"] == cfg["source_peer_report"] and
            peer_report["schema"] == "P196_STD4_MEASURED_CONTEXT_REPAIR_ROOT_REVIEW_V1" and
            peer_report["status"] == "CLOSED_SOURCE_REVIEW_COMPILATION_PENDING" and
            len(peer_report["checks"]) == 6 and all(x["ok"] is True for x in peer_report["checks"]) and
            peer_report["findings"] == [] and
            peer_report["source"] == target["source"] and
            peer_report["original_source"] == cfg["original_source"] and
            peer_report["author_packet"] == cfg["source_author_packet"]["git_blob"] and
            peer_report["complete_source_and_failure_api"] == cfg["source_api"]["git_blob"] and
            peer_report["measured_original_record"] == cfg["original_record"]["git_blob"] and
            peer_report["failure_receipt"] == cfg["original_receipt"] and
            peer_report["source_header_exact"] is True and
            peer_report["imports_options_audit_exact"] is True and
            peer_report["source_invocations"] == peer["source_invocations"] == 0,
            "Closed repair peer binds the fresh source and measured original")
    reservation_raw = checked((HERE / "RESERVATION.json").read_bytes(), cfg["reservation"], "Stock4 reservation")
    reservation = json.loads(reservation_raw)
    require(reservation["schema"] == "P196_ROOT494839_STD4_MEASURED_REPAIR_RESERVATION_V1" and
            reservation["status"] == "RESERVED_MEASURED_REPAIR_UNINVOKED" and
            reservation["owner"] == "ROOT494839" and reservation["task"] == TASK and
            reservation["subject"] == target and reservation["intake"] == cfg["intake"] and
            reservation["source_peer"] == cfg["source_peer"] and
            reservation["source_peer_report"] == cfg["source_peer_report"] and
            reservation["current_consumption"] == cfg["prior_consumption"] and
            reservation["parallel_native59_selection"] == cfg["parallel_native59_selection"] and
            reservation["original_record"] == cfg["original_record"] and
            reservation["original_source"] == cfg["original_source"] and
            reservation["current_consumption_count"] == 684 and
            reservation["parallel_source_count"] == 74 and
            reservation["source_invocations"] == reservation["project_providers"] == 0 and
            reservation["automatic_retry_allowed"] is False and
            reservation["original_source_reentry_allowed"] is False and reservation["activation"] is False,
            "Exact single fresh measured reservation")
    original_record_raw = checked((HERE / "ORIGINAL_STD3_RECORD.json").read_bytes(),
                                  cfg["original_record"], "Measured Stock3 record")
    original_receipt_raw = checked((HERE / "ORIGINAL_STD3_RECEIPT.json").read_bytes(),
                                   cfg["original_receipt"], "Measured Stock3 receipt")
    original_stderr = checked((HERE / "ORIGINAL_STD3_STDERR.txt").read_bytes(),
                             cfg["original_stderr"], "Measured Stock3 stderr")
    original_marker_raw = checked((HERE / "ORIGINAL_STD3_SOURCE_CONSUMED.json").read_bytes(),
                                  cfg["original_consumed_marker"], "Original consumed marker")
    original_record = json.loads(original_record_raw)
    original_receipt = json.loads(original_receipt_raw)
    original_marker = json.loads(original_marker_raw)
    require(original_record["schema"] == "P196_ROOT494839_STD3_COMPLETE_REJECTED_ORIGINAL_V1" and
            original_record["status"] == "REJECTED_MEASURED_OUT_OF_MEMORY" and
            original_record["source"] == cfg["original_source"] and
            original_record["controller"] == cfg["basis_controller"] and
            original_record["config"] == cfg["original_config"] and
            original_record["receipt"] == cfg["original_receipt"] and
            original_record["stderr"] == cfg["original_stderr"] and
            original_record["consumed_marker"] == cfg["original_consumed_marker"] and
            original_record["run_id"] == cfg["basis_original_run"] == 52824654124 and
            original_record["job_id"] == cfg["basis_original_job"] == 163518835312 and
            original_record["head"] == "649d8ec198213078f2171a38711dd637cfc28ebe" and
            original_record["run_attempt"] == 1 and original_record["accepted"] is False and
            original_record["object"] is None and original_record["ordered_axiom_reports"] == [] and
            original_record["source_reentry_allowed"] is False,
            "Exact rejected consumed Stock3 original")
    require(original_receipt["schema"] == "P196_SEPARATE_STD_ORIGINAL_V1" and
            original_receipt["status"] == "REJECTED" and original_receipt["exit_code"] == 1 and
            original_receipt["source"] == cfg["original_source"] and
            original_receipt["module"] == target["module"] and
            original_receipt["result_class"] == RESULT_CLASS and
            original_receipt["limits"] == cfg["limits"] and
            original_receipt["original_invocations"] == 1 and
            original_receipt["accepted_provider_invocations"] == 0 and
            original_receipt["project_provider_restorations"] == 0 and
            original_receipt["adoptable_within_stock_scope"] is False and
            original_receipt["separate_replay_or_imported_type_acceptance"] is False and
            original_receipt["stderr"] == cfg["original_stderr"] and
            original_receipt["stdout"] == original_record["stdout"] and
            "candidate_object" not in original_receipt and
            original_stderr == b"INTERNAL PANIC: out of memory\n",
            "Measured OOM under unchanged limits has no accepted object")
    require(original_marker["status"] == "CONSUMED_BEFORE_PROCESS_ENTRY" and
            original_marker["target"]["source"] == cfg["original_source"] and
            original_marker["target"]["module"] == target["module"] and
            original_marker["run_id"] == original_record["run_id"] and
            original_marker["head"] == original_record["head"] and
            original_marker["run_attempt"] == 1 and
            original_marker["command"] == original_receipt["command"] and
            original_marker["limits"] == cfg["limits"] and
            original_marker["automatic_retry_allowed"] is False,
            "Original marker and terminal receipt bind the same consumed process")
    activation = json.loads((HERE / "ACTIVATE.json").read_bytes())
    expected_activation = {"task": TASK, "scope": RESULT_CLASS, "config": CONFIG_PIN,
                           "controller": identity(pathlib.Path(__file__).read_bytes()),
                           "source": target["source"], "automatic_retry_allowed": False}
    require(activation == expected_activation, "Exact Root activation")
    ledger_raw = checked((HERE / "CONSUMPTION684.json").read_bytes(), cfg["prior_consumption"], "Prior consumption")
    ledger = json.loads(ledger_raw)
    consumed = ledger["consumed_source_ids"]
    require(ledger["schema"] == cfg["prior_consumption_schema"] and
            len(consumed) == len(set(consumed)) == cfg["prior_consumption_count"] == ledger["count"] == 684,
            "Exact original58 plus three separate Std consumptions")
    prior_ledger_raw = checked((HERE / "CONSUMPTION683.json").read_bytes(),
                               cfg["preserved_parallel_consumption"], "Unchanged Native59 consumption snapshot")
    prior_ledger = json.loads(prior_ledger_raw)
    prior_ids = prior_ledger["consumed_source_ids"]
    require(prior_ledger["schema"] == ledger["schema"] and
            len(prior_ids) == len(set(prior_ids)) == cfg["preserved_parallel_consumption_count"] == 683 and
            consumed == prior_ids + [cfg["original_source"]["git_blob"]] and
            ledger["basis_previous_ledger"] == cfg["preserved_parallel_consumption"] and
            ledger["std3"] == cfg["original_record"],
            "Exact ordered one-source Stock3 append preserves the Native59 baseline")
    require("4120c9b0507c991ef4415faae2899b0d029738ab" in consumed and
            "97af87b772b78410a0cd1ca659eb70d946dffd1e" in consumed and
            "35ab02b75ea18b46ba0f939174518c887eaa3151" in consumed,
            "All three previous stock originals remain consumed")
    require(target["source"]["git_blob"] not in consumed, "Fresh source identity")
    parallel_raw = checked((HERE / "NATIVE59_SELECTION.json").read_bytes(),
                           cfg["parallel_native59_selection"], "Exact parallel source selection")
    parallel = json.loads(parallel_raw)
    parallel_ids = [row["source"]["git_blob"] for row in parallel["subjects"]]
    require(parallel["schema"] == "P196_NATIVE59_EXACT_SOURCE_SELECTION_V1" and
            len(parallel_ids) == len(set(parallel_ids)) == cfg["parallel_native59_source_count"] == 74 and
            parallel["cumulative_consumption"] == cfg["preserved_parallel_consumption"] and
            target["source"]["git_blob"] not in parallel_ids and
            cfg["original_source"]["git_blob"] not in parallel_ids,
            "Separate fresh Stock4 source is excluded from the unchanged Native59 cohort")
    source = checked((HERE / "SOURCE.lean.txt").read_bytes(), target["source"], "Exact reserved source")
    imports = [w for line in source.decode().splitlines() if line.startswith("import ") for w in line[7:].split()]
    require(imports == target["imports"] == ["Lean"], "Zero project imports")
    require(target["source"]["git_blob"] == "ca6c3b8753b26d0509ce14e23103ba21fa4f18c2",
            "Only the fresh reviewed measured Stock4 repair")
    require(source.decode() == intake["target"]["complete_source"], "Intake whole source equality")
    original_source = checked((HERE / "ORIGINAL_STD3_SOURCE.lean.txt").read_bytes(),
                              cfg["original_source"], "Consumed original source custody")
    source_inverse_raw = checked((HERE / "SOURCE_REPAIR_INVERSE.json").read_bytes(),
                                 cfg["source_inverse"], "Exact source repair inverse")
    source_inverse = json.loads(source_inverse_raw)
    require(source_inverse["schema"] == "P196_STOCK3_MEASURED_CONTEXT_REPAIR_EXACT_INVERSE_V1" and
            source_inverse["original"] == cfg["original_source"] and
            source_inverse["current"] == target["source"] and
            source_inverse["module"] == target["module"] and
            source_inverse["operation_count"] == len(source_inverse["operations"]) == 1 and
            source_inverse["whole_original_source"] == original_source.decode("utf-8") and
            source_inverse["whole_current_source"] == source.decode("utf-8") and
            source_inverse["forward_exact"] is True and source_inverse["reverse_exact"] is True,
            "Exact reviewed proof-body replacement retains original and successor bytes")
    operation = source_inverse["operations"][0]
    pos, before, after = operation["offset_chars"], operation["before"], operation["after"]
    original_text, current_text = original_source.decode("utf-8"), source.decode("utf-8")
    require(original_text[pos:pos + len(before)] == before and
            original_text[:pos] + after + original_text[pos + len(before):] == current_text and
            current_text[pos:pos + len(after)] == after and
            current_text[:pos] + before + current_text[pos + len(after):] == original_text,
            "Whole source forward and inverse equality")
    require(target["module"] == "P196.Direct196Overflow.SelectedHighSeventhFlatScalar" and
            target["relative_source"] == "P196/Direct196Overflow/SelectedHighSeventhFlatScalar.lean",
            "Exact module and physical source path")
    require(not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b", source.decode(), re.M),
            "No proof bypass")
    require(target["audits"] == ["Direct196Overflow.SelectedHighSeventhFlatScalar.four_flat_high_seventh_scalar"],
            "Exact single public audit")
    for name, data in (("SOURCE.lean.txt", source), ("CONFIG.json", raw_config),
                       ("CONSUMPTION684.json", ledger_raw),
                       ("CONSUMPTION683.json", prior_ledger_raw),
                       ("NATIVE59_SELECTION.json", parallel_raw),
                       ("RESERVATION.json", reservation_raw),
                       ("ORIGINAL_STD3_RECORD.json", original_record_raw),
                       ("ORIGINAL_STD3_RECEIPT.json", original_receipt_raw),
                       ("ORIGINAL_STD3_STDERR.txt", original_stderr),
                       ("ORIGINAL_STD3_SOURCE_CONSUMED.json", original_marker_raw),
                       ("ORIGINAL_STD3_SOURCE.lean.txt", original_source),
                       ("SOURCE_REPAIR_INVERSE.json", source_inverse_raw),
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
    publication = save("PUBLICATION.json", {"schema": "P196_STD4_COMPLETE_PUBLICATION_V1",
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
