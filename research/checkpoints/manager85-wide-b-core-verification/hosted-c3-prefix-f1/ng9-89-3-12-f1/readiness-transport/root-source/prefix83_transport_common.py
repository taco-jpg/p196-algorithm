#!/usr/bin/env python3
"""Exact inherited hosted DATA/HTTP helpers for the disabled prefix83 transport."""
import sys
sys.dont_write_bytecode = True
import argparse, base64, copy, hashlib, importlib.util, json, os, re, stat, time
from pathlib import Path
from urllib import request, error, parse
REPOSITORY = "taco-jpg/p196-algorithm"
# The unchanged DATA runner permits only this existing isolated push route.
G1_BRANCH = "research/manager85-isolated-data-recovery"
PUBLIC_PREFIX = 'research/checkpoints/manager85-wide-b-core-verification/hosted-c3-prefix-f1/ng9-89-3-12-f1/'
GRANT_PREFIX = PUBLIC_PREFIX + "grants/"
COORDINATION_PREFIX = PUBLIC_PREFIX + "coordination/"
READINESS_PREFIX = PUBLIC_PREFIX + "readiness/"
DATA_RUNNER_SHA = "cc805233207d2fd77432d024b20ca0ecd598b93defd60e809a258f2425d915ed"
ORIGINAL95_ROWS_SHA = "7abf2c4d34eb0affa41367fdec7b655683ec34c60e741443ae2f8063f07e85c4"
MAX_JSON, WAIT_SECONDS, CENSUS_SECONDS = 16 * 1024 * 1024, 90, 120
COORDINATION_WAIT_SECONDS, MAX_PUBLIC_INPUT = 90, 512 * 1024
OWNED_STATE = None
NETWORK_ENABLED = False

def need(ok, message):
    if not ok:
        raise ValueError(message)

def canonical(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def read_file(path, expected=None, maximum=MAX_JSON):
    path = Path(path)
    need(path.is_absolute() and path.resolve() == path, "Absolute no-link input required")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as stream:
        info = os.fstat(stream.fileno())
        need(stat.S_ISREG(info.st_mode) and info.st_size <= maximum, "Input size/type")
        raw = stream.read(maximum + 1)
        need(len(raw) == info.st_size and (expected is None or digest(raw) == expected),
             "Input byte identity")
        return raw

def write_new(root, name, raw):
    need(re.fullmatch(r"[A-Za-z0-9_.-]+", name) is not None, "Fixed evidence basename")
    fd = os.open(root / name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    try:
        view = memoryview(raw)
        while view:
            count = os.write(fd, view[:1048576])
            need(count > 0, "Evidence write failed")
            view = view[count:]
        os.fsync(fd)
    finally:
        os.close(fd)
    return {"path": str(root / name), "bytes": len(raw), "sha256": digest(raw)}

def unique_json(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate JSON field")
        result[key] = value
    return result

def decode_json(raw):
    return json.loads(raw, object_pairs_hook=unique_json)

def json_file(path, expected=None):
    return decode_json(read_file(path, expected))

def remember_owned_state(path):
    global OWNED_STATE
    info = path.stat(follow_symlinks=False)
    need(stat.S_ISDIR(info.st_mode) and info.st_uid == os.geteuid()
         and stat.S_IMODE(info.st_mode) == 0o700, "Private owned bridge directory required")
    OWNED_STATE = (path, info.st_dev, info.st_ino)

def local_census():
    records, conflicts, failures = [], [], []
    own = os.getpid()
    names = sorted(x for x in os.listdir("/proc") if x.isdecimal())
    need(len(names) <= 32768, "Process census bound exceeded")
    for text in names:
        pid = int(text)
        if pid == own:
            continue
        try:
            comm = Path("/proc", text, "comm").read_text().strip()
            with open("/proc/" + text + "/cmdline", "rb") as stream:
                raw = stream.read(65537)
            need(len(raw) <= 65536, "Process command bound exceeded")
            args = raw.split(b"\0")
            labels = [os.path.basename(x.decode("utf-8", "replace")) for x in args if x]
            matched = (comm in ("lean", "lake", "lean4checker") or
                       any(x in ("gate.py", "original_gate.py", "run_gate.py", "bounded_stage.py") for x in labels))
            # No full command line, environment, token, or private session is recorded.
            record = {"pid": pid, "comm": comm,
                      "matched_known_native_or_controller": matched}
            records.append(record)
            if matched:
                conflicts.append(record)
        except (FileNotFoundError, ProcessLookupError):
            continue
        except Exception as exc:
            failures.append({"pid": pid, "error_type": type(exc).__name__})
    return {"schema": "manager85-hosted-visible-process-census-v1",
            "observed_at_unix_seconds": time.time(), "own_bridge_pid": own,
            "visible_namespace_only": True, "process_records": records,
            "conflicts": conflicts, "errors": failures,
            "global_or_historical_cleanup_claimed": False}

def boot_id():
    with open("/proc/sys/kernel/random/boot_id", "r") as stream:
        value = stream.read(80).strip()
    need(re.fullmatch(r"[0-9a-f-]{36}", value), "Actual boot identifier unavailable")
    return value

def public_run(identity):
    return {"repository": REPOSITORY, "run_id": identity["GITHUB_RUN_ID"],
            "run_attempt": identity["GITHUB_RUN_ATTEMPT"], "head_sha": identity["GITHUB_SHA"],
            "ref": identity["GITHUB_REF"]}

def public_claim(claim, task, fence):
    need(set(claim) == {"task", "source_record_sha256"}
         and re.fullmatch(r"[0-9a-f]{64}", claim["source_record_sha256"]),
         "Actual public claim provenance required")
    row = claim["task"]
    need(set(row) == {"taskId", "agentNumber", "fence", "status", "expiresAt", "updatedAt"},
         "Only complete public task fields may reach the runner")
    need(row["taskId"] == task and row["fence"] == fence and row["agentNumber"] == 231
         and row["status"] == "active" and type(row["expiresAt"]) is int
         and type(row["updatedAt"]) is int
         and row["updatedAt"] <= int(time.time() * 1000) < row["expiresAt"],
         "Current same-owner task claim missing or expired")
    return row

def coordination_event(event, expected=None):
    need(event["actor"] == "agent:231" and event["sender"]["kind"] == "agent"
         and event["sender"]["number"] == 231 and event["kind"] in ("message", "result")
         and type(event["seq"]) is int and isinstance(event["payload"]["text"], str)
         and (expected is None or event["seq"] == expected),
         "Original public coordination event identity")

def selected_data_evidence(options, identity):
    root = Path(options.data_output)
    expected = (Path(os.environ["RUNNER_TEMP"]) /
                ("manager85-data-recovery-" + identity["GITHUB_RUN_ID"] + "-" +
                 identity["GITHUB_RUN_ATTEMPT"]) / "output")
    need(root.is_absolute() and root.resolve() == root and root == expected,
         "DATA evidence must belong to this actual run's isolated output")
    paths = ("final_result.json", "source_inventory.json", "compatible_restore_map.json",
             "old95_evidence/receipt.json", "runtime_evidence/materialization-result.json",
             "workspace-bootstrap.json", "all_acquisitions.json",
             "runtime_evidence/materialization-journal.jsonl")
    records, values = [], {}
    for name in paths:
        raw = read_file(root / name, maximum=4 * 1024 * 1024)
        text = raw.decode("utf-8")
        record = {"path": name, "bytes": len(raw), "sha256": digest(raw),
                  "encoding": "utf-8", "content": text}
        records.append(record)
        if name.endswith(".jsonl"):
            lines = [decode_json(line) for line in raw.splitlines() if line.strip()]
            need(lines, "Empty runtime materialization journal")
            values[name] = lines
        else:
            values[name] = decode_json(raw)
    pins = {row["path"]: row for row in records}
    result = values["final_result.json"]
    need(result["schema"] == "manager85-isolated-data-recovery-result-v1"
         and result["status"] == "PASS_EXACT_DATA_RECOVERY_NO_NATIVE_NO_NEW_PROOF"
         and result["actual_runner_exit_code"] == 0 and result["Lean_checker_invocations"] == 0
         and result["new_proof_acceptance"] is False, "Current DATA execution did not pass")
    source = result["source_context"]
    need(source["repository"] == REPOSITORY and source["commit"] == identity["GITHUB_SHA"]
         and source["branch"] in (G1_BRANCH, "refs/heads/" + G1_BRANCH)
         and source["run_id"] == identity["GITHUB_RUN_ID"]
         and source["run_attempt"] == identity["GITHUB_RUN_ATTEMPT"],
         "DATA result belongs to another actual run/source")
    gate_check = result["unchanged_gate_data_checks"]
    need(gate_check["status"] == "PASS_ORIGINAL_PACKET_AND_RUNTIME_READERS_ONLY"
         and gate_check["functions_called"] == ["packet", "runtime"]
         and gate_check["accepted_import_count"] == 95,
         "Original controller DATA-only reader checks missing")
    old = values["old95_evidence/receipt.json"]
    need(old["schema"] == "manager85-exact95-data-recovery-result-v1"
         and old["status"] == "COMPLETE" and old["errors"] == []
         and old["native_calls"] == 0 and old["new_acceptance"] is False
         and old["new_canonical_keys"] == 0 and old["original_rows_sha256"] == ORIGINAL95_ROWS_SHA,
         "Exact95 DATA recovery contract failed")
    for name, count in (("accepted95", 190), ("packet87", 87), ("pending804", 29)):
        row = old["scopes"][name]
        need(row["expected_files"] == row["present_files"] == count
             and row["byte_complete"] is True and row["missing"] == []
             and len(row["files"]) == count, "Incomplete actual DATA scope: " + name)
    restore = values["compatible_restore_map.json"]
    required = old["restore_map"]["required_carrier_archive"]
    acquired = required["acquired_record"]
    need(acquired["status"] == "VERIFIED_SCANNED"
         and acquired["id"] == required["acquisition_id"] == "artifact_17791409213",
         "Required Gate5 carrier was not actually acquired and scanned")
    installed = restore["original_gate5"]
    need(restore["schema"] == "manager85-new-isolated-host-original-path-restore-map-v1"
         and restore["packet_root"] == "/workspace/scratch/efe76f9f3d86/manager85/g1_audit_only_continuation_preparation/packet"
         and installed["source"] == acquired["path"]
         and installed["destination"] == required["absolute_destination"]
         == "/workspace/scratch/075963184f49/manager88_actual_first_hit_marker/old007_carriers/gate5.zip"
         and installed["bytes"] == required["bytes"] == 24217736
         and installed["sha256"] == required["sha256"]
         == "700001ca093e50b65f101d81082a78d9bedc279dae6e02f6613b0f926085f10a"
         and installed["status"] == "NEWLY_RESTORED_ISOLATED_HOST"
         and installed["original_host_survival_claimed"] is False
         and result["restored_gate5"] == installed,
         "Installed Gate5 identity differs from its actual acquisition/restore contract")
    runtime = values["runtime_evidence/materialization-result.json"]
    runtime_pin = pins["runtime_evidence/materialization-result.json"]
    journal_pin = pins["runtime_evidence/materialization-journal.jsonl"]
    need(runtime["schema"] == "manager85-exact-runtime-materialization-result-v1"
         and runtime["status"] == "PASS_EXACT_TOOL_BYTES_MATERIALIZED"
         and runtime["verified_regular_files"] == 1492 and runtime["verified_symlinks"] == 12
         and runtime["native_invocations"] == 0 and runtime["mathematical_acceptance"] is False,
         "Exact runtime DATA materialization failed")
    journal = values["runtime_evidence/materialization-journal.jsonl"]
    need(journal[-1]["event"] == "COMMITTED"
         and journal[-1]["receipt_sha256"] == runtime_pin["sha256"],
         "Runtime journal does not commit the full actual receipt")
    need(result["runtime_stage"]["status"] == "PASS_NEWLY_RESTORED_RUNTIME_DATA_ONLY"
         and result["runtime_stage"]["receipt_sha256"] == runtime_pin["sha256"]
         and result["runtime_stage"]["journal_sha256"] == journal_pin["sha256"],
         "Final DATA result/runtime receipt linkage")
    return {"schema": "manager85-hosted-g1-selected-complete-data-evidence-v1",
            "actual_hosted_run": identity, "source_runner_sha256": DATA_RUNNER_SHA,
            "selection": list(paths), "files": records,
            "actual_data_status": result["status"], "accepted_input_count": 95,
            "pending804_is_accepted": False, "new_proof_acceptance": False,
            "bridge_runtime_or_accepted_object_reads": 0}

class NoRedirect(request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def public_path(identity, prefix):
    need(prefix in (GRANT_PREFIX, COORDINATION_PREFIX, READINESS_PREFIX), "Fixed public path class")
    return prefix + identity["GITHUB_RUN_ID"] + "-" + identity["GITHUB_RUN_ATTEMPT"] + ".json"

def api_json(suffix, timeout, maximum, method="GET", body=None):
    need(NETWORK_ENABLED is True, "Disabled Uniform transport cannot access the API")
    need(method in ("GET", "PUT") and suffix.startswith("/repos/" + REPOSITORY + "/"),
         "Fixed repository API only")
    media = ("application/vnd.github.object+json" if method == "GET" and "/contents/" in suffix
             else "application/vnd.github+json")
    headers = {"Accept": media, "Cache-Control": "no-cache",
               "User-Agent": "manager85-g1-public-grant-bridge",
               "X-GitHub-Api-Version": "2022-11-28"}
    token = os.environ.get("GITHUB_TOKEN")
    if token:
        headers["Authorization"] = "Bearer " + token
    need(method != "PUT" or bool(token), "Readiness creation requires the scoped job token")
    if body is not None:
        headers["Content-Type"] = "application/json"
    opener = request.build_opener(request.ProxyHandler({}), NoRedirect())
    req = request.Request("https://api.github.com" + suffix, data=body, headers=headers, method=method)
    try:
        with opener.open(req, timeout=timeout) as response:
            raw = response.read(maximum + 1)
            need(response.status == (201 if method == "PUT" else 200)
                 and len(raw) <= maximum, "Bounded public API response")
    except error.HTTPError as exc:
        code = exc.code
        exc.close()
        if code == 404 and method == "GET":
            return None
        raise ValueError("Public API rejected with status " + str(code)) from None
    return decode_json(raw)

def contents_suffix(relative, ref=None):
    need(relative.startswith(PUBLIC_PREFIX) and ".." not in relative.split("/"),
         "Fixed public custody prefix")
    suffix = "/repos/" + REPOSITORY + "/contents/" + parse.quote(relative, safe="/")
    if ref is not None:
        need(ref == G1_BRANCH, "Exact task branch required")
        suffix += "?" + parse.urlencode({"ref": ref})
    return suffix

def read_public_file(identity, prefix, timeout):
    relative = public_path(identity, prefix)
    need(prefix in (GRANT_PREFIX, COORDINATION_PREFIX), "Only coordination/grant may be polled")
    document = api_json(contents_suffix(relative, G1_BRANCH), timeout, 2 * MAX_PUBLIC_INPUT)
    if document is None:
        return None
    need(document["type"] == "file" and document["path"] == relative
         and document["encoding"] == "base64" and type(document["size"]) is int
         and 0 < document["size"] <= MAX_PUBLIC_INPUT, "Unexpected public input contents")
    content = base64.b64decode("".join(document["content"].split()).encode("ascii"), validate=True)
    need(len(content) == document["size"], "Public input length")
    object_sha = hashlib.sha1(b"blob " + str(len(content)).encode() + b"\0" + content).hexdigest()
    need(object_sha == document["sha"], "Public input Git identity")
    return content, {"path": relative, "ref": G1_BRANCH,
                     "git_blob": object_sha, "bytes": len(content), "sha256": digest(content)}

READINESS_PART_BYTES = 3 * 1024 * 1024
READINESS_MAX_PARTS = 6
READINESS_DESCRIPTOR_BYTES = 64 * 1024
READINESS_PUBLICATION_BYTES = 8 * 1024 * 1024

def readiness_transport_plan(ready, raw):
    identity = ready["actual_hosted_run"]
    relative = public_path(identity, READINESS_PREFIX)
    need(ready["readiness_repository_path"] == relative and 0 < len(raw) <= MAX_JSON
         and canonical(ready) == raw, "Exact bounded logical readiness bytes required")
    raw.decode("utf-8")
    whole = digest(raw)
    prefix = relative[:-5] + ".parts/" + whole + "/"
    parts = []
    offset = 0
    while offset < len(raw):
        end = min(offset + READINESS_PART_BYTES, len(raw))
        while end < len(raw) and raw[end] & 0xC0 == 0x80:
            end -= 1
        need(end > offset, "Readiness UTF8 part boundary")
        body = raw[offset:end]
        body.decode("utf-8")
        index = len(parts)
        row = {"index": index, "offset": offset, "bytes": len(body), "sha256": digest(body),
               "git_blob": hashlib.sha1(b"blob " + str(len(body)).encode() + b"\0" + body).hexdigest(),
               "path": prefix + format(index, "04d") + ".utf8"}
        parts.append((row, body))
        offset = end
    need(0 < len(parts) <= READINESS_MAX_PARTS, "Readiness part count exceeds fixed bound")
    descriptor = {"schema": "manager231-readiness-lossless-parts-v1", "encoding": "utf-8",
        "repository": REPOSITORY, "branch": G1_BRANCH,
        "source_commit": identity["GITHUB_SHA"], "run_id": identity["GITHUB_RUN_ID"],
        "run_attempt": identity["GITHUB_RUN_ATTEMPT"], "readiness_repository_path": relative,
        "logical_readiness": {"bytes": len(raw), "sha256": whole},
        "part_count": len(parts), "parts": [row for row, body in parts]}
    descriptor_raw = canonical(descriptor)
    need(len(descriptor_raw) <= READINESS_DESCRIPTOR_BYTES, "Readiness descriptor bound")
    return descriptor, descriptor_raw, parts

def publish_readiness(state, ready, raw):
    import signal
    identity = ready["actual_hosted_run"]
    relative = public_path(identity, READINESS_PREFIX)
    descriptor, descriptor_raw, parts = readiness_transport_plan(ready, raw)
    remaining = ready["deadline_monotonic_seconds"] - time.monotonic()
    need(0 < remaining <= WAIT_SECONDS and signal.getitimer(signal.ITIMER_REAL) == (0.0, 0.0),
         "Readiness publication exceeded the grant window")
    object_sha = hashlib.sha1(b"blob " + str(len(descriptor_raw)).encode() + b"\0" + descriptor_raw).hexdigest()
    attempted = {"schema": "manager85-hosted-g1-readiness-publication-v1",
        "status": "CREATE_ATTEMPTED_NOT_YET_CONFIRMED", "path": relative, "ref": G1_BRANCH,
        "actual_hosted_run": identity, "readiness_sha256": digest(raw),
        "logical_bytes": len(raw), "git_blob": object_sha, "bytes": len(descriptor_raw),
        "publication_sha256": digest(descriptor_raw), "transport_mode": descriptor["schema"],
        "method": "PUT_CREATE_ONLY_WITHOUT_EXISTING_SHA", "automatic_retry": False,
        "planned_parts": descriptor["parts"]}
    write_new(state, "readiness-publication-attempt.json", canonical(attempted))
    previous = signal.getsignal(signal.SIGALRM)
    def expired(signum, frame):
        raise TimeoutError("Readiness publication deadline; no native invocation")
    def budget(cap):
        left = ready["deadline_monotonic_seconds"] - time.monotonic()
        need(0 < left <= WAIT_SECONDS, "Readiness publication deadline; no native invocation")
        return min(cap, left)
    signal.signal(signal.SIGALRM, expired)
    signal.setitimer(signal.ITIMER_REAL, remaining)
    try:
        def create_once(path, body, label):
            need(0 < len(body) <= READINESS_PUBLICATION_BYTES,
                 "Exact bounded readiness publication body required")
            git = hashlib.sha1(b"blob " + str(len(body)).encode() + b"\0" + body).hexdigest()
            record = {"path": path, "bytes": len(body), "sha256": digest(body), "git_blob": git,
                "status": "CREATE_ATTEMPTED_NOT_YET_CONFIRMED", "automatic_retry": False}
            write_new(state, label + "-attempt.json", canonical(record))
            request_body = canonical({"message": "Record exact readiness part or descriptor "
                                      + identity["GITHUB_RUN_ID"] + "/" + identity["GITHUB_RUN_ATTEMPT"],
                                      "content": base64.b64encode(body).decode("ascii"), "branch": G1_BRANCH})
            result = api_json(contents_suffix(path), budget(10.0), MAX_JSON,
                              method="PUT", body=request_body)
            need(result is not None and result["content"]["path"] == path
                 and result["content"]["sha"] == git
                 and re.fullmatch(r"[0-9a-f]{40}", result["commit"]["sha"]),
                 "Readiness creation identity mismatch")
            write_new(state, label + "-create-response.json", canonical(result))
            blob = api_json("/repos/" + REPOSITORY + "/git/blobs/" + git,
                            budget(10.0), 2 * len(body) + 65536)
            need(blob is not None and blob["encoding"] == "base64" and blob["sha"] == git
                 and blob["size"] == len(body), "Readiness full-body readback metadata")
            returned = base64.b64decode("".join(blob["content"].split()).encode("ascii"), validate=True)
            need(returned == body, "Readiness full-body readback differs")
            current = api_json(contents_suffix(path, G1_BRANCH), budget(5.0), 2 * len(body) + 65536)
            need(current is not None and current["type"] == "file" and current["path"] == path
                 and current["sha"] == git and current["size"] == len(body),
                 "Readiness publication absent from actual task ref")
            budget(5.0)
            confirmed = dict(record, status="CREATE_AND_COMPLETE_READBACK_CONFIRMED",
                             commit=result["commit"]["sha"], full_body_equal=True)
            write_new(state, label + "-confirmed.json", canonical(confirmed))
            return confirmed, returned
        confirmed_parts, returned_parts = [], []
        for row, body in parts:
            label = "readiness-part-" + format(row["index"], "04d")
            write_new(state, label + ".utf8", body)
            confirmed, returned = create_once(row["path"], body, label)
            need(all(confirmed[k] == row[k] for k in ("path", "bytes", "sha256", "git_blob")),
                 "Published readiness part differs from fixed plan")
            confirmed_parts.append(confirmed); returned_parts.append(returned)
        need(b"".join(returned_parts) == raw, "Readiness complete logical readback differs")
        write_new(state, "readiness-transport-descriptor.json", descriptor_raw)
        # The unchanged readiness path becomes visible only after every part is verified.
        publication, returned_descriptor = create_once(relative, descriptor_raw, "readiness-descriptor")
        need(returned_descriptor == descriptor_raw, "Readiness descriptor readback differs")
        confirmed = dict(attempted, status="CREATE_AND_COMPLETE_READBACK_CONFIRMED",
            commit=publication["commit"], full_body_equal=True, descriptor_published_last=True,
            logical_full_body_equal=True, confirmed_parts=confirmed_parts,
            transport_descriptor={"body": descriptor_raw.decode("utf-8"),
                                  "bytes": len(descriptor_raw), "sha256": digest(descriptor_raw),
                                  "git_blob": object_sha})
        write_new(state, "readiness-publication.json", canonical(confirmed))
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, previous)

def read_public_grant(ready, timeout):
    need(ready["grant_repository_path"] == public_path(ready["actual_hosted_run"], GRANT_PREFIX)
         and ready["grant_ref"] == G1_BRANCH, "Fixed grant destination changed")
    return read_public_file(ready["actual_hosted_run"], GRANT_PREFIX, timeout)


ORIGINAL_CORE_SHA = '5a91f1679a02ba2dd860b268e55372232e7b4886ef086100fd7d330a9885b089'
ORIGINAL_CORE_MANIFEST_SHA = '2a2c01350cfa22b3a64d84d02dd0d058787fef107dd323363e9f4adcf1fd0be6'
SOURCE_ALLOCATION_EVENT = 8537
CONFIG_SCHEMA = 'manager231-hosted-c3-ng9-remaining3-89-transport-v1'
GATE_SHA = '9d1868ec957996281d77449560e664ae7cb5cdff9a18aec2d4004cb51c7e73c4'
AUTHORITY_SHA = 'c95a2603937d9bb2bd571c8044334cb4b1aa8e6abc2ce6c99b78994f95d1bcc2'
CORE_MANIFEST_SHA = 'e8baf741dee76ee6ab1a107d86eaabb021470ad1e97c025094c6a722fd33b429'
CORE_MANIFEST_BYTES = 237191
CORE_PAYLOAD_SHA = '831b346366f4d84172bae69e9b7bed7d0cf6f2b5edff2d4cab610d67eb71a157'
HOST_ADAPTER_SHA = '12ae46ace93dc6d773c789e8664bac2bfe4bad9e449277f29a3de7711ca40c9c'
SCOPE_SHA = 'c01c00f6de6b79779422d618e0149e180cd90fb82b0b1462276ae3f728b60d11'
ORIGINAL83_METADATA_SHA = "b5eacb0b2abfd6260d58f51c85e1c68d94c49acf99cfe9c68026ae25cfe59ed3"
DELTA6_CARRIER_SHA = "19876ac33078f41a88fa736a25b3c0bf9eeb57d81a5072618f71abdde177d81c"
DELTA6_CARRIER_BYTES = 1319441
DELTA6_ZIP_SHA = "64b815e5a33b9a050fe1650ad257f28322527ff359f499626821cfedbb02a56c"
DELTA6_ZIP_BYTES = 989189
RUNTIME_SHA = "0412d1f1c6cd840a44ffbef95d466d5385baea48f5b59197b7451b32ecb83d1f"
RUNTIME_ROOT = Path("/workspace/scratch/075963184f49/manager88_k1_loaded11_gate/runtime")
TASK_ID = 'p196-c3-nongrowing-bit-classification-native-9-24-r231'
IDENTITY_FIELDS = ("native_task_id", "native_owner_agent_number", "executor_agent_number",
                   "native_fence", "native_allocation_event", "current_scope_event", "priority_order_event")
NATIVE_SCOPE = {'original95_selected_count': 77, 'delta6_selected_count': 6, 'accepted_first_selected_count': 0, 'accepted_ng9_prefix_selected_count': 6, 'accepted_input_count': 89, 'new_module_count': 3, 'endpoint_count': 12, 'full_audit_argument_count': 154, 'new_native_stages_max': 9, 'old_dependency_builds': 0, 'old_dependency_replays': 0}
SOURCE_REVIEW_STATUS = 'PASS_SOURCE_ONLY_REMAINING3_CORE_ALLOCATION8537_EXECUTOR_PENDING'

def exact_record(path, record, maximum=MAX_JSON):
    need(isinstance(record, dict) and set(record) == {"bytes", "sha256"}
         and type(record["bytes"]) is int and 0 < record["bytes"] <= maximum
         and re.fullmatch(r"[0-9a-f]{64}", record["sha256"]), "Actual immutable record pin missing")
    raw = read_file(Path(path), record["sha256"], maximum)
    need(len(raw) == record["bytes"], "Actual record byte count changed")
    return raw

def load_config(path, expected, require_ready=False):
    config = json_file(Path(path), expected)
    need(config["schema"] == CONFIG_SCHEMA and type(config["transport_enabled"]) is bool
         and config["repository"] == REPOSITORY and config["isolated_branch"] == G1_BRANCH
         and config["public_prefix"] == PUBLIC_PREFIX and config["native_scope"] == NATIVE_SCOPE
         and config["deadlines"] == {"coordination_seconds":90, "grant_seconds":90,
              "census_seconds":120, "native_outer_seconds":3000}
         and config["native_grant"] is None and config["actual_executable_review"] is None,
         "Exact disabled prefix83 transport contract changed")
    need(config["gate_sha256"] == GATE_SHA and config["authority_sha256"] == AUTHORITY_SHA
         and config["core_manifest_sha256"] == CORE_MANIFEST_SHA
         and config["core_payload_sha256"] == CORE_PAYLOAD_SHA
         and config["host_adapter_sha256"] == HOST_ADAPTER_SHA
         and config["native_scope_sha256"] == SCOPE_SHA
         and config["runtime_receipt_sha256"] == RUNTIME_SHA
         and config["data_runner_sha256"] == DATA_RUNNER_SHA
         and config["delta6_carrier"] == {"bytes":DELTA6_CARRIER_BYTES,"sha256":DELTA6_CARRIER_SHA},
         "Fixed prefix83 control or original-byte carrier identity changed")
    future = config["future"]
    required = {"allocation_record", "execution_authority", "reviewed_inactive_manifest_sha256",
                "active_manifest_sha256", "active_manifest_bytes", "independent_source_review",
                "workflow_source_head", "preflight_guard_program_sha256"}
    need(set(future) == required, "Incomplete or additional future authority field")
    if require_ready:
        need(config["transport_enabled"] is True and all(future[k] is not None for k in required),
             "Prefix83 actual allocation, source review or current run is unbound")
        identity = future["execution_authority"]
        need(set(identity) == set(IDENTITY_FIELDS) and identity["native_task_id"] == TASK_ID
             and identity["native_owner_agent_number"] == identity["executor_agent_number"] == 231
             and identity["native_fence"] == 1
             and type(identity['native_allocation_event']) is int
             and identity['native_allocation_event']==SOURCE_ALLOCATION_EVENT
             and identity['current_scope_event'] is None and identity['priority_order_event'] is None
             and re.fullmatch(r"[0-9a-f]{40}", future["workflow_source_head"])
             and future["reviewed_inactive_manifest_sha256"] == CORE_MANIFEST_SHA
             and re.fullmatch(r"[0-9a-f]{64}",future["active_manifest_sha256"])
             and type(future["active_manifest_bytes"]) is int and future["active_manifest_bytes"] > 0
             and re.fullmatch(r"[0-9a-f]{64}",future["preflight_guard_program_sha256"]),
             "Exact distinct prefix83 allocation/current source not bound")
        for role in ("allocation_record","independent_source_review"):
            row=future[role]
            need(isinstance(row,dict) and set(row)=={"bytes","sha256"}
                 and type(row["bytes"]) is int and row["bytes"] > 0
                 and re.fullmatch(r"[0-9a-f]{64}",row["sha256"]),
                 "Future actual immutable evidence pin missing")
    return config

def import_gate(packet):
    read_file(packet / "gate.py", GATE_SHA)
    need(not any(packet.rglob("*.pyc")), "Closed packet cannot acquire Python bytecode")
    need(all(name not in sys.modules for name in
             ("original_gate", "intake", "prefix83_intake_adapter", "original83_intake_adapter", "prefix89_intake_adapter", "native_authority_adapter")),
         "Fresh Python transport interpreter required")
    spec = importlib.util.spec_from_file_location("exact_prefix83_controller", packet / "gate.py")
    need(spec is not None and spec.loader is not None, "Cannot import exact prefix83 controller")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def args_for(packet, state, attempt, manifest_sha):
    root = packet.parent / "attempts" / attempt
    return argparse.Namespace(packet=packet, inputs=root / "inputs", output=root / "evidence",
        toolchain=RUNTIME_ROOT / "toolchain", checker=RUNTIME_ROOT / "checker/.lake/build/bin/lean4checker",
        runtime_receipt=packet / "evidence/runtime_fresh_intake.json",
        authorization=state / "authorization.json", expected_manifest=manifest_sha,
        expected_runtime_receipt=RUNTIME_SHA, expected_authorization=None)

def run_identity(config):
    env = os.environ
    need(env.get("GITHUB_ACTIONS") == "true" and env.get("GITHUB_REPOSITORY") == REPOSITORY
         and env.get("RUNNER_ENVIRONMENT") == "github-hosted"
         and env.get("GITHUB_EVENT_NAME") == "push", "Actual isolated hosted push required")
    result = {key: env.get(key) for key in
              ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_REF", "GITHUB_JOB", "RUNNER_NAME")}
    need(all(isinstance(v, str) and v for v in result.values())
         and re.fullmatch(r"[1-9][0-9]*", result["GITHUB_RUN_ID"])
         and re.fullmatch(r"[1-9][0-9]*", result["GITHUB_RUN_ATTEMPT"])
         and result["GITHUB_REF"] == "refs/heads/" + G1_BRANCH
         and result["GITHUB_SHA"] == config["future"]["workflow_source_head"],
         "Actual hosted source/ref/run differs from its exact binding")
    return result
