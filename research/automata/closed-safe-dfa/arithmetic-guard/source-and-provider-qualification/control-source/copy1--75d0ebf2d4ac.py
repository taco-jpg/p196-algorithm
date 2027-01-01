#!/usr/bin/env python3
"""Copy one exact already-qualified RunNormalize object; never execute a proof or audit."""
import gzip, hashlib, io, json, os, re, shutil, tarfile, time, urllib.error, urllib.request, zipfile
from pathlib import Path
REPO = "taco-jpg/p196-algorithm"
API = "https://api.github.com/repos/" + REPO
TOKEN = os.environ.get("GITHUB_TOKEN", "")
ROOT = EVIDENCE = None
M = None
NETWORK_BLOCKED = None
_ENTERED = False
_COUNTS = {}
_METADATA_IDS = set()
_STARTED_ARTIFACTS = set()
_ACTIVE_ARTIFACT = None
ARTIFACT_IDS = {18327163488}
_GET_BLOB = _API_JSON = _DOWNLOAD = None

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

def identity_fields_match(actual, expected, label):
    for key in ("bytes", "sha256", "git_blob"):
        if key in expected and actual.get(key) != expected[key]:
            raise RuntimeError(label + ": literal identity differs")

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

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def observe_http_failure(exc):
    global NETWORK_BLOCKED
    if exc.code in (401, 403, 429) or exc.headers.get("Retry-After"):
        NETWORK_BLOCKED = {
            "transport": "rest", "http_status": exc.code, "observed_at": time.time(),
            "retry_after": exc.headers.get("Retry-After"),
            "ratelimit_reset": exc.headers.get("X-RateLimit-Reset"),
            "ratelimit_remaining": exc.headers.get("X-RateLimit-Remaining"),
            "ratelimit_limit": exc.headers.get("X-RateLimit-Limit"),
            "action": "STOP_NEW_ENTRIES_AND_NETWORK_PUBLICATION_NO_RETRY",
        }
        write_json("network_backoff.json", NETWORK_BLOCKED)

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


def require(condition, label):
    if not condition:
        raise RuntimeError(label)

def record_request(kind):
    require(kind in _COUNTS and kind in (
        "new_external_archive_acquisition_attempts", "artifact_metadata_requests",
        "artifact_redirect_requests", "bounded_public_download_attempts",
        "new_external_archive_acquisitions", "providers_installed"), "Known copy-only counter")
    _COUNTS[kind] += 1
    require(_COUNTS[kind] <= 1, "The one original external carrier bound was exceeded")
    write_json("REQUEST_COUNTS.json", {
        "schema": "P196_GUARD23_RUN_NORMALIZE_REQUESTS_V1",
        "counts": dict(_COUNTS), "started_artifact_ids": sorted(_STARTED_ARTIFACTS),
        "metadata_artifact_ids": sorted(_METADATA_IDS)})

def api(path):
    require(path == "/actions/artifacts/18327163488" and
            _ACTIVE_ARTIFACT == 18327163488 and not _METADATA_IDS,
            "Only the one frozen original artifact metadata request")
    _METADATA_IDS.add(18327163488)
    record_request("artifact_metadata_requests")
    return _API_JSON("/repos/" + REPO + path, maximum=1024 * 1024)

def download_public(url, destination, expected):
    require(_ACTIVE_ARTIFACT == 18327163488, "One frozen current acquisition")
    record_request("bounded_public_download_attempts")
    _DOWNLOAD(url, destination, expected, auth=False)
    check_file(destination, expected, "Exact original external archive")
    record_request("new_external_archive_acquisitions")

def validate_original_normalize(d, ready):
    require(d["schema"] == "P196_GUARD23_RUN_NORMALIZE_COPY1_DESCRIPTOR_V1" and
            d["status"] == "DISABLED_COPY_ONLY_ORIGINAL_OBJECT" and
            d["selected_route"] == "PINNED_ORIGINAL_EXTERNAL_ARCHIVE" and
            d["allowed_artifacts"] == [18327163488] and
            d["max_uncompressed_tar_bytes"] == 2097152 and
            d["max_compile_metadata_bytes"] == 262144 and
            d["preknown_compile_metadata_identity"] is None,
            "Exact saved original format and selected COPY1 route")
    p = d["provider"]
    require(p["module"] == "P196.CarrySwitchRunNormalize" and
            p["source"]["git_blob"] == "38a0d161b0f510e5258592a063d995331fa79748" and
            p["object"]["git_blob"] == "20a1f8bc39299e8f4201f94adc212c3ac0b9ad5d" and
            p["source"]["bytes"] == 5250 and p["object"]["bytes"] == 488872 and
            p["imports"] == ["P196.RunLengthDynamics.ThreeRun.Count"] and
            p["verification_scope"] == "PUBLIC_THEOREM_AUDITS" and
            d["counts"] == {"objects": 1, "object_bytes": 488872,
                "new_external_archive_acquisitions": 1,
                "existing_guard_1_through_22_endpoint_rereads": 0,
                "source_compiler_invocations": 0, "provider_compiler_invocations": 0,
                "imported_type_audit_invocations": 0, "official_checker_invocations": 0,
                "new_full_public_type_credit": 0},
            "Exact object and original named-audit scope")
    receipt_raw = _GET_BLOB(d["original_receipt"])
    receipt = json.loads(receipt_raw)
    (EVIDENCE / "ORIGINAL_RECEIPT.json").write_bytes(receipt_raw)
    format_raw = _GET_BLOB(d["format_derivation"])
    form = json.loads(format_raw)
    (EVIDENCE / "ORIGINAL_FORMAT_DERIVATION.json").write_bytes(format_raw)
    require(form["original_receipt"] == d["original_receipt"] and
            form["derived_member_paths"] == d["expected_member_paths"] == [
                p["source_member"], p["object_member"], p["compile_receipt_member"],
                p["compile_stdout_member"], p["compile_stderr_member"]] and
            form["compile_metadata_status"] == "COMPILE_COLLECTED_AWAITING_CHECKS" and
            receipt["schema"] == "FFBA_ROOT361_ORIGINAL_TARGET_V1" and
            receipt["status"] == receipt["verification_status"] ==
                "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS" and
            receipt["module"] == p["module"] and receipt["imports"] == p["imports"] and
            receipt["verification_scope"] == p["verification_scope"] and
            receipt["invocations"] == 1 and receipt["accepted_provider_compiles"] == 0 and
            receipt["accepted_provider_replays"] == 0 and
            receipt["provider_source_objects_unchanged"] is True and
            receipt["compile_preserved_before_checker"] is True and
            receipt["source_entry_claim_created"] is True and
            receipt["source_commit"] == p["original_head"] and
            receipt["input_manifest"] == p["original_manifest"] and
            "exact_source_utf8" not in receipt,
            "Saved original three-stage PASS and its compact final-receipt shape")
    for key, expected in (("source", p["source"]), ("source_after", p["source"]),
                          ("object", p["object"])):
        identity_fields_match(receipt[key], expected, "Original " + key)
    require(receipt["object_versions"] and all(
                v["identity"] == p["object"] for v in receipt["object_versions"]) and
            receipt["runtime_integrity_before"] == receipt["runtime_integrity_after"] ==
                p["original_runtime"] and p["original_runtime"]["status"] == "EXACT" and
            p["original_runtime"]["lean_sha256"] == d["official_runtime"]["executable"]["sha256"] ==
                "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
            "The same original object and official runtime")
    entry = receipt["original_entry"]
    require(entry["schema"] == "FFBA_ROOT361_ORIGINAL_ENTRY_V1" and
            entry["source"] == p["source"] and entry["module"] == p["module"] and
            int(entry["run_id"]) == p["compile_artifact"]["run"] and entry["attempt"] == 1 and
            entry["head"] == p["original_head"] and entry["manifest"] == p["original_manifest"] and
            entry["command_kind"] ==
                "ONE_ORIGINAL_SOURCE_COMPILE_THEN_SAME_OBJECT_CHECK_AND_IMPORTED_AUDIT" and
            entry["claim_tag"] == "evidence/ffba-original-entry-" + p["source"]["git_blob"] and
            entry["claim_transport"]["write_retries"] == 0 and
            entry["claim_transport"]["create_response"] == entry["claim_transport"]["readback"] and
            entry["claim_transport"]["readback"]["object"]["sha"] == entry["claim_commit"] and
            set(entry["direct_project_providers"]) == set(p["imports"]),
            "Exact historical original-entry provenance without ref requests")
    for name, old in entry["direct_project_providers"].items():
        require(name in ready and ready[name]["source"] == old["source"] and
                ready[name]["object"] == old["object"],
                "Exact already-copied direct original supplier")
    require(set(receipt["stages"]) == {"compile", "official_checker", "imported_axiom_audit"} and
            receipt["expected_public_theorem_audits"] ==
                receipt["expected_imported_axiom_reports"] == 6 and
            receipt["expected_existing_api_type_checks"] == [] and
            receipt["imported_api_type_checks"]["names"] == [] and
            receipt["imported_api_type_checks"]["passed"] is True,
            "Original six named audits; no complete-public-type credit")
    stage_results = {}
    for name, stage in receipt["stages"].items():
        require(stage["status"] == "COLLECTED" and stage["process_created"] is True and
                stage["exit_code"] == 0 and stage["wall_timeout"] is False and
                "stdout" not in stage and "stderr" not in stage and
                d["stage_streams"][name] == {
                    "stdout": stage["stdout_identity"], "stderr": stage["stderr_identity"]},
                "Literal original collected stage " + name)
        streams = {}
        for stream in ("stdout", "stderr"):
            raw = _GET_BLOB(stage[stream + "_identity"])
            path = EVIDENCE / "original_streams" / (name + "." + stream + ".txt")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
            streams[stream] = raw.decode("utf-8")
        stage_results[name] = {**stage, **streams}
    for stage_name, report_name in (("compile", "inline_axiom_audit"),
                                    ("imported_axiom_audit", "imported_axiom_audit")):
        result = audit_output(stage_results[stage_name], p["exact_ordered_audit_names"])
        require(result["passed"] and result["reports"] == p["recorded_audit_reports"] and
                receipt[report_name] == result, "Exact original ordered named audits")
    require("replaying " + p["module"] in stage_results["official_checker"]["stdout"],
            "Original official-checker stream, never rerun")
    audit_text = receipt["imported_audit_source_utf8"]
    checked(audit_text.encode("utf-8"), receipt["imported_api_type_checks"]["source"],
            "Exact original imported-audit source")
    require(re.findall(r"^#print axioms (.+)$", audit_text, re.M) == p["exact_ordered_audit_names"] and
            re.findall(r"^import\s+(\S+)\s*$", audit_text, re.M) == [p["module"]],
            "Exact original imported declarations")
    (EVIDENCE / "ORIGINAL_IMPORTED_AUDIT.lean.txt").write_text(audit_text, encoding="utf-8")
    donor = p["compile_artifact"]
    old = receipt["compile_carrier"]
    require(donor["artifact_id"] == old["artifact_id"] == 18327163488 and
            donor["artifact_name"] == old["artifact_name"] and donor["run"] == int(old["run"]) and
            donor["head"] == old["head"] == p["original_head"] and
            donor["outer_archive"] == old["outer_archive"] and
            donor["inner_archive"] == old["package"] and
            donor["inner_archive_member_suffix"] == old["package_member"] and
            old["immutable_overwrite"] is False and old["transport"]["exit_code"] == 0 and
            old["transport"]["wall_timeout"] is False,
            "One exact original compile carrier")
    return p, receipt

def verified_normalize_archive(d, p, receipt, outer):
    donor = p["compile_artifact"]
    inner = ROOT / (donor["donor_id"] + ".tar.gz")
    with zipfile.ZipFile(outer) as archive:
        entries = archive.infolist()
        require(len(entries) == 1 and entries[0].filename == donor["inner_archive_member_suffix"],
                "Original ZIP contains only its exact inner TAR.GZ")
        unique_zip_member(archive, donor["inner_archive_member_suffix"], donor["inner_archive"], inner)
    with inner.open("rb") as handle:
        with gzip.GzipFile(fileobj=handle, mode="rb") as packed:
            unpacked = packed.read(d["max_uncompressed_tar_bytes"] + 1)
    require(len(unpacked) <= d["max_uncompressed_tar_bytes"], "Bounded original TAR decompression")
    with tarfile.open(fileobj=io.BytesIO(unpacked), mode="r:") as archive:
        members = archive.getmembers()
        require(len(members) == len({m.name for m in members}) == 5 and
                {m.name for m in members} == set(d["expected_member_paths"]) and
                all(m.isfile() and not m.name.startswith("/") and
                    ".." not in m.name.split("/") and "\\" not in m.name for m in members),
                "Exactly five unique regular original members")
        metadata_member = archive.getmember(p["compile_receipt_member"])
        require(0 <= metadata_member.size <= d["max_compile_metadata_bytes"],
                "Captured compile metadata bound")
        with archive.extractfile(metadata_member) as handle:
            metadata_raw = handle.read(metadata_member.size + 1)
        require(len(metadata_raw) == metadata_member.size, "Complete captured compile metadata")
        captured = json.loads(metadata_raw)
        require(set(captured["stages"]) == {"compile"} and
                set(captured["stages"]["compile"]) ==
                    set(receipt["stages"]["compile"]) | {"stdout", "stderr"},
                "Captured metadata precedes both later native checks")
        for key, value in captured.items():
            if key not in ("status", "stages", "exact_source_utf8"):
                require(key in receipt and receipt[key] == value,
                        "Captured original field matches saved final receipt: " + key)
        source, obj = original_compile_payload(p, receipt, archive)
        for member in members:
            path = EVIDENCE / "original_members" / member.name
            path.parent.mkdir(parents=True, exist_ok=True)
            with archive.extractfile(member) as handle:
                data = handle.read(member.size + 1)
            require(len(data) == member.size, "Complete exact original member")
            path.write_bytes(data)
    return source, obj, inner

def restore_original_normalize(d, imports, evidence, ready, get_blob, api_json, download):
    global ROOT, EVIDENCE, M, _ENTERED, _COUNTS, _ACTIVE_ARTIFACT
    global _GET_BLOB, _API_JSON, _DOWNLOAD
    require(not _ENTERED, "One COPY1 entry per original native batch")
    _ENTERED = True
    ROOT = EVIDENCE = Path(evidence)
    ROOT.mkdir(exist_ok=False)
    M = d
    _GET_BLOB, _API_JSON, _DOWNLOAD = get_blob, api_json, download
    _COUNTS = {key: 0 for key in (
        "new_external_archive_acquisition_attempts", "artifact_metadata_requests",
        "artifact_redirect_requests", "bounded_public_download_attempts",
        "new_external_archive_acquisitions", "providers_installed",
        "source_compiler_invocations", "provider_compiler_invocations",
        "imported_type_audit_invocations", "official_checker_invocations",
        "existing_guard_1_through_22_endpoint_rereads", "new_full_public_type_credit")}
    write_json("DESCRIPTOR.json", d)
    try:
        p, receipt = validate_original_normalize(d, ready)
        require(p["module"] not in ready, "No original provider replacement")
        _ACTIVE_ARTIFACT = p["compile_artifact"]["artifact_id"]
        _STARTED_ARTIFACTS.add(_ACTIVE_ARTIFACT)
        record_request("new_external_archive_acquisition_attempts")
        outer = download_exact_donor(p["compile_artifact"])
        source, obj, inner = verified_normalize_archive(d, p, receipt, outer)
        checked(source, p["source"], "Original source bytes")
        checked(obj, p["object"], "Original object bytes")
        require(re.findall(r"^import\s+(\S+)\s*$", source.decode("utf-8"), re.M) == p["imports"],
                "Exact original source imports")
        stem = p["module"].replace(".", "/")
        dest_source, dest_object = Path(imports) / (stem + ".lean"), Path(imports) / (stem + ".olean")
        require(not dest_source.exists() and not dest_object.exists(), "Fresh isolated original destinations")
        dest_source.parent.mkdir(parents=True, exist_ok=True)
        dest_source.write_bytes(source)
        dest_object.write_bytes(obj)
        retained_source, retained_object = "sources/" + stem + ".lean", "objects/" + stem + ".olean"
        for name, raw in ((retained_source, source), (retained_object, obj)):
            path = EVIDENCE / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
        check_file(dest_source, p["source"], "Installed unchanged original source")
        check_file(dest_object, p["object"], "Installed unchanged original object")
        record_request("providers_installed")
        row = {"module": p["module"], "source": p["source"], "object": p["object"],
            "imports": p["imports"], "kind": "ROOT361_ORIGINAL_NAMED_AUDITS",
            "status": "RESTORED_EXACT_ORIGINAL_THREE_STAGE_PASS",
            "original_receipt": d["original_receipt"],
            "original_verification_scope": p["verification_scope"],
            "original_ordered_audits": p["recorded_audit_reports"],
            "original_runtime": p["original_runtime"],
            "retained_source_path": retained_source, "retained_object_path": retained_object,
            "exact_original_outer_archive": {"path": outer.name, "pin": file_identity(outer)},
            "exact_original_inner_archive": {"path": inner.name, "pin": file_identity(inner)},
            "new_external_archive_acquisitions": 1, "new_full_public_type_credit": 0,
            "source_compiler_invocations": 0, "provider_compiler_invocations": 0,
            "imported_type_audit_invocations": 0, "official_checker_invocations": 0,
            "existing_guard_1_through_22_endpoint_rereads": 0,
            "historical_registry_or_ledger_writes": 0}
        result = {"schema": "P196_GUARD23_RUN_NORMALIZE_COPY_RESULT_V1",
            "status": "COMPLETE_EXACT_COPY_ONLY", "copies": [row], "counts": dict(_COUNTS),
            "source_and_object_bytes_unchanged": True, "new_object_and_archives_full_cloud_bytes": True}
        write_json("COPY_ONLY_RUN_NORMALIZE_RESULT.json", result)
        return row, result, dict(_COUNTS)
    except Exception as exc:
        write_json("COPY_ONLY_RUN_NORMALIZE_FAILURE.json", {
            "schema": "P196_GUARD23_RUN_NORMALIZE_COPY_FAILURE_V1", "status": "COPY_FAILED_NO_SOURCE_ENTRY",
            "error_type": type(exc).__name__, "message": str(exc), "counts": dict(_COUNTS),
            "automatic_retry_allowed": False})
        raise

def download_exact_donor(donor):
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
    request = urllib.request.Request(
        API + "/actions/artifacts/" + str(donor["artifact_id"]) + "/zip",
        headers={"Authorization": "Bearer " + TOKEN, "User-Agent": "FFBA-Whole-C-original-check"})
    location = None
    record_request("artifact_redirect_requests")
    try:
        urllib.request.build_opener(NoRedirect).open(request, timeout=120)
    except urllib.error.HTTPError as exc:
        if exc.code in (301, 302, 303, 307, 308):
            location = exc.headers.get("Location")
        else:
            observe_http_failure(exc)
            raise RuntimeError("Donor redirect HTTP " + str(exc.code))
    if not location or not location.startswith("https://"):
        raise RuntimeError("Missing secure donor redirect")
    destination = ROOT / ("donor-" + donor["donor_id"] + ".zip")
    # Never persist the signed redirect or forward the Authorization header.
    download_public(location, destination, expected)
    return destination

