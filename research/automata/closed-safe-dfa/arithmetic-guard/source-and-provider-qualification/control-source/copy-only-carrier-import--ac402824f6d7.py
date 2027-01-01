"""Disabled exact three-provider COPY_ONLY_CARRIER_IMPORT.
No main block, compiler, checker, type-audit, source claim, or ref operation.
Only explicit restore_rank_carriers() may perform the three reviewed first acquisitions.
"""
import gzip
import hashlib
import io
import json
from pathlib import Path
import re
import shutil
import tarfile
import time
import urllib.error
import urllib.request
import zipfile

REPO = "taco-jpg/p196-algorithm"
API = "https://api.github.com/repos/" + REPO
PASS = "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
DESCRIPTOR_PIN = {"git_blob":"ebd7f82193e1766def7a40c49c6ed17439a636d7","bytes":34307,"sha256":"0c1e1f86ced6895cefe929d3135c2b9693f9d88485f9cf2ae7f1330c1045c927"}
ARTIFACT_IDS = (18347819412, 18348108675, 18355108777)
MODULES = ("P196.CarrySwitchGlobalRank", "P196.CarrySwitchOriginalGlobalRank",
           "P196.CarrySwitchGlobalRankTransport")
ROOT = EVIDENCE = CONTEXT = TOKEN = M = None
PROVIDER_PINS = {}
INITIAL_PROVIDER_MODULES = set()
RECEIPT_CACHE = {}
NETWORK_BLOCKED = None
_STARTED = False
_READ_BLOB = _API_JSON = _DOWNLOAD = None
_TEXT_PINS = {}
_TEXT_BYTES = {}
_COUNTS = {}
_STARTED_ARTIFACTS = set()
_METADATA_IDS = set()
_ACTIVE_ARTIFACT = None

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

def blob(sha):
    pin = _TEXT_PINS.get(sha)
    if pin is None:
        raise RuntimeError("Original text pin is outside the reviewed descriptor")
    data = _READ_BLOB(pin)
    if not isinstance(data, bytes):
        raise RuntimeError("Immutable text reader must return bytes")
    checked(data, pin, "Exact reviewed original text")
    _TEXT_BYTES[sha] = data
    return data

def module_path(module, suffix):
    if not re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", module):
        raise RuntimeError("Invalid project module path")
    return CONTEXT.joinpath(*module.split(".")).with_suffix(suffix)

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

def pinned_json(pin, label):
    if not all(k in pin for k in ("git_blob", "bytes", "sha256")):
        raise RuntimeError(label + ": incomplete immutable pin")
    if pin["git_blob"] not in RECEIPT_CACHE:
        raw = blob(pin["git_blob"])
        checked(raw, pin, label)
        RECEIPT_CACHE[pin["git_blob"]] = (json.loads(raw), raw)
    value, raw = RECEIPT_CACHE[pin["git_blob"]]
    checked(raw, pin, label)
    return value, raw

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

def install_provider(module, source, obj, source_expected, object_expected, imports, origin):
    si = checked(source, source_expected, module + " source")
    oi = checked(obj, object_expected, module + " object")
    if re.findall(r"^import\s+(\S+)\s*$", source.decode(), re.M) != imports:
        raise RuntimeError("Provider source import mismatch")
    sp, op = module_path(module, ".lean"), module_path(module, ".olean")
    if sp.exists() or op.exists() or module in PROVIDER_PINS:
        raise RuntimeError("Duplicate provider destination")
    sp.parent.mkdir(parents=True, exist_ok=True)
    sp.write_bytes(source)
    op.write_bytes(obj)
    PROVIDER_PINS[module] = {"source": si, "object": oi, "imports": imports, "origin": origin}
    INITIAL_PROVIDER_MODULES.add(module)
    return {"module": module, **PROVIDER_PINS[module]}

def assert_provider_integrity():
    for module, pin in PROVIDER_PINS.items():
        check_file(module_path(module, ".lean"), pin["source"], module + " source")
        check_file(module_path(module, ".olean"), pin["object"], module + " object")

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

def identity_fields_match(actual, expected, label):
    for key in ("bytes", "sha256", "git_blob"):
        if key in expected and actual.get(key) != expected[key]:
            raise RuntimeError(label + ": literal identity differs")

def validate_old_audit(reports, names):
    if [r["name"] for r in reports] != names:
        raise RuntimeError("Original receipt ordered audit-name mismatch")
    for report in reports:
        axioms = report.get("axioms", report.get("axioms_in_reported_order"))
        if not isinstance(axioms, list) or not set(axioms) <= set(M["allowed_axioms"]):
            raise RuntimeError("Original receipt audit contains unapproved axioms")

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

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def record_request(kind):
    if kind not in _COUNTS or kind not in (
            "new_external_archive_acquisition_attempts", "artifact_metadata_requests",
            "artifact_redirect_requests", "bounded_public_download_attempts",
            "new_external_archive_acquisitions", "providers_installed"):
        raise RuntimeError("Unrecognized copy-only request counter")
    _COUNTS[kind] += 1
    if _COUNTS[kind] > 3:
        raise RuntimeError("The exact three-provider request bound was exceeded")
    write_json("REQUEST_COUNTS.json", {
        "schema": "P196_GUARD22_COPY_ONLY_CARRIER_REQUESTS_V1",
        "counts": dict(_COUNTS), "started_artifact_ids": sorted(_STARTED_ARTIFACTS),
        "metadata_artifact_ids": sorted(_METADATA_IDS)})

def api(path):
    if not re.fullmatch(r"/actions/artifacts/[0-9]+", path):
        raise RuntimeError("Only the exact three new artifact metadata paths are allowed")
    artifact = int(path.rsplit("/", 1)[1])
    if artifact not in ARTIFACT_IDS or artifact != _ACTIVE_ARTIFACT or artifact in _METADATA_IDS:
        raise RuntimeError("Artifact outside the current first-acquisition allowlist")
    _METADATA_IDS.add(artifact)
    record_request("artifact_metadata_requests")
    return _API_JSON("/repos/" + REPO + path, maximum=1024 * 1024)

def download_public(url, destination, expected):
    if _ACTIVE_ARTIFACT not in ARTIFACT_IDS:
        raise RuntimeError("No exact current artifact acquisition")
    record_request("bounded_public_download_attempts")
    _DOWNLOAD(url, destination, expected, auth=False)
    check_file(destination, expected, "Exact bounded original archive download")
    record_request("new_external_archive_acquisitions")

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

def canonical_bytes(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")

def validate_rank_descriptor(d, official_runtime):
    if (d["schema"] != "P196_GUARD22_COPY_ONLY_CARRIER_IMPORT_DESCRIPTOR_V1"
            or d["status"] != "DISABLED_COPY_ONLY_COMPONENT_NO_EXECUTION"
            or d["repository"] != REPO
            or d["original_function_donor"]["git_blob"] != "4ecf65abcc51e81eaee8e81b8dc5ff3aab3d4ec3"
            or d["allowed_artifacts"] != list(ARTIFACT_IDS)
            or [p["module"] for p in d["providers"]] != list(MODULES)):
        raise RuntimeError("The exact three-provider disabled descriptor differs")
    if (d["official_runtime"] != official_runtime
            or official_runtime["executable"]["sha256"] !=
                "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
            or official_runtime["archive"]["sha256"] !=
                "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"
            or d["standard_object_catalog"]["git_blob"] !=
                "c61513526f4dbc8d56dbc2e006df20a49d046dfc"):
        raise RuntimeError("Same official Lean4.19 runtime requirement differs")
    expected = {"providers": 3, "objects": 3, "object_bytes": 469792,
                "source_bytes": 16649, "outer_archive_bytes": 182972,
                "original_named_audits": 10, "new_full_public_type_credit": 0}
    if d["counts"] != expected:
        raise RuntimeError("Exact carrier-import counts differ")
    if (len(d["text_pins"]) != 24 or len(_TEXT_PINS) != 24
            or d["allowed_axioms"] != ["propext", "Classical.choice", "Quot.sound"]):
        raise RuntimeError("Exact text authority or axiom allowlist differs")
    for i, provider in enumerate(d["providers"]):
        carrier = provider["compile_artifact"]
        if (carrier["artifact_id"] != ARTIFACT_IDS[i]
                or carrier["donor_id"] != "rank-" + str(i + 1)
                or provider["carrier_kind"] != "ORIGINAL_COMPILE_ARTIFACT_FIRST_ACQUISITION"
                or provider["saved_git_alternative_selected"] is not False
                or provider["verification_scope"] != "PUBLIC_THEOREM_AUDITS"
                or provider["proof_claim"] != "EXACT_ORDERED_AUDITED_THEOREMS_ONLY"
                or provider["imported_type_check_names"] != []
                or provider["new_full_public_type_credit"] != 0
                or provider["max_uncompressed_tar_bytes"] != 2097152):
            raise RuntimeError("Exact first-acquisition route or original audit scope differs")
        paths = [m["path"] for m in provider["members"]]
        if (len(paths) != 5 or len(set(paths)) != 5
                or set(paths) != {provider["source_member"], provider["object_member"],
                    provider["compile_receipt_member"], provider["compile_stdout_member"],
                    provider["compile_stderr_member"]}):
            raise RuntimeError("The exact five original compile members differ")
    return d

def validate_rank_receipt(provider, ready):
    receipt, _ = pinned_json(provider["original_receipt"], "Original full PASS receipt")
    adoption, _ = pinned_json(provider["original_adoption"], "Original Root qualification")
    accepted = adoption
    for key in provider["adoption_locator"]:
        accepted = accepted[key]
    checked(canonical_bytes(accepted), provider["adoption_row_digest"],
            "Exact narrower original qualification row")
    for key in ("source", "object"):
        identity_fields_match(accepted[key], provider[key], "Root accepted " + key)
    identity_fields_match(accepted["receipt"], provider["original_receipt"], "Root accepted receipt")
    adopted_audits = (provider["exact_ordered_audit_names"] if provider["module"] == MODULES[2]
                      else provider["recorded_audit_reports"])
    if accepted["audits"] != adopted_audits:
        raise RuntimeError("Original Root named-audit scope differs")
    if provider["module"] == MODULES[2] and (
            accepted["inline_axiom_audit"] != receipt["inline_axiom_audit"]
            or accepted["imported_axiom_audit"] != receipt["imported_axiom_audit"]):
        raise RuntimeError("Original third-provider complete audit reports differ")
    if (receipt["schema"] != provider["original_receipt_schema"]
            or receipt["module"] != provider["module"]
            or receipt["status"] != PASS or receipt["verification_status"] != PASS
            or receipt["invocations"] != 1
            or receipt["source_entry_claim_created"] is not True
            or receipt["compile_preserved_before_checker"] is not True
            or receipt["provider_source_objects_unchanged"] is not True
            or receipt["accepted_provider_compiles"] != 0
            or receipt["accepted_provider_replays"] != 0):
        raise RuntimeError("Original three-stage qualification is incomplete")
    for key, pin in (("source", provider["source"]), ("source_after", provider["source"]),
                     ("object", provider["object"]), ("input_manifest", provider["original_manifest"])):
        identity_fields_match(receipt[key], pin, "Original receipt " + key)
    checked(receipt["exact_source_utf8"].encode("utf-8"), provider["source"], "Original source text")
    if (receipt["imports"] != provider["imports"]
            or receipt["source_commit"] != provider["original_head"]
            or receipt["verification_scope"] != "PUBLIC_THEOREM_AUDITS"
            or receipt["proof_claim"] != "EXACT_ORDERED_AUDITED_THEOREMS_ONLY"
            or receipt["expected_existing_api_type_checks"] != []
            or receipt["imported_api_type_checks"]["names"] != []
            or receipt["imported_api_type_checks"]["passed"] is not True):
        raise RuntimeError("Original imports, source generation, or narrower audit scope differs")
    names = provider["exact_ordered_audit_names"]
    if (receipt["expected_public_theorem_audits"] != len(names)
            or receipt["expected_imported_axiom_reports"] != len(names)):
        raise RuntimeError("Original named-audit count differs")
    checked(receipt["imported_audit_source_utf8"].encode("utf-8"),
            provider["imported_audit_source"], "Original imported theorem-audit source")
    identity_fields_match(receipt["imported_api_type_checks"]["source"],
                          provider["imported_audit_source"], "Original imported audit identity")
    entry = receipt["original_entry"]
    binding = entry["binding"]
    if (str(binding["run_id"]) != str(provider["original_run_id"])
            or binding["run_attempt"] != 1 or binding["head"] != provider["original_head"]
            or binding["module"] != provider["module"] or binding["ordered_audits"] != names
            or entry["readback_complete"] is not True
            or entry["repository_write_by_runner"] is not False):
        raise RuntimeError("Original owned-entry binding differs")
    identity_fields_match(entry["binding_identity"], provider["original_binding"], "Original entry")
    identity_fields_match(binding["source"], provider["source"], "Original entry source")
    direct = [{"module": p["module"], "source": p["source"], "object": p["object"]}
              for p in entry["resolved_project_providers_before_entry"]]
    if (direct != provider["original_direct_providers"]
            or {p["module"] for p in direct} != {n for n in provider["imports"] if n.startswith("P196.")}):
        raise RuntimeError("Original direct supplier qualification differs")
    for dependency in direct:
        module = dependency["module"]
        if module not in ready:
            raise RuntimeError("An original qualified direct supplier is unavailable")
        identity_fields_match(ready[module]["source"], dependency["source"], "Current supplier source")
        identity_fields_match(ready[module]["object"], dependency["object"], "Current supplier object")
        check_file(module_path(module, ".olean"), dependency["object"], "Unchanged installed supplier")
    for key in ("runtime_integrity_before", "runtime_integrity_after"):
        runtime = receipt[key]
        if (runtime != provider["original_runtime"] or runtime["status"] != "EXACT"
                or runtime["standard_object_count"] != 1471
                or runtime["standard_catalog"] != M["standard_object_catalog"]
                or runtime["lean_sha256"] != M["official_runtime"]["executable"]["sha256"]):
            raise RuntimeError("Original official runtime identity differs")
    if not receipt["object_versions"] or receipt["object_versions"][0]["stage"] != "compile":
        raise RuntimeError("Original compiled object capture is absent")
    for version in receipt["object_versions"]:
        identity_fields_match(version["identity"], provider["object"], "Original object version")
    if set(receipt["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}:
        raise RuntimeError("Original three-stage receipt is incomplete")
    outputs = {}
    for name, stage in receipt["stages"].items():
        if (stage["exit_code"] != 0 or stage["wall_timeout"]
                or stage["status"] != "COLLECTED" or stage["process_created"] is not True):
            raise RuntimeError("Original stage was not a clean PASS")
        current = dict(stage)
        for stream in ("stdout", "stderr"):
            pin = stage[stream + "_identity"]
            data = blob(pin["git_blob"])
            checked(data, pin, "Original exact stage stream")
            current[stream] = data.decode("utf-8")
            if current[stream] != stage[stream]:
                raise RuntimeError("Original embedded stream differs from its saved bytes")
        outputs[name] = current
    if "replaying " + provider["module"] not in outputs["official_checker"]["stdout"]:
        raise RuntimeError("Original official checker module binding differs")
    for key, stage, reports in (
            ("inline_axiom_audit", "compile", provider["recorded_audit_reports"]),
            ("imported_axiom_audit", "imported_axiom_audit", provider["recorded_imported_audit_reports"])):
        actual = audit_output(outputs[stage], names)
        if (not actual["passed"] or actual != receipt[key] or actual["reports"] != reports):
            raise RuntimeError("Original clean ordered theorem-audit record differs")
        validate_old_audit(reports, names)
    carrier, donor = receipt["compile_carrier"], provider["compile_artifact"]
    for key in ("artifact_id", "artifact_name", "head", "outer_archive"):
        if carrier[key] != donor[key]:
            raise RuntimeError("Original compile carrier differs")
    if (str(carrier["run"]) != str(donor["run"]) or carrier["immutable_overwrite"] is not False
            or carrier["package"] != donor["inner_archive"]
            or carrier["package_member"] != donor["inner_archive_member_suffix"]):
        raise RuntimeError("Original exact inner carrier differs")
    write_json("original-qualifications/" + provider["source"]["git_blob"] + ".json", receipt)
    return receipt

def verified_compile_archive(provider, receipt, outer):
    donor = provider["compile_artifact"]
    inner = ROOT / (donor["donor_id"] + ".tar.gz")
    with zipfile.ZipFile(outer) as archive:
        entries = archive.infolist()
        if len(entries) != 1 or entries[0].filename != donor["inner_archive_member_suffix"]:
            raise RuntimeError("Original compile ZIP must contain exactly its pinned inner archive")
        unique_zip_member(archive, donor["inner_archive_member_suffix"], donor["inner_archive"], inner)
    with inner.open("rb") as handle:
        with gzip.GzipFile(fileobj=handle, mode="rb") as packed:
            unpacked = packed.read(provider["max_uncompressed_tar_bytes"] + 1)
    if len(unpacked) > provider["max_uncompressed_tar_bytes"]:
        raise RuntimeError("Original inner TAR exceeds the explicit decompression bound")
    with tarfile.open(fileobj=io.BytesIO(unpacked), mode="r:") as archive:
        entries = archive.getmembers()
        expected = {m["path"]: m["identity"] for m in provider["members"]}
        if len(entries) != 5 or len({m.name for m in entries}) != 5 or {m.name for m in entries} != set(expected):
            raise RuntimeError("Original inner TAR must contain exactly five unique pinned members")
        for member in entries:
            if (not member.isfile() or member.name.startswith("/")
                    or ".." in member.name.split("/") or "\\" in member.name
                    or member.size != expected[member.name]["bytes"]):
                raise RuntimeError("Original compile TAR member is unsafe or has a changed size")
            handle = archive.extractfile(member)
            if handle is None:
                raise RuntimeError("Original member is unavailable")
            with handle:
                data = handle.read(member.size + 1)
            checked(data, expected[member.name], "Exact original compile member " + member.name)
        source, obj = original_compile_payload(provider, receipt, archive)
    return source, obj, inner

def restore_rank_carriers(descriptor_pin, imports, ready, evidence_root,
                          read_blob, api_json, download, token, official_runtime):
    global ROOT, EVIDENCE, CONTEXT, TOKEN, M, _READ_BLOB, _API_JSON, _DOWNLOAD
    global _TEXT_PINS, _TEXT_BYTES, _STARTED, _COUNTS, _ACTIVE_ARTIFACT
    if _STARTED:
        raise RuntimeError("This exact first-copy component cannot be entered twice")
    _STARTED = True
    if descriptor_pin != DESCRIPTOR_PIN:
        raise RuntimeError("Only the exact reviewed carrier descriptor may be selected")
    _READ_BLOB, _API_JSON, _DOWNLOAD = read_blob, api_json, download
    raw = read_blob(descriptor_pin)
    if not isinstance(raw, bytes):
        raise RuntimeError("The exact descriptor reader must return bytes")
    checked(raw, descriptor_pin, "Three-provider descriptor")
    d = json.loads(raw)
    _TEXT_PINS = {p["git_blob"]: p for p in d["text_pins"]}
    _TEXT_BYTES = {}
    M = validate_rank_descriptor(d, official_runtime)
    CONTEXT = Path(imports).resolve()
    if not CONTEXT.is_dir():
        raise RuntimeError("Existing qualified import directory is required")
    EVIDENCE = Path(evidence_root).resolve()
    EVIDENCE.mkdir(parents=True, exist_ok=False)
    ROOT = EVIDENCE / "archives"
    ROOT.mkdir(exist_ok=False)
    TOKEN = token
    _COUNTS = {
        "new_external_archive_acquisition_attempts": 0,
        "artifact_metadata_requests": 0, "artifact_redirect_requests": 0,
        "bounded_public_download_attempts": 0, "new_external_archive_acquisitions": 0,
        "providers_installed": 0, "existing_guard_1_through_21_endpoint_rereads": 0,
        "source_compiler_invocations": 0, "provider_compiler_invocations": 0,
        "imported_type_audit_invocations": 0, "official_checker_invocations": 0,
        "refs_written": 0, "new_full_public_type_credit": 0}
    restored = []
    failure = None
    try:
        for provider in d["providers"]:
            module = provider["module"]
            if module in ready or module_path(module, ".lean").exists() or module_path(module, ".olean").exists():
                raise RuntimeError("A new external provider would overwrite an existing qualification")
            receipt = validate_rank_receipt(provider, ready)
            donor = provider["compile_artifact"]
            artifact = donor["artifact_id"]
            if artifact in _STARTED_ARTIFACTS:
                raise RuntimeError("An original carrier may only be acquired once by this component")
            _ACTIVE_ARTIFACT = artifact
            _STARTED_ARTIFACTS.add(artifact)
            record_request("new_external_archive_acquisition_attempts")
            outer = download_exact_donor(donor)
            source, obj, inner = verified_compile_archive(provider, receipt, outer)
            installed = install_provider(module, source, obj, provider["source"], provider["object"],
                                         provider["imports"], "RESTORED_ROOT361_FIRST_CARRIER_IMPORT")
            assert_provider_integrity()
            retained = EVIDENCE / "objects" / Path(*module.split(".")).with_suffix(".olean")
            retained.parent.mkdir(parents=True, exist_ok=True)
            with retained.open("xb") as handle:
                handle.write(obj)
            check_file(retained, provider["object"], "Permanently retained new exact object")
            retained_source = EVIDENCE / "sources" / Path(*module.split(".")).with_suffix(".lean.txt")
            retained_source.parent.mkdir(parents=True, exist_ok=True)
            with retained_source.open("xb") as handle:
                handle.write(source)
            record = {
                "schema": "P196_GUARD22_COPY_ONLY_CARRIER_IMPORT_RECEIPT_V1",
                "module": module, "source": provider["source"], "object": provider["object"],
                "imports": provider["imports"],
                "status": "EXACT_ORIGINAL_QUALIFIED_OBJECT_COPIED_AFTER_FIRST_CARRIER_VERIFICATION",
                "kind": "ROOT361_ORIGINAL_NAMED_AUDITS",
                "original_receipt": provider["original_receipt"],
                "original_adoption": provider["original_adoption"],
                "original_adoption_locator": provider["adoption_locator"],
                "original_qualification_digest": provider["adoption_row_digest"],
                "verification_scope": provider["verification_scope"],
                "proof_claim": provider["proof_claim"],
                "original_named_audits": provider["exact_ordered_audit_names"],
                "original_full_public_type_credit": 0, "new_full_public_type_credit": 0,
                "source_compiler_invocations": 0, "provider_compiler_invocations": 0,
                "imported_type_audit_invocations": 0, "official_checker_invocations": 0,
                "existing_guard_1_through_21_endpoint_rereads": 0,
                "new_external_archive_acquisitions": 1,
                "exact_original_outer_archive": check_file(outer, donor["outer_archive"], "Original outer archive"),
                "exact_original_inner_archive": check_file(inner, donor["inner_archive"], "Original inner archive"),
                "original_member_identities": provider["members"],
                "retained_object_path": retained.relative_to(EVIDENCE).as_posix(),
                "retained_source_path": retained_source.relative_to(EVIDENCE).as_posix(),
                "new_object_cloud_bytes_must_be_emitted": True,
                "same_official_runtime_requirement": d["official_runtime"],
                "original_runtime_integrity": provider["original_runtime"],
                "historical_records_unchanged": True}
            receipt_pin = write_json("receipts/" + provider["object"]["git_blob"] + ".json", record)
            ready[module] = {"source": installed["source"], "object": installed["object"],
                             "origin": "RESTORED_ROOT361_FIRST_CARRIER_IMPORT",
                             "original_qualification": provider["original_receipt"],
                             "current_copy_receipt": receipt_pin,
                             "verification_scope": "PUBLIC_THEOREM_AUDITS"}
            restored.append(record)
            record_request("providers_installed")
            _ACTIVE_ARTIFACT = None
        assert_provider_integrity()
        expected = {
            "new_external_archive_acquisition_attempts": 3,
            "artifact_metadata_requests": 3, "artifact_redirect_requests": 3,
            "bounded_public_download_attempts": 3, "new_external_archive_acquisitions": 3,
            "providers_installed": 3, "existing_guard_1_through_21_endpoint_rereads": 0,
            "source_compiler_invocations": 0, "provider_compiler_invocations": 0,
            "imported_type_audit_invocations": 0, "official_checker_invocations": 0,
            "refs_written": 0, "new_full_public_type_credit": 0}
        if _COUNTS != expected or sum(r["object"]["bytes"] for r in restored) != 469792:
            raise RuntimeError("Completed copy-only accounting differs")
        return ready, restored
    except Exception as exc:
        failure = type(exc).__name__
        raise
    finally:
        _ACTIVE_ARTIFACT = None
        write_json("COPY_ONLY_CARRIER_IMPORT_RESULT.json", {
            "schema": "P196_GUARD22_COPY_ONLY_CARRIER_IMPORT_RESULT_V1",
            "status": "COMPLETE_EXACT_COPY_ONLY" if failure is None and len(restored) == 3
                      else "INCOMPLETE_COPY_ONLY_NO_SOURCE_ENTRY",
            "descriptor": descriptor_pin, "counts": dict(_COUNTS),
            "artifact_ids_started": sorted(_STARTED_ARTIFACTS),
            "copies": restored, "failure_class": failure,
            "old_guard_records_unchanged": True,
            "no_new_theorem_or_full_public_type_credit": True,
            "all_new_object_bytes_retained_and_required_in_cloud": True,
            "no_signed_urls_or_tokens_recorded": True})

