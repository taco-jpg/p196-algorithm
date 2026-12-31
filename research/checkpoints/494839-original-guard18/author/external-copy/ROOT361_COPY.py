"""Inert exact Root361 provider-copy component. No source or checker entry.

Explicit restore_root361_cofinal_copy() is the only operational entry.
Original named-audit scopes remain distinct from full public-type audits.
"""
import base64
import hashlib
import json
import os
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
PINNED_RUNTIME = {"version": "4.19.0", "lean_binary_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"}
PINNED_CHECKER = {"commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f"}
ROOT = EVIDENCE = CONTEXT = TOKEN = M = PROVIDERS = None
PROVIDER_PINS = {}
INITIAL_PROVIDER_MODULES = set()
RECEIPT_CACHE = {}
NETWORK_BLOCKED = None
_STARTED = False
_READ_BLOB = _API_JSON = _DOWNLOAD = None
_TEXT_PINS = {}
_TEXT_BYTES = {}
_DONOR_IDS = set()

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

def download_public(url, destination, expected):
    # The inherited bounded downloader sends no Authorization on this request.
    _DOWNLOAD(url, destination, expected, auth=False)
    check_file(destination, expected, "Exact bounded original archive download")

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

def validate_owned_receipt(provider):
    allowed_originals = {
        "bb90267f85a8774053fcc95531607391457a2436": ("P196.CarrySwitchBalance", "9112cb39a8e527901297ac3d214a1164cb9a9a8a", 18317142572),
        "4729b437f784f237687e56204adef450caee6c32": ("P196.CarrySwitchPrefixSum", "12844171d74af140622b95df4a7e43dbe72e7bcc", 18316793478),
        "cc0f170950e7ade70ebe64c1d1570c5697d83b7b": ("P196.CarrySwitchForwardCones", "7855559376aa44ebb1a94970d05a7cf8fa4b905d", 18316933028),
        "30fef4ed6d472f73dbb85e7fb56fc90091ae4095": ("P196.CarrySwitchDifferencePropagation", "60700709964d5c99786180163ac713a59c5b4cb3", 18321815245),
        "a0fd35581f59b99e08f496b3e7e133e80b203eb7": ("P196.CarrySwitchSeedBound", "186ec3a3dfda0b30331415f3ba85289a981919e5", 18321279679),
        "d05e29f7bd6ab0336c79120eda2230770d7e8a8b": ("P196.CarrySwitchFiniteBoundary", "86c4ebe53ad1f691e9176f483b1188e799c580cf", 18322092745),
        "c0308180bbb93a96b7f07de38ba880661b148277": ("P196.CarrySwitchPhysicalEvolution", "fe7a5c2dad768f4c4a1ba26f5d0e08d348caeaa0", 18321533495),
        "36741388b47788e7bcd7f7e9f1408db1fcb952de": ("P196.CarrySwitchPhysicalWindows", "718341ba0483d4985a41ed3c9e50fcdbd276cd01", 18322990761),
        "941f01c0e89f0d07a77418ab60e3285529746528": ("P196.CarrySwitchPhysicalSeeds", "6041b342be6aa1e99ddb18448d5e8970b7dd2975", 18323324441),
        "75326d41c3f3d568cc32e86bc9aa5cdeb5f3e49d": ("P196.SaturatedProfile.TemplateStep", "d34914daf15ee6eea6e9a0dd7a05241ebd5a6735", 18324366945),
        "a0fa204aff6e76d73d00cccef5443d6d88ca8b91": ("P196.CarrySwitchOriginalBoundary", "bea43934ef4ba965073745570e9203a7afd2c7e8", 18326214186),
        "c6e1403c609d9d4a4e7f5b9a59ea410be20a7c22": ("P196.RunLengthDynamics.ThreeRun.Normalize", "29963b4968b0366f4e441a00414e07401c4dac78", 18326538697),
        "605068b57b0772dc6afb2b677d14166c5d01e0ee": ("P196.RunLengthDynamics.ThreeRun.Count", "0ab6d724ca7fa26e4b143598201663f7ede963e3", 18326598780),
        "18a5ec572ebfc07795d10633a191837ed64d9813": ("P196.CarrySwitchCofinalProfile", "79576aa682bf324db0066975a8e5d3ff6d39abe1", 18327681587),
        "fbf74dda9d7c030696a5b3f0e2dae4d0e1409a36": ("P196.CarrySwitchCofinalMaximal", "fab06b1ebe18926a76d1830193a6a78cc9c3aafc", 18328086994),
        "37977a8d0f4d737be8c148023c42cf9c41c09e2c": ("P196.CarrySwitchOriginalRuns", "fe131fb981c2f1860e9fd3fde6cac55ce899b60b", 18329096939),
        "7a970561d4f44635c1f3d91defb3c8a881d080f3": ("P196.CarrySwitchCofinalRuns", "97f18c62d74c276b8dba598e860bcf950f391bdc", 18330498262),
        "3eeb9b5e0d56417f57d3563ff201cf6f448e5885": ("P196.CarrySwitchMaximalRuns", "e65f46ab06bfa59a332f1b96bbab067c5299ef14", 18329774865),
    }
    expected = allowed_originals.get(provider["source"]["git_blob"])
    binding = (provider["module"], provider["receipt"]["git_blob"],
               provider["compile_artifact"]["artifact_id"])
    if expected is None or binding != expected:
        raise RuntimeError("Only the eighteen exact original FULL PASS providers are permitted")
    receipt, _ = pinned_json(provider["receipt"], "Exact original complete PASS receipt")
    runtime, _ = pinned_json(provider["runtime_receipt"], "Exact original runtime receipt")
    if receipt["schema"] != "FFBA_ROOT361_ORIGINAL_TARGET_V1" or receipt["module"] != provider["module"]:
        raise RuntimeError("Original PASS schema or module differs")
    if (receipt["status"] != PASS or receipt["verification_status"] != PASS or receipt["invocations"] != 1
            or receipt["source_entry_claim_created"] is not True
            or receipt["compile_preserved_before_checker"] is not True
            or receipt["provider_source_objects_unchanged"] is not True
            or receipt["accepted_provider_compiles"] != 0 or receipt["accepted_provider_replays"] != 0):
        raise RuntimeError("Original provider lacks complete immutable three-gate PASS")
    for key, expected in (("source", provider["source"]), ("source_after", provider["source"]),
                          ("object", provider["object"]), ("input_manifest", provider["original_manifest"])):
        identity_fields_match(receipt[key], expected, "Original provider " + key)
    if receipt["imports"] != provider["imports"] or receipt["source_commit"] != provider["original_head"]:
        raise RuntimeError("Original provider imports or head differ")
    entry = receipt["original_entry"]
    if (str(entry["run_id"]) != str(provider["original_run_id"]) or entry["attempt"] != 1
            or entry["head"] != provider["original_head"]
            or entry["claim_tag"] != "evidence/ffba-original-entry-" + provider["source"]["git_blob"]):
        raise RuntimeError("Original source-entry binding differs")
    identity_fields_match(entry["source"], provider["source"], "Original claimed source")
    identity_fields_match(entry["manifest"], provider["original_manifest"], "Original claimed manifest")
    if (runtime["lean"]["sha256"] != PINNED_RUNTIME["lean_binary_sha256"]
            or runtime["checker_commit"] != PINNED_CHECKER["commit"] or runtime["standard_objects"] != 1471
            or runtime["standard_object_catalog"] != M["standard_object_catalog"]):
        raise RuntimeError("Original provider runtime/checker/standard binding differs")
    for key in ("runtime_integrity_before", "runtime_integrity_after"):
        bound = receipt[key]
        if (bound["status"] != "EXACT" or bound["standard_object_count"] != 1471
                or bound["standard_catalog"] != M["standard_object_catalog"]
                or bound["lean_sha256"] != PINNED_RUNTIME["lean_binary_sha256"]
                or bound["checker_identity"] != runtime["checker"]):
            raise RuntimeError("Original provider runtime integrity is incomplete")
    versions = receipt["object_versions"]
    if not versions or versions[0]["stage"] != "compile":
        raise RuntimeError("Original compiled object capture is absent")
    for version in versions:
        identity_fields_match(version["identity"], provider["object"], "Captured original object")
    if set(receipt["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}:
        raise RuntimeError("Original provider stages are incomplete")
    streams, outputs = {}, {}
    for key, stage in receipt["stages"].items():
        if (stage["exit_code"] != 0 or stage["wall_timeout"] or stage["status"] != "COLLECTED"
                or stage["process_created"] is not True):
            raise RuntimeError("Original provider stage failed: " + key)
        output = dict(stage)
        for stream in ("stdout", "stderr"):
            pin = stage[stream + "_identity"]
            if pin["git_blob"] not in streams:
                raw = blob(pin["git_blob"])
                checked(raw, pin, "Original stage " + stream)
                streams[pin["git_blob"]] = raw.decode()
            output[stream] = streams[pin["git_blob"]]
        outputs[key] = output
    if "replaying " + provider["module"] not in outputs["official_checker"]["stdout"]:
        raise RuntimeError("Original checker module output differs")
    inline_names = provider["exact_ordered_audit_names"]
    inline_reports = provider["recorded_audit_reports"]
    imported_names, imported_reports = inline_names, inline_reports
    canonical_original_apis = {
        "75326d41c3f3d568cc32e86bc9aa5cdeb5f3e49d": [
            "Agent109.normalize", "Agent109.norm", "Agent109.carryWord",
            "Agent109.normalize_eq_norm", "Agent109.norm_append", "Agent109.kOf",
            "Agent109.tOf", "Agent109.norm_band_tail", "Agent109.norm_band"],
        "c6e1403c609d9d4a4e7f5b9a59ea410be20a7c22": ["PaperThreeRun.three"],
        "605068b57b0772dc6afb2b677d14166c5d01e0ee": [
            "PaperThreeRun.runCount", "PaperThreeRun.runCount_cons", "PaperThreeRun.Run",
            "PaperThreeRun.Reduced", "PaperThreeRun.expand", "PaperThreeRun.reduced_exists",
            "PaperThreeRun.runCount_expand"],
    }
    exact_api_names = canonical_original_apis.get(provider["source"]["git_blob"])
    if exact_api_names is not None:
        canonical_source = receipt.get("exact_source_utf8")
        if canonical_source is None:
            canonical_source = blob(provider["source"]["git_blob"]).decode()
        checked(canonical_source.encode(), provider["source"], "Original canonical source audit scope")
        imported_names = provider["exact_ordered_imported_audit_names"]
        imported_reports = provider["recorded_imported_audit_reports"]
        expected_script = "import " + provider["module"] + "\n\n" + "\n\n".join(
            "#check @" + name + "\n#print axioms " + name for name in exact_api_names) + "\n"
        if (inline_names or inline_reports or imported_names != exact_api_names
                or provider["imported_type_check_names"] != exact_api_names
                or provider["source_inline_audit_count"] != 0
                or provider["existing_imported_api_audit_count"] != len(exact_api_names)
                or provider["canonical_new_mathematics_credit"] != 0
                or provider["verification_scope"] != "EXISTING_CANONICAL_SOURCE_VALIDATION"
                or receipt["verification_scope"] != "EXISTING_CANONICAL_SOURCE_VALIDATION"
                or receipt["canonical_new_mathematics_credit"] != 0
                or receipt["expected_public_theorem_audits"] != 0
                or receipt["expected_imported_axiom_reports"] != len(exact_api_names)
                or receipt["expected_existing_api_type_checks"] != exact_api_names
                or receipt["imported_api_type_checks"]["names"] != exact_api_names
                or receipt["imported_api_type_checks"]["passed"] is not True
                or provider["imported_audit_source_utf8"] != expected_script
                or receipt["imported_audit_source_utf8"] != expected_script
                or re.findall(r"^\s*#print\s+axioms\s+\S+\s*$", canonical_source, re.M)):
            raise RuntimeError("Exact original zero-inline and separate imported canonical API scope differs")
        checked(expected_script.encode(), provider["imported_audit_source_identity"], "Original canonical imported script")
        identity_fields_match(receipt["imported_api_type_checks"]["source"],
                              provider["imported_audit_source_identity"], "Original canonical type-check script")
    elif not inline_names:
        raise RuntimeError("An ordinary original theorem provider cannot silently omit its source audits")
    for key, stage, names, reports in (
            ("inline_axiom_audit", "compile", inline_names, inline_reports),
            ("imported_axiom_audit", "imported_axiom_audit", imported_names, imported_reports)):
        audit = receipt[key]
        actual = audit_output(outputs[stage], names)
        if (audit["passed"] is not True or not actual["passed"]
                or actual["reports"] != reports or audit["reports"] != actual["reports"]
                or audit["expected"] != names):
            raise RuntimeError("Original ordered provider audits differ")
        validate_old_audit(actual["reports"], names)
    carrier, donor = receipt["compile_carrier"], provider["compile_artifact"]
    if (carrier["artifact_id"] != donor["artifact_id"] or carrier["artifact_name"] != donor["artifact_name"]
            or str(carrier["run"]) != str(donor["run"]) or carrier["head"] != donor["head"]
            or carrier["outer_archive"] != donor["outer_archive"] or carrier["package"] != donor["inner_archive"]
            or carrier["package_member"] != donor["inner_archive_member_suffix"]):
        raise RuntimeError("Original emitted-object carrier differs")
    initial = {p["module"]: p for p in PROVIDERS["accepted_pairs"] + PROVIDERS["compiled_proof_providers"] + PROVIDERS["native_inline_providers"]}
    direct = entry["direct_project_providers"]
    project_imports = {name for name in provider["imports"] if name.startswith("P196.")}
    if set(direct) != project_imports:
        raise RuntimeError("Original direct project dependency set differs")
    for module, binding in direct.items():
        current = initial[module]
        identity_fields_match(binding["source"], current["source"], "Original dependency source")
        identity_fields_match(binding["object"], current["object"], "Original dependency object")
        if binding["imports"] != current["imports"]:
            raise RuntimeError("Original dependency imports differ")
    write_json("owned-original-pass/" + provider["source"]["git_blob"] + "-final-receipt.json", receipt)
    write_json("owned-original-pass/" + provider["source"]["git_blob"] + "-runtime-receipt.json", runtime)
    return receipt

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


def api(path):
    if not re.fullmatch(r"/actions/artifacts/[0-9]+", path):
        raise RuntimeError("Only exact original artifact metadata is permitted")
    if int(path.rsplit("/", 1)[1]) not in _DONOR_IDS:
        raise RuntimeError("Original artifact is outside the reviewed nineteen donors")
    return _API_JSON("/repos/" + REPO + path, maximum=1024 * 1024)


def validate_copy_descriptor(descriptor):
    if (descriptor["schema"] != "P196_ROOT494839_ROOT361_COFINAL_COPY_DESCRIPTOR_V1"
            or descriptor["status"] != "DISABLED_COPY_ONLY_COMPONENT_NO_EXECUTION"
            or descriptor["plan"]["git_blob"] != "48b69c0cdb25ad2e4aa95f535ba174d1d5541a36"
            or descriptor["original_controller"]["git_blob"] != "4328701b5f78db5bdedc1ac1c19e7c117bf5af64"
            or descriptor["original_manifest"]["git_blob"] != "d895652027b6c91e5fdb856bfd65cab88fa49166"):
        raise RuntimeError("Exact reviewed copy-only preparation differs")
    plan, _ = pinned_json(descriptor["plan"], "Root exact twenty-two-module import plan")
    catalogue, _ = pinned_json(descriptor["provider_catalogue"], "Original twenty-provider catalogue")
    selected, _ = pinned_json(descriptor["selected_source_catalogue"], "Original four-source selection")
    routes, _ = pinned_json(descriptor["selected_copy_routes"], "Original four full-PASS copy routes")
    adoption, _ = pinned_json(descriptor["original_adoption"], "Root original four-source adoption")
    old_manifest, _ = pinned_json(descriptor["original_manifest"], "Original executed manifest")
    authority, _ = pinned_json(descriptor["accepted_authority"], "Original accepted-pair authority")
    index, _ = pinned_json(descriptor["provider_archive_index"], "Original provider archive index")
    expected_inputs = {"provider_catalog": "provider_catalogue",
                       "selected_source_catalog": "selected_source_catalogue",
                       "adoption": "original_adoption", "copy_routes": "selected_copy_routes"}
    for old_key, current_key in expected_inputs.items():
        if plan["root361"][old_key] != descriptor[current_key]:
            raise RuntimeError("Root original authority pin differs")
    if (plan["counts"] != {"needed": 22, "current_exact_overlap": 1,
                          "new_qualified_objects": 21, "new_object_bytes": 8934672}
            or plan["exact_overlap"] != descriptor["overlap"]
            or plan["root_module"] != "P196.CarrySwitchMaximalRuns"
            or catalogue["count"] != 20
            or len(catalogue["accepted_pairs"]) != 3
            or len(catalogue["compiled_proof_providers"]) != 16
            or len(catalogue["native_inline_providers"]) != 1
            or len(catalogue["donors"]) != 17
            or plan["original_archive_donors"] != catalogue["donors"]
            or catalogue["accepted_authority"] != descriptor["accepted_authority"]
            or catalogue["cache_index"] != descriptor["provider_archive_index"]):
        raise RuntimeError("Original provider and authority counts differ")
    selected_names = ["P196.CarrySwitchCofinalRuns", "P196.CarrySwitchMaximalRuns"]
    if descriptor["selected_route_modules"] != selected_names or routes["count"] != 4:
        raise RuntimeError("Only the two original required selected modules may be appended")
    added = [p for p in routes["providers"] if p["module"] in selected_names]
    if [p["module"] for p in added] != selected_names:
        raise RuntimeError("Required original selected routes are missing or duplicated")
    for provider in added:
        choice = [x for x in selected["sources"] if x["module"] == provider["module"]]
        accepted = [x for x in adoption["results"] if x["module"] == provider["module"]]
        if len(choice) != 1 or len(accepted) != 1:
            raise RuntimeError("Original selected or adopted row is not unique")
        choice, accepted = choice[0], accepted[0]
        if (choice["source_identity"] != provider["source"]
                or choice["imports"] != provider["imports"]
                or choice["exact_ordered_audit_names"] != provider["exact_ordered_audit_names"]
                or accepted["source"] != provider["source"]
                or accepted["object"] != provider["object"]
                or accepted["receipt"] != provider["receipt"]
                or accepted["status"] != PASS or accepted["source_invocations"] != 1
                or accepted["exact_ordered_audits"] != provider["recorded_audit_reports"]
                or provider["verification_scope"] != "PUBLIC_THEOREM_AUDITS"
                or provider["imported_type_check_names"] != []
                or provider["existing_imported_api_audit_count"] != 0):
            raise RuntimeError("Exact selected-source adoption or narrower audit scope differs")
        checked(choice["full_source_utf8"].encode(), provider["source"], "Original selected source")
    providers = {
        "accepted_pairs": catalogue["accepted_pairs"],
        "compiled_proof_providers": catalogue["compiled_proof_providers"] + added,
        "native_inline_providers": catalogue["native_inline_providers"],
        "donors": catalogue["donors"] + [p["compile_artifact"] for p in added],
    }
    rows = providers["accepted_pairs"] + providers["compiled_proof_providers"] + providers["native_inline_providers"]
    by_module = {p["module"]: p for p in rows}
    plan_rows = {p["module"]: p for p in plan["providers"]}
    if len(rows) != len(by_module) or len(by_module) != 22 or set(by_module) != set(plan_rows):
        raise RuntimeError("The exact original provider cone differs")
    for module, provider in by_module.items():
        planned = plan_rows[module]
        original = dict(planned["original_provider_record"])
        original.pop("origin_group", None)
        if original != provider:
            raise RuntimeError("Whole original provider record differs: " + module)
        for key in ("source", "object", "imports"):
            if planned[key] != provider[key]:
                raise RuntimeError("Root plan projection differs: " + module + " " + key)
        if planned["reuse_current_object"] != (module == descriptor["overlap"]["module"]):
            raise RuntimeError("Original Foundation overlap classification differs")
    foundation = by_module[descriptor["overlap"]["module"]]
    if (foundation["source"]["git_blob"] != descriptor["overlap"]["source"]
            or foundation["object"]["git_blob"] != descriptor["overlap"]["object"]
            or foundation["verification_scope"] != "ORIGINAL_NATIVE_COMPILATION_AND_126_INLINE_AXIOMS_ONLY"
            or foundation["separate_official_checker"] is not False
            or foundation["independent_imported_audit"] is not False):
        raise RuntimeError("Existing Foundation identity or native-only scope differs")
    order = descriptor["topological_modules"]
    if len(order) != 22 or set(order) != set(by_module):
        raise RuntimeError("Exact topological copy order differs")
    available = set()
    for module in order:
        if any(dep.startswith("P196.") and dep not in available for dep in by_module[module]["imports"]):
            raise RuntimeError("Original direct provider imports are not closed topologically")
        available.add(module)
    copy_modules = [m for m in order if m != foundation["module"]]
    if (descriptor["copy_modules"] != copy_modules
            or sum(by_module[m]["object"]["bytes"] for m in copy_modules) != 8934672):
        raise RuntimeError("Exact twenty-one copied identities or byte count differs")
    donors = providers["donors"]
    if (len(donors) != 19 or len({d["donor_id"] for d in donors}) != 19
            or len({d["artifact_id"] for d in donors}) != 19
            or sum(d["outer_archive"]["bytes"] for d in donors) != 135609467):
        raise RuntimeError("Exact nineteen original archive identities differ")
    donor_map = {d["donor_id"]: d for d in donors}
    for provider in providers["compiled_proof_providers"]:
        if donor_map[provider["donor_id"]] != provider["compile_artifact"]:
            raise RuntimeError("Whole original compile donor differs")
    if (authority["schema"] != "p196-current-native-accepted-core958/v1"
            or authority["accepted_count"] != 958
            or index["schema"] != "FFBA_COPIED_PROVIDER_ARTIFACT_INDEX_V1"
            or index["status"] != "COPY_ONLY_HASH_MATCHED_NO_NEW_ACCEPTANCE"
            or index["provider_count"] != 471 or index["member_count"] != 942
            or index["uncompressed_bytes"] != 395118730):
        raise RuntimeError("Original accepted authority or provider index differs")
    for provider in providers["accepted_pairs"]:
        accepted_rows = [x for x in authority["pairs"] if x["module"] == provider["module"]]
        index_rows = [x for x in index["pairs"] if x["module"] == provider["module"]]
        if len(accepted_rows) != 1 or len(index_rows) != 1:
            raise RuntimeError("Original accepted archive row is not unique")
        accepted_row, index_row = accepted_rows[0], index_rows[0]
        if (accepted_row["imports"] != provider["imports"]
                or accepted_row["source_sha256"] != provider["source"]["sha256"]
                or accepted_row["object_sha256"] != provider["object"]["sha256"]
                or provider["accepted_authority"] != descriptor["accepted_authority"]
                or index["inner_archive"] != donor_map[provider["donor_id"]]["inner_archive"]):
            raise RuntimeError("Original accepted pair authority differs")
        for kind in ("source", "object"):
            identity_fields_match(index_row[kind], provider[kind], "Original indexed accepted pair")
            if index_row[kind]["member"] != provider[kind + "_member_suffix"]:
                raise RuntimeError("Original indexed member differs")
    if old_manifest["allowed_axioms"] != ["propext", "Classical.choice", "Quot.sound"]:
        raise RuntimeError("Original axiom policy differs")
    if old_manifest["standard_object_catalog"] != {
            "bytes": 260922, "git_blob": "c61513526f4dbc8d56dbc2e006df20a49d046dfc",
            "sha256": "1d198ecde5ae55fdd7521636170a2a559df51d24556763665aa13fbdb01aa4c2"}:
        raise RuntimeError("Original standard-library identity differs")
    return plan, providers, old_manifest, by_module

def restore_root361_cofinal_copy(descriptor_pin, imports, ready, evidence_root,
                                  get_blob, api_json, download, token):
    """Copy twenty-one original objects without invoking Lean or a checker.

    The three callbacks have the unchanged bounded Guard17 interfaces.
    A separately reviewed activated runner must authorize this one-use entry.
    """
    global _STARTED, _READ_BLOB, _API_JSON, _DOWNLOAD, _TEXT_PINS, _TEXT_BYTES, _DONOR_IDS
    global ROOT, EVIDENCE, CONTEXT, TOKEN, M, PROVIDERS, PROVIDER_PINS, INITIAL_PROVIDER_MODULES
    if _STARTED:
        raise RuntimeError("This exact copy component is one-use; no automatic retry")
    _STARTED = True
    if not all(callable(x) for x in (get_blob, api_json, download)) or not token:
        raise RuntimeError("The reviewed read-only transport interfaces are required")
    _READ_BLOB, _API_JSON, _DOWNLOAD, TOKEN = get_blob, api_json, download, token
    descriptor_raw = get_blob(descriptor_pin)
    checked(descriptor_raw, descriptor_pin, "Exact frozen copy descriptor")
    descriptor = json.loads(descriptor_raw)
    pins = descriptor["text_pins"]
    if not isinstance(pins, list) or len(pins) != 67:
        raise RuntimeError("Exact original text-input catalogue differs")
    _TEXT_PINS = {}
    _TEXT_BYTES = {}
    for pin in pins:
        if (set(("git_blob", "bytes", "sha256")) - set(pin)
                or not re.fullmatch(r"[0-9a-f]{40}", pin["git_blob"])
                or not re.fullmatch(r"[0-9a-f]{64}", pin["sha256"])
                or type(pin["bytes"]) is not int or not 0 <= pin["bytes"] <= 8 * 1024**2
                or pin["git_blob"] in _TEXT_PINS):
            raise RuntimeError("Invalid or duplicated bounded immutable text input")
        _TEXT_PINS[pin["git_blob"]] = pin
    if descriptor["counts"] != {
            "closure_modules": 22, "copy_modules": 21, "reuse_existing_modules": 1,
            "accepted_archive_pairs": 3, "original_three_stage_pairs": 18, "donors": 19,
            "copied_object_bytes": 8934672, "outer_download_bytes": 135609467,
            "full_public_type_audits_granted": 0}:
        raise RuntimeError("Copy-only descriptor counts differ")
    if any(value != 0 for value in descriptor["execution"].values()):
        raise RuntimeError("No mathematical execution or publication belongs to this component")
    if descriptor["transport"] != {
            "metadata_requests": 19, "archive_redirect_requests": 19,
            "bounded_public_downloads": 19, "one_attempt_per_request": True,
            "no_signed_url_persistence": True, "no_authorization_on_redirect_download": True,
            "git_binary_requests": 0, "author_original_endpoint_requests": 0}:
        raise RuntimeError("The exact read-only original transport differs")
    CONTEXT = Path(imports).resolve()
    if not CONTEXT.is_dir():
        raise RuntimeError("The caller's already-restored import directory is absent")
    ROOT = Path(evidence_root).resolve()
    ROOT.mkdir(parents=True, exist_ok=False)
    EVIDENCE = ROOT / "evidence"
    EVIDENCE.mkdir(exist_ok=False)
    (EVIDENCE / "COPY_DESCRIPTOR.original.json").write_bytes(descriptor_raw)
    plan, PROVIDERS, M, by_module = validate_copy_descriptor(descriptor)
    foundation = by_module[descriptor["overlap"]["module"]]
    if foundation["module"] not in ready:
        raise RuntimeError("The exact already-qualified Foundation must be installed first")
    for kind in ("source", "object"):
        identity_fields_match(ready[foundation["module"]][kind], foundation[kind], "Existing Foundation " + kind)
    foundation_path = module_path(foundation["module"], ".olean")
    check_file(foundation_path, foundation["object"], "Already-installed exact Foundation")
    if any(module in ready or module_path(module, ".lean").exists() or module_path(module, ".olean").exists()
           for module in descriptor["copy_modules"]):
        raise RuntimeError("An exact copy target is already present; no replacement or replay")
    _DONOR_IDS = {d["artifact_id"] for d in PROVIDERS["donors"]}
    PROVIDER_PINS = {}
    INITIAL_PROVIDER_MODULES = set()
    receipts = {}
    for provider in PROVIDERS["compiled_proof_providers"]:
        receipts[provider["module"]] = validate_owned_receipt(provider)
    originals = EVIDENCE / "original-text"
    originals.mkdir(exist_ok=False)
    for sha, data in sorted(_TEXT_BYTES.items()):
        with (originals / (sha + ".txt")).open("xb") as stream:
            stream.write(data)
            stream.flush()
            os.fsync(stream.fileno())
    write_json("PREFLIGHT.json", {
        "status": "EXACT_21_ORIGINAL_PAIRS_AND_FOUNDATION_REUSE_QUALIFIED_FOR_COPY",
        "descriptor": descriptor_pin, "original_text_pins": [
            _TEXT_PINS[sha] for sha in sorted(_TEXT_BYTES)],
        "original_three_stage_receipts": len(receipts),
        "existing_foundation_object": foundation["object"],
        "source_compiler_invocations": 0, "provider_compiler_invocations": 0,
        "checker_invocations": 0, "imported_audit_invocations": 0})
    archives, restoration = {}, []
    accepted_modules = {p["module"] for p in PROVIDERS["accepted_pairs"]}
    try:
        for donor in PROVIDERS["donors"]:
            outer_path = download_exact_donor(donor)
            with zipfile.ZipFile(outer_path) as outer:
                if donor["kind"] == "ACTIONS_OUTER_ZIP_CONTAINING_INNER_PROVIDER_ZIP":
                    inner_path = ROOT / ("inner-" + donor["donor_id"] + ".zip")
                    unique_zip_member(outer, donor["inner_archive_member_suffix"], donor["inner_archive"], inner_path)
                    archives[donor["donor_id"]] = zipfile.ZipFile(inner_path)
                elif donor["kind"] == "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ":
                    inner_path = ROOT / ("inner-" + donor["donor_id"] + ".tar.gz")
                    unique_zip_member(outer, donor["inner_archive_member_suffix"], donor["inner_archive"], inner_path)
                    archives[donor["donor_id"]] = tarfile.open(inner_path, "r:gz")
                else:
                    raise RuntimeError("Unsupported immutable original donor")
        installed = {foundation["module"]}
        for module in descriptor["copy_modules"]:
            provider = by_module[module]
            if any(dep.startswith("P196.") and dep not in installed for dep in provider["imports"]):
                raise RuntimeError("A literal dependency is not installed in this exact cone")
            for dependency in provider["imports"]:
                if dependency.startswith("P196."):
                    check_file(module_path(dependency, ".olean"), by_module[dependency]["object"],
                               "Unchanged exact original dependency")
            archive = archives[provider["donor_id"]]
            if module in accepted_modules:
                source = unique_zip_member(archive, provider["source_member_suffix"], provider["source"])
                obj = unique_zip_member(archive, provider["object_member_suffix"], provider["object"])
                origin = {"kind": "UNCHANGED_ACCEPTED_PAIR",
                          "authority": provider["accepted_authority"],
                          "donor_id": provider["donor_id"], "no_compile": True, "no_replay": True,
                          "full_public_type_audits_granted": 0}
            else:
                source, obj = original_compile_payload(provider, receipts[module], archive)
                origin = {
                    "kind": "UNCHANGED_ORIGINAL_THREE_GATE_PASS",
                    "receipt": provider["receipt"], "runtime_receipt": provider["runtime_receipt"],
                    "literal_recorded_status": provider["recorded_status"],
                    "compile_artifact": provider["compile_artifact"],
                    "official_checker_claim": provider["official_checker_claim"],
                    "verification_scope": provider.get("verification_scope", "PUBLIC_THEOREM_AUDITS"),
                    "source_inline_audit_count": len(provider["exact_ordered_audit_names"]),
                    "imported_api_type_checks": provider.get("imported_type_check_names", []),
                    "full_public_type_audits_granted": 0,
                    "no_compile": True, "no_replay": True}
            row = install_provider(module, source, obj, provider["source"], provider["object"],
                                   provider["imports"], origin)
            module_path(module, ".lean").chmod(0o444)
            module_path(module, ".olean").chmod(0o444)
            restoration.append(row)
            installed.add(module)
    finally:
        for archive in archives.values():
            archive.close()
    if (len(PROVIDER_PINS) != 21 or len(INITIAL_PROVIDER_MODULES) != 21
            or [row["module"] for row in restoration] != descriptor["copy_modules"]
            or sum(row["object"]["bytes"] for row in restoration) != 8934672):
        raise RuntimeError("The exact twenty-one copied original pairs are incomplete")
    assert_provider_integrity()
    check_file(foundation_path, foundation["object"], "Existing Foundation remains unchanged")
    updated = dict(ready)
    for row in restoration:
        updated[row["module"]] = {
            "source": row["source"], "object": row["object"],
            "origin": "ROOT361_ORIGINAL_QUALIFIED_OBJECT_COPIED",
            "original_verification": row["origin"],
            "new_full_public_type_audits": 0}
    write_json("ROOT361_COPY_RESULT.json", {
        "schema": "P196_ROOT494839_ROOT361_COFINAL_COPY_RESULT_V1",
        "status": "EXACT_ORIGINAL_OBJECTS_COPIED_WITH_RETAINED_QUALIFICATION",
        "descriptor": descriptor_pin, "installed": restoration,
        "reused_foundation": {"module": foundation["module"], "source": foundation["source"],
                             "object": foundation["object"],
                             "verification_scope": foundation["verification_scope"],
                             "recompiled": False, "copied_again": False},
        "copied_modules": 21, "copied_object_bytes": 8934672,
        "source_compiler_invocations": 0, "provider_compiler_invocations": 0,
        "checker_invocations": 0, "imported_audit_invocations": 0,
        "new_full_public_type_audits": 0, "source_entry_claims": 0,
        "git_writes": 0, "original_metadata_reads": 19,
        "original_archive_downloads": 19, "original_archive_retries": 0})
    return updated, restoration
