"""Recover one immutable failed-run artifact as DATA; never execute archive contents."""
import base64
import hashlib
import io
import json
import os
import re
import resource
import signal
import stat
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
from decimal import Decimal
from pathlib import Path, PurePosixPath

SELECTION = json.loads(r'''{"repository":"taco-jpg/p196-algorithm","repository_id":1417407400,"run":53235475044,"job":164858328674,"head":"94c83cbd2615b0862912be55a583f82040a11a7b","attempt":1,"artifact_id":18440303241,"artifact_name":"p196-owner-manager-first-pair-source-seven-compatible-native-53235475044-1","archive_bytes":13438075,"archive_sha256":"57e7bdad95cce12d999fa073aa443e23cdecf9e57293db693ff5b85403f64735","original_files":null,"maximum_original_files":64,"activation_pin":{"bytes":51942,"sha256":"e3dbb138377eb80f5a7a1f79af9092df524632823106b9e38b9fa0edfad5ec44","git_blob":"67900fd70ad820a1f015701cfce615bafaa733ec"},"runner_pin":{"bytes":199793,"sha256":"53643b0d146d530868c5f823857c456e7571e6baa6d55e788461f863e4ed5b05","git_blob":"7e941b5197ed6a8a6045b63c6f3c95fa47c2e17d"},"workflow_sha256":"41030964123ae61068a9000d9c73cf9b0a8bf238b6127b1a60b4104454f30e91","original_job_log":{"successful_bodies_received":0,"failed_transport_attempts":2,"error":"Transport closed","refetch_permitted":false}}''')
EXPECTED_CONTINUATION = json.loads(r'''{"schema":"p196-exact-unrun-c2-continuation-v1","module":"P196.Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel","original_run":53212731435,"original_job":164785132053,"original_head":"5e757ae009f0f5c57d323a5d7763fa7848aa67c7","original_activation_id":"root95-interior-c2-1798844217000-89cd2021","original_activation":{"commit":"5e757ae009f0f5c57d323a5d7763fa7848aa67c7","path":"research/checkpoints/actual196-manager-interior-second-high-intake/canonical-compatible-profile/activations/3ba7a131f117217c055e76b8f923754e1206c5a62c5367551016602ab898e25e.json","pin":{"bytes":27602,"sha256":"776f91bead19c12ee2b27bb7d768f95210aa3956e2d548d6150b34203189e19a","git_blob":"2d1fdbcb6f89596b828477dd35ffa96ea5962142"}},"original_source_claim":{"commit":"5e757ae009f0f5c57d323a5d7763fa7848aa67c7","path":"research/checkpoints/owner-native-verification/claims/796c8cdbd62e1dbc9882beab1083cfba245f807181e89bdb67273a37cc2725b6.json","pin":{"bytes":3891,"sha256":"288dfe78d75fc36fbbc7149d9dff86e9ca5f08fbe79b689bae34b1adc4d2d7ca","git_blob":"842c840862149c1950cd998970dfd49667a2a803"}},"original_public_receipt":{"commit":"6d6fa18635e545005e20e7d16aedd09d32b11368","path":"research/checkpoints/actual196-manager-interior-second-high-original-run-53212731435/public/LEAN_VERIFICATION.redacted.json","pin":{"bytes":766913,"sha256":"53a15241314af2aec0e8adcc13021734f12a04b31de8c6fd031ad7a39e85b2fe","git_blob":"adf3d154178627d9da489ad14e4737028e52bb21"}},"continuation_claim_path":"research/checkpoints/owner-native-verification/continuations/796c8cdbd62e1dbc9882beab1083cfba245f807181e89bdb67273a37cc2725b6.json","original_target_status":"UNRUN","original_target_stages":0,"original_target_acceptances":0,"prior_whole_charge_ns":113860630803,"prior_whole_charge_seconds":"113.860630803","cumulative_cap_ns":750000000000,"remaining_before_new_bootstrap_ns":636139369197,"original_claim_erased":false,"original_claim_reused":false,"automatic_refund":false,"maximum_continuations_for_this_source":1,"authorization":"Fresh authenticated owner authorization under standing user instruction to repair and continue; original closed claim and charges remain immutable."}''')
TARGETS = json.loads(r'''[{"module":"P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior","source_pin":{"bytes":33854,"sha256":"1cd719f03896bd40c43fd2360d3298dda32556378655c5655ed0ec809d9e9879","git_blob":"9ea587722abffa7e0fed7694aa089388f8a2e30e"},"audit_pin":{"bytes":75722,"sha256":"ab516287c872d8a8965646f84c138eaa6cc037224e8ac150234d85e563850aed","git_blob":"3bf7cd56062ee39756fc6a3224881656347e0ae6"}},{"module":"P196.Actual196NongrowthAdjacency.SourceNineFourthGap","source_pin":{"bytes":4489,"sha256":"38c0d67d65a3d537bb38bf454f1844796390d28ad1ada32d50d46af4a679b85c","git_blob":"60c8d5a376f0d72824e22ddd1c492de51e4371a8"},"audit_pin":{"bytes":76403,"sha256":"1f6e6a2ba92e5d363aa4054d273f12a32ada72bb66d3d1d3cad463dd9fc90b97","git_blob":"dd5718172bf37d31b58d9f2b54159addbcd3a0db"}}]''')
REPO = SELECTION["repository"]
API = "https://api.github.com/repos/" + REPO
PREFIX = "research/checkpoints/actual196-interior-source-nine-gap-bootstrap-recovery/original532354-data-recovery"
ACTIVATION_PATH = PREFIX + "/ACTIVATE.json"
CLAIM_PATH = PREFIX + "/CLAIM.json"
WORKFLOW_PATH = ".github/workflows/p196-original-53235475044-data-recovery.yml"
OWNER = {"login": "sodium-qed", "id": 128518157}
MAX_API = 2 * 1024 * 1024
MAX_MEMBER = 16 * 1024 * 1024
MAX_ARCHIVE_RAW = 16 * 1024 * 1024
MAX_PUBLIC_RAW = 8 * 1024 * 1024
MAX_WIRE = 16 * 1024 * 1024
MAX_REQUESTS = 24
WALL_SECONDS = 180
CPU_SECONDS = 60
ADDRESS_BYTES = 512 * 1024 * 1024
FILE_BYTES = 32 * 1024 * 1024
BENIGN_AUTHORIZATION = EXPECTED_CONTINUATION["authorization"]
SECRET_KEYS = frozenset(("authorization", "proxy-authorization", "password", "passwd",
                         "secret", "token", "cookie", "access_token", "client_secret",
                         "private_key", "credentials"))
SECRET_PATTERN = re.compile(
    rb"(?i)(?:-----BEGIN [A-Z ]*PRIVATE KEY-----|github_pat_[A-Za-z0-9_]{12,}|"
    rb"gh[pousr]_[A-Za-z0-9]{20,}|AKIA[0-9A-Z]{16}|"
    rb"(?:authorization|proxy-authorization)\s*[:=]\s*(?:bearer|basic)\s+\S+|"
    rb"(?:password|passwd|client_secret|access_token|private_key)"
    rb"\s*[:=]\s*[\"']?[A-Za-z0-9_+/=-]{8,})")
URL_PATTERN = re.compile(rb"https?://[^\s\"'<>\\\x00-\x20]+", re.I)
COMPILE_LABEL = "01_" + TARGETS[0]["module"] + "_compile"
ORIGINAL_STAGE_LABELS = ("setup00_restore_original_provider_data", "setup01_unpack_lean",
                         "setup02_build_official_checker", COMPILE_LABEL)

class Rejected(Exception):
    pass

def need(condition, code):
    if not condition:
        raise Rejected(code)

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

def serial(value):
    return (json.dumps(value, ensure_ascii=True, sort_keys=True, indent=2, allow_nan=False)
            + "\n").encode("ascii")

def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "DUPLICATE_JSON_KEY")
        result[key] = value
    return result

def forbidden_constant(_value):
    raise Rejected("NONFINITE_JSON_NUMBER")

def parse_json(raw):
    need(len(raw) <= MAX_MEMBER, "JSON_SIZE_LIMIT")
    return json.loads(raw.decode("utf-8", "strict"), object_pairs_hook=unique,
                      parse_constant=forbidden_constant)

def json_value_spans(raw):
    """Return exact string-value spans without treating object keys as URL values."""
    text = raw.decode("utf-8", "strict")
    decoder = json.JSONDecoder(parse_constant=forbidden_constant)
    spans = []
    def skip(i):
        while i < len(text) and text[i] in " \t\r\n":
            i += 1
        return i
    def value(i, path, depth):
        need(depth <= 100, "JSON_DEPTH_LIMIT")
        i = skip(i)
        need(i < len(text), "JSON_UNEXPECTED_END")
        if text[i] == "{":
            out, i = {}, skip(i + 1)
            if i < len(text) and text[i] == "}":
                return out, i + 1
            while True:
                need(i < len(text) and text[i] == '"', "JSON_OBJECT_KEY")
                key, end = decoder.raw_decode(text, i)
                need(isinstance(key, str) and key not in out, "DUPLICATE_JSON_KEY")
                i = skip(end)
                need(i < len(text) and text[i] == ":", "JSON_COLON")
                out[key], i = value(i + 1, path + (key,), depth + 1)
                i = skip(i)
                need(i < len(text) and text[i] in ",}", "JSON_OBJECT_END")
                if text[i] == "}":
                    return out, i + 1
                i = skip(i + 1)
        if text[i] == "[":
            out, i = [], skip(i + 1)
            if i < len(text) and text[i] == "]":
                return out, i + 1
            while True:
                item, i = value(i, path + (len(out),), depth + 1)
                out.append(item)
                i = skip(i)
                need(i < len(text) and text[i] in ",]", "JSON_ARRAY_END")
                if text[i] == "]":
                    return out, i + 1
                i = skip(i + 1)
        item, end = decoder.raw_decode(text, i)
        need(not isinstance(item, (dict, list)), "JSON_SCALAR")
        if isinstance(item, str):
            spans.append((path, i, end, item))
        return item, end
    result, end = value(0, (), 0)
    need(skip(end) == len(text), "JSON_TRAILING_DATA")
    need(result == parse_json(raw), "JSON_SPAN_PARSER_DISAGREES")
    return text, result, spans

def signed_url(value):
    need(len(value) <= 32768, "URL_LENGTH_LIMIT")
    parsed = urllib.parse.urlsplit(value)
    if parsed.scheme.lower() not in ("http", "https"):
        return False
    need(parsed.username is None and parsed.password is None, "URL_USERINFO_REJECTED")
    keys = [k.casefold() for k, _ in urllib.parse.parse_qsl(parsed.query, keep_blank_values=True)]
    keys += [k.casefold() for k, _ in urllib.parse.parse_qsl(parsed.fragment, keep_blank_values=True)]
    return any(k in ("sig", "signature", "token", "access_token", "jwt") or
               k.startswith(("x-amz-", "x-goog-")) for k in keys)

def reject_credentials(raw, runtime_token=b""):
    need(SECRET_PATTERN.search(raw) is None, "CREDENTIAL_PATTERN_REJECTED")
    need(not runtime_token or runtime_token not in raw, "RUNTIME_CREDENTIAL_REJECTED")
    for match in URL_PATTERN.finditer(raw):
        need(not signed_url(match.group().decode("ascii", "strict")), "SIGNED_URL_REMAINS")

def sanitize_json(raw, allow_exact_continuation=False, runtime_token=b""):
    """Only signed URL tokens change; the one receipt prose exception stays literal."""
    text, obj, spans = json_value_spans(raw)
    if allow_exact_continuation:
        need(isinstance(obj, dict) and obj.get("unrun_continuation") == EXPECTED_CONTINUATION,
             "EXACT_CONTINUATION_OBJECT_REQUIRED")
    exceptions = []
    todo = [((), obj)]
    while todo:
        path, value = todo.pop()
        if isinstance(value, dict):
            for key, item in value.items():
                key_path = path + (key,)
                if key.casefold() in SECRET_KEYS:
                    empty = item is None or item is False or item == "" or item == "[REDACTED]"
                    if not empty:
                        need(allow_exact_continuation and
                             key_path == ("unrun_continuation", "authorization") and
                             item == BENIGN_AUTHORIZATION, "SECRET_JSON_FIELD_REJECTED")
                        exceptions.append({"path": list(key_path),
                                           "literal": BENIGN_AUTHORIZATION,
                                           "qualification": "Exact already-public prose, not a credential."})
                todo.append((key_path, item))
        elif isinstance(value, list):
            todo.extend((path + (i,), item) for i, item in enumerate(value))
    need(len(exceptions) == (1 if allow_exact_continuation else 0), "AUTHORIZATION_EXCEPTION_COUNT")
    replacements, changes = [], []
    for path, start, end, value in spans:
        if re.match(r"(?i)^https?://", value) and signed_url(value):
            parsed = urllib.parse.urlsplit(value)
            public = urllib.parse.urlunsplit((parsed.scheme, parsed.netloc, parsed.path, "", ""))
            reject_credentials(public.encode("utf-8"), runtime_token)
            changes.append({"json_path": list(path), "original_json_character_span": [start, end],
                            "original_json_byte_span": [len(text[:start].encode("utf-8")),
                                                       len(text[:end].encode("utf-8"))],
                            "original_url_sha256": hashlib.sha256(value.encode("utf-8")).hexdigest(),
                            "original_url_bytes": len(value.encode("utf-8")), "public_url": public,
                            "public_url_sha256": hashlib.sha256(public.encode("utf-8")).hexdigest(),
                            "removed_components": [k for k, present in
                                                   (("query", parsed.query), ("fragment", parsed.fragment))
                                                   if present]})
            replacements.append((start, end, json.dumps(public, ensure_ascii=True)))
    public_text = text
    for start, end, replacement in reversed(replacements):
        public_text = public_text[:start] + replacement + public_text[end:]
    public_raw = public_text.encode("utf-8")
    _, public_obj, public_spans = json_value_spans(public_raw)
    for _path, _start, _end, value in public_spans:
        reject_credentials(value.encode("utf-8"), runtime_token)
    reject_credentials(public_raw, runtime_token)
    return obj, public_raw, changes, exceptions, public_obj

def safe_member_name(name):
    need(isinstance(name, str) and 1 <= len(name) <= 512 and
         re.fullmatch(r"[A-Za-z0-9_./-]+", name) is not None, "UNSAFE_ARCHIVE_NAME")
    p = PurePosixPath(name)
    need(not p.is_absolute() and all(v not in ("", ".", "..") for v in name.split("/")) and
         str(p) == name and "\\" not in name, "UNSAFE_ARCHIVE_PATH")
    return name

def inspect_zip_structure(raw):
    """Inspect bytes in memory only; archive members are never extracted or executed."""
    members, inventory, total = {}, [], 0
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        infos = archive.infolist()
        need(len(infos) <= 64, "ZIP_ENTRY_LIMIT")
        seen = set()
        for info in infos:
            is_dir = info.is_dir()
            name = info.filename[:-1] if is_dir else info.filename
            safe_member_name(name)
            need(name not in seen, "ZIP_DUPLICATE_MEMBER")
            seen.add(name)
            mode = info.external_attr >> 16
            need(not (info.flag_bits & 1), "ZIP_ENCRYPTION_REJECTED")
            need(not stat.S_ISLNK(mode), "ZIP_SYMLINK_REJECTED")
            need(stat.S_IFMT(mode) in (0, stat.S_IFREG, stat.S_IFDIR), "ZIP_SPECIAL_FILE_REJECTED")
            need(0 <= info.file_size <= MAX_MEMBER and
                 info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED), "ZIP_MEMBER_LIMIT")
            if is_dir:
                need(info.file_size == 0, "ZIP_DIRECTORY_HAS_BYTES")
                continue
            need(stat.S_IFMT(mode) != stat.S_IFDIR, "ZIP_FILE_DIRECTORY_MODE")
            total += info.file_size
            need(total <= MAX_ARCHIVE_RAW, "ZIP_TOTAL_LIMIT")
            data = archive.read(info)
            need(len(data) == info.file_size, "ZIP_MEMBER_LENGTH")
            members[name] = data
            inventory.append({"path": name, **pin(data), "compressed_bytes": info.compress_size,
                              "crc32": format(info.CRC, "08x"), "zip_mode": mode,
                              "compress_type": info.compress_type,
                              "data_executed": False})
    need(1 <= len(members) <= SELECTION["maximum_original_files"], "ORIGINAL_FILE_COUNT")
    return members, sorted(inventory, key=lambda r: r["path"]), total

def seconds(ns):
    need(type(ns) is int and ns >= 0, "INVALID_NANOSECONDS")
    return str(ns // 10**9) + "." + str(ns % 10**9).zfill(9)

def validate_original_receipt(receipt, members):
    """Bind original evidence without assuming its failure stage or promoting any theorem."""
    names = [t["module"] for t in TARGETS]
    need(receipt.get("schema") == "p196-manager-first-pair-source-seven-derived-native-result-v1",
         "ORIGINAL_RECEIPT_SCHEMA")
    gh = receipt.get("github", {})
    need(gh.get("GITHUB_REPOSITORY") == REPO and
         gh.get("GITHUB_RUN_ID") == str(SELECTION["run"]) and
         gh.get("GITHUB_RUN_ATTEMPT") == "1" and
         gh.get("GITHUB_SHA") == SELECTION["head"], "ORIGINAL_RECEIPT_RUN_IDENTITY")
    need(receipt.get("target_order") == names and
         [m.get("module") for m in receipt.get("modules", [])] == names, "ORIGINAL_TARGET_ORDER")
    stages = receipt.get("stages", [])
    need(isinstance(stages, list) and len(stages) <= 16, "ORIGINAL_STAGE_COUNT")
    for stage in stages:
        label = stage["label"]
        need(isinstance(label, str) and re.fullmatch(r"[A-Za-z0-9_.-]+", label) is not None,
             "ORIGINAL_STAGE_LABEL")
        path = "logs/" + label + ".log"
        need(stage.get("log", {}).get("path") == path and path in members, "ORIGINAL_LOG_PATH")
        actual = pin(members[path])
        need(actual["bytes"] == stage["log"]["bytes"] and
             actual["sha256"] == stage["log"]["sha256"], "ORIGINAL_LOG_PIN")
        resource_path = "resources/" + label + ".json"
        need(resource_path in members and parse_json(members[resource_path]) == stage,
             "ORIGINAL_STAGE_RESOURCE")
    if "FAILURE.json" in members:
        need(parse_json(members["FAILURE.json"]) == receipt.get("failure"), "ORIGINAL_FAILURE_RECORD")
    if "control/ACTIVATION_CONSUMED.json" in members:
        consumed = parse_json(members["control/ACTIVATION_CONSUMED.json"])
        need(consumed.get("actual_commit") == SELECTION["head"] and
             consumed.get("run_id") == str(SELECTION["run"]) and
             consumed.get("run_attempt") == "1" and
             consumed.get("activation_sha256") == SELECTION["activation_pin"]["sha256"],
             "ORIGINAL_CONSUMED_ACTIVATION")
    source_count = 0
    for target in TARGETS:
        for kind, suffix in (("source", ".lean"), ("audit", "Audit.lean")):
            path = "source/" + target["module"] + suffix
            if path in members:
                need(pin(members[path]) == target[kind + "_pin"], "ORIGINAL_SELECTED_SOURCE_AUDIT_PIN")
                source_count += 1
    observed_keys = ["status", "accepted_modules", "component_verified_prefix", "canonical_pool_admission",
        "p196_verification_subprocesses_started", "controlled_subprocesses_started",
        "provider_reconstruction_attempts", "accepted_provider_stage_reruns_started",
        "accepted_source_recompilations_started", "accepted_provider_replays_started",
        "provider_verification_is_repeated", "final_input_integrity_errors",
        "runtime_inputs_unchanged", "current_runner_charge_ns", "current_runner_charge_seconds",
        "continuation_cumulative_charge_ns", "continuation_remaining_ns",
        "all_column50_known_lower_bound_seconds", "charge_scope", "failure"]
    return {"original_receipt_present": True,
            "original_facts_from_receipt": {k: receipt.get(k) for k in observed_keys},
            "original_selected_source_audits_present": source_count,
            "original_stage_count": len(stages),
            "original_stages": [{"label": x.get("label"), "kind": x.get("kind"),
                "role": x.get("role"), "started": x.get("started"),
                "status": x.get("status"), "returncode": x.get("returncode"),
                "elapsed_ns": x.get("stage_elapsed_ns")} for x in stages],
            "new_mathematical_admissions": 0, "native_or_provider_execution_by_recovery": 0,
            "refund": False}

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

class Transport:
    def __init__(self, token, start):
        self.token = token
        self.start = start
        self.requests = []
        self.artifact_gets = 0
        self.signed_gets = 0
        self.opener = urllib.request.build_opener(NoRedirect)
    def remaining(self):
        left = WALL_SECONDS - (time.monotonic() - self.start)
        need(left > 0, "RECOVERY_WALL_LIMIT")
        return left
    def get(self, path, maximum=MAX_API):
        need(path.startswith("/") and not path.startswith("//") and "/logs" not in path,
             "API_PATH_REJECTED")
        need(len(self.requests) < MAX_REQUESTS, "API_REQUEST_LIMIT")
        self.requests.append({"method": "GET", "repository_relative_path": path})
        req = urllib.request.Request(API + path, method="GET",
              headers={"Authorization": "Bearer " + self.token, "Accept": "application/vnd.github+json",
                       "X-GitHub-Api-Version": "2022-11-28"})
        with self.opener.open(req, timeout=min(40, self.remaining())) as response:
            raw = response.read(maximum + 1)
        need(len(raw) <= maximum, "API_RESPONSE_LIMIT")
        return raw
    def api(self, path, maximum=MAX_API):
        return parse_json(self.get(path, maximum))
    def file_at(self, path, revision, maximum=MAX_API):
        safe_member_name(path)
        need(re.fullmatch("[0-9a-f]{40}", revision) is not None, "COMMIT_ID_REQUIRED")
        row = self.api("/contents/" + urllib.parse.quote(path, safe="/") + "?ref=" + revision,
                       maximum * 2 + 8192)
        need(row.get("type") == "file" and row.get("encoding") == "base64", "CONTENTS_ENVELOPE")
        raw = base64.b64decode("".join(row["content"].split()), validate=True)
        need(len(raw) <= maximum and pin(raw)["git_blob"] == row["sha"], "CONTENTS_PIN")
        return raw
    def archive(self):
        need(self.artifact_gets == 0, "ARCHIVE_ALREADY_REQUESTED")
        self.artifact_gets = 1
        path = "/actions/artifacts/" + str(SELECTION["artifact_id"]) + "/zip"
        self.requests.append({"method": "GET", "repository_relative_path": path})
        req = urllib.request.Request(API + path, method="GET",
                  headers={"Authorization": "Bearer " + self.token, "Accept": "application/vnd.github+json",
                           "X-GitHub-Api-Version": "2022-11-28"})
        try:
            with self.opener.open(req, timeout=min(40, self.remaining())) as response:
                raw = response.read(SELECTION["archive_bytes"] + 1)
        except urllib.error.HTTPError as error:
            need(error.code in (301, 302, 303, 307, 308), "ARCHIVE_HTTP_FAILURE")
            location = error.headers.get("Location", "")
            error.close()
            parsed = urllib.parse.urlsplit(location)
            host = parsed.hostname or ""
            need(len(location) <= 32768 and parsed.scheme == "https" and
                 parsed.username is None and parsed.password is None and
                 parsed.port in (None, 443) and not parsed.fragment and
                 re.fullmatch(r"[a-z0-9.-]+", host) is not None and
                 any(host.endswith(suffix) for suffix in
                     (".blob.core.windows.net", ".actions.githubusercontent.com")),
                 "ARCHIVE_REDIRECT_ORIGIN")
            need(self.signed_gets == 0, "SIGNED_DOWNLOAD_ALREADY_REQUESTED")
            self.signed_gets = 1
            # No authorization, cookies, automatic redirects, or retry on the delivery request.
            unsigned = urllib.request.Request(location, method="GET",
                                              headers={"Accept": "application/octet-stream"})
            with self.opener.open(unsigned, timeout=min(80, self.remaining())) as response:
                raw = response.read(SELECTION["archive_bytes"] + 1)
        need(len(raw) == SELECTION["archive_bytes"] and
             hashlib.sha256(raw).hexdigest() == SELECTION["archive_sha256"], "ARCHIVE_DIGEST")
        return raw

def validate_original_metadata(run, job, artifact):
    need(run.get("id") == SELECTION["run"] and run.get("head_sha") == SELECTION["head"] and
         run.get("run_attempt") == 1 and run.get("status") == "completed" and
         run.get("conclusion") == "failure" and run.get("repository", {}).get("id") == 1417407400 and
         run.get("repository", {}).get("full_name") == REPO, "ORIGINAL_RUN_METADATA")
    need(job.get("id") == SELECTION["job"] and job.get("run_id") == SELECTION["run"] and
         job.get("status") == "completed" and job.get("conclusion") == "failure", "ORIGINAL_JOB_METADATA")
    need(artifact.get("id") == SELECTION["artifact_id"] and
         artifact.get("name") == SELECTION["artifact_name"] and
         artifact.get("size_in_bytes") == SELECTION["archive_bytes"] and
         artifact.get("digest") == "sha256:" + SELECTION["archive_sha256"] and
         artifact.get("expired") is False and
         artifact.get("workflow_run", {}).get("id") == SELECTION["run"] and
         artifact.get("workflow_run", {}).get("head_sha") == SELECTION["head"] and
         artifact.get("workflow_run", {}).get("repository_id") == 1417407400, "ORIGINAL_ARTIFACT_METADATA")

def validate_owner_guard(transport, script):
    env = os.environ
    need(env.get("GITHUB_REPOSITORY") == REPO and env.get("GITHUB_REF_NAME") == "main" and
         env.get("GITHUB_RUN_ATTEMPT") == "1" and env.get("GITHUB_EVENT_NAME") == "push" and
         env.get("GITHUB_ACTOR") == OWNER["login"] and
         env.get("GITHUB_TRIGGERING_ACTOR") == OWNER["login"], "RECOVERY_PUSH_CONTEXT")
    head = env.get("GITHUB_SHA", "")
    need(re.fullmatch("[0-9a-f]{40}", head) is not None, "RECOVERY_HEAD")
    event_raw = Path(env["GITHUB_EVENT_PATH"]).read_bytes()
    need(len(event_raw) <= MAX_API, "PUSH_EVENT_LIMIT")
    event = parse_json(event_raw)
    need(event.get("after") == head and event.get("ref") == "refs/heads/main" and
         event.get("deleted") is False and event.get("forced") is False and
         event.get("repository", {}).get("full_name") == REPO and
         event.get("repository", {}).get("id") == 1417407400 and
         event.get("sender", {}).get("login") == OWNER["login"] and
         event.get("sender", {}).get("id") == OWNER["id"], "RECOVERY_PUSH_EVENT")
    activation_raw = transport.file_at(ACTIVATION_PATH, head)
    activation = parse_json(activation_raw)
    need(activation.get("schema") == "p196-original532354-data-recovery-activation-v1" and
         activation.get("enabled") is True and activation.get("mode") == "DATA_ONLY" and
         activation.get("selection") == SELECTION and activation.get("owner") == OWNER and
         activation.get("native_invocations") == 0 and activation.get("provider_invocations") == 0 and
         activation.get("source_claim_mutations") == 0 and activation.get("original_job_log_refetches") == 0,
         "RECOVERY_ACTIVATION_SCOPE")
    need(activation.get("program_pin") == pin(script.read_bytes()), "RECOVERY_PROGRAM_PIN")
    now = int(time.time() * 1000)
    issued, expires = activation.get("issued_at_ms"), activation.get("expires_at_ms")
    need(type(issued) is int and type(expires) is int and issued <= now < expires and
         0 < expires - issued <= 3600000, "RECOVERY_ACTIVATION_DEADLINE")
    parent = activation.get("expected_parent", "")
    need(re.fullmatch("[0-9a-f]{40}", parent) is not None and event.get("before") == parent,
         "RECOVERY_EXPECTED_PARENT")
    current = transport.api("/actions/runs/" + env["GITHUB_RUN_ID"])
    need(current.get("head_sha") == head and current.get("run_attempt") == 1 and
         current.get("event") == "push" and current.get("path") == WORKFLOW_PATH and
         current.get("actor", {}).get("login") == OWNER["login"] and
         current.get("actor", {}).get("id") == OWNER["id"] and
         current.get("triggering_actor", {}).get("login") == OWNER["login"] and
         current.get("triggering_actor", {}).get("id") == OWNER["id"] and
         current.get("repository", {}).get("id") == 1417407400, "RECOVERY_AUTHENTICATED_RUN")
    commit = transport.api("/commits/" + head)
    expected_paths = sorted((WORKFLOW_PATH, ACTIVATION_PATH, CLAIM_PATH))
    need([p["sha"] for p in commit.get("parents", [])] == [parent] and
         sorted(f["filename"] for f in commit.get("files", [])) == expected_paths and
         all(f.get("status") == "added" for f in commit["files"]), "RECOVERY_EXACT_THREE_ADDITIONS")
    workflow = transport.file_at(WORKFLOW_PATH, head, 65536)
    need(activation.get("workflow_pin") == pin(workflow), "RECOVERY_WORKFLOW_PIN")
    history = transport.api("/commits?path=" + urllib.parse.quote(CLAIM_PATH, safe="") +
                            "&sha=" + parent + "&per_page=1")
    need(history == [], "RECOVERY_CLAIM_ALREADY_USED")
    claim_raw = transport.file_at(CLAIM_PATH, head, 65536)
    claim = parse_json(claim_raw)
    need(claim == {"schema": "p196-one-original-artifact-recovery-claim-v1",
                   "status": "CONSUMED_FOR_ONE_DATA_RECOVERY",
                   "activation": pin(activation_raw), "selection": SELECTION,
                   "program_pin": activation["program_pin"], "workflow_pin": activation["workflow_pin"],
                   "native_source_claim": False, "automatic_retry": False, "refund": False},
         "RECOVERY_EXACT_FRESH_CLAIM")
    review = activation.get("independent_review", {})
    review_raw = transport.file_at(review["commit_path"], review["commit"], 131072)
    need(pin(review_raw) == review["pin"], "RECOVERY_REVIEW_PIN")
    binding = parse_json(review_raw)
    need(binding.get("schema") == "p196-original532354-data-recovery-control-review-v1" and
         binding.get("result") == "PASS" and binding.get("program_pin") == activation["program_pin"] and
         binding.get("workflow_pin") == activation["workflow_pin"] and binding.get("selection") == SELECTION and
         binding.get("native_authorization") is False, "RECOVERY_DISTINCT_REVIEW")
    return {"head": head, "parent": parent, "activation": pin(activation_raw),
            "claim": pin(claim_raw), "workflow": pin(workflow), "review": pin(review_raw),
            "run_id": env["GITHUB_RUN_ID"], "attempt": 1, "mode": "DATA_ONLY"}

def prepare_public(members, inventory, runtime_token):
    public, transformations = {}, []
    for path, expected in (("control/ACTIVATION.json", SELECTION["activation_pin"]),
                           ("control/HOSTED_RUNNER.py", SELECTION["runner_pin"])):
        if path in members:
            need(pin(members[path]) == expected, "ORIGINAL_FIXED_CONTROL_PIN")
    if "control/WORKFLOW.yml" in members:
        need(hashlib.sha256(members["control/WORKFLOW.yml"]).hexdigest() ==
             SELECTION["workflow_sha256"], "ORIGINAL_WORKFLOW_PIN")
    facts = {"original_receipt_present": False, "new_mathematical_admissions": 0,
             "native_or_provider_execution_by_recovery": 0, "refund": False}
    if "LEAN_VERIFICATION.json" in members:
        raw_receipt = members["LEAN_VERIFICATION.json"]
        receipt, filtered, redactions, permitted, public_receipt_obj = sanitize_json(raw_receipt,
            allow_exact_continuation=False, runtime_token=runtime_token)
        need(permitted == [], "UNEXPECTED_PROSE_EXCEPTION")
        facts = validate_original_receipt(receipt, members)
        facts["original_facts_from_receipt"]["failure"] = public_receipt_obj.get("failure")
        public["public/LEAN_VERIFICATION.redacted.json"] = filtered
        transformations.append({"original_path": "LEAN_VERIFICATION.json",
            "public_path": "public/LEAN_VERIFICATION.redacted.json", "original": pin(raw_receipt),
            "public": pin(filtered), "redactions": redactions, "exact_prose_exceptions": []})
    selected_json = sorted(p for p in members if
        p in ("FAILURE.json", "control/BOOTSTRAP.json", "control/ACTIVATION_CONSUMED.json") or
        (p.startswith("resources/") and p.endswith(".json")))
    for path in selected_json:
        _, filtered, redactions, permitted, _ = sanitize_json(members[path], runtime_token=runtime_token)
        need(permitted == [], "NONRECEIPT_PROSE_EXCEPTION")
        out_path = path if not redactions else path[:-5] + ".redacted.json"
        public[out_path] = filtered
        transformations.append({"original_path": path, "public_path": out_path,
            "original": pin(members[path]), "public": pin(filtered),
            "redactions": redactions, "exact_prose_exceptions": []})
    for path in sorted(p for p in members if p.startswith("logs/") and p.endswith(".log")):
        reject_credentials(members[path], runtime_token)
        public[path] = members[path]
        transformations.append({"original_path": path, "public_path": path,
            "original": pin(members[path]), "public": pin(members[path]),
            "redactions": [], "exact_prose_exceptions": []})
    public["ORIGINAL_MEMBER_INDEX.json"] = serial({"selection": SELECTION, "files": inventory,
        "file_count": len(inventory), "raw_archive_published": False,
        "archive_contents_executed": False, "binary_objects_exported_to_log": False})
    public["REDACTION_BINDING.json"] = serial({"schema": "p196-original532354-exact-public-transform-v1",
        "selection": SELECTION, "transformations": transformations,
        "only_redactions": "Exact complete signed URL string query/fragment spans",
        "other_receipt_bytes_literal": True, "credential_rule_elsewhere": "FAIL_CLOSED",
        "original_signed_receipt_published": False})
    return public, facts

def write_public(out, files, runtime_token):
    need(sum(len(raw) for raw in files.values()) <= MAX_PUBLIC_RAW, "PUBLIC_TOTAL_LIMIT")
    for path, raw in files.items():
        safe_member_name(path)
        reject_credentials(raw, runtime_token)
    out.mkdir(exist_ok=False)
    wire = 0
    for path, raw in files.items():
        target = out.joinpath(*PurePosixPath(path).parts)
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as stream:
            stream.write(raw)
        p = pin(raw)
        chunk_count = max(1, (len(raw) + 16383) // 16384)
        records = [{"event": "FILE_BEGIN", "path": path, "pin": p, "chunks": chunk_count}]
        records.extend({"event": "CHUNK", "path": path, "file_sha256": p["sha256"],
                        "index": i, "chunks": chunk_count, "offset": i * 16384,
                        "base64": base64.b64encode(raw[i*16384:(i+1)*16384]).decode("ascii")}
                       for i in range(chunk_count))
        records.append({"event": "FILE_END", "path": path, "pin": p, "chunks": chunk_count})
        for record in records:
            line = "P196_ORIGINAL532354_DATA_V1 " + json.dumps(record, separators=(",", ":"), ensure_ascii=True)
            wire += len(line) + 1
            need(len(line) <= 30000 and wire <= MAX_WIRE, "PUBLIC_WIRE_LIMIT")
            print(line, flush=True)

def main():
    started = time.monotonic()
    resource.setrlimit(resource.RLIMIT_AS, (ADDRESS_BYTES, ADDRESS_BYTES))
    resource.setrlimit(resource.RLIMIT_CPU, (CPU_SECONDS, CPU_SECONDS))
    resource.setrlimit(resource.RLIMIT_FSIZE, (FILE_BYTES, FILE_BYTES))
    signal.signal(signal.SIGALRM, lambda _s, _f: (_ for _ in ()).throw(Rejected("RECOVERY_WALL_LIMIT")))
    signal.alarm(WALL_SECONDS)
    token = os.environ.get("GITHUB_TOKEN", "")
    need(bool(token), "MISSING_ACTIONS_READ_TOKEN")
    transport = Transport(token, started)
    authority = validate_owner_guard(transport, Path(__file__))
    run = transport.api("/actions/runs/" + str(SELECTION["run"]))
    job = transport.api("/actions/jobs/" + str(SELECTION["job"]))
    artifact = transport.api("/actions/artifacts/" + str(SELECTION["artifact_id"]))
    validate_original_metadata(run, job, artifact)
    archive = transport.archive()
    members, inventory, raw_total = inspect_zip_structure(archive)
    public, facts = prepare_public(members, inventory, token.encode("utf-8"))
    for name, value in (("ORIGINAL_RUN.json", run), ("ORIGINAL_JOB.json", job),
                        ("ORIGINAL_ARTIFACT.json", artifact)):
        raw = serial(value)
        _, filtered, changes, exceptions, _ = sanitize_json(raw, runtime_token=token.encode("utf-8"))
        need(not changes and not exceptions, "PUBLIC_METADATA_TRANSFORM_UNEXPECTED")
        public[name] = filtered
    result = {"schema": "p196-original532354-data-recovery-result-v1",
              "status": "PASS_ORIGINAL_DATA_RECOVERY_NOT_NATIVE_ACCEPTANCE",
              "selection": SELECTION, "authority": authority, "facts": facts,
              "archive": {"bytes": len(archive), "sha256": hashlib.sha256(archive).hexdigest(),
                          "original_files": len(inventory), "uncompressed_bytes": raw_total},
              "archive_api_requests": transport.artifact_gets, "signed_delivery_requests": transport.signed_gets,
              "request_audit": transport.requests, "automatic_retries": 0,
              "original_job_log_requests": 0, "native_invocations": 0, "provider_invocations": 0,
              "source_claim_mutations": 0, "repository_mutations": 0,
              "original_archive_written": False, "original_signed_receipt_written": False,
              "recovery_elapsed_ns_before_export": int((time.monotonic()-started)*10**9),
              "recovery_cost_scope": "Separate DATA operation; no native charge reset or refund.",
              "public_files": [{"path": p, **pin(raw)} for p, raw in sorted(public.items())]}
    public["RECOVERY_RESULT.json"] = serial(result)
    out = Path(os.environ["RUNNER_TEMP"]) / "p196-original532354-data-recovery-public"
    write_public(out, public, token.encode("utf-8"))
    print("P196_ORIGINAL532354_DATA_SUCCESS " + json.dumps(
        {"status": result["status"], "facts": facts, "public_files": len(public),
         "result": pin(public["RECOVERY_RESULT.json"])}, separators=(",", ":")), flush=True)

if __name__ == "__main__":
    try:
        main()
    except BaseException as error:
        # Never print exception text, raw URLs, headers, response bodies, or tracebacks.
        code = str(error) if isinstance(error, Rejected) and re.fullmatch("[A-Z0-9_]+", str(error)) else "RECOVERY_REJECTED"
        print("P196_ORIGINAL532354_DATA_FAILURE " + json.dumps(
            {"code": code, "native_invocations": 0, "provider_invocations": 0,
             "original_job_log_requests": 0, "acceptance_claim": False}, separators=(",", ":")), flush=True)
        sys.exit(1)
