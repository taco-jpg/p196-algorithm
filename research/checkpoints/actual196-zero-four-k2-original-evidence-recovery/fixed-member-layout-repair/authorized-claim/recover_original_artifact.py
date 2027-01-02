"""Recover two fixed immutable original artifacts as DATA; execute no archive member."""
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

RECOVERY_SELECTION = json.loads(r'''{"schema":"p196-minimal532444-and-data532432-fixed-recovery-selection-v1","repository":"taco-jpg/p196-algorithm","repository_id":1417407400,"artifacts":[{"key":"native532444","repository":"taco-jpg/p196-algorithm","repository_id":1417407400,"run":53244426302,"job":164886965560,"head":"6f15027230c83be51bd1e01e8ab966b4b79e22b6","attempt":1,"conclusion":"failure","artifact_id":18444350516,"artifact_name":"p196-zero-four-k2-minimal-native-53244426302-1","archive_bytes":1771520,"archive_sha256":"478c65b96dcfe6ee993b5924147f828ed31d902ee8c29f520c8b3ee14218d301","original_files":43,"maximum_original_files":64,"reported_summary_charge_ns":37483640344,"original_job_log_refetch":false},{"key":"data532432","repository":"taco-jpg/p196-algorithm","repository_id":1417407400,"run":53243215898,"job":164883100776,"head":"15288c967374e6be305d1caccee51d5f7fde768b","attempt":1,"conclusion":"success","artifact_id":18443905627,"artifact_name":"p196-zero-four-k2-control-tests-53243215898-1","archive_bytes":4346021,"archive_sha256":"7eb0488293e91eb51f3cacef836826ade3f0d538569be1e409bbe6dbab478364","original_files":39,"maximum_original_files":64,"reported_data_elapsed_ns":8560808445,"original_job_log_refetch":false}],"original_job_log_requests":0,"native_execution":0,"provider_execution":0,"source_claim_mutations":0,"outer_git_sha1":"Not supplied for either original ZIP; exact API artifact/run/head/bytes/SHA256 mandatory, all member triples observed.","aggregate":{"archive_bytes":6117541,"maximum_original_files":82,"maximum_raw_bytes":16777216,"maximum_public_bytes":8388608,"maximum_wire_bytes":16777216,"maximum_api_requests":24,"maximum_archive_requests":2,"maximum_signed_deliveries":2}}''')
SELECTION = RECOVERY_SELECTION["artifacts"][0]
EXPECTED_CONTINUATION = json.loads(r'''{"schema":"p196-exact-unrun-c2-continuation-v1","module":"P196.Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel","original_run":53212731435,"original_job":164785132053,"original_head":"5e757ae009f0f5c57d323a5d7763fa7848aa67c7","original_activation_id":"root95-interior-c2-1798844217000-89cd2021","original_activation":{"commit":"5e757ae009f0f5c57d323a5d7763fa7848aa67c7","path":"research/checkpoints/actual196-manager-interior-second-high-intake/canonical-compatible-profile/activations/3ba7a131f117217c055e76b8f923754e1206c5a62c5367551016602ab898e25e.json","pin":{"bytes":27602,"sha256":"776f91bead19c12ee2b27bb7d768f95210aa3956e2d548d6150b34203189e19a","git_blob":"2d1fdbcb6f89596b828477dd35ffa96ea5962142"}},"original_source_claim":{"commit":"5e757ae009f0f5c57d323a5d7763fa7848aa67c7","path":"research/checkpoints/owner-native-verification/claims/796c8cdbd62e1dbc9882beab1083cfba245f807181e89bdb67273a37cc2725b6.json","pin":{"bytes":3891,"sha256":"288dfe78d75fc36fbbc7149d9dff86e9ca5f08fbe79b689bae34b1adc4d2d7ca","git_blob":"842c840862149c1950cd998970dfd49667a2a803"}},"original_public_receipt":{"commit":"6d6fa18635e545005e20e7d16aedd09d32b11368","path":"research/checkpoints/actual196-manager-interior-second-high-original-run-53212731435/public/LEAN_VERIFICATION.redacted.json","pin":{"bytes":766913,"sha256":"53a15241314af2aec0e8adcc13021734f12a04b31de8c6fd031ad7a39e85b2fe","git_blob":"adf3d154178627d9da489ad14e4737028e52bb21"}},"continuation_claim_path":"research/checkpoints/owner-native-verification/continuations/796c8cdbd62e1dbc9882beab1083cfba245f807181e89bdb67273a37cc2725b6.json","original_target_status":"UNRUN","original_target_stages":0,"original_target_acceptances":0,"prior_whole_charge_ns":113860630803,"prior_whole_charge_seconds":"113.860630803","cumulative_cap_ns":750000000000,"remaining_before_new_bootstrap_ns":636139369197,"original_claim_erased":false,"original_claim_reused":false,"automatic_refund":false,"maximum_continuations_for_this_source":1,"authorization":"Fresh authenticated owner authorization under standing user instruction to repair and continue; original closed claim and charges remain immutable."}''')
REPO = RECOVERY_SELECTION["repository"]
API = "https://api.github.com/repos/" + REPO
PREFIX = "research/checkpoints/actual196-zero-four-k2-original-evidence-recovery/fixed-member-layout-repair/authorized-claim"
ACTIVATION_PATH = PREFIX + "/ACTIVATE.json"
CLAIM_PATH = PREFIX + "/CLAIM.json"
WORKFLOW_PATH = ".github/workflows/p196-minimal532444-data532432-recovery-claim.yml"
OWNER = {"login": "sodium-qed", "id": 128518157}
FIXED_MEMBER_PINS = json.loads(r'''{"native532444":{"HOSTED_RUNNER.py":{"bytes":53970,"sha256":"b52cecf1b45230247ad9e298b1b99a2eeebee7005fdcd29b8451ee8bf435a485","git_blob":"38c64d1ea70bb3b4d7aaf6362e5ba356a8e1f854"},"run_exact.py":{"bytes":47947,"sha256":"d97a2d4be812174783f94b51389c26cd32a789ce32384359a561e990e7243e4f","git_blob":"d29150c165db367a4a0f905b125ca6905e2d2357"},"WORKFLOW.yml":{"bytes":9363,"sha256":"3db39d8d31ecdf1235a2a01276f4da80f3c478456af4977f206935764ca0b32c","git_blob":"be48eafef124a8235617b9e81afd3ca5965a3149"}},"data532432":{"RUN_TESTS.py":{"bytes":13021,"sha256":"19bfb336d23553b24592eb74de42e362e789ac0e3e61f9411bcb50b51698297a","git_blob":"a250989bbc38527e4b40397d085857c5f6a49cd8"},"WORKFLOW.yml":{"bytes":5643,"sha256":"45a944f41e57862e1d0975513ebc1a8d2d8c554a7459317b5c86c636afd48eec","git_blob":"0d89b27586281b2d628959fe4b71b723533354e0"},"test_control.py":{"bytes":20059,"sha256":"eacc7c07a44a90fed374d11a7fabd1f579233bb1852c0dd7869a5b8a5e2bf1cf","git_blob":"47eac36b4a72f067d682c0228a189fd675080fc0"}}}''')
FIXED_MEMBER_PATHS = json.loads(r'''{"native532444":{"HOSTED_RUNNER.py":["p196-zero-four-k2-control/HOSTED_RUNNER.py"],"run_exact.py":["p196-zero-four-k2-control/run_exact.py","p196-root95-evidence/run_exact.py"],"WORKFLOW.yml":["p196-zero-four-k2-control/WORKFLOW.yml"]},"data532432":{"RUN_TESTS.py":["RUN_TESTS.py"],"WORKFLOW.yml":["WORKFLOW.yml"],"test_control.py":["profile/verification/test_control.py"]}}''')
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
         run.get("conclusion") == SELECTION["conclusion"] and run.get("repository", {}).get("id") == 1417407400 and
         run.get("repository", {}).get("full_name") == REPO, "ORIGINAL_RUN_METADATA")
    need(job.get("id") == SELECTION["job"] and job.get("run_id") == SELECTION["run"] and
         job.get("status") == "completed" and job.get("conclusion") == SELECTION["conclusion"], "ORIGINAL_JOB_METADATA")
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
    need(activation.get("schema") == "p196-minimal532444-data532432-recovery-path-repair-activation-v1" and
         activation.get("enabled") is True and activation.get("mode") == "DATA_ONLY" and
         activation.get("selection") == RECOVERY_SELECTION and activation.get("owner") == OWNER and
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
    need(claim == {"schema": "p196-two-fixed-original-artifacts-path-repair-claim-v1",
                   "status": "CONSUMED_FOR_ONE_DATA_RECOVERY",
                   "activation": pin(activation_raw), "selection": RECOVERY_SELECTION,
                   "program_pin": activation["program_pin"], "workflow_pin": activation["workflow_pin"],
                   "native_source_claim": False, "automatic_retry": False, "refund": False},
         "RECOVERY_EXACT_FRESH_CLAIM")
    review = activation.get("independent_review", {})
    review_raw = transport.file_at(review["commit_path"], review["commit"], 131072)
    need(pin(review_raw) == review["pin"], "RECOVERY_REVIEW_PIN")
    binding = parse_json(review_raw)
    need(binding.get("schema") == "p196-minimal532444-data532432-recovery-path-repair-control-review-v1" and
         binding.get("result") == "PASS" and binding.get("program_pin") == activation["program_pin"] and
         binding.get("workflow_pin") == activation["workflow_pin"] and binding.get("selection") == RECOVERY_SELECTION and
         binding.get("native_authorization") is False, "RECOVERY_DISTINCT_REVIEW")
    return {"head": head, "parent": parent, "activation": pin(activation_raw),
            "claim": pin(claim_raw), "workflow": pin(workflow), "review": pin(review_raw),
            "run_id": env["GITHUB_RUN_ID"], "attempt": 1, "mode": "DATA_ONLY"}


def write_public(out, files, runtime_token, usage):
    byte_count = sum(len(raw) for raw in files.values())
    need(usage["bytes"] + byte_count <= MAX_PUBLIC_RAW, "PUBLIC_TOTAL_LIMIT")
    for path, raw in files.items():
        safe_member_name(path)
        reject_credentials(raw, runtime_token)
    usage["bytes"] += byte_count
    out.mkdir(exist_ok=False)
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
            line = "P196_MINIMAL532444_DATA532432_V1 " + json.dumps(record, separators=(",", ":"), ensure_ascii=True)
            usage["wire"] += len(line) + 1
            need(len(line) <= 30000 and usage["wire"] <= MAX_WIRE, "PUBLIC_WIRE_LIMIT")
            print(line, flush=True)


def find_original_result(members, expected_schema):
    found = []
    for path, raw in members.items():
        if PurePosixPath(path).name == "RESULT.json":
            obj = parse_json(raw)
            if isinstance(obj, dict) and obj.get("schema") == expected_schema:
                found.append((path, obj))
    need(len(found) == 1, "EXACT_ORIGINAL_RESULT_REQUIRED")
    return found[0]

def fixed_member_observations(members):
    key = SELECTION["key"]
    need(set(FIXED_MEMBER_PATHS[key]) == set(FIXED_MEMBER_PINS[key]),
         "FIXED_ROLE_DEFINITION_MISMATCH")
    observations = []
    for leaf, expected in FIXED_MEMBER_PINS[key].items():
        paths = FIXED_MEMBER_PATHS[key][leaf]
        matches = sorted(path for path in members if PurePosixPath(path).name == leaf)
        observed = [{"path": path, **pin(members[path])} for path in matches]
        exact_paths = matches == sorted(paths) and len(paths) == len(set(paths))
        all_pins = exact_paths and all(pin(members[path]) == expected for path in paths)
        observations.append({"role": leaf, "expected_paths": paths, "expected_pin": expected,
                             "observed_members": observed, "exact_path_set": exact_paths,
                             "all_original_pins_match": all_pins,
                             "valid": exact_paths and all_pins})
    return observations


def build_member_diagnostic(members, inventory, archive_pin, runtime_token):
    selected = SELECTION
    need(archive_pin["bytes"] == selected["archive_bytes"] and
         archive_pin["sha256"] == selected["archive_sha256"],
         "DIAGNOSTIC_ORIGINAL_ARCHIVE_PIN")
    need(len(inventory) == len(members) == selected["original_files"] and
         {row["path"] for row in inventory} == set(members),
         "DIAGNOSTIC_EXACT_MEMBER_SET")
    for row in inventory:
        need({name: row[name] for name in ("bytes", "sha256", "git_blob")} ==
             pin(members[row["path"]]), "DIAGNOSTIC_ORIGINAL_MEMBER_PIN")
    value = {"schema": "p196-two-fixed-artifacts-prevalidation-member-diagnostic-v1",
             "status": "AUTHENTICATED_ARCHIVE_FIXED_ROLE_VALIDATION_PENDING",
             "selection": selected, "original_archive_observed_pin": archive_pin,
             "historical_outer_git_sha1": None, "file_count": len(inventory),
             "files": inventory, "fixed_original_roles": fixed_member_observations(members),
             "member_contents_exported": False, "archive_members_executed": False,
             "new_mathematical_admissions": 0, "native_invocations": 0,
             "qualification": "Only paths and exact member identities. Fixed-role validation and original result validation have not yet succeeded."}
    raw = serial(value)
    need(len(raw) <= 65536, "PREVALIDATION_DIAGNOSTIC_LIMIT")
    _, checked, changes, exceptions, _ = sanitize_json(
        raw, allow_exact_continuation=False, runtime_token=runtime_token)
    need(checked == raw and not changes and not exceptions,
         "PREVALIDATION_DIAGNOSTIC_NOT_PUBLIC")
    return raw


def prepare_public_current(members, inventory, runtime_token):
    selected = SELECTION
    key = selected["key"]
    role_observations = fixed_member_observations(members)
    need(all(row["valid"] for row in role_observations), "ORIGINAL_FIXED_INPUT_PIN")
    facts = {"new_mathematical_admissions": 0, "execution_by_recovery": 0,
             "refund": False, "original_job_log_refetch": False,
             "fixed_original_roles": role_observations}
    if key == "native532444":
        result_path, result = find_original_result(
            members, "p196-zero-four-k2-bounded-native-result-v1")
        need(result.get("head") == selected["head"] and
             str(result.get("run")) == str(selected["run"]) and
             str(result.get("attempt")) == "1", "ORIGINAL_NATIVE_RESULT_IDENTITY")
        need(result.get("status") == "FAILED_NATIVE_ATTEMPT" and
             result.get("accepted_modules") == [] and
             result.get("current_runner_charge_ns") == 37483640344,
             "ORIGINAL_REPORTED_MINIMAL_SUMMARY")
        need(result.get("prior_measured_charge_ns") == 492462930320 and
             result.get("unmeasured_bootstrap_reserve_ns") == 120000000000 and
             result.get("original_cap_ns") == 750000000000,
             "ORIGINAL_BUDGET_PRESERVED")
        need(result.get("measured_cumulative_charge_ns") == 529946570664 and
             result.get("budget_usage_including_reserve_ns") == 649946570664,
             "ORIGINAL_EXACT_NEW_CHARGE")
        logs = {PurePosixPath(p).name for p in members if p.endswith(".log")}
        need({"engine.stdout.log", "engine.stderr.log"} <= logs, "ORIGINAL_ENGINE_LOGS_REQUIRED")
        states = [(p, r) for p, r in members.items()
                  if PurePosixPath(p).name == "STATE.json"]
        need(len(states) == 1 and pin(states[0][1]) == result.get("engine_state_pin"),
             "ORIGINAL_ENGINE_STATE_PIN")
        state = parse_json(states[0][1])
        facts.update({"result_path": result_path, "original_status": result["status"],
                      "engine_status": result.get("engine_status"),
                      "native_engine_started": result.get("native_engine_started"),
                      "original_accepted_modules": result["accepted_modules"],
                      "whole_current_charge_ns": result["current_runner_charge_ns"],
                      "measured_cumulative_charge_ns": result["measured_cumulative_charge_ns"],
                      "unmeasured_reserve_ns": 120000000000,
                      "remaining_arithmetic_ns": 100053429336,
                      "original_reported_remaining_ns": result.get("remaining_ns"),
                      "original_engine_state_path": states[0][0],
                      "engine_target_count": len(state.get("targets", [])),
                      "failure_stage_not_assumed": True})
        export_paths = sorted(p for p in members if
            p.endswith((".json", ".log", ".stdout", ".stderr", ".txt")))
    else:
        need(key == "data532432", "FIXED_SECOND_ARTIFACT")
        result_path, result = find_original_result(
            members, "p196-zero-four-k2-isolated-test-job-result-v1")
        need(result.get("head") == selected["head"] and
             str(result.get("run")) == str(selected["run"]) and
             str(result.get("attempt")) == "1", "ORIGINAL_DATA_RESULT_IDENTITY")
        need(result.get("native") == 0 and result.get("provider_execution") == 0 and
             result.get("runtime_execution") == 0 and result.get("source_claim_creation") == 0
             and result.get("live_ref_mutation") == 0, "ORIGINAL_DATA_ZERO_NATIVE")
        need(result.get("python_test_returncode") == 0, "ORIGINAL_PYTHON_TEST_SUCCESS")
        for name, field in (("test.stdout.log", "stdout_pin"), ("test.stderr.log", "stderr_pin")):
            matches = [raw for p,raw in members.items() if PurePosixPath(p).name == name]
            need(len(matches) == 1 and pin(matches[0]) == result.get(field),
                 "ORIGINAL_CONTROL_TEST_LOG_PIN")
        facts.update({"result_path": result_path, "original_status": result.get("status"),
                      "original_native": 0, "original_provider_execution": 0,
                      "original_source_claim_creation": 0,
                      "python_test_returncode": result["python_test_returncode"],
                      "reported_data_elapsed_ns": selected["reported_data_elapsed_ns"],
                      "actual_data_elapsed_fields": {k:v for k,v in result.items()
                          if "elapsed" in k or k.endswith("ended_monotonic_ns")},
                      "data_elapsed_not_native_charge": True})
        wanted = {"RESULT.json", "BOOTSTRAP.json", "test.stdout.log", "test.stderr.log",
                  "ACTIVATION.json", "CURRENT_TEST_REVIEW.json", "SELECTION.json"}
        export_paths = sorted(p for p in members if PurePosixPath(p).name in wanted
                              and not p.startswith("profile/"))
    public, transformations = {}, []
    for path in export_paths:
        raw = members[path]
        if path.endswith(".json"):
            _, filtered, redactions, exceptions, _ = sanitize_json(
                raw, allow_exact_continuation=False, runtime_token=runtime_token)
            need(exceptions == [], "NO_PROSE_OR_SECRET_EXCEPTION")
            relative = path if not redactions else path[:-5] + ".redacted.json"
        else:
            reject_credentials(raw, runtime_token)
            filtered, redactions, relative = raw, [], path
        out_path = key + "/files/" + relative
        need(out_path not in public, "PUBLIC_PATH_COLLISION")
        public[out_path] = filtered
        transformations.append({"original_path": path, "public_path": out_path,
                                "original": pin(raw), "public": pin(filtered),
                                "redactions": redactions, "exact_prose_exceptions": []})
    public[key + "/ORIGINAL_MEMBER_INDEX.json"] = serial({
        "selection": selected, "file_count": len(inventory), "files": inventory,
        "archive_contents_executed": False, "raw_archive_published": False,
        "binary_objects_exported": False})
    public[key + "/REDACTION_BINDING.json"] = serial({
        "schema": "p196-two-fixed-original-artifact-public-transform-v1",
        "selection": selected, "transformations": transformations,
        "only_redactions": "Exact complete signed URL string query/fragment spans in JSON",
        "other_original_bytes_literal": True, "credentials_fail_closed": True,
        "legacy_continuation_exception_active": False})
    return public, facts

def main():
    global SELECTION
    started = time.monotonic()
    resource.setrlimit(resource.RLIMIT_AS, (ADDRESS_BYTES, ADDRESS_BYTES))
    resource.setrlimit(resource.RLIMIT_CPU, (CPU_SECONDS, CPU_SECONDS))
    resource.setrlimit(resource.RLIMIT_FSIZE, (FILE_BYTES, FILE_BYTES))
    signal.signal(signal.SIGALRM, lambda _s, _f: (_ for _ in ()).throw(Rejected("RECOVERY_WALL_LIMIT")))
    signal.alarm(WALL_SECONDS)
    token = os.environ.get("GITHUB_TOKEN", "")
    need(bool(token), "MISSING_ACTIONS_READ_TOKEN")
    first = Transport(token, started)
    authority = validate_owner_guard(first, Path(__file__))
    public, observations, transports = {}, [], []
    raw_total = 0
    public_usage = {"bytes": 0, "wire": 0}
    out = Path(os.environ["RUNNER_TEMP"]) / "p196-minimal532444-data532432-public"
    out.mkdir(exist_ok=False)
    for number, selected in enumerate(RECOVERY_SELECTION["artifacts"]):
        SELECTION = selected
        transport = first if number == 0 else Transport(token, started)
        if number:
            transport.requests = first.requests
        run = transport.api("/actions/runs/" + str(selected["run"]))
        job = transport.api("/actions/jobs/" + str(selected["job"]))
        artifact = transport.api("/actions/artifacts/" + str(selected["artifact_id"]))
        validate_original_metadata(run, job, artifact)
        archive = transport.archive()
        members, inventory, size = inspect_zip_structure(archive)
        need(len(inventory) == selected["original_files"], "EXACT_ORIGINAL_FILE_COUNT")
        raw_total += size
        need(raw_total <= MAX_ARCHIVE_RAW, "COMBINED_ORIGINAL_RAW_BOUND")
        diagnostic = build_member_diagnostic(members, inventory, pin(archive), token.encode("utf-8"))
        write_public(out / ("diagnostic-" + selected["key"]),
                     {selected["key"] + "/PREVALIDATION_MEMBER_DIAGNOSTIC.json": diagnostic},
                     token.encode("utf-8"), public_usage)
        outputs, facts = prepare_public_current(members, inventory, token.encode("utf-8"))
        for name, value in (("ORIGINAL_RUN.json", run), ("ORIGINAL_JOB.json", job),
                            ("ORIGINAL_ARTIFACT.json", artifact)):
            raw = serial(value)
            _, filtered, changes, exceptions, _ = sanitize_json(
                raw, allow_exact_continuation=False, runtime_token=token.encode("utf-8"))
            need(not changes and not exceptions, "PUBLIC_METADATA_TRANSFORM_UNEXPECTED")
            outputs[selected["key"] + "/" + name] = filtered
        need(not (set(public) & set(outputs)), "TWO_ARTIFACT_OUTPUT_COLLISION")
        public.update(outputs)
        observations.append({"selection": selected, "facts": facts,
                             "archive": {"bytes": len(archive),
                                "sha256": hashlib.sha256(archive).hexdigest(),
                                "observed_git_blob": pin(archive)["git_blob"],
                                "historical_git_blob": None,
                                "regular_files": len(inventory), "uncompressed_bytes": size}})
        transports.append(transport)
        del archive, members
    need(len(first.requests) <= MAX_REQUESTS and
         sum(t.artifact_gets for t in transports) == 2 and
         sum(t.signed_gets for t in transports) <= 2, "EXACT_TWO_DOWNLOAD_BOUNDS")
    result = {"schema": "p196-minimal532444-data532432-recovery-result-v1",
              "status": "PASS_ORIGINAL_DATA_RECOVERY_NOT_NATIVE_ACCEPTANCE",
              "selection": RECOVERY_SELECTION, "authority": authority,
              "originals": observations, "request_audit": first.requests,
              "archive_api_requests": 2,
              "signed_delivery_requests": sum(t.signed_gets for t in transports),
              "automatic_retries": 0, "original_job_log_requests": 0,
              "native_invocations": 0, "provider_invocations": 0,
              "source_claim_mutations": 0, "repository_mutations": 0,
              "original_archive_written": False, "original_signed_receipt_written": False,
              "recovery_elapsed_ns_before_export": int((time.monotonic()-started)*10**9),
              "recovery_cost_scope": "Separate DATA operation; no native charge reset, refund or claim reuse.",
              "public_files": [{"path": p, **pin(raw)} for p, raw in sorted(public.items())]}
    public["RECOVERY_RESULT.json"] = serial(result)
    write_public(out / "complete", public, token.encode("utf-8"), public_usage)
    print("P196_MINIMAL532444_DATA532432_SUCCESS " + json.dumps(
        {"status": result["status"], "public_files": len(public),
         "result": pin(public["RECOVERY_RESULT.json"]), "native_invocations": 0},
        separators=(",", ":")), flush=True)

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        code = str(error) if isinstance(error, Rejected) and re.fullmatch("[A-Z0-9_]+", str(error)) else "RECOVERY_REJECTED"
        print("P196_MINIMAL532444_DATA532432_FAILURE " + json.dumps(
            {"code": code, "native_invocations": 0, "provider_invocations": 0,
             "original_job_log_requests": 0, "acceptance_claim": False},
            separators=(",", ":")), flush=True)
        sys.exit(1)
