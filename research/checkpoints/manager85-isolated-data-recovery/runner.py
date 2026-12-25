#!/usr/bin/env python3
"""Inactive isolated DATA-ONLY public-byte recovery controller.
No Lean/checker process, proof replay, native grant, or repository write exists here.
"""
import sys
sys.dont_write_bytecode = True
import argparse
import ast
import base64
import contextlib
import hashlib
import importlib.util
import io
import json
import os
import pathlib
import platform
import resource
import runpy
import signal
import ssl
import stat
import time
import urllib.error
import urllib.parse
import urllib.request

CHUNK = 1048576
MAX_API_JSON = 16 * CHUNK
REPOSITORY = "taco-jpg/p196-algorithm"
API_ORIGIN = "https://api.github.com"
REDIRECT_SUFFIXES = (".blob.core.windows.net", ".githubusercontent.com")
SOURCE_PREFIX = "research/checkpoints/manager85-isolated-data-recovery"
WORKFLOW_PATH = ".github/workflows/manager85-isolated-data-recovery.yml"
NETWORK_PHASE = False
DEADLINE_EXPIRED = False


class RecoveryRejected(Exception):
    pass


class DeadlineExceeded(BaseException):
    pass


def need(condition, message):
    if not condition:
        raise RecoveryRejected(message)


def no_duplicates(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def load_json(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=no_duplicates)


def encoded(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode("utf-8")


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def safe_relative(value):
    need(isinstance(value, str) and value and not value.startswith("/")
         and "\\" not in value and "\x00" not in value,
         "Unsafe relative path")
    need(all(x and x not in (".", "..") for x in value.split("/")),
         "Non-normal relative path")
    return value


def safe_error(error):
    if isinstance(error, urllib.error.HTTPError):
        return {"type": type(error).__name__, "http_status": error.code}
    if isinstance(error, urllib.error.URLError):
        return {"type": type(error).__name__, "network_error_detail_redacted": True}
    return {"type": type(error).__name__, "message": str(error)[:2048]}


def write_fd(fd, raw):
    view = memoryview(raw)
    while view:
        count = os.write(fd, view[:CHUNK])
        need(count > 0, "Output write made no progress")
        view = view[count:]


def write_new(path, raw, mode=0o600):
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, mode)
    try:
        write_fd(fd, raw)
        os.fsync(fd)
    finally:
        os.close(fd)
    return {"path": str(path), "bytes": len(raw), "sha256": sha(raw)}


def open_regular(path):
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    try:
        need(stat.S_ISREG(os.fstat(fd).st_mode), "Input is not a regular file")
        return os.fdopen(fd, "rb", buffering=0)
    except BaseException:
        os.close(fd)
        raise


def hash_file(path, expected_bytes=None):
    with open_regular(path) as stream:
        before = os.fstat(stream.fileno())
        h = hashlib.sha256()
        count = 0
        while True:
            part = stream.read(CHUNK)
            if not part:
                break
            count += len(part)
            need(expected_bytes is None or count <= expected_bytes, "Input exceeds pinned size")
            h.update(part)
        after = os.fstat(stream.fileno())
        need((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns)
             == (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns),
             "Input changed during hashing")
        need(expected_bytes is None or count == expected_bytes, "Input size mismatch")
        return {"bytes": count, "sha256": h.hexdigest()}


def read_small(path, maximum=MAX_API_JSON):
    with open_regular(path) as stream:
        rows = []
        size = 0
        while True:
            part = stream.read(CHUNK)
            if not part:
                break
            size += len(part)
            need(size <= maximum, "Metadata input exceeded bound")
            rows.append(part)
    return b"".join(rows)


def no_native_audit(event, args):
    if event.startswith(("subprocess.", "os.exec", "os.spawn", "os.posix_spawn", "os.fork")) or event in ("os.system", "os.startfile", "ctypes.dlopen"):
        raise RecoveryRejected("Process/native execution forbidden in DATA-ONLY runner")
    if event in ("socket.connect", "socket.getaddrinfo") and not NETWORK_PHASE:
        raise RecoveryRejected("Network disabled outside fixed acquisition")


def deadline(signum, frame):
    global DEADLINE_EXPIRED
    DEADLINE_EXPIRED = True
    raise DeadlineExceeded("Fixed DATA-ONLY wall deadline exceeded")


def check_deadline():
    if DEADLINE_EXPIRED:
        raise DeadlineExceeded("Fixed DATA-ONLY wall deadline exceeded")


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

POLICY = json.loads(r'''{
  "schema": "manager85-isolated-data-recovery-policy-v1",
  "isolated_branch": "research/manager85-isolated-data-recovery",
  "repository": "taco-jpg/p196-algorithm",
  "scope": {
    "runtime_files": 1492,
    "runtime_links": 12,
    "original_input_pairs": 95,
    "pending804_accepted": false,
    "original_packet_files": 87,
    "native_invocations": 0
  },
  "runtime_root": "/workspace/scratch/075963184f49/manager88_k1_loaded11_gate/runtime",
  "runtime_source_sha256": "1f3752c100e681d087537b44e48159073634dac4e8e596ad9ffd2f7cb3955c50",
  "old95_contract_sha256": "652303d284ad57593410f3faf156b72be68fd8ef6e20fc517c2655f551d361c9",
  "old95_source_sha256": "889a5fa78b722c5b2350173867ed27d29ff99dc6acab1614f5aa5a68a331d1c8",
  "acquisitions": [
    {
      "id": "runtime_archive",
      "kind": "artifact_zip",
      "repository": "taco-jpg/p196-algorithm",
      "artifact_id": 17786433755,
      "run_id": 51633588102,
      "name": "p196-native-runtime-51633588102-1",
      "bytes": 563141676,
      "sha256": "5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8",
      "source_commit": "f4f212529c90473e67ab365a992af37a9d9d5df9"
    },
    {
      "id": "runtime_source",
      "kind": "git_blob",
      "repository": "taco-jpg/p196-algorithm",
      "git_blob": "13f926a536f6e36a66f18ecf517bb21d2127645c",
      "bytes": 39791,
      "sha256": "1f3752c100e681d087537b44e48159073634dac4e8e596ad9ffd2f7cb3955c50"
    },
    {
      "id": "runtime_contract",
      "kind": "git_blob",
      "repository": "taco-jpg/p196-algorithm",
      "git_blob": "f90d01509cd84346a10732085e0fd54b63eb11b8",
      "bytes": 564532,
      "sha256": "54dada40574a3bebeb9c86dcd8582eedfee99f1ed32c45da1b1ef53de167179f"
    },
    {
      "id": "runtime_tests",
      "kind": "git_blob",
      "repository": "taco-jpg/p196-algorithm",
      "git_blob": "94647d386ee22cf776931081bac127c226f947f2",
      "bytes": 88302,
      "sha256": "28d85427ba01e39805cf433dd3b45ae619a29cee87af3e775acff892ab4bd626"
    },
    {
      "id": "old95_helper",
      "kind": "git_blob",
      "repository": "taco-jpg/p196-algorithm",
      "git_blob": "1407718477d4e81642cb53521faa162cf944d702",
      "bytes": 741989,
      "sha256": "cc50bd129714347c4fba80abcfd81347515e168dc806dbf1b6a1cd26cbc301bb"
    },
    {
      "id": "old95_fixed_source",
      "kind": "git_blob",
      "repository": "taco-jpg/p196-algorithm",
      "git_blob": "8ca3671c4b690f7e85f8df515d575bbda7798590",
      "bytes": 38932,
      "sha256": "889a5fa78b722c5b2350173867ed27d29ff99dc6acab1614f5aa5a68a331d1c8"
    },
    {
      "id": "dc2_packet",
      "kind": "git_blob",
      "repository": "taco-jpg/p196-algorithm",
      "git_blob": "dc2af72fa49468951045681220228961997fa2c7",
      "bytes": 5499435,
      "sha256": "b20ab4001ae6e62f9b1ebade2d8b11effa03935324d6182cbfb5e2e77636ecda"
    },
    {
      "id": "ac7_binary_zip",
      "kind": "git_blob",
      "repository": "taco-jpg/p196-algorithm",
      "git_blob": "ac7a75434ee2c04750d5e72c2301429097757ff7",
      "bytes": 1159380,
      "sha256": "0d154a63456b4956109b289306a1a12a4c702e970715fdd54b95db8a7fd9bb5c"
    },
    {
      "id": "core02_capsule",
      "kind": "git_blob",
      "repository": "taco-jpg/p196-algorithm",
      "git_blob": "e4b91a0c00c99da6cac62919163b6f7a235a9487",
      "bytes": 678704,
      "sha256": "83140194a18f83dc6660a8da4dd58f58d91b56a171d994540c0f5e97d44aefad"
    },
    {
      "id": "artifact_17788453198",
      "kind": "artifact_zip",
      "repository": "taco-jpg/p196-algorithm",
      "artifact_id": 17788453198,
      "run_id": 51635700482,
      "name": "direct196-a-dependency-closure-51635700482-1",
      "bytes": 22153212,
      "sha256": "a7431d38d9f5f0aebbcb41a44ada8553a16804954890d4e4ab02ab96664376a1",
      "source_commit": "b22aec9e3fb24a372f956535e3ce1804ea1648ae"
    },
    {
      "id": "artifact_17791409213",
      "kind": "artifact_zip",
      "repository": "taco-jpg/p196-algorithm",
      "artifact_id": 17791409213,
      "run_id": 51645671927,
      "name": "direct196-b-dependency-closure-51645671927-1",
      "bytes": 24217736,
      "sha256": "700001ca093e50b65f101d81082a78d9bedc279dae6e02f6613b0f926085f10a",
      "source_commit": "5f7ca5743b0879454e566107c80a7f2755373e4e"
    },
    {
      "id": "artifact_17800857807",
      "kind": "artifact_zip",
      "repository": "taco-jpg/p196-algorithm",
      "artifact_id": 17800857807,
      "run_id": 51667924997,
      "name": "p196-serotine70-clock-51667924997-1",
      "bytes": 6962650,
      "sha256": "1261ce1dc188936ecfc1f32ca251da10d74dd417496c2ac4be5e72662fb495c4",
      "source_commit": "5c91efaa8a89c92c6259fc3d3906b508b424cdac"
    },
    {
      "id": "artifact_17799348892",
      "kind": "artifact_zip",
      "repository": "taco-jpg/p196-algorithm",
      "artifact_id": 17799348892,
      "run_id": 51664353062,
      "name": "p196-serotine13-middle-value-independent-51664353062-1",
      "bytes": 2169299,
      "sha256": "59da7e147878f7ed7050e3e60f53d7c8ada569d11c89b0a2192d6c7370a84e23",
      "source_commit": "cc43c239cf8ebe4d8c3ced3bfa6d2dd93efb39f8"
    },
    {
      "id": "artifact_17798782439",
      "kind": "artifact_zip",
      "repository": "taco-jpg/p196-algorithm",
      "artifact_id": 17798782439,
      "run_id": 51662260380,
      "name": "p196-serotine13-middle-value-independent-51662260380-1",
      "bytes": 2570857,
      "sha256": "b5526d0c7cfdc9827a10ddceaaf761a891e7f1901a50ff15b26b1f85f2705b0f",
      "source_commit": "647967ad8ad10ddb6d415e3f2d96103f3941818a"
    },
    {
      "id": "artifact_17797825844",
      "kind": "artifact_zip",
      "repository": "taco-jpg/p196-algorithm",
      "artifact_id": 17797825844,
      "run_id": 51658255092,
      "name": "p196-serotine13-middle-value-independent-51658255092-1",
      "bytes": 2220110,
      "sha256": "8ccbc4101cb1b6d4807543fe380566f00eed0205adc3db4e93ed21c97b78c948",
      "source_commit": "18757325f6d48fb351a5b88f90d81775c3ea4960"
    },
    {
      "id": "artifact_17799005002",
      "kind": "artifact_zip",
      "repository": "taco-jpg/p196-algorithm",
      "artifact_id": 17799005002,
      "run_id": 51659333482,
      "name": "r74-incoming1000-controls-51659333482-1",
      "bytes": 22382698,
      "sha256": "525f82058a2ce420d00f8277e639da502bbbf0587996f49b73a411eba28704f9",
      "source_commit": "9fae483161c43b12a13e992221dcf35ed0979f24"
    },
    {
      "id": "artifact_17762999876",
      "kind": "artifact_zip",
      "repository": "taco-jpg/p196-algorithm",
      "artifact_id": 17762999876,
      "run_id": 51576611785,
      "name": "direct196-e764-verification-3be5df40d01b1b7a2583097fac19ecb983d4adf2",
      "bytes": 292210,
      "sha256": "7a4f181c6a09a9ed85e2eecf01e6228ba2dd82fcf4e1f3ad2acc716e65188ac7",
      "source_commit": "3be5df40d01b1b7a2583097fac19ecb983d4adf2"
    },
    {
      "id": "temporal_git_zip",
      "kind": "git_blob",
      "repository": "taco-jpg/p196-algorithm",
      "git_blob": "815a447703488a96130f5122e831070b35302f9e",
      "bytes": 1381887,
      "sha256": "541f4a40dc7ab97858e12c9fd04ae3204c0b6238ba26877ff4e9762a4b6e6edc"
    },
    {
      "id": "core02_source",
      "kind": "git_blob",
      "repository": "taco-jpg/p196-algorithm",
      "git_blob": "3b623070bea3ba85607100e1d57250f6ae8c921d",
      "bytes": 8304,
      "sha256": "44bdde0a4a9cde25acc51b099a41d6da365889fa3406cd047c3466c7c47a458f"
    },
    {
      "id": "core02_capsule_manifest",
      "kind": "git_blob",
      "repository": "taco-jpg/p196-algorithm",
      "git_blob": "6a2453bac5838673c3da5cbb4a72adf6629a8930",
      "bytes": 64486,
      "sha256": "85e5c4233580c8eb23174041f164daae19e82ef5fa94a8504bc553e04d58cfc2"
    }
  ],
  "helper_payloads": [
    {
      "acquisition_id": "runtime_source",
      "path": "materialize_runtime.py",
      "bytes": 39791,
      "sha256": "1f3752c100e681d087537b44e48159073634dac4e8e596ad9ffd2f7cb3955c50",
      "member": null
    },
    {
      "acquisition_id": "runtime_contract",
      "path": "runtime_contract.json",
      "bytes": 564532,
      "sha256": "54dada40574a3bebeb9c86dcd8582eedfee99f1ed32c45da1b1ef53de167179f",
      "member": null
    },
    {
      "acquisition_id": "runtime_tests",
      "path": "test_materializer_guards.py",
      "bytes": 6910,
      "sha256": "636034dade0940640adb9e53495de056760a29b8450b110a9d365fd3e5afc96b",
      "member": {
        "path": "tests/test_materializer_guards.py",
        "field": "body"
      }
    },
    {
      "acquisition_id": "old95_fixed_source",
      "path": "recover_old_inputs.py",
      "bytes": 38932,
      "sha256": "889a5fa78b722c5b2350173867ed27d29ff99dc6acab1614f5aa5a68a331d1c8",
      "member": null
    },
    {
      "acquisition_id": "old95_helper",
      "path": "recovery_contract.json",
      "bytes": 616571,
      "sha256": "652303d284ad57593410f3faf156b72be68fd8ef6e20fc517c2655f551d361c9",
      "member": {
        "path": "recovery_contract.json",
        "field": "content"
      }
    }
  ],
  "limits": {
    "cpu_count": 1,
    "address_space_bytes": 8589934592,
    "wall_seconds": 1500,
    "workflow_minutes": 35,
    "chunk_bytes": 1048576,
    "original95_scanned_uncompressed_cap": 1073741824
  },
  "unknown_original95_coverage": "Only9 pairs had previously demonstrated public member routes; other actual coverage must be measured. Partial validated output is retained.",
  "original_context_scope": "Existing two-target input context; not an asserted minimal closure for a separate retained804 audit.",
  "native_authorization": false,
  "private_library_acquisition": false,
  "automatic_retry": false
}''')


class FixedAcquirer:
    """Single-attempt fixed public GitHub acquisition; no unlisted fallback."""
    def __init__(self, token, root, evidence, state):
        self.token = token
        self.root = root
        self.evidence = evidence
        self.state = state
        self.progress = None
        self.opener = urllib.request.build_opener(
            urllib.request.ProxyHandler({}), NoRedirect(),
            urllib.request.HTTPSHandler(context=ssl.create_default_context()))

    def request(self, url, api=True):
        parsed = urllib.parse.urlsplit(url)
        need(parsed.scheme == "https" and parsed.port in (None, 443)
             and parsed.username is None and parsed.password is None and not parsed.fragment,
             "Invalid acquisition URL")
        if api:
            need(parsed.netloc == "api.github.com" and not parsed.query,
                 "API request left fixed GitHub origin")
        else:
            need(parsed.hostname and any(parsed.hostname.endswith(s) for s in REDIRECT_SUFFIXES),
                 "Artifact redirect left fixed storage suffixes")
        headers = {"User-Agent": "manager85-data-only-recovery",
                   "Accept": "application/vnd.github+json",
                   "X-GitHub-Api-Version": "2022-11-28"}
        if api and self.token:
            headers["Authorization"] = "Bearer " + self.token
        request = urllib.request.Request(url, headers=headers, method="GET")
        return self.opener.open(request, timeout=60)

    def json_response(self, url, maximum=MAX_API_JSON):
        with self.request(url, api=True) as response:
            need(response.status == 200, "Unexpected API response status")
            chunks = []
            size = 0
            while True:
                piece = response.read(CHUNK)
                if not piece:
                    break
                size += len(piece)
                need(size <= maximum, "API JSON exceeded fixed bound")
                chunks.append(piece)
        raw = b"".join(chunks)
        return raw, load_json(raw)

    def blob(self, row):
        object_id = row["git_blob"]
        need(len(object_id) == 40 and all(c in "0123456789abcdef" for c in object_id),
             "Malformed immutable Git blob ID")
        endpoint = API_ORIGIN + "/repos/" + REPOSITORY + "/git/blobs/" + object_id
        raw, response = self.json_response(endpoint)
        need(response["sha"] == object_id and response["encoding"] == "base64",
             "Git blob identity or encoding changed")
        compact = "".join(response["content"].splitlines())
        value = base64.b64decode(compact, validate=True)
        need(len(value) == row["bytes"] == response["size"] and sha(value) == row["sha256"],
             "Immutable Git blob full byte identity mismatch")
        git_digest = hashlib.sha1(
            ("blob " + str(len(value)) + "\0").encode("ascii") + value).hexdigest()
        need(git_digest == object_id, "Git object identity mismatch")
        destination = self.root / (row["id"] + ".blob")
        measured = write_new(destination, value)
        write_new(self.evidence / (row["id"] + ".api-response.json"), raw)
        return {"id": row["id"], "kind": "git_blob", "outcome": "AVAILABLE",
                "local_path": str(destination), "bytes": measured["bytes"],
                "sha256": measured["sha256"], "original_git_blob": object_id}

    def artifact(self, row):
        artifact_id = row["artifact_id"]
        need(type(artifact_id) is int and artifact_id > 0, "Invalid artifact ID")
        endpoint = API_ORIGIN + "/repos/" + REPOSITORY + "/actions/artifacts/" + str(artifact_id)
        raw, metadata = self.json_response(endpoint, maximum=CHUNK)
        write_new(self.evidence / (row["id"] + ".artifact-metadata.json"), raw)
        need(metadata["id"] == artifact_id and metadata["size_in_bytes"] == row["bytes"]
             and metadata["expired"] is False
             and metadata["workflow_run"]["id"] == row["run_id"],
             "Original artifact metadata differs or artifact expired")
        if row.get("name") is not None:
            need(metadata["name"] == row["name"], "Original artifact name differs")
        if metadata.get("digest") is not None:
            need(metadata["digest"] == "sha256:" + row["sha256"],
                 "Original artifact API digest differs")
        try:
            response = self.request(endpoint + "/zip", api=True)
        except urllib.error.HTTPError as redirect:
            need(redirect.code == 302, "Expected artifact redirect absent")
            location = redirect.headers.get("Location")
            need(isinstance(location, str) and location, "Artifact redirect absent")
            redirect.close()
            response = self.request(location, api=False)
            location = None
        destination = self.root / (row["id"] + ".zip")
        fd = os.open(destination, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        h = hashlib.sha256()
        size = 0
        self.progress = {"unaccepted_partial_path": str(destination),
                         "observed_bytes": 0, "observed_sha256": h.hexdigest()}
        try:
            with response:
                need(response.status == 200, "Unexpected artifact storage response")
                while True:
                    piece = response.read(CHUNK)
                    if not piece:
                        break
                    size += len(piece)
                    need(size <= row["bytes"], "Artifact exceeds exact size bound")
                    h.update(piece)
                    write_fd(fd, piece)
                    self.progress.update(observed_bytes=size, observed_sha256=h.hexdigest())
            need(size == row["bytes"] and h.hexdigest() == row["sha256"],
                 "Original artifact ZIP full byte identity mismatch")
            os.fsync(fd)
        finally:
            os.close(fd)
        return {"id": row["id"], "kind": "artifact_zip", "outcome": "AVAILABLE",
                "local_path": str(destination), "bytes": size, "sha256": h.hexdigest(),
                "original_artifact_id": artifact_id, "original_run_id": row["run_id"]}

    def acquire(self, row):
        safe_relative(row["id"])
        need("/" not in row["id"] and row["repository"] == REPOSITORY,
             "Unapproved acquisition identity or repository")
        check_deadline()
        self.progress = None
        try:
            if row["kind"] == "git_blob":
                result = self.blob(row)
            elif row["kind"] == "artifact_zip":
                result = self.artifact(row)
            else:
                raise RecoveryRejected("Unsupported acquisition kind")
        except Exception as error:
            result = {"id": row["id"], "kind": row["kind"],
                      "outcome": "UNAVAILABLE_OR_REJECTED",
                      "local_path": None, "bytes": None, "sha256": None,
                      "unaccepted_partial": self.progress,
                      "error": safe_error(error), "retry_attempted": False}
        self.state["acquisitions"].append(result)
        write_new(self.evidence / (row["id"] + ".acquisition.json"), encoded(result))
        return result


def source_inventory(repository_root):
    expected = {WORKFLOW_PATH, SOURCE_PREFIX + "/runner.py"}
    actual = set()
    for current, directories, files in os.walk(repository_root, followlinks=False):
        directories[:] = [n for n in directories if n != ".git"]
        for name in directories:
            need(not pathlib.Path(current, name).is_symlink(), "Source directory symlink")
        for name in files:
            actual.add(pathlib.Path(current, name).relative_to(repository_root).as_posix())
    need(actual == expected, "Isolated tree must contain exactly the two reviewed files")
    result = []
    for relative in sorted(expected):
        raw = read_small(repository_root / relative)
        result.append({"path": relative, "bytes": len(raw), "sha256": sha(raw)})
    return result


def validate_job_context():
    need(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_REF_NAME") == POLICY["isolated_branch"],
         "Wrong isolated DATA-ONLY source route")
    commit = os.environ.get("GITHUB_SHA", "")
    need(len(commit) == 40 and all(c in "0123456789abcdef" for c in commit),
         "Missing actual source commit")
    need(sys.version_info >= (3, 11) and os.name == "posix", "Python3.11+ POSIX required")
    rows = POLICY["acquisitions"]
    need(0 < len(rows) <= 24 and len({r["id"] for r in rows}) == len(rows),
         "Acquisition count or uniqueness differs")
    need(sum(r["bytes"] for r in rows) <= 3221225472, "Acquisition byte budget exceeded")
    for row in rows:
        safe_relative(row["id"])
        need("/" not in row["id"] and row["repository"] == REPOSITORY
             and type(row["bytes"]) is int and 0 < row["bytes"] <= 2147483648
             and len(row["sha256"]) == 64
             and row["kind"] in ("git_blob", "artifact_zip"),
             "Unbound acquisition row")
    return {"repository": REPOSITORY, "commit": commit,
            "branch": POLICY["isolated_branch"],
            "run_id": os.environ["GITHUB_RUN_ID"],
            "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"]}


def apply_limits():
    permitted = os.sched_getaffinity(0)
    need(permitted, "No permitted CPU")
    os.sched_setaffinity(0, {min(permitted)})
    resource.setrlimit(resource.RLIMIT_AS, (8589934592, 8589934592))
    resource.setrlimit(resource.RLIMIT_FSIZE, (2147483648, 2147483648))
    resource.setrlimit(resource.RLIMIT_NOFILE, (512, 512))
    resource.setrlimit(resource.RLIMIT_CPU, (1500, 1530))
    signal.signal(signal.SIGALRM, deadline)
    signal.setitimer(signal.ITIMER_REAL, 1500)
    return {"cpu_affinity": sorted(os.sched_getaffinity(0)),
            "address_space_limit": resource.getrlimit(resource.RLIMIT_AS),
            "file_size_limit": resource.getrlimit(resource.RLIMIT_FSIZE),
            "open_file_limit": resource.getrlimit(resource.RLIMIT_NOFILE),
            "cpu_time_limit": resource.getrlimit(resource.RLIMIT_CPU),
            "wall_deadline_seconds": 1500}


def deploy_helpers(index, root):
    root.mkdir(mode=0o700)
    mapping = {r["id"]: r for r in index}
    capsules = {}
    output = []
    for row in POLICY["helper_payloads"]:
        acquired = mapping[row["acquisition_id"]]
        need(acquired["outcome"] == "AVAILABLE", "Pinned helper source unavailable")
        name = safe_relative(row["path"])
        need("/" not in name, "Helper directory is flat")
        if row["member"] is None:
            raw = read_small(acquired["local_path"])
        else:
            aid = row["acquisition_id"]
            if aid not in capsules:
                capsules[aid] = load_json(read_small(acquired["local_path"]))
            member = row["member"]
            matches = [r for r in capsules[aid]["files"] if r["path"] == member["path"]]
            need(len(matches) == 1, "Helper member absent or duplicated")
            content = matches[0][member["field"]]
            need(isinstance(content, str), "Helper member is not a complete UTF8 body")
            raw = content.encode("utf-8")
        need(len(raw) == row["bytes"] and sha(raw) == row["sha256"], "Pinned helper identity differs")
        write_new(root / name, raw)
        output.append({"path": str(root / name), "bytes": len(raw), "sha256": sha(raw)})
    return output


def parse_helper(path):
    raw = read_small(path)
    tree = ast.parse(raw.decode("utf-8"), filename=str(path), mode="exec")
    blocked = {"subprocess", "ctypes", "socket", "urllib", "requests", "http", "ftplib"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            need(not any(a.name.split(".")[0] in blocked for a in node.names),
                 "Data helper imports process or network module")
        elif isinstance(node, ast.ImportFrom):
            need((node.module or "").split(".")[0] not in blocked, "Disallowed helper import")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
            need(node.func.attr not in ("system", "popen", "execv", "execve", "spawnv",
                                      "spawnve", "fork", "forkpty", "posix_spawn"),
                 "Data helper contains process launch")
    return {"path": str(path), "sha256": sha(raw), "status": "ACTUAL_PYTHON_PARSE_POLICY_PASS"}


def python_stage(label, source, argv, output, state, signal_fixture=False):
    check_deadline()
    before = time.monotonic()
    row = {"label": label, "source": str(source), "source_identity": hash_file(source),
           "argv": [str(source)] + list(argv), "status": "RUNNING",
           "native_invocations": 0}
    write_new(output / (label + ".started.json"), encoded(row))
    previous_argv = sys.argv[:]
    previous_timer = signal.setitimer(signal.ITIMER_REAL, 0) if signal_fixture else None
    log_path = output / (label + ".log")
    code = 1
    try:
        with open(log_path, "x", encoding="utf-8") as log:
            with contextlib.redirect_stdout(log), contextlib.redirect_stderr(log):
                sys.argv = [str(source)] + list(argv)
                try:
                    runpy.run_path(str(source), run_name="__main__")
                    code = 0
                except SystemExit as stopped:
                    code = 0 if stopped.code is None else stopped.code
                    need(type(code) is int, "Non-integer Python helper exit")
                except Exception as error:
                    row["error"] = safe_error(error)
                    code = 1
    finally:
        sys.argv = previous_argv
        elapsed = time.monotonic() - before
        if previous_timer is not None:
            signal.signal(signal.SIGALRM, deadline)
            remaining = previous_timer[0] - elapsed
            if remaining <= 0:
                global DEADLINE_EXPIRED
                DEADLINE_EXPIRED = True
            else:
                signal.setitimer(signal.ITIMER_REAL, remaining, previous_timer[1])
        row.update(status="PASSED" if code == 0 else "FAILED",
                   returncode=code, seconds=elapsed, process_launches=0)
        if log_path.exists():
            row["complete_log"] = {"path": str(log_path), **hash_file(log_path)}
        write_new(output / (label + ".result.json"), encoded(row))
        state["python_stages"].append(row)
    check_deadline()
    return code


def workspace_parent(destination):
    text = str(destination)
    need(text.startswith("/workspace/scratch/"), "Restore destination is outside fixed workspace")
    relative = safe_relative(text[len("/workspace/"):])
    root = os.open("/workspace", os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        parts = relative.split("/")
        for component in parts[:-1]:
            try:
                os.mkdir(component, 0o700, dir_fd=root)
            except FileExistsError:
                pass
            following = os.open(component, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW,
                                dir_fd=root)
            info = os.fstat(following)
            need(info.st_uid == os.getuid(), "Restore parent has another owner")
            os.close(root)
            root = following
        return root, parts[-1]
    except BaseException:
        os.close(root)
        raise


def install_exact(source, destination, pin):
    parent, leaf = workspace_parent(destination)
    target_fd = None
    try:
        target_fd = os.open(leaf, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                            0o600, dir_fd=parent)
        h = hashlib.sha256()
        count = 0
        with open_regular(source) as stream:
            while True:
                part = stream.read(CHUNK)
                if not part:
                    break
                count += len(part)
                need(count <= pin["bytes"], "Restore copy exceeds fixed bytes")
                h.update(part)
                write_fd(target_fd, part)
        need(count == pin["bytes"] and h.hexdigest() == pin["sha256"],
             "Restored original bytes differ")
        os.fsync(target_fd)
        os.fchmod(target_fd, 0o644)
        need(os.fstat(target_fd).st_nlink == 1, "Unexpected restored hardlink")
        return {"source": str(source), "destination": str(destination),
                "bytes": count, "sha256": h.hexdigest(),
                "status": "NEWLY_RESTORED_ISOLATED_HOST",
                "original_host_survival_claimed": False}
    finally:
        if target_fd is not None:
            os.close(target_fd)
        os.close(parent)


def restore_compatible_inputs(contract, result, acquired, state):
    need(result["schema"] == "manager85-exact95-data-recovery-result-v1"
         and result["status"] == "COMPLETE" and result["new_acceptance"] is False
         and result["native_calls"] == 0, "Recovery is incomplete or rejected")
    need(result["contract_sha256"] == POLICY["old95_contract_sha256"],
         "Recovery receipt contract differs")
    fixed = contract["restore_map"]
    observed = result["restore_map"]
    need(observed["eligible_for_separate_install"] is True
         and result["all_restored_files_label"] == "NEWLY_RESTORED_ISOLATED_HOST",
         "Recovery restore-map label changed")
    need(len(fixed["donor_files"]) == len(observed["donor_files"]) == 188,
         "Exact188 non-null donor destinations differ")
    for original, row in zip(fixed["donor_files"], observed["donor_files"]):
        need(all(row[k] == original[k] for k in original) and row["recovered"] is True,
             "Original donor identity or destination changed")
        record = install_exact(row["recovered_source_path"], row["absolute_destination"], row)
        state["restored_donors"].append(record)
    nulls = fixed["null_donor_targets"]
    need(len(nulls) == 2 and all(r["donor_path"] is None for r in nulls),
         "Null ThirdActual donors must remain null")
    carrier = fixed["required_carrier_archive"]
    archive = next(r for r in acquired if r["id"] == carrier["acquisition_id"])
    need(archive["outcome"] == "AVAILABLE", "Required original Gate5 ZIP unavailable")
    state["restored_gate5"] = install_exact(
        archive["local_path"], carrier["absolute_destination"], carrier)
    packet_scope = result["scopes"]["packet87"]
    need(packet_scope["byte_complete"] is True and packet_scope["present_files"] == 87,
         "Original87 packet incomplete")
    packet_root = fixed["packet_root"]
    for row in contract["packet"]["inventory"]:
        need(row["path"].startswith("packet/"), "Original packet prefix changed")
        name = safe_relative(row["path"][7:])
        record = install_exact(pathlib.Path(packet_scope["destination"]) / name,
                               packet_root + "/" + name, row)
        state["restored_packet_files"].append(record)
    need(len(state["restored_packet_files"]) == 87, "Wrong restored packet count")
    state["null_donor_routes"] = nulls
    state["compatible_packet_root"] = packet_root


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    need(spec is not None and spec.loader is not None, "Pinned Python module load unavailable")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def unchanged_gate_data_checks(packet_root, state):
    from types import SimpleNamespace
    root = pathlib.Path(packet_root)
    gate_path = root / "gate.py"
    need(hash_file(gate_path) == {
        "bytes": 62748,
        "sha256": "dddc64451bfcc90a9ba8ba94802b47206518c17a2c868444cb09d10efb782f4b"},
        "Original unchanged gate identity differs")
    need(hash_file(root / "input-manifest.json")["sha256"]
         == "3f43f0bfdc397a3c3bfe9b5f33e270dc5c04d18f2c867f8d0ceedcc0fadbfdaa",
         "Original inactive manifest differs")
    old_path = sys.path[:]
    try:
        gate = load_module("manager85_original_gate_data_only", gate_path)
        runtime_root = pathlib.Path(POLICY["runtime_root"])
        args = SimpleNamespace(
            packet=root,
            expected_manifest="3f43f0bfdc397a3c3bfe9b5f33e270dc5c04d18f2c867f8d0ceedcc0fadbfdaa",
            runtime_receipt=root / "evidence/runtime_fresh_intake.json",
            expected_runtime_receipt="0412d1f1c6cd840a44ffbef95d466d5385baea48f5b59197b7451b32ecb83d1f",
            toolchain=runtime_root / "toolchain",
            checker=runtime_root / "checker/.lake/build/bin/lean4checker")
        checked_packet = gate.packet(args)
        checked_runtime = gate.runtime(args)
        state["unchanged_gate_data_checks"] = {
            "status": "PASS_ORIGINAL_PACKET_AND_RUNTIME_READERS_ONLY",
            "controller_sha256": "dddc64451bfcc90a9ba8ba94802b47206518c17a2c868444cb09d10efb782f4b",
            "manifest_sha256": args.expected_manifest,
            "accepted_import_count": len(checked_packet["accepted_imports"]),
            "runtime": checked_runtime,
            "functions_called": ["packet", "runtime"],
            "functions_not_called": ["main", "authorize", "run", "stage"],
            "historical_authority_is_not_current_authorization": True,
            "native_invocations": 0, "new_proof_acceptance": False}
    finally:
        sys.path[:] = old_path


def make_old95_index(contract, acquired, evidence):
    available = {r["id"]: r for r in acquired}
    items = []
    for pin in contract["acquisitions"]:
        observed = available.get(pin["id"])
        row = {"id": pin["id"], "outcome": "NOT_ATTEMPTED",
               "path": None, "bytes": None, "sha256": None,
               "error_code": None, "error_evidence_sha256": None}
        if observed is not None and observed["outcome"] == "AVAILABLE":
            row.update(outcome="ACQUIRED", path=observed["local_path"],
                       bytes=observed["bytes"], sha256=observed["sha256"])
            for key in ("repository", "artifact_id", "run_id", "git_blob"):
                row[key] = pin.get(key)
        elif observed is not None:
            error_path = evidence / (pin["id"] + ".acquisition.json")
            row.update(outcome="FAILED", error_code="FIXED_ACQUISITION_FAILED",
                       error_evidence_sha256=hash_file(error_path)["sha256"])
        items.append(row)
    return {"schema": "manager85-old-input-acquisition-index-v1", "items": items}


def preflight(args):
    repository_root = pathlib.Path(os.environ["GITHUB_WORKSPACE"]).absolute()
    work = pathlib.Path(args.work_root).absolute()
    expected = pathlib.Path(os.environ["RUNNER_TEMP"]) / (
        "manager85-data-recovery-" + os.environ["GITHUB_RUN_ID"] + "-"
        + os.environ["GITHUB_RUN_ATTEMPT"])
    need(work == expected and not work.exists(), "Wrong or existing evidence root")
    work.mkdir(mode=0o700)
    output = work / "output"
    output.mkdir(mode=0o700)
    controls = output / "controls"
    controls.mkdir(mode=0o700)
    result = {"status": "PREFLIGHT_INCOMPLETE", "new_proof_acceptance": False,
              "native_authorization": False}
    try:
        inventory = source_inventory(repository_root)
        for row in inventory:
            name = "workflow.yml" if row["path"] == WORKFLOW_PATH else "runner.py"
            write_new(controls / name, read_small(repository_root / row["path"]))
        write_new(output / "source_inventory.json", encoded(inventory))
        result["source_context"] = validate_job_context()
        result["source_inventory"] = inventory
        result["status"] = "PASS_ISOLATED_DATA_SOURCE_PREFLIGHT"
        result["policy_sha256"] = sha(encoded(POLICY))
        result["host"] = {"platform": platform.platform(),
                          "machine": platform.machine(), "python": sys.version,
                          "python_executable": sys.executable,
                          "uid": os.getuid(), "gid": os.getgid(),
                          "runner_environment": os.environ.get("RUNNER_ENVIRONMENT"),
                          "historical_host_survival_claimed": False}
        return_code = 0
    except Exception as error:
        result["status"] = "FAILED_PREFLIGHT_NO_ACQUISITION"
        result["error"] = safe_error(error)
        return_code = 1
    write_new(output / "preflight.json", encoded(result))
    print(json.dumps({"status": result["status"], "evidence": str(output)}, sort_keys=True))
    return return_code


def validate_new_workspace(output):
    raw = read_small(output / "workspace-bootstrap.json", CHUNK)
    receipt = load_json(raw)
    need(receipt["status"] == "CREATED_FRESH_OWNED_WORKSPACE"
         and receipt["uid"] == os.getuid() and receipt["gid"] == os.getgid(),
         "Fresh workspace bootstrap absent")
    info = os.stat("/workspace", follow_symlinks=False)
    need(stat.S_ISDIR(info.st_mode) and info.st_uid == os.getuid()
         and stat.S_IMODE(info.st_mode) == 0o700
         and info.st_dev == receipt["device"] and info.st_ino == receipt["inode"],
         "Fresh workspace identity changed")
    return {"receipt_sha256": sha(raw), "identity": receipt,
            "status_label": "NEWLY_RESTORED_ISOLATED_HOST"}


def collect_runtime_metadata(output):
    parent = pathlib.Path(POLICY["runtime_root"]).parent
    destination = output / "runtime_evidence"
    if not destination.exists():
        destination.mkdir(mode=0o700)
    copied = []
    for name in ("materialization-journal.jsonl", "materialization-result.json",
                 "materialization-failure.json"):
        source = parent / name
        if source.is_file() and not source.is_symlink():
            raw = read_small(source, 64 * CHUNK)
            target = destination / name
            if not target.exists():
                copied.append(write_new(target, raw))
            else:
                need(hash_file(target) == {"bytes": len(raw), "sha256": sha(raw)},
                     "Previously preserved runtime evidence changed")
                copied.append({"path": str(target), "bytes": len(raw), "sha256": sha(raw)})
    return copied


def runtime_receipt_passes(output):
    path = output / "runtime_evidence/materialization-result.json"
    failure = output / "runtime_evidence/materialization-failure.json"
    need(path.is_file() and not failure.exists(), "Runtime materialization did not complete")
    raw = read_small(path, 64 * CHUNK)
    receipt = load_json(raw)
    journal_raw = read_small(output / "runtime_evidence/materialization-journal.jsonl", 64 * CHUNK)
    journal = [load_json(line) for line in journal_raw.splitlines() if line]
    need(receipt["status"] == "PASS_EXACT_TOOL_BYTES_MATERIALIZED"
         and receipt["verified_regular_files"] == 1492
         and receipt["verified_symlinks"] == 12
         and receipt["native_invocations"] == 0
         and journal and journal[-1]["event"] == "COMMITTED"
         and journal[-1]["receipt_sha256"] == sha(raw),
         "Runtime receipt or commit marker differs")
    return {"receipt_sha256": sha(raw), "journal_sha256": sha(journal_raw),
            "regular_files": 1492, "symlinks": 12,
            "status": "PASS_NEWLY_RESTORED_RUNTIME_DATA_ONLY"}


def copy_evidence_file(source, destination, pin):
    target = os.open(destination, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    h = hashlib.sha256()
    count = 0
    try:
        with open_regular(source) as stream:
            while True:
                part = stream.read(CHUNK)
                if not part:
                    break
                count += len(part)
                need(count <= pin["bytes"], "Evidence copy exceeds pinned size")
                h.update(part)
                write_fd(target, part)
        need(count == pin["bytes"] and h.hexdigest() == pin["sha256"],
             "Evidence copy identity differs")
        os.fsync(target)
    finally:
        os.close(target)
    return {"path": str(destination), "bytes": count, "sha256": h.hexdigest()}


def execute_data(args):
    global NETWORK_PHASE
    work = pathlib.Path(args.work_root).absolute()
    output = work / "output"
    pre = load_json(read_small(output / "preflight.json"))
    need(pre["status"] == "PASS_ISOLATED_DATA_SOURCE_PREFLIGHT"
         and pre["source_context"] == validate_job_context()
         and pre["source_inventory"] == source_inventory(pathlib.Path(os.environ["GITHUB_WORKSPACE"])),
         "Preflight source context changed")
    state = {
        "schema": "manager85-isolated-data-recovery-result-v1",
        "status": "INCOMPLETE_DATA_ONLY",
        "source_context": pre["source_context"],
        "source_inventory": pre["source_inventory"],
        "policy_sha256": sha(encoded(POLICY)),
        "started_unix_time": time.time(),
        "acquisitions": [], "python_stages": [],
        "restored_donors": [], "restored_packet_files": [],
        "new_proof_acceptance": False, "Lean_checker_invocations": 0,
        "native_authorization": False, "main_or_canonical_writes": 0,
        "private_library_transfers": 0,
        "old95_scope": "Historical two-target controller input context; smaller audit scope requires its separate review.",
        "partial_validated_outputs_must_be_preserved": True,
        "historical_host_survival_claimed": False}
    write_new(output / "run-start.json", encoded(state))
    acquirer = None
    exit_code = 1
    try:
        state["new_workspace"] = validate_new_workspace(output)
        need(os.listdir("/workspace/scratch") == [], "Fresh isolated workspace is not empty")
        state["resource_limits"] = apply_limits()
        sys.addaudithook(no_native_audit)
        required_disk = (sum(r["bytes"] for r in POLICY["acquisitions"])
                         + 1509088633 + 2 * 49116902
                         + 1073741824 + 268435456 + 1073741824)
        volumes = {}
        for name in (str(work), "/workspace"):
            v = os.statvfs(name)
            available = v.f_bavail * v.f_frsize
            need(available >= required_disk, "Insufficient disk for bounded DATA-ONLY recovery")
            volumes[name] = available
        state["disk_budget"] = {"required_bytes": required_disk, "observed_free_bytes": volumes}
        inputs = work / "acquisition"
        inputs.mkdir(mode=0o700)
        acquire_evidence = output / "acquisition"
        acquire_evidence.mkdir(mode=0o700)
        acquirer = FixedAcquirer(os.environ.get("GITHUB_TOKEN"), inputs, acquire_evidence, state)
        NETWORK_PHASE = True
        try:
            for row in POLICY["acquisitions"]:
                acquirer.acquire(row)
        finally:
            NETWORK_PHASE = False
            acquirer.token = None
            os.environ.pop("GITHUB_TOKEN", None)
            os.environ.pop("GH_TOKEN", None)
        write_new(output / "all_acquisitions.json", encoded(state["acquisitions"]))
        helpers = output / "helpers"
        state["helper_payloads"] = deploy_helpers(state["acquisitions"], helpers)
        state["python_parse_checks"] = [
            parse_helper(helpers / name) for name in
            ("materialize_runtime.py", "recover_old_inputs.py", "test_materializer_guards.py")]
        guard_code = python_stage(
            "01-runtime-rejection-checks", helpers / "test_materializer_guards.py",
            ["--source", str(helpers / "materialize_runtime.py"),
             "--sha256", POLICY["runtime_source_sha256"]],
            output, state, signal_fixture=True)
        need(guard_code == 0, "Runtime data-guard tests failed; materialization blocked")
        contract = load_json(read_small(helpers / "recovery_contract.json"))
        need(sha(read_small(helpers / "recovery_contract.json")) == POLICY["old95_contract_sha256"],
             "Exact old95 recovery contract changed")
        old_index = make_old95_index(contract, state["acquisitions"], acquire_evidence)
        index_path = output / "old95_input_index.json"
        write_new(index_path, encoded(old_index))
        recovery_code = python_stage(
            "02-original-input-recovery", helpers / "recover_old_inputs.py",
            ["--spec", str(helpers / "recovery_contract.json"),
             "--inputs", str(index_path), "--destination", str(output / "exact95"),
             "--pending-destination", str(output / "pending804"),
             "--packet-destination", str(output / "original87"),
             "--receipt-directory", str(output / "old95_evidence")],
            output, state)
        state["old95_helper_exit"] = recovery_code

        acquired = {r["id"]: r for r in state["acquisitions"]}
        gate5 = acquired.get("artifact_17791409213")
        if gate5 and gate5["outcome"] == "AVAILABLE":
            carriers = output / "original_carriers"
            carriers.mkdir(mode=0o700)
            state["preserved_original_gate5_zip"] = copy_evidence_file(
                gate5["local_path"], carriers / "gate5.zip",
                contract["restore_map"]["required_carrier_archive"])
        runtime_row = acquired.get("runtime_archive")
        runtime_code = None
        if runtime_row and runtime_row["outcome"] == "AVAILABLE":
            destination = str(pathlib.Path(POLICY["runtime_root"]).parent)
            parent_fd, leaf = workspace_parent(destination)
            os.close(parent_fd)
            runtime_code = python_stage(
                "03-runtime-materialization", helpers / "materialize_runtime.py",
                ["--contract", str(helpers / "runtime_contract.json"),
                 "--archive", runtime_row["local_path"],
                 "--destination", destination, "--perform-materialization"],
                output, state)
        else:
            state["runtime_stage"] = "NOT_REACHED_EXACT_ORIGINAL_ARCHIVE_UNAVAILABLE"
        state["runtime_helper_exit"] = runtime_code
        state["runtime_evidence_files"] = collect_runtime_metadata(output)
        recovered_path = output / "old95_evidence/receipt.json"
        if recovered_path.is_file():
            recovered = load_json(read_small(recovered_path, 64 * CHUNK))
            state["original_input_result"] = {
                "path": str(recovered_path), **hash_file(recovered_path),
                "status": recovered["status"], "scopes": recovered["scopes"],
                "missing_or_rejected_preserved": True}
        else:
            recovered = None
            state["original_input_result"] = {"status": "NO_COMPLETE_HELPER_RECEIPT"}
        if runtime_code == 0:
            state["runtime_stage"] = runtime_receipt_passes(output)
        if recovery_code == 0 and runtime_code == 0 and recovered is not None:
            restore_compatible_inputs(contract, recovered, state["acquisitions"], state)
            unchanged_gate_data_checks(state["compatible_packet_root"], state)
            state["status"] = "PASS_EXACT_DATA_RECOVERY_NO_NATIVE_NO_NEW_PROOF"
            exit_code = 0
        else:
            state["status"] = "INCOMPLETE_OR_REJECTED_DATA_RECOVERY_PARTIAL_BYTES_PRESERVED"
            exit_code = 2
        write_new(output / "compatible_restore_map.json", encoded({
            "schema": "manager85-new-isolated-host-original-path-restore-map-v1",
            "status": state["status"],
            "runtime_root": POLICY["runtime_root"],
            "donors": state["restored_donors"],
            "original_gate5": state.get("restored_gate5"),
            "original_packet_files": state["restored_packet_files"],
            "null_donors_unchanged": contract["restore_map"]["null_donor_targets"],
            "packet_root": state.get("compatible_packet_root"),
            "status_label": "NEWLY_RESTORED_ISOLATED_HOST",
            "old_native_authority_reusable": False,
            "subsequent_native_step_authorized": False,
            "pending804_accepted": False,
            "new_proof_acceptance": False}))
    except BaseException as error:
        state["status"] = "FAILED_OR_INTERRUPTED_DATA_RECOVERY_PARTIAL_BYTES_PRESERVED"
        state["error"] = safe_error(error)
        if acquirer is not None:
            state["unaccepted_acquisition_progress"] = acquirer.progress
        exit_code = 1
    finally:
        NETWORK_PHASE = False
        os.environ.pop("GITHUB_TOKEN", None)
        os.environ.pop("GH_TOKEN", None)
        signal.setitimer(signal.ITIMER_REAL, 0)
        try:
            state["runtime_evidence_files"] = collect_runtime_metadata(output)
        except Exception as preservation_error:
            state["runtime_preservation_error"] = safe_error(preservation_error)
            exit_code = 1
            state["status"] = "FAILED_RUNTIME_EVIDENCE_PRESERVATION"
        state["finished_unix_time"] = time.time()
        state["actual_runner_exit_code"] = exit_code
        state["ephemeral_host_warning"] = (
            "This is a newly restored isolated job host. Uploaded bytes and receipts survive "
            "only through the actual artifact; these absolute host paths are not a promise "
            "of persistence into another job. A later native route requires a new current "
            "census, claim and concrete grant. No native action was authorized here.")
        write_new(output / "final_result.json", encoded(state))
    print(json.dumps({"status": state["status"], "evidence": str(output),
                      "Lean_checker_invocations": 0}, sort_keys=True))
    return exit_code


def main():
    parser = argparse.ArgumentParser(description="Fixed isolated DATA-ONLY recovery")
    parser.add_argument("--work-root", required=True)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--preflight", action="store_true")
    mode.add_argument("--execute-data-only", action="store_true")
    args = parser.parse_args()
    if args.preflight:
        return preflight(args)
    if args.execute_data_only:
        return execute_data(args)
    print(json.dumps({"status": "INACTIVE_NOT_EXECUTED", "native_authorization": False}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
