#!/usr/bin/env python3
"""Export one existing artifact's exact bytes. Never invoke a compiler or checker."""
import base64, hashlib, io, json, os, pathlib, resource, urllib.error, urllib.parse, urllib.request, zipfile
REPO = "taco-jpg/p196-algorithm"
ARTIFACT_ID = 17785721470
RUN_ID = 51627760193
EXPECTED_ZIP_SHA256 = "6103fc0a90de065b1071811603150ea9afa11560703463174d8bd18a968a75f5"
EXPECTED_ZIP_BYTES = 620918
TARGET_OBJECT_SHA256 = "457f7b19db5540d2b27b2c9005c584eb564cdb6e7441d4a512b5bf9b3dbc3a89"
TARGET_SOURCE_SHA256 = "9adc7122031eb0749f399c672cd43acb39c0a78d6d69bd46504a2240fe760327"
OUTPUT_ROOT = "research/checkpoints/13b-cloud-artifact-byte-recovery/exports/PositivePredecessor"
CHUNK_BYTES = 65536
MAX_ARCHIVE_BYTES = 8 * 1024 * 1024
MAX_MEMBER_BYTES = 16 * 1024 * 1024
MAX_TOTAL_BYTES = 64 * 1024 * 1024
MAX_MEMBERS = 512
resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
resource.setrlimit(resource.RLIMIT_CPU, (300, 300))
if hasattr(os, "sched_getaffinity"):
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
TOKEN = os.environ["GH_TOKEN"]
HEAD = os.environ["GITHUB_SHA"]
assert os.environ["GITHUB_REPOSITORY"] == REPO

def digest(data):
    return hashlib.sha256(data).hexdigest()

def jbytes(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode("utf-8")

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def api(path, value=None):
    assert path.startswith("/repos/" + REPO + "/")
    request = urllib.request.Request(
        "https://api.github.com" + path,
        data=None if value is None else jbytes(value),
        headers={"Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28", "Content-Type": "application/json"},
        method="GET" if value is None else "POST")
    with urllib.request.build_opener(NoRedirect).open(request, timeout=90) as response:
        return json.load(response)

def download_zip():
    request = urllib.request.Request(
        f"https://api.github.com/repos/{REPO}/actions/artifacts/{ARTIFACT_ID}/zip",
        headers={"Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28"})
    opener = urllib.request.build_opener(NoRedirect)
    try:
        response = opener.open(request, timeout=90)
    except urllib.error.HTTPError as error:
        if error.code != 302:
            raise RuntimeError(f"Artifact redirect request failed with HTTP {error.code}") from None
        location = error.headers["Location"]
        if urllib.parse.urlsplit(location).scheme != "https":
            raise RuntimeError("Non-HTTPS artifact redirect")
        # Never send the repository credential to the signed download endpoint.
        response = urllib.request.urlopen(urllib.request.Request(location), timeout=90)
    with response:
        raw = response.read(MAX_ARCHIVE_BYTES + 1)
    if len(raw) > MAX_ARCHIVE_BYTES:
        raise RuntimeError("Artifact exceeds the fixed recovery limit")
    return raw

metadata = api(f"/repos/{REPO}/actions/artifacts/{ARTIFACT_ID}")
assert metadata["id"] == ARTIFACT_ID
assert metadata["workflow_run"]["id"] == RUN_ID
assert metadata["size_in_bytes"] == EXPECTED_ZIP_BYTES
assert metadata["digest"] == "sha256:" + EXPECTED_ZIP_SHA256
assert not metadata["expired"]
archive = download_zip()
assert len(archive) == EXPECTED_ZIP_BYTES
assert digest(archive) == EXPECTED_ZIP_SHA256

tree_entries = []
def text_entry(relative, value):
    assert isinstance(value, str)
    tree_entries.append({"path": OUTPUT_ROOT + "/" + relative,
                         "mode": "100644", "type": "blob", "content": value})

def chunks(relative, raw):
    records = []
    for offset in range(0, len(raw), CHUNK_BYTES):
        part = raw[offset:offset + CHUNK_BYTES]
        path = relative + f"/{offset // CHUNK_BYTES:05d}.b64"
        encoded = base64.b64encode(part).decode("ascii") + "\n"
        text_entry(path, encoded)
        records.append({"path": OUTPUT_ROOT + "/" + path, "offset": offset,
                        "bytes": len(part), "sha256": digest(part),
                        "base64_text_sha256": digest(encoded.encode("ascii"))})
    return records

zip_chunks = chunks("zip", archive)
members = []
seen = set()
total = 0
target_object_found = False
target_source_found = False
with zipfile.ZipFile(io.BytesIO(archive)) as zf:
    infos = zf.infolist()
    assert len(infos) <= MAX_MEMBERS
    for index, info in enumerate(infos):
        name = info.filename
        path = pathlib.PurePosixPath(name)
        assert name not in seen
        seen.add(name)
        assert not path.is_absolute() and ".." not in path.parts and "\\" not in name
        if info.is_dir():
            continue
        assert 0 <= info.file_size <= MAX_MEMBER_BYTES
        total += info.file_size
        assert total <= MAX_TOTAL_BYTES
        raw = zf.read(info)
        assert len(raw) == info.file_size
        item = {"member": name, "bytes": len(raw), "sha256": digest(raw)}
        if name.endswith("objects/P196/NeutralNineBoundaryClock/PredecessorTrace/Positive.olean"):
            assert item["sha256"] == TARGET_OBJECT_SHA256 and len(raw) > 0
            target_object_found = True
        if name.endswith("source/lean/P196/NeutralNineBoundaryClock/PredecessorTrace/Positive.lean"):
            assert item["sha256"] == TARGET_SOURCE_SHA256
            target_source_found = True
        try:
            decoded = raw.decode("utf-8")
            assert "\x00" not in decoded
        except (UnicodeDecodeError, AssertionError):
            item["encoding"] = "base64-chunks"
            item["chunks"] = chunks(f"binary/{index:04d}", raw)
        else:
            item["encoding"] = "utf-8"
            relative = "text/" + name + ".txt"
            text_entry(relative, decoded)
            item["path"] = OUTPUT_ROOT + "/" + relative
        members.append(item)
assert target_object_found and target_source_found
manifest = {
    "status": "EXACT_EXISTING_ARTIFACT_BYTES_EXPORTED_NO_VERIFICATION_RUN",
    "artifact_id": ARTIFACT_ID, "source_run_id": RUN_ID,
    "archive_bytes": len(archive), "archive_sha256": digest(archive),
    "target_source_sha256": TARGET_SOURCE_SHA256,
    "target_object_sha256": TARGET_OBJECT_SHA256,
    "export_workflow_head": HEAD, "export_script_sha256": digest(pathlib.Path(__file__).read_bytes()),
    "chunk_bytes": CHUNK_BYTES, "zip_chunks": zip_chunks,
    "members": members, "member_count": len(members), "total_uncompressed_bytes": total,
    "compiler_invocations": 0, "checker_invocations": 0,
    "branch_updates": 0, "policy_or_proof_edits": 0
}
manifest_raw = jbytes(manifest)
text_entry("MANIFEST.json", manifest_raw.decode("utf-8"))
head = api(f"/repos/{REPO}/git/commits/{HEAD}")
tree = api(f"/repos/{REPO}/git/trees", {"base_tree": head["tree"]["sha"], "tree": tree_entries})
commit = api(f"/repos/{REPO}/git/commits", {
    "message": "Preserve exact existing PositivePredecessor artifact bytes; no compiler or checker",
    "tree": tree["sha"], "parents": [HEAD]})
print(json.dumps({"status": "ARTIFACT_EXPORT_COMPLETE", "commit": commit["sha"],
                  "manifest_path": OUTPUT_ROOT + "/MANIFEST.json",
                  "manifest_sha256": digest(manifest_raw), "artifact_sha256": digest(archive),
                  "exported_files": len(tree_entries), "members": len(members),
                  "total_uncompressed_bytes": total, "compiler_invocations": 0,
                  "checker_invocations": 0, "branch_updates": 0}, indent=2))
