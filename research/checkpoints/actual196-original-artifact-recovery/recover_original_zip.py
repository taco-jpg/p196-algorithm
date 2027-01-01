import base64
import hashlib
import json
import os
import urllib.request
import urllib.parse

a = RECOVERY
part = PART
assert a["schema"] == "p196-original-artifact-byte-recovery-v1"
assert a["repository"] == "taco-jpg/p196-algorithm"
assert a["run_id"] == 53190550617
assert a["original_head"] == "73e48e87bd64a962d2c6463e8447a216f9e7db82"
assert a["artifact_id"] == 18421098500
assert a["zip_bytes"] == 1971835
assert a["zip_sha256"] == "25d8a034efc28c6174c64bcd7eed662c47b88f23020335a340ccf1540ff57803"
assert a["part_bytes"] == 1048572
assert part in (0, 1)
token = os.environ["P196_CI_TOKEN"]
base = "https://api.github.com/repos/" + a["repository"] + "/actions/artifacts/" + str(a["artifact_id"])

class ScopedRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, msg, headers, newurl):
        assert urllib.parse.urlparse(newurl).scheme == "https"
        redirected = super().redirect_request(request, fp, code, msg, headers, newurl)
        if redirected is not None and urllib.parse.urlparse(request.full_url).netloc != urllib.parse.urlparse(newurl).netloc:
            redirected.remove_header("Authorization")
        return redirected

opener = urllib.request.build_opener(ScopedRedirect())

def get(url):
    request = urllib.request.Request(url, headers={
        "Authorization": "Bearer " + token,
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "p196-original-evidence-recovery"
    })
    with opener.open(request, timeout=120) as response:
        return response.read(a["zip_bytes"] + 1)

metadata = json.loads(get(base))
assert metadata["id"] == a["artifact_id"]
assert metadata["workflow_run"]["id"] == a["run_id"]
assert metadata["workflow_run"]["head_sha"] == a["original_head"]
assert metadata["size_in_bytes"] == a["zip_bytes"]
assert metadata["digest"] == "sha256:" + a["zip_sha256"]
assert metadata["expired"] is False
data = get(base + "/zip")
assert len(data) == a["zip_bytes"]
assert hashlib.sha256(data).hexdigest() == a["zip_sha256"]
start = part * a["part_bytes"]
end = min(start + a["part_bytes"], len(data))
chunk = data[start:end]
record = {
    "schema": a["schema"], "repository": a["repository"],
    "run_id": a["run_id"], "original_head": a["original_head"],
    "artifact_id": a["artifact_id"], "zip_bytes": len(data),
    "zip_sha256": a["zip_sha256"], "part": part, "parts": 2,
    "offset": start, "bytes": len(chunk),
    "sha256": hashlib.sha256(chunk).hexdigest(),
    "kind": "begin",
    "qualification": "Literal original artifact bytes only; no Lean invocation or provider replay."
}
def emit(record):
    print("P196_ORIGINAL_ZIP_SLICE_V1 " + json.dumps(record, sort_keys=True, separators=(",", ":")))
emit(record)
pieces = 0
for local_offset in range(0, len(chunk), 32760):
    piece = chunk[local_offset:local_offset+32760]
    emit({"kind": "chunk", "part": part, "index": pieces,
          "offset": start + local_offset, "bytes": len(piece),
          "sha256": hashlib.sha256(piece).hexdigest(),
          "base64": base64.b64encode(piece).decode("ascii")})
    pieces += 1
record["kind"] = "end"
record["chunks"] = pieces
emit(record)
