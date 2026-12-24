#!/usr/bin/env python3
"""Persist exact calibration bytes on its own branch; never execute Lean."""
from pathlib import Path
import base64, hashlib, json, os, re, stat, urllib.request, zipfile
REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "research/f86-left5-s0h8-calibration-repair1-20261224"
PACKET = "research/checkpoints/f86-left5-s0h8-calibration-repair1-20261224"
TEMP = Path(os.environ["RUNNER_TEMP"])
SOURCE = TEMP/"f86-left5-s0h8-calibration-repair1"
OUT = TEMP/"f86-left5-s0h8-retained"
sha = lambda raw: hashlib.sha256(raw).hexdigest()
pack = lambda value: (json.dumps(value,indent=2,sort_keys=True)+"\n").encode()

def put(path,raw):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("xb") as f:
        f.write(raw); f.flush(); os.fsync(f.fileno())

def api(path,method="GET",data=None):
    request = urllib.request.Request("https://api.github.com/repos/"+REPOSITORY+path,
        method=method,data=None if data is None else json.dumps(data).encode(),
        headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],
                 "Accept":"application/vnd.github+json","Content-Type":"application/json"})
    with urllib.request.urlopen(request,timeout=60) as response:
        return json.load(response)

assert os.environ["GITHUB_REF_NAME"] == BRANCH
assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"
run_id = os.environ["GITHUB_RUN_ID"]
assert re.fullmatch("[0-9]+",run_id)
OUT.mkdir(exist_ok=False)
archive = OUT/"captured_run.zip"
members = []
with zipfile.ZipFile(archive,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
    if SOURCE.exists():
        for path in sorted(SOURCE.rglob("*")):
            if path.is_dir(): continue
            assert path.is_file() and not path.is_symlink()
            relative = path.relative_to(SOURCE).as_posix()
            raw = path.read_bytes(); mode = stat.S_IMODE(path.stat().st_mode)
            info = zipfile.ZipInfo(relative)
            info.create_system = 3
            info.external_attr = (stat.S_IFREG | mode) << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            z.writestr(info,raw)
            members.append({"path":relative,"bytes":len(raw),"sha256":sha(raw),"mode":mode})
with zipfile.ZipFile(archive) as z:
    assert z.testzip() is None
    assert sorted(z.namelist()) == sorted(row["path"] for row in members)
    for row in members:
        info = z.getinfo(row["path"])
        assert sha(z.read(row["path"])) == row["sha256"]
        assert stat.S_IMODE(info.external_attr >> 16) == row["mode"]
manifest = {"status":"EXACT_CAPTURED_CALIBRATION_PAYLOAD_PRESERVED",
    "source_commit":os.environ["GITHUB_SHA"],"run_id":int(run_id),"run_attempt":1,
    "branch":BRANCH,"calibration_step":os.environ.get("CALIBRATION_OUTCOME"),
    "archive_sha256":sha(archive.read_bytes()),"archive_bytes":archive.stat().st_size,
    "members":members,"canonical_numeric_gate_claimed":False,
    "full_left5_exclusion":False,"cap_witness":False,"P196_resolved":False}
for name in ["CHECKPOINT.json","ACCEPTED.json","FAILURE.json"]:
    path = SOURCE/name
    if path.exists():
        raw = path.read_bytes()
        manifest[name+"_sha256"] = sha(raw)
        try:
            manifest[name] = json.loads(raw)
        except (UnicodeDecodeError,json.JSONDecodeError) as error:
            manifest[name+"_parse_error"] = type(error).__name__+": "+str(error)
put(OUT/"manifest.json",pack(manifest))
parent = api("/git/ref/heads/"+BRANCH)["object"]["sha"]
assert parent == os.environ["GITHUB_SHA"], "Branch changed; preserved bytes must be reconciled without a new proof run."
tree = api("/git/commits/"+parent)["tree"]["sha"]
prefix = PACKET+"/actual"+run_id+"_1/"
entries = []
for name in ["captured_run.zip","manifest.json"]:
    raw = (OUT/name).read_bytes()
    blob = api("/git/blobs","POST",{"content":base64.b64encode(raw).decode(),"encoding":"base64"})["sha"]
    entries.append({"path":prefix+name,"mode":"100644","type":"blob","sha":blob})
tree = api("/git/trees","POST",{"base_tree":tree,"tree":entries})["sha"]
commit = api("/git/commits","POST",{"message":"Preserve actual isolated S0H8 calibration outcome",
    "tree":tree,"parents":[parent]})["sha"]
assert api("/git/ref/heads/"+BRANCH)["object"]["sha"] == parent
attempt = {"status":"ABOUT_TO_PUBLISH_CAPTURED_BYTES","parent":parent,"commit":commit,
    "branch":BRANCH,"force":False,"paths":entries,
    "manifest_sha256":sha((OUT/"manifest.json").read_bytes())}
put(OUT/"publication_attempt.json",pack(attempt))
api("/git/refs/heads/"+BRANCH,"PATCH",{"sha":commit,"force":False})
put(OUT/"publication_accepted_pending_readback.json",pack({**attempt,
    "status":"PUSH_SUCCEEDED_READBACK_PENDING"}))
observed = api("/git/ref/heads/"+BRANCH)["object"]["sha"]
publication = {**attempt,"observed":observed,
    "status":"PUSH_SUCCEEDED_READBACK_MATCH" if observed == commit else "PUSH_SUCCEEDED_READBACK_ADVANCED"}
put(OUT/"publication.json",pack(publication))
print(json.dumps({"status":publication["status"],"commit":commit,
    "archive_sha256":manifest["archive_sha256"],"archive_bytes":manifest["archive_bytes"]}),flush=True)
assert observed == commit, "Publication succeeded; inspect subsequent branch advancement before any retry."
