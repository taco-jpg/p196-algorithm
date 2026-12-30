#!/usr/bin/env python3
"""Read original079 evidence only. No Lean, checker, or provider execution."""
from pathlib import Path, PurePosixPath
import base64, gzip, hashlib, json, os, re, subprocess, sys
import urllib.error, urllib.request, zipfile

REPO = "taco-jpg/p196-algorithm"
ROUTE = "research/checkpoints/2fda-native-symbolic/checkpoint162_hosted079/recovery001"
WORKFLOW = ".github/workflows/2fda-checkpoint162-native.yml"
PART_CHARS, BATCH_LIMIT = 60000, 95000

class RecoveryError(Exception):
    pass

def require(ok, message):
    if not ok:
        raise RecoveryError(message)

def pin(raw):
    return {"blob": hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
            "sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw)}

def jb(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",",":"))+"\n").encode()

def checked(path, expected):
    raw = Path(path).read_bytes()
    require(pin(raw) == expected, "Pinned file mismatch: "+str(path))
    return raw

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def controls():
    require(os.environ.get("GITHUB_REPOSITORY") == REPO, "Wrong repository")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Only original recovery attempt permitted")
    require(os.environ.get("GITHUB_REF") == "refs/heads/main", "Wrong branch")
    a = json.loads(Path(ROUTE, "ACTIVATE_RECOVERY001.json").read_bytes())
    cr = checked(Path(ROUTE, "controls.json"), a["controls"])
    c = json.loads(cr)
    checked(Path(ROUTE, "recover079.py"), c["script"])
    checked(WORKFLOW, a["controller"])
    require(a["schema"] == "p196.native079.evidence-recovery.activation.v1", "Activation schema mismatch")
    require(c["schema"] == "p196.native079.evidence-recovery.controls.v1", "Controls schema mismatch")
    require(a["original_run_id"] == c["original"]["run_id"] and
            a["artifact"] == c["original"]["artifact"], "Activation original binding mismatch")
    require(git("rev-parse","HEAD") == os.environ["GITHUB_SHA"], "Checkout/event mismatch")
    require(git("rev-parse","HEAD^") == a["prepared_commit"], "Prepared parent mismatch")
    require(git("rev-parse","HEAD^^") == c["preparation_parent_commit"], "Preparation base mismatch")
    require(git("diff-tree","--no-commit-id","--name-only","-r","HEAD").splitlines() ==
            [ROUTE+"/ACTIVATE_RECOVERY001.json"], "Activation changes more than its trigger")
    require(c["native_invocations"] == 0, "Native invocation is forbidden in recovery")
    return c, a, pin(cr)

def api(path):
    req = urllib.request.Request("https://api.github.com/repos/"+REPO+path, headers={
        "Authorization":"Bearer "+os.environ["GH_TOKEN"],
        "Accept":"application/vnd.github+json", "X-GitHub-Api-Version":"2022-11-28"})
    with urllib.request.urlopen(req, timeout=90) as r:
        raw = r.read()
    return json.loads(raw), raw

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def original_archive(c, out):
    o = c["original"]
    run, rr = api("/actions/runs/"+str(o["run_id"]))
    require(run["id"] == o["run_id"] and run["status"] == "completed", "Original run is not terminal")
    require(run["head_sha"] == o["commit"] and run["run_attempt"] == 1, "Original run binding mismatch")
    art, ar = api("/actions/artifacts/"+str(o["artifact"]["id"]))
    e = o["artifact"]
    require(art["id"] == e["id"] and art["name"] == e["name"], "Artifact identity mismatch")
    require(art["workflow_run"]["id"] == o["run_id"] and
            art["workflow_run"]["head_sha"] == o["commit"], "Artifact/run mismatch")
    require(not art["expired"] and art["size_in_bytes"] == e["bytes"] and
            art["digest"] == "sha256:"+e["sha256"], "Artifact digest/size/expiry mismatch")
    req = urllib.request.Request("https://api.github.com/repos/"+REPO+
        "/actions/artifacts/"+str(e["id"])+"/zip", headers={
        "Authorization":"Bearer "+os.environ["GH_TOKEN"],
        "Accept":"application/vnd.github+json", "X-GitHub-Api-Version":"2022-11-28"})
    response = None
    try:
        response = urllib.request.build_opener(NoRedirect()).open(req, timeout=90)
    except urllib.error.HTTPError as exc:
        if exc.code not in (301,302,303,307,308):
            raise
        location = exc.headers.get("Location")
        require(isinstance(location,str) and location.startswith("https://"), "Non-HTTPS artifact redirect")
        # Deliberately do not forward Authorization to the signed storage URL.
        response = urllib.request.urlopen(urllib.request.Request(location,
            headers={"Accept":"application/octet-stream"}), timeout=120)
    path = out / "original079.zip"
    total, digest = 0, hashlib.sha256()
    with response, path.open("wb") as f:
        while True:
            block = response.read(1024*1024)
            if not block:
                break
            total += len(block)
            require(total <= e["bytes"], "Artifact transfer exceeds pinned length")
            digest.update(block)
            f.write(block)
    require(total == e["bytes"] and digest.hexdigest() == e["sha256"], "Whole artifact identity mismatch")
    return path, {"run_metadata":pin(rr), "artifact_metadata":pin(ar),
                  "terminal_status":run["status"], "conclusion":run["conclusion"],
                  "archive":{"sha256":digest.hexdigest(),"bytes":total}}

def archive_index(z, c):
    infos = z.infolist()
    names = [i.filename for i in infos]
    require(len(names) == len(set(names)), "Duplicate ZIP member")
    for name in names:
        p = PurePosixPath(name)
        require(not p.is_absolute() and ".." not in p.parts, "Unsafe ZIP member path")
    require("original079-export/index.json" in names, "Original export index absent")
    raw = z.read("original079-export/index.json")
    idx = json.loads(raw)
    o = c["original"]
    require(idx["schema"] == "p196.native079.original-evidence-export.v1" and
            idx["commit"] == o["commit"] and idx["run_id"] == o["run_id"] and idx["run_attempt"] == 1,
            "Original index identity mismatch")
    rows = idx["records"]
    require(len({r["file"] for r in rows}) == len(rows), "Duplicate indexed record filename")
    require(len({r["path"] for r in rows}) == len(rows), "Duplicate indexed evidence path")
    actual = {n for n in names if re.fullmatch(r"original079-export/record-[0-9]{4}\.json",n)}
    require(actual == {"original079-export/"+r["file"] for r in rows}, "Original record set differs from index")
    return raw, idx, infos

def record(z, row):
    require(re.fullmatch(r"record-[0-9]{4}\.json",row["file"]) is not None, "Unexpected record filename")
    wire = z.read("original079-export/"+row["file"])
    require(pin(wire) == row["record"], "Original record wire pin mismatch")
    r = json.loads(wire)
    require(r["path"] == row["path"] and r["encoding"] == row["encoding"] and r["raw"] == row["raw"],
            "Original record/index mismatch")
    if r["encoding"] == "utf-8":
        payload = r["data"].encode()
    else:
        require(r["encoding"] == "base64", "Unknown original record encoding")
        payload = base64.b64decode(r["data"], validate=True)
    require(pin(payload) == row["raw"], "Original payload pin mismatch")
    require(z.read("evidence/"+row["path"]) == payload, "Record differs from archived original evidence")
    return wire

def transport(raw):
    gz = gzip.compress(raw, compresslevel=9, mtime=0)
    b64 = base64.b64encode(gz).decode("ascii")
    wrapped = ("\n".join(b64[i:i+76] for i in range(0,len(b64),76))+"\n").encode("ascii")
    return {"raw":pin(raw),"gzip":pin(gz),"base64_lf":pin(wrapped),"data":wrapped.decode("ascii")}

def critical(c, a, cp, out):
    path, observation = original_archive(c, out)
    with zipfile.ZipFile(path) as z:
        ir, idx, infos = archive_index(z,c)
        rows = [r for r in idx["records"] if r["path"].endswith("result.json") or
                r["path"].endswith("summary.json") or r["path"].endswith("strict-build.log")]
        files = [{"path":r["path"],"record":r["record"],"raw":r["raw"],
                  "wire_utf8":record(z,r).decode("utf-8")} for r in rows]
    body = jb({"schema":"p196.native079.priority-original-records.v1","original":c["original"],
        "observation":observation,"index":{"pin":pin(ir),"utf8":ir.decode("utf-8")},
        "files":files,"qualification":"All available original result, summary, and strict-log records; no admissions.",
        "original_record_count":len(idx["records"]),"native":0,"original_records_changed":0})
    tr = transport(body)
    line = b"P196079_PRIORITY_BUNDLE "+jb(tr)
    require(len(line) <= 250000, "Priority bundle exceeds bounded first-job log")
    (out/"priority-bundle.json").write_bytes(body)
    sys.stdout.buffer.write(line)
    print("P196079_PRIORITY_COMPLETE "+json.dumps({"bundle":pin(body),"selected_records":len(files),
          "original_index":pin(ir),"native":0},separators=(",",":")),flush=True)

def prepare(c, a, cp, out):
    path, observation = original_archive(c,out)
    target = out/"transport"
    target.mkdir()
    (target/"batches").mkdir()
    items, batches, lines, size = [], [], [], 0
    counts = {"gzip_transports":0,"base64_transports":0,"existing_object_records_decoded":0}
    def flush():
        nonlocal lines, size
        if not lines:
            return
        name = "batch-"+str(len(batches)).zfill(3)+".jsonl"
        body = b"".join(lines)
        require(len(body) <= BATCH_LIMIT, "Readout batch exceeds bounded log")
        (target/"batches"/name).write_bytes(body)
        batches.append({"id":len(batches),"file":name,"pin":pin(body)})
        lines, size = [], 0
    def add(kind, name, raw):
        nonlocal size
        require(len(raw) <= 100*1024*1024, "Single original record exceeds recovery bound")
        tr = transport(raw)
        counts["gzip_transports"] += 1
        counts["base64_transports"] += 1
        text = tr.pop("data")
        parts = [text[i:i+PART_CHARS] for i in range(0,len(text),PART_CHARS)]
        item = {"id":len(items),"kind":kind,"name":name,**tr,"parts":len(parts)}
        items.append(item)
        for n, part in enumerate(parts):
            line = b"P196079_RECOVERY_PART "+jb({"item":item["id"],"part":n,"total":len(parts),
                   **tr,"data":part})
            require(len(line) <= BATCH_LIMIT, "Transport part exceeds bounded log")
            if size+len(line) > BATCH_LIMIT:
                flush()
            lines.append(line)
            size += len(line)
    with zipfile.ZipFile(path) as z:
        ir, idx, infos = archive_index(z,c)
        add("original_index","original079-export/index.json",ir)
        member_data = [{"name":i.filename,"bytes":i.file_size,"compressed_bytes":i.compress_size,
                        "crc32":i.CRC,"external_attr":i.external_attr} for i in infos]
        add("new_recovery_metadata","archive-members.json",jb(member_data))
        # Priority source records precede object carriers in the full transport too.
        rows = sorted(idx["records"],key=lambda r:(r["encoding"]=="base64",r["file"]))
        for row in rows:
            wire = record(z,row)
            if row["encoding"]=="base64":
                counts["existing_object_records_decoded"] += 1
            add("original_record","original079-export/"+row["file"],wire)
    receipt = {"schema":"p196.native079.read-only-evidence-recovery.v1",
        "status":"ORIGINAL_ARCHIVE_AND_ALL_RECORDS_VERIFIED","original":c["original"],
        "observation":observation,"controls":cp,"controller":a["controller"],
        "activation_commit":os.environ["GITHUB_SHA"],"recovery_run_id":int(os.environ["GITHUB_RUN_ID"]),
        "original_index":pin(ir),"original_record_count":len(idx["records"]),
        "original_lean_invocations_repeated":0,"provider_rebuilds":0,"provider_replays":0,
        "new_object_encodings":0,"original_records_changed":0,"admissions_claimed":0,
        "counts_before_receipt":dict(counts),
        "qualification":"Read-only recovery. Original failures and partial stages remain exact; no proof is re-executed."}
    rr = jb(receipt)
    (target/"recovery-receipt.json").write_bytes(rr)
    add("new_recovery_receipt","recovery-receipt.json",rr)
    flush()
    require(0<len(batches)<=256,"Recovery matrix size is out of bounds")
    manifest = {"schema":"p196.native079.recovery-transport-manifest.v1","original":c["original"],
        "original_index":pin(ir),"receipt":pin(rr),"items":items,"batches":batches,
        "record_bytes_unchanged":True,"native":0,
        "transport_encoding":"gzip9-mtime0/base64LF","transport_counts":counts}
    mr = jb(manifest)
    (target/"manifest.json").write_bytes(mr)
    line = b"P196079_RECOVERY_MANIFEST "+jb(transport(mr))
    require(len(line)<=95000,"Recovery manifest exceeds bounded preparation log")
    with open(os.environ["GITHUB_OUTPUT"],"a",encoding="utf-8") as f:
        f.write("matrix="+json.dumps({"batch":[b["id"] for b in batches]},separators=(",",":"))+"\n")
        f.write("manifest_blob="+pin(mr)["blob"]+"\n")
        f.write("manifest_sha256="+pin(mr)["sha256"]+"\n")
        f.write("manifest_bytes="+str(len(mr))+"\n")
    sys.stdout.buffer.write(line)
    print("P196079_RECOVERY_READY "+json.dumps({"manifest":pin(mr),"batches":len(batches),
          "items":len(items),"original_records":len(idx["records"]),"native":0},
          separators=(",",":")),flush=True)

def emit(c, a, cp, out):
    del c,a,cp
    mr = (out/"manifest.json").read_bytes()
    expected = {"blob":os.environ["P196_MANIFEST_BLOB"],"sha256":os.environ["P196_MANIFEST_SHA256"],
                "bytes":int(os.environ["P196_MANIFEST_BYTES"])}
    require(pin(mr)==expected,"Downloaded manifest differs from preparation output")
    m = json.loads(mr)
    number = int(os.environ["P196_BATCH"])
    require(0<=number<len(m["batches"]),"Readout batch is out of range")
    b = m["batches"][number]
    require(b["id"]==number and b["file"]=="batch-"+str(number).zfill(3)+".jsonl",
            "Readout batch identity mismatch")
    body = checked(out/"batches"/b["file"],b["pin"])
    require(len(body)<=BATCH_LIMIT,"Readout exceeds bounded log")
    sys.stdout.buffer.write(body)
    print("P196079_RECOVERY_BATCH_COMPLETE "+json.dumps({"batch":number,"pin":b["pin"],
          "manifest":expected,"native":0},separators=(",",":")),flush=True)

def main():
    mode = sys.argv[1] if len(sys.argv)==2 else ""
    require(mode in ("critical","prepare","emit"),"Only read-only recovery modes permitted")
    out = Path(os.environ["P196_RECOVERY_OUT"])
    if mode!="emit":
        out.mkdir(parents=True,exist_ok=False)
    c,a,cp = controls()
    if mode=="critical":
        critical(c,a,cp,out)
    elif mode=="prepare":
        prepare(c,a,cp,out)
    else:
        emit(c,a,cp,out)

if __name__=="__main__":
    try:
        main()
    except Exception as exc:
        safe = {"status":"RECOVERY_FAILED","error_type":type(exc).__name__,"native":0}
        if isinstance(exc,RecoveryError):
            safe["message"]=str(exc)
        if isinstance(exc,urllib.error.HTTPError):
            safe["http_status"]=exc.code
        print("P196079_RECOVERY_FAILURE "+json.dumps(safe,separators=(",",":")),flush=True)
        raise SystemExit(1)
