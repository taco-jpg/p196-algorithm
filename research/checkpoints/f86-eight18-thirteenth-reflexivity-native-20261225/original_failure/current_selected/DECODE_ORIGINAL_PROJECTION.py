import base64,hashlib,json,re,zlib
from pathlib import Path
ROOT=Path(__file__).resolve().parent
raw_path=ROOT/"ORIGINAL_JOB_LOG.txt"
raw=raw_path.read_bytes()
assert len(raw)==3766524 and hashlib.sha256(raw).hexdigest()=="69b9ee470d87c517c97ee42c9fd4e21f9f80477eba1e815d05d4bb274ad946c2"
text=raw.decode("utf-8")
records=[]
for line in text.splitlines():
    m=re.fullmatch(r"\ufeff?\d{4}-\d\d-\d\dT[^ ]+Z P196_EVIDENCE_JSON (.*)",line)
    if m: records.append(json.loads(m.group(1)))
assert all(r.get("kind") in {"file","chunk","complete"} for r in records)
done=[r for r in records if r["kind"]=="complete"]
assert len(done)==1 and records[-1]==done[0]
complete=done[0]
assert complete["scope"]=="POST_PRESERVATION_BYTE_PROJECTION"
assert complete["transport_complete"] is True
assert complete["native_acceptance_claimed"] is False
assert complete["recorded_job_status"]=="failure"
headers=[r for r in records if r["kind"]=="file"]
chunks=[r for r in records if r["kind"]=="chunk"]
assert len(headers)==18 and len(chunks)==sum(h["chunks"] for h in headers)
assert len({r["path"] for r in headers})==18
assert len(complete["expected_paths"])==33 and len(set(complete["expected_paths"]))==33
assert len(complete["missing_files"])==15
assert all(r["reason"]=="absent_from_preserved_original" for r in complete["missing_files"])
assert {r["path"] for r in headers}|{r["path"] for r in complete["missing_files"]}==set(complete["expected_paths"])
assert not ({r["path"] for r in headers}&{r["path"] for r in complete["missing_files"]})
assert [{k:v for k,v in h.items() if k!="kind"} for h in headers]==complete["files"]
checks=[];bindings=[];total=0
def check(name,actual,expected):
    ok=actual==expected
    checks.append({"name":name,"passed":ok,"actual":actual,"expected":expected})
    if not ok: raise AssertionError(name)
for h in headers:
    rel=Path(h["path"])
    assert not rel.is_absolute() and all(x not in {"..","."} for x in rel.parts)
    same=[c for c in chunks if c["path"]==h["path"]]
    check("chunk count "+h["path"],len(same),h["chunks"])
    check("chunk order "+h["path"],[c["index"] for c in same],list(range(h["chunks"])))
    parts=[];offset=0
    for c in same:
        b=base64.b64decode(c["base64"],validate=True)
        check("chunk canonical "+h["path"]+" "+str(c["index"]),base64.b64encode(b).decode("ascii")==c["base64"],True)
        check("chunk offset "+h["path"]+" "+str(c["index"]),c["offset"],offset)
        check("chunk bytes "+h["path"]+" "+str(c["index"]),len(b),c["bytes"])
        check("chunk SHA256 "+h["path"]+" "+str(c["index"]),hashlib.sha256(b).hexdigest(),c["sha256"])
        offset+=len(b);parts.append(b)
    body=b"".join(parts)
    check("file bytes "+h["path"],len(body),h["bytes"])
    check("file SHA256 "+h["path"],hashlib.sha256(body).hexdigest(),h["sha256"])
    check("file CRC32 "+h["path"],f"{zlib.crc32(body)&0xffffffff:08x}",h["crc32"])
    check("original ZIP mode "+h["path"],h["original_zip_mode"],420)
    assert len(body)<=16777216
    total+=len(body)
    out=ROOT/"selected_originals"/rel;out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(body)
    assert out.read_bytes()==body
    git=hashlib.sha1(b"blob "+str(len(body)).encode()+b"\0"+body).hexdigest()
    bindings.append({**h,"git_blob_sha1":git,"saved_git_mode":"100644","local_file":str(out),"utf8_text":not h["path"].endswith(".olean")})
    if not h["path"].endswith(".olean"): body.decode("utf-8")
assert total<=16777216
report={"schema":1,"status":"COMPLETE_ORIGINAL_PROJECTION_BYTE_VERIFIED","raw":{"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob_sha1":"19cd3c5fd47609606fe7f97f27a2cf3d49c94ddf"},"record_count":len(records),"file_count":len(headers),"chunk_count":len(chunks),"total_decoded_bytes":total,"expected_paths":33,"genuine_missing_paths":15,"bindings":bindings,"check_count":len(checks),"checks":checks,"failed":[],"complete":complete,"native_execution":0,"original_provider_requests":0,"native_acceptance":False}
(ROOT/"PROJECTION_COMPLETE.json").write_text(json.dumps(complete,indent=2)+"\n")
(ROOT/"PROJECTION_BYTE_CHECKS.json").write_text(json.dumps(report,indent=2)+"\n")
run_path=ROOT/"selected_originals/r64-eight18-seven-fourteenth-native/evidence/run.json"
run=json.loads(run_path.read_text())
summary={"projection":{"files":len(headers),"chunks":len(chunks),"bytes":total,"checks":len(checks)},"native":{"status":run.get("status"),"source_commit":run.get("source_commit"),"native_processes_started":run.get("native_processes_started"),"old_source_compilations":run.get("old_source_compilations"),"old_replays":run.get("old_replays"),"targets":run.get("targets"),"stages":[{k:v for k,v in s.items() if k in {"module","stage","status","returncode","seconds","command","log_sha256"}} for s in run.get("stages",[])]}}
print(json.dumps(summary,indent=2))
print((ROOT/"selected_originals/r64-eight18-seven-fourteenth-native/evidence/OuterElevenTenEightEighteenTwelfthZero.compile.log").read_text())
