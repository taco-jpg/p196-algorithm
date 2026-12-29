import base64,hashlib,json,os,stat,sys,time,zlib
from pathlib import Path
root=Path("/workspace/scratch/p196-manager365-native-recovery/recovered153-cap-firstbit")
work=Path("/dev/shm/p196_2fda_native149/recovered153-cap-firstbit")
plan=json.loads((root/"recovery/accepted-plan.json").read_text())
authority=json.loads((root/"recovery/minimal-closure.json").read_text())
expected={r["module"]:r for r in authority["rows"]}
def h(b):return {"blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest(),"bytes":len(b)}
def check(b,p):assert h(b)=={k:p[k] for k in ("blob","sha256","bytes")},("identity",p)
def write_once(p,x):
    p.parent.mkdir(parents=True,exist_ok=True)
    with p.open("x") as f:json.dump(x,f,indent=2);f.write("\n");f.flush();os.fsync(f.fileno())
def utf16slice(t,start,end):return t.encode("utf-16-le")[2*start:2*end].decode("utf-16-le")
report=root/"recovery/accepted-members";report.mkdir(parents=True,exist_ok=True)
selected=set(sys.argv[1:])
assert not selected or selected<=set(r["module"] for r in plan["rows"])
out=[]
for row in plan["rows"]:
    m=row["module"]
    if selected and m not in selected:continue
    r=expected[m];assert row["object"]==r["object"] and row["source"]==r["source"] and m!=authority["root"]
    p=work/"lib"/Path(*m.split(".")).with_suffix(".olean")
    result=report/(r["object"]["blob"]+".result.json");started=report/(r["object"]["blob"]+".started.json")
    if result.exists():
        saved=json.loads(result.read_text());check(p.read_bytes(),r["object"]);assert saved["status"]=="EXACT_RESTORED_RECOVERY_ONLY"
        out.append({"module":m,"status":"ALREADY_CLOSED"});continue
    assert not started.exists(),("ambiguous restoration; do not repeat",m)
    assert not p.exists(),("unrecorded existing object; inspect first",m)
    texts=[]
    for part in row["parts"]:
        b=(root/"transports"/(part["blob"]+".txt")).read_bytes();check(b,part);texts.append(b.decode("utf-8"))
    source=work/"sources"/Path(*m.split(".")).with_suffix(".lean");check(source.read_bytes(),r["source"])
    encoded_slices=[]
    if row["format"]=="archive_parts":
        check(row["descriptor_text"].encode("utf-8"),row["descriptor"])
        desc=json.loads(row["descriptor_text"]);assert desc["kind"]=="object" and desc["module"]==m
        raw=desc["observed_raw"];assert raw["git_blob_sha1_computed"]==r["object"]["blob"] and raw["sha256"]==r["object"]["sha256"] and raw["bytes"]==r["object"]["bytes"]
        offset=0
        for i,(text,part) in enumerate(zip(texts,desc["compressed_transport"]["parts"])):
            q=json.loads(text)
            assert q["schema"]=="p196.original-member-zlib-slice.v1" and q["encoding"]=="base64-of-zlib-stream-slice"
            assert q["slice_index"]==i and q["slice_count"]==len(texts) and q["record_id"]==desc["record_id"]
            assert q["compressed_offset"]==offset==part["compressed_offset"] and q["compressed_slice_bytes"]==part["compressed_slice_bytes"]
            assert q["compressed_slice_sha256"]==part["compressed_slice_sha256"] and q["compressed_stream_sha256"]==desc["compressed_transport"]["sha256"] and q["raw_member_sha256"]==r["object"]["sha256"]
            encoded_slices.append((q["data"],part["compressed_slice_sha256"],part["compressed_slice_bytes"]));offset+=part["compressed_slice_bytes"]
        assert offset==desc["compressed_transport"]["bytes"]
        compressed_expected=desc["compressed_transport"]
    else:
        t="".join(texts);check(t.encode("utf-8"),row["logical"]);packet=json.loads(t);binding=row["record_binding"]
        rec=packet["files"][binding["original_path"]]
        assert rec["encoding"]=="zlib+base64" and rec["bytes"]==r["object"]["bytes"] and rec["sha256"]==r["object"]["sha256"]
        assert binding["raw"]==r["object"]
        if "original_character_slice" in binding:
            s=binding["original_character_slice"];check(utf16slice(t,s["start"],s["end_exclusive"]).encode("utf-8"),binding["record_text"])
        compact=json.dumps(rec,ensure_ascii=False,separators=(",",":")).encode("utf-8")
        if "compact_record" in binding:check(compact,binding["compact_record"])
        encoded=rec["data"].encode("ascii")
        if "encoded_data_identity" in binding:check(encoded,binding["encoded_data_identity"])
        if "compressed_base64_text_sha256" in binding:assert hashlib.sha256(encoded).hexdigest()==binding["compressed_base64_text_sha256"]
        assert len(encoded)==binding.get("encoded_characters",binding.get("encoded_data_characters"))
        encoded_slices=[(rec["data"],None,None)];compressed_expected=None
    write_once(started,{"schema":"FirstBitRecovery153.AcceptedRestoreStart.v1","module":m,"object":r["object"],"source":r["source"],"parts":row["parts"],"purpose":"RESTORE_ALREADY_ACCEPTED_BYTES_ONLY_NO_NEW_ADMISSION","time_utc_epoch":time.time()})
    compressed_parts=[]
    for encoded,sha,size in encoded_slices:
        b=base64.b64decode(encoded,validate=True)
        if sha:assert hashlib.sha256(b).hexdigest()==sha and len(b)==size
        compressed_parts.append(b)
    compressed=b"".join(compressed_parts)
    if compressed_expected:assert len(compressed)==compressed_expected["bytes"] and hashlib.sha256(compressed).hexdigest()==compressed_expected["sha256"]
    d=zlib.decompressobj();raw=d.decompress(compressed,r["object"]["bytes"]+1)
    assert len(raw)==r["object"]["bytes"] and d.eof and not d.unconsumed_tail and not d.unused_data and d.flush()==b""
    check(raw,r["object"]);p.parent.mkdir(parents=True,exist_ok=True)
    with p.open("xb") as f:f.write(raw);f.flush();os.fsync(f.fileno())
    p.chmod(0o444);s=p.lstat();assert stat.S_ISREG(s.st_mode) and s.st_nlink==1 and stat.S_IMODE(s.st_mode)==0o444
    check(p.read_bytes(),r["object"])
    saved={"schema":"FirstBitRecovery153.AcceptedRestoreResult.v1","status":"EXACT_RESTORED_RECOVERY_ONLY","module":m,"source":r["source"],"object":r["object"],"path":str(p),"physical_transports":row["parts"],"base64_decode_calls":len(encoded_slices),"inflate_calls":1,"encodes":0,"proof_invocations":0,"source_decodes":0,"old_verification_windows_reopened":False,"new_admission":False,"new_mathematical_credit":False,"regular_readonly_independent":True}
    write_once(result,saved);out.append({"module":m,"status":saved["status"]})
print(json.dumps({"rows":out,"count":len(out)}))
