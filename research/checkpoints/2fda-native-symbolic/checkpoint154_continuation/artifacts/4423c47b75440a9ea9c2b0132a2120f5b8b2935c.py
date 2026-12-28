import base64,hashlib,json,os,stat,sys,time,zlib
from pathlib import Path
root=Path("/workspace/scratch/p196-manager365-native-recovery/recovered153-cap-firstbit")
work=Path("/dev/shm/p196_2fda_native149/recovered153-cap-firstbit")
plan=json.loads((root/"recovery/native-plan-v2.json").read_text())
authority=json.loads((root/"recovery/minimal-closure.json").read_text())
expected={r["module"]:r for r in authority["rows"]}
def h(b):return {"blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest(),"bytes":len(b)}
def check(b,p):assert h(b)=={k:p[k] for k in ("blob","sha256","bytes")},("identity mismatch",p["blob"])
def write_once(p,x):
    p.parent.mkdir(parents=True,exist_ok=True)
    with p.open("x") as f:json.dump(x,f,indent=2);f.write("\n");f.flush();os.fsync(f.fileno())
report=root/"recovery/native-members";report.mkdir(parents=True,exist_ok=True)
selected=set(sys.argv[1:])
if selected:assert selected<=set(r["module"] for r in plan["rows"])
out=[]
for row in plan["rows"]:
    m=row["module"]
    if selected and m not in selected:continue
    r=expected[m];assert row["object"]==r["object"] and row["source"]==r["source"] and m!=authority["root"]
    p=work/"lib"/Path(*m.split(".")).with_suffix(".olean")
    result=report/(r["object"]["blob"]+".result.json")
    started=report/(r["object"]["blob"]+".started.json")
    if result.exists():
        saved=json.loads(result.read_text());check(p.read_bytes(),r["object"]);assert saved["status"]=="EXACT_RESTORED_RECOVERY_ONLY"
        out.append({"module":m,"status":"ALREADY_CLOSED","result":str(result)});continue
    assert not started.exists(),("ambiguous prior restoration; inspect without repeating decode",m)
    assert not p.exists(),("unrecorded existing object; inspect first",m)
    texts=[]
    for part in row["parts"]:
        q=root/"transports"/(part["blob"]+".txt");b=q.read_bytes();check(b,part);texts.append(b.decode("utf-8"))
    source=work/"sources"/Path(*m.split(".")).with_suffix(".lean");check(source.read_bytes(),r["source"])
    if row["format"]=="packet":
        assert len(texts)==1
        packet=json.loads(texts[0]);assert packet["module"]==m and packet["raw"]==r["object"] and packet["source"]==r["source"]
        assert packet["compression"]=="zlib" and packet["encoding"]=="base64"
        encoded=packet["payload"].encode("ascii");check(encoded,packet["encoded"])
        compressed_expected=packet["compressed"];wbits=15
    else:
        encoded="".join(texts).encode("ascii")
        compressed_expected=row.get("compressed");wbits=31
    write_once(started,{"schema":"FirstBitRecovery153.NativeRestoreStart.v1","module":m,"object":r["object"],"source":r["source"],"physical_transports":row["parts"],"purpose":"RECOVERY_ONLY_NO_NEW_MATH_OR_PARENT_PROOF","time_utc_epoch":time.time()})
    compressed=base64.b64decode(b"".join(encoded.split()),validate=True)
    if compressed_expected:check(compressed,compressed_expected)
    d=zlib.decompressobj(wbits);raw=d.decompress(compressed,r["object"]["bytes"]+1)
    assert len(raw)==r["object"]["bytes"] and d.eof and not d.unconsumed_tail and not d.unused_data
    assert d.flush()==b""
    check(raw,r["object"])
    p.parent.mkdir(parents=True,exist_ok=True)
    with p.open("xb") as f:f.write(raw);f.flush();os.fsync(f.fileno())
    p.chmod(0o444);s=p.lstat();assert stat.S_ISREG(s.st_mode) and s.st_nlink==1 and not stat.S_IMODE(s.st_mode)&0o222
    check(p.read_bytes(),r["object"])
    saved={"schema":"FirstBitRecovery153.NativeRestoreResult.v1","status":"EXACT_RESTORED_RECOVERY_ONLY","module":m,"source":r["source"],"object":r["object"],"path":str(p),"physical_transports":row["parts"],"base64_decode_calls":1,"inflate_calls":1,"encodes":0,"proof_invocations":0,"new_mathematical_credit":False,"regular_readonly_independent":True}
    write_once(result,saved);out.append({"module":m,"status":saved["status"],"result":str(result)})
print(json.dumps({"rows":out,"count":len(out)}))
