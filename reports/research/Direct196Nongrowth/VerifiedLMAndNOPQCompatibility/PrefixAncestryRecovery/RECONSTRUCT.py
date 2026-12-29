import pathlib,json,base64,hashlib,tarfile,sys
root=pathlib.Path(sys.argv[1]);d=json.loads((root/"PARTS.local.json").read_text());out=root/"reconstructed.tar.gz"
def pin_stream(f,n):
    s=hashlib.sha256();g=hashlib.sha1(("blob "+str(n)+"\0").encode());total=0
    while True:
        b=f.read(1048576)
        if not b:break
        total+=len(b);s.update(b);g.update(b)
    assert total==n
    return {"bytes":total,"sha256":s.hexdigest(),"git_blob":g.hexdigest()}
with out.open("xb") as dst:
    for p in d["parts"]:
        raw=(root/p["path"]).read_bytes()
        got={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(("blob "+str(len(raw))+"\0").encode()+raw).hexdigest()}
        assert all(got[k]==p[k] for k in got)
        assert raw.endswith(b"\n")
        b=base64.b64decode(raw[:-1],validate=True);assert len(b)==p["decoded_bytes"];dst.write(b)
with out.open("rb") as f:actual=pin_stream(f,out.stat().st_size)
assert all(actual[k]==d["archive"][k] for k in actual)
expected={p["path"]:p for p in d["expected_archive_files"]};verified=[]
with tarfile.open(out,"r:gz") as tar:
    members=tar.getmembers();assert len(members)==len(expected);assert set(t.name for t in members)==set(expected)
    for t in members:
        assert t.isfile()
        with tar.extractfile(t) as f:got=pin_stream(f,t.size)
        assert all(got[k]==expected[t.name][k] for k in got)
        verified.append({"path":t.name,**got})
r={"schema":"p196-local-archive-parts-reconstruction-receipt-v1","status":"EXACT_ARCHIVE_AND_ALL_MEMBERS_RECONSTRUCTED","archive":actual,"reconstructed_path":str(out),"parts":len(d["parts"]),"verified_members":verified,"native_invocations":0,"compiler_or_checker_runs":0,"proof_replays":0}
with (root/"RECONSTRUCTION.json").open("x") as f:f.write(json.dumps(r,indent=2)+"\n")
print(json.dumps({"status":r["status"],"parts":r["parts"],"members":len(verified),"archive":actual,"native_invocations":0}))
