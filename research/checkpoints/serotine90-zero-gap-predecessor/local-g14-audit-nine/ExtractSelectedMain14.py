import hashlib, json, pathlib, zipfile
base=pathlib.Path("/workspace/scratch/0650993c5835")
archive=base/".p196-runtime/p196_main14_local_compact.zip"
donor=base/".p196-runtime/main14"
roster=json.loads((base/".native-route-local/main64-required-members.json").read_text())
def ident(data):
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}
sha=hashlib.sha256()
with archive.open("rb") as f:
    for chunk in iter(lambda:f.read(1024*1024),b""): sha.update(chunk)
assert archive.stat().st_size==70750832 and sha.hexdigest()=="1975e58fc3e1e27d04c79ac5a3ef23029004b72813ab0973de28f383915ac2e6"
rows=[]
with zipfile.ZipFile(archive) as z:
    assert len(z.infolist())==1809 and len(set(z.namelist()))==1809
    sums=json.loads(z.read("SHA256SUMS.json"))
    for name in roster["paths"]:
        rel=pathlib.PurePosixPath(name)
        assert not rel.is_absolute() and ".." not in rel.parts
        data=z.read(name); pin=ident(data)
        if name!="SHA256SUMS.json":
            prior=sums[name]
            assert all(pin[k]==prior[k] for k in ("bytes","sha256","git_blob") if k in prior),name
        dest=donor.joinpath(*rel.parts)
        assert dest.resolve().is_relative_to(donor.resolve()) and not dest.is_symlink()
        existed=dest.exists()
        if existed: assert dest.read_bytes()==data,name
        else:
            dest.parent.mkdir(parents=True,exist_ok=True)
            with dest.open("xb") as f: f.write(data)
        assert ident(dest.read_bytes())==pin
        rows.append({"path":name,"identity":pin,"already_present":existed})
report={"schema":"p196.local-main64-selected-extraction.v1","original_artifact":18135378743,"original_zip_sha256":"df150f37f6ca233a84aafedd48ea18c35387f7d424ddf8a9b87479a1c975edbd","compact_zip_sha256":sha.hexdigest(),"members":rows,"count":len(rows),"proof_operations":0,"native_operations":0}
path=base/".native-route-local/main64-selected-extraction.json"
path.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
print(json.dumps({"count":len(rows),"extracted":sum(not x["already_present"] for x in rows),"already_present":sum(x["already_present"] for x in rows),"report":str(path),"native_operations":0}))
