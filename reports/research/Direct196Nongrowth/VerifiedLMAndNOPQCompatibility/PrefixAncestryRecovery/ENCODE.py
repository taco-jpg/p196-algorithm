import pathlib,json,base64,hashlib,sys
root=pathlib.Path(sys.argv[1]);d=json.loads((root/"INPUT.json").read_text());arc=pathlib.Path(d["archive"]["path"])
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(("blob "+str(len(b))+"\0").encode()+b).hexdigest()}
sha=hashlib.sha256();parts=[];total=0
(root/"parts").mkdir(exist_ok=True)
with arc.open("rb") as f:
    i=0
    while True:
        b=f.read(d["raw_part_bytes"])
        if not b:break
        sha.update(b);total+=len(b);raw=base64.b64encode(b)+b"\n";name=f"parts/part-{i:04d}.b64"
        with (root/name).open("xb") as out:out.write(raw)
        parts.append({"path":name,"index":i,"decoded_bytes":len(b),**pin(raw)});i+=1
assert total==d["archive"]["bytes"] and sha.hexdigest()==d["archive"]["sha256"]
m={"schema":"p196-exact-local-archive-encoded-parts-v1","archive":d["archive"],"whole_archive_blob_created":False,"encoding":"base64 with one trailing newline per part","raw_part_bytes":d["raw_part_bytes"],"parts":parts,"expected_archive_files":d["expected_archive_files"],"native_invocations":0}
with (root/"PARTS.local.json").open("x") as out:out.write(json.dumps(m,indent=2)+"\n")
print(json.dumps({"part_count":len(parts),"archive_bytes":total,"archive_sha256":sha.hexdigest(),"part_text_bytes":sum(p["bytes"] for p in parts),"native_invocations":0}))
