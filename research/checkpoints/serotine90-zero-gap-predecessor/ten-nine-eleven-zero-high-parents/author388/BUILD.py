#!/usr/bin/env python3
import hashlib,json,pathlib,sys
def pin(b):
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
inp=pathlib.Path(sys.argv[1])
root=pathlib.Path(sys.argv[2])
data=json.loads(inp.read_text())
paths={"source":"sources/"+data["module"].replace(".","/")+".lean","audit":"audit/ImportedAudit.lean"}
records=[]
for key,rel in paths.items():
    dst=root/rel
    if dst.exists(): raise RuntimeError("Refuse to overwrite an existing selected artifact")
    b=data[key].encode()
    dst.parent.mkdir(parents=True,exist_ok=True)
    dst.write_bytes(b)
    records.append({"path":rel,**pin(b)})
receipt={"schema":"p196-support388-source-construction-v1","input":pin(inp.read_bytes()),"builder":pin(pathlib.Path(__file__).read_bytes()),"files":records,"source_constructions":1,"native_attempts":0}
(root/"BUILD_RECEIPT.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt,indent=2))
