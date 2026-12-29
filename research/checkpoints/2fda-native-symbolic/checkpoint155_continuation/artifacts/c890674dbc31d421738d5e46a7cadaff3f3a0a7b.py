from pathlib import Path
import hashlib,json
base=Path("/workspace/scratch/p196-manager365-native-recovery/orbit-correlation-peer155")
manifest=json.loads((base/"local-artifact-manifest.json").read_text())
def pin(data):
    return {"blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest(),"sha256":hashlib.sha256(data).hexdigest(),"bytes":len(data)}
rows=[]
for role,entry in manifest["artifacts"].items():
    path=base/entry["filename"];data=path.read_bytes()
    expected={k:entry[k] for k in ("blob","sha256","bytes")}
    normalized=False
    if pin(data)!=expected and data.endswith(b"\n") and pin(data[:-1])==expected:
        data=data[:-1];path.write_bytes(data);normalized=True
    actual=pin(data)
    assert actual==expected,(role,actual,expected)
    rows.append({"role":role,"filename":entry["filename"],"actual":actual,"exact":True,"generated_copy_single_LF_normalized":normalized})
result={"schema":"Orbit.CorrelationPeer.LocalReadback.v1","status":"PASS_COMPLETE_LOCAL_EXACT_READBACK_PUBLICATION_PENDING","files":rows,"counts":{"files":len(rows),"bytes":sum(x["actual"]["bytes"] for x in rows)},"native_proof_invocations":0,"raw_object_decodes":0,"raw_object_encodings":0,"GitHub_calls":0}
raw=json.dumps(result,indent=2)+"\n"
(base/"local-readback.json").write_text(raw)
print(raw,end="")
