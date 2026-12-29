import base64,hashlib,json,os,stat,time,zlib
from pathlib import Path
ROOT=Path("/workspace/scratch/p196-manager365-native-recovery/recovered153-cap-correlated-ancestry")
INTENT=ROOT/"recovery/object-transport-intent.json"
OUT=ROOT/"object-transport001"
def h(b):return {"blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest(),"bytes":len(b)}
def save(p,x):
    raw=(json.dumps(x,ensure_ascii=False,separators=(",",":"))+"\n").encode("utf-8")
    with p.open("xb") as f:f.write(raw);f.flush();os.fsync(f.fileno())
    return h(raw)
def main():
    assert not OUT.exists()
    x=json.loads(INTENT.read_text());p=Path(x["object_path"]);s=p.lstat()
    assert stat.S_ISREG(s.st_mode) and s.st_nlink==1 and stat.S_IMODE(s.st_mode)==0o444
    raw=p.read_bytes();assert h(raw)==x["object"]
    gate=(ROOT/"native/gate001/result.json").read_bytes();assert h(gate)==x["native_gate"]
    g=json.loads(gate);assert g["status"]=="PASSED_STRICT_REPLAY_IMPORTED14" and g["source"]==x["source"] and g["object"]==x["object"]
    OUT.mkdir()
    start={"schema":"AOneCorrelatedAncestry.TransportStarted.v1","intent":h(INTENT.read_bytes()),"object":x["object"],"native_gate":x["native_gate"],"started_utc_epoch":time.time()}
    sp=save(OUT/"started.json",start)
    compressed=zlib.compress(raw,9)
    encoded=base64.b64encode(compressed).decode("ascii")
    packet={"schema":"p196.native-olean-transport.v1","module":x["module"],"role":"object","source":x["source"],"raw":x["object"],"compression":"zlib","compression_level":9,"encoding":"base64","compressed":h(compressed),"encoded":h(encoded.encode("ascii")),"payload":encoded,"native_gate":x["native_gate"],"source_only_history":{"intake":x["historical_source_only_intake"],"index":x["historical_source_only_index"]},"independent_source_peer":"PENDING","canonical_admission":"PENDING"}
    pp=save(OUT/"packet.json",packet)
    assert p.read_bytes()==raw
    result={"schema":"AOneCorrelatedAncestry.TransportClosed.v1","status":"ENCODED_ONCE_NEW_CHECKED_OBJECT","intent":h(INTENT.read_bytes()),"started":sp,"module":x["module"],"source":x["source"],"raw_object":x["object"],"compressed":h(compressed),"encoded":h(encoded.encode("ascii")),"packet":pp,"native_gate":x["native_gate"],"counts":{"objects":1,"zlib_calls":1,"base64_calls":1,"decodes":0,"parent_proofs":0},"input_unchanged":True,"further_encoding_for_this_window_forbidden":True}
    rp=save(OUT/"result.json",result);print(json.dumps({"status":result["status"],"packet":pp,"result":rp,"directory":str(OUT)}))
if __name__=="__main__":main()
