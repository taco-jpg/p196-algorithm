import base64,hashlib,json,os,stat,time,zlib
from pathlib import Path
ROOT=Path("/workspace/scratch/p196-manager365-native-recovery/recovered153-cap-firstbit")
INTENT=ROOT/"recovery/fresh-transport-intent.json"
OUT=ROOT/"fresh-transport001"
def h(b):return {"blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest(),"bytes":len(b)}
def save(p,x):
    raw=(json.dumps(x,ensure_ascii=False,separators=(",",":"))+"\n").encode("utf-8")
    with p.open("xb") as f:f.write(raw);f.flush();os.fsync(f.fileno())
    return h(raw)
def main():
    assert not OUT.exists()
    x=json.loads(INTENT.read_text());p=Path(x["recovered_object_path"]);s=p.lstat()
    assert stat.S_ISREG(s.st_mode) and s.st_nlink==1 and stat.S_IMODE(s.st_mode)==0o444
    raw=p.read_bytes();assert h(raw)==x["recovered_object"]
    gate=(ROOT/"recovery-gate-evidence/result.json").read_bytes();assert h(gate)==x["recovery_gate"]
    g=json.loads(gate);assert g["status"]=="RECOVERY_ONLY_STRICT_REPLAY_IMPORTED8_PASS" and g["source"]==x["source"] and g["object"]==x["recovered_object"]
    OUT.mkdir()
    start={"schema":"FirstBitRecovery153.FreshTransportStarted.v1","intent":h(INTENT.read_bytes()),"object":x["recovered_object"],"recovery_gate":x["recovery_gate"],"purpose":"FRESH_CHECKED_RECOVERY_ARTIFACT_ONLY","started_utc_epoch":time.time()}
    sp=save(OUT/"started.json",start)
    compressed=zlib.compress(raw,9)
    encoded=base64.b64encode(compressed).decode("ascii")
    packet={"schema":"p196.native-olean-recovery-transport.v1","module":x["module"],"role":"object","source":x["source"],"raw":x["recovered_object"],"compression":"zlib","compression_level":9,"encoding":"base64","compressed":h(compressed),"encoded":h(encoded.encode("ascii")),"payload":encoded,"recovery_origin":{"recovery_gate":x["recovery_gate"],"historical_native_gate":x["historical_native_gate"],"historical_packet_status":x["historical_packet_status"],"new_mathematical_credit":False,"original_source_unchanged":True}}
    pp=save(OUT/"packet.json",packet)
    assert p.read_bytes()==raw
    result={"schema":"FirstBitRecovery153.FreshTransportClosed.v1","status":"ENCODED_ONCE_FRESH_RECOVERED_OBJECT","intent":h(INTENT.read_bytes()),"started":sp,"module":x["module"],"source":x["source"],"raw_object":x["recovered_object"],"compressed":h(compressed),"encoded":h(encoded.encode("ascii")),"packet":pp,"recovery_gate":x["recovery_gate"],"historical_packet_status":x["historical_packet_status"],"counts":{"objects":1,"zlib_calls":1,"base64_calls":1,"decodes":0,"parent_proofs":0,"new_mathematical_results":0},"input_unchanged":True,"further_encoding_for_this_window_forbidden":True}
    rp=save(OUT/"result.json",result);print(json.dumps({"status":result["status"],"packet":pp,"result":rp,"directory":str(OUT)}))
if __name__=="__main__":main()
