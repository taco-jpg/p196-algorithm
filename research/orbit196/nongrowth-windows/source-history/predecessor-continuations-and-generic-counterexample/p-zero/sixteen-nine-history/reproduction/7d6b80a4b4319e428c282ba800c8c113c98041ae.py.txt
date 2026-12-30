#!/usr/bin/env python3
"""Encode only the new gate001 target object once, after complete native closure."""
from pathlib import Path
import base64,gzip,hashlib,json,os,stat
ROOT=Path("/workspace/scratch/p196-manager365-native-recovery/recovered158-cap-sixteen-nine")
OUT=ROOT/"recovery/object001"
RESULT=ROOT/"native/gate001/result.json"
def pin(b):
    return {"blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest(),"bytes":len(b)}
def write_exclusive(path,b):
    with path.open("xb") as f:f.write(b);f.flush();os.fsync(f.fileno())
def text(o):return (json.dumps(o,indent=2)+"\n").encode()
def main():
    assert not OUT.exists()
    gate=json.loads(RESULT.read_text())
    assert pin(RESULT.read_bytes())=={"blob":"eaf262e3c54878dc7da43066cbc1af6e91f57db9","sha256":"ac0d88bce74d86237e47c377705104e7a259e7e3e34dd567fbe2133cebb3a450","bytes":98339}
    assert gate["status"]=="PASSED_STRICT_REPLAY_IMPORTED16" and gate["same_object_replay_and_audit"] and gate["all_parent_objects_unchanged"]
    assert gate["strict_axioms"]==gate["imported_axioms"] and len(gate["public_endpoints"])==16
    obj=ROOT/"native/gate001/Actual196TwoFourteenPZeroAOneSixteenNine.olean"
    lib=Path(gate["recovered_object_path"])
    for p in (obj,lib):
        s=p.lstat();assert stat.S_ISREG(s.st_mode) and not p.is_symlink() and s.st_nlink==1 and stat.S_IMODE(s.st_mode)==0o444
        assert pin(p.read_bytes())==gate["object"]
    OUT.mkdir()
    intent={"schema":"AOneSixteenNine.NewObjectEncodeIntent.v1","status":"OPEN_EXACT_NEW_GATE001_OBJECT_ONCE","source":gate["source"],"object":gate["object"],"native_gate":pin(RESULT.read_bytes()),"object_path":str(obj),"encodings_authorized":1,"old_object_encodings":0,"parent_gate002_outcome":"UNKNOWN"}
    write_exclusive(OUT/"intent.json",text(intent))
    raw=obj.read_bytes();compressed=gzip.compress(raw,compresslevel=9,mtime=0)
    encoded=base64.b64encode(compressed).decode("ascii")
    encoded="\n".join(encoded[i:i+76] for i in range(0,len(encoded),76))+"\n"
    eb=encoded.encode("ascii")
    assert gzip.decompress(base64.b64decode(eb))==raw
    parts=[]
    for i,start in enumerate(range(0,len(eb),1200000)):
        b=eb[start:start+1200000];p=OUT/("object.olean.gz.b64.part"+str(i+1)+".txt")
        write_exclusive(p,b);parts.append({"index":i,"start":start,"end":start+len(b),"path":str(p),"pin":pin(b)})
    manifest={"schema":"AOneSixteenNine.CurrentObjectTransport.v1","module":gate["module"],"source":gate["source"],"raw_object":gate["object"],"native_gate":pin(RESULT.read_bytes()),"encoding":"gzip+base64","gzip_mtime":0,"gzip_level":9,"compressed":pin(compressed),"encoded_complete":pin(eb),"literal_parts":parts,"source_path":str(ROOT/"native/sources001/P196/Actual196TwoFourteenPZeroAOneSixteenNine.lean"),"raw_object_path":str(obj),"readonly_import_object_path":str(lib),"endpoint_count":16,"axioms":gate["imported_axioms"],"roundtrip_verified":True,"encodings":1,"old_object_encodings":0,"native_proof_repetitions":0,"parent_gate002_outcome":"UNKNOWN","canonical_admission":"SEPARATE_PENDING"}
    write_exclusive(OUT/"manifest.json",text(manifest))
    seal={"schema":"AOneSixteenNine.NewObjectEncodeSeal.v1","status":"CLOSED_EXACT_NEW_GATE001_OBJECT_ONCE","intent":pin((OUT/"intent.json").read_bytes()),"manifest":pin((OUT/"manifest.json").read_bytes()),"raw_object":gate["object"],"complete_encoded":pin(eb),"literal_parts":[p["pin"] for p in parts],"encodings":1,"roundtrip_verifications":1,"old_object_encodings":0,"native_invocations":0,"source_unchanged":True}
    write_exclusive(OUT/"seal.json",text(seal))
    print(json.dumps({"status":seal["status"],"manifest":seal["manifest"],"seal":pin((OUT/"seal.json").read_bytes()),"parts":parts}))
if __name__=="__main__":main()
