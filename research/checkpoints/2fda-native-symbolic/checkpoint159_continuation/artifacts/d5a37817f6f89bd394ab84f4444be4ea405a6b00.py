#!/usr/bin/env python3
"""Copy exact restored parents for new SixteenNine gate001; no proof or codec invocation."""
from pathlib import Path
import hashlib,json,os,shutil,stat
ROOT=Path("/workspace/scratch/p196-manager365-native-recovery/recovered158-cap-sixteen-nine")
RESTORED=Path("/workspace/scratch/p196-manager365-native-recovery/recovered157-cap-five-nine-eleven/native")
CLOSURE=ROOT/"recovery/minimal-closure001.json"
PLAN=ROOT/"recovery/gate-plan001.json"
LIB=ROOT/"native/lib001"
SOURCES=ROOT/"native/sources001"
RECEIPT=ROOT/"recovery/gate001-parent-copy.json"
def pin_file(p):
    size=p.stat().st_size
    g=hashlib.sha1(b"blob "+str(size).encode()+b"\0");h=hashlib.sha256()
    with p.open("rb") as f:
        while True:
            b=f.read(1024*1024)
            if not b:break
            g.update(b);h.update(b)
    return {"blob":g.hexdigest(),"sha256":h.hexdigest(),"bytes":size}
def info(p):
    s=p.lstat()
    return {"regular":stat.S_ISREG(s.st_mode),"symlink":p.is_symlink(),"nlink":s.st_nlink,"mode":oct(stat.S_IMODE(s.st_mode))}
def main():
    assert not RECEIPT.exists() and not LIB.exists() and not SOURCES.exists()
    assert not (ROOT/"native/gate001").exists()
    plan=json.loads(PLAN.read_text());closure=json.loads(CLOSURE.read_text())
    assert pin_file(CLOSURE)==plan["expected_parent_closure"]
    parents=[r for r in closure["rows"] if r["module"]!=plan["module"]]
    assert len(parents)==130 and len(closure["rows"])==131
    requests=[]
    for r in parents:
        rel=Path(*r["module"].split("."))
        for kind,original,target,expected in (
            ("source",RESTORED/"sources003"/rel.with_suffix(".lean"),SOURCES/rel.with_suffix(".lean"),r["source"]),
            ("object",RESTORED/"lib003"/rel.with_suffix(".olean"),LIB/rel.with_suffix(".olean"),r["object"])):
            before=info(original)
            assert before["regular"] and not before["symlink"] and before["nlink"]==1,(str(original),before)
            assert pin_file(original)==expected,str(original)
            requests.append({"module":r["module"],"kind":kind,"original":str(original),"destination":str(target),"pin":expected,"original_attributes":before})
    candidate=ROOT/"source001"/Path(*plan["module"].split(".")).with_suffix(".lean")
    before=info(candidate);assert before["regular"] and not before["symlink"] and before["nlink"]==1
    assert pin_file(candidate)==plan["source"]
    requests.append({"module":plan["module"],"kind":"candidate_source","original":str(candidate),"destination":str(SOURCES/Path(*plan["module"].split(".")).with_suffix(".lean")),"pin":plan["source"],"original_attributes":before})
    LIB.mkdir();SOURCES.mkdir()
    for r in requests:
        src=Path(r["original"]);dst=Path(r["destination"]);dst.parent.mkdir(parents=True,exist_ok=True)
        assert not dst.exists()
        with src.open("rb") as fi,dst.open("xb") as fo:
            shutil.copyfileobj(fi,fo,1024*1024);fo.flush();os.fsync(fo.fileno())
        dst.chmod(0o444);after=info(dst)
        assert after["regular"] and not after["symlink"] and after["nlink"]==1 and after["mode"]=="0o444"
        assert pin_file(dst)==r["pin"]
        assert info(src)==r["original_attributes"]
        r["destination_attributes"]=after
    receipt={"schema":"AOneSixteenNine.Gate001IndependentParentCopy.v1","status":"EXACT_READONLY_INDEPENDENT_COPY_PASS","source":plan["source"],"plan":pin_file(PLAN),"parent_closure":pin_file(CLOSURE),"restored_root":str(RESTORED),"source_root":str(SOURCES),"object_root":str(LIB),"historical_parent_unknown_gate":plan["historical_parent_unknown_gate"],"counts":{"parent_pairs":130,"parent_objects":130,"parent_sources":130,"candidate_sources":1,"files":len(requests)},"records":requests,"native_invocations":0,"parent_proof_invocations":0,"codec_invocations":0,"original_files_modified":0}
    RECEIPT.write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps({"status":receipt["status"],"counts":receipt["counts"],"receipt":str(RECEIPT),"receipt_pin":pin_file(RECEIPT)}))
if __name__=="__main__":main()
