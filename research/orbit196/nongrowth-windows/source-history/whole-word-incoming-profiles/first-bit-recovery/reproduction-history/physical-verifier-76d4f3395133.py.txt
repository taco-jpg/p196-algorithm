import hashlib,json,stat,sys
from pathlib import Path
root=Path("/workspace/scratch/p196-manager365-native-recovery/recovered153-cap-firstbit")
work=Path("/dev/shm/p196_2fda_native149/recovered153-cap-firstbit")
text=(root/"recovery/minimal-closure.json").read_bytes();plan=json.loads(text)
def h(b):return {"blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest(),"bytes":len(b)}
def check(p,pin):
    s=p.lstat();assert stat.S_ISREG(s.st_mode) and s.st_nlink==1 and stat.S_IMODE(s.st_mode)==0o444
    assert h(p.read_bytes())==pin
    return {"path":str(p),"identity":pin,"regular":True,"readonly":True,"single_link":True}
rows=[];target=None
for r in plan["rows"]:
    sp=work/"sources"/Path(*r["module"].split(".")).with_suffix(".lean")
    source=check(sp,r["source"])
    if r["module"]==plan["root"]:
        target={"module":r["module"],"source":source,"historical_object":r["object"],"current_object_status":"LOST_AWAITING_AUTHORIZED_RECOVERY_ONLY_REBUILD","imports":r["imports"]};continue
    op=work/"lib"/Path(*r["module"].split(".")).with_suffix(".olean")
    rows.append({"module":r["module"],"source":source,"object":check(op,r["object"]),"imports":r["imports"],"original_authority":r["authority"]})
assert len(rows)==125 and len(list((work/"lib").rglob("*.olean")))==125
native=[json.loads(p.read_text()) for p in sorted((root/"recovery/native-members").glob("*.result.json"))]
accepted=[json.loads(p.read_text()) for p in sorted((root/"recovery/accepted-members").glob("*.result.json"))]
assert len(native)==32 and len(accepted)==68 and all(r["status"]=="EXACT_RESTORED_RECOVERY_ONLY" for r in native+accepted)
receipt={"schema":"FirstBitRecovery153.ExactPhysicalParentClosure.v1","status":"COMPLETE125_EXACT_READONLY_PARENTS_RECOVERY_TARGET_PENDING","owner":"/root/cap_analysis","minimal_closure":h(text),"rows":rows,"target":target,"project_edges":plan["project_edges"],"standard_edges":plan["standard_edges"],"omitted_original_modules":plan["omitted_original_modules"],"counts":{"parents":125,"source_texts":126,"surviving_exact_copies":25,"restored_native_objects":32,"restored_accepted_objects":68,"object_bytes":sum(r["object"]["identity"]["bytes"] for r in rows),"parent_proof_invocations":0,"new_object_encodings":0,"source_decodes":0},"current_library":str(work/"lib"),"current_sources":str(work/"sources"),"original_mathematical_claims_unchanged":True,"original_windows_not_reopened":True,"new_mathematical_credit":False}
raw=json.dumps(receipt,ensure_ascii=False,indent=2)+"\n";(root/"recovery/physical-closure.json").write_text(raw)
sys.stdout.write(raw)
