#!/usr/bin/env python3
import hashlib,json,os,pathlib,stat,time
R=pathlib.Path("/workspace/scratch/efe76f9f3d86/original12_preparation")
def ident(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def check(b,p):
    q=ident(b);assert q["bytes"]==p["bytes"] and q["sha256"]==p["sha256"]
    if p.get("git_blob"):assert q["git_blob"]==p["git_blob"]
    return q
started=time.monotonic()
p=R/"retained_input_carriers/selected36_transport/TRANSPORT_MAP_CURRENT35.json"
raw=p.read_bytes(); mp=check(raw,{"bytes":177956,"sha256":"04f7fc34dbb2748fa07d50cf90e5137850490cddda6a48ba63c224fad1018041","git_blob":"b35425f768bc8a9e0fd7adc242f7aefb9cf8d162"})
d=json.loads(raw);out=R/"additional35_restore_v1";out.mkdir(exist_ok=False)
rows=[]
for row in d["rows"]:
    module=row["module"];rel=module.replace(".","/")
    s=R/"inputs/lean"/(rel+".lean")
    assert s.is_file() and not s.is_symlink()
    source=check(s.read_bytes(),row["source"]["expected"])
    if row["object"]["status"]!="EXACT_RETAINED_OBJECT_BYTES_VERIFIED":continue
    paths=[x["local_path"] for x in row["object"]["authenticated_routes"] if x.get("local_path")]
    assert paths
    origin=pathlib.Path(paths[0]);assert origin.is_file() and not origin.is_symlink()
    b=origin.read_bytes();ob=check(b,row["object"]["expected"])
    dst=R/"inputs/lean"/(rel+".olean");dst.parent.mkdir(parents=True,exist_ok=True)
    assert not dst.exists() and not dst.is_symlink()
    with dst.open("xb") as f:f.write(b)
    os.chmod(dst,0o644);assert dst.read_bytes()==b
    rows.append({"module":module,"ledger_index":row["ledger_index"],"source":source,"object":ob,
                 "source_path":str(s),"original_retained_object_path":str(origin),"current_object_path":str(dst),
                 "mode":stat.S_IMODE(dst.stat().st_mode)})
assert len(rows)==35
receipt={"schema":"manager320-current-additional35-data-restoration-v1","status":"PASS_DATA_ONLY_35_RESTORED_ONE_PENDING",
         "root_transport_map":mp,"rows":rows,"source_count_matched":36,"objects_restored":35,
         "object_bytes":sum(x["object"]["bytes"] for x in rows),"missing":d["residual"],
         "source_byte_changes":0,"native_calls":0,"old_builds":0,"old_replays":0,"original_provider_calls":0,
         "current_native_admission":None,"elapsed_seconds":time.monotonic()-started}
(out/"CURRENT_ADDITIONAL35_RESTORATION.json").write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
print(json.dumps({k:receipt[k] for k in ("schema","status","source_count_matched","objects_restored","object_bytes","elapsed_seconds")}))
