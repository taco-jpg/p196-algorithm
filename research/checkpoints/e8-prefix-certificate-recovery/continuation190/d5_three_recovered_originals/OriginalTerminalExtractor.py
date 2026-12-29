#!/usr/bin/env python3
"""Read-only extraction of three already-recovered original D5 terminal ZIPs."""
import ast, base64, hashlib, json, pathlib, stat, zipfile, zlib

ARCHIVE_ROOT = pathlib.Path("/workspace/scratch/e8e69f9d0f3e/p196-hosted-staging/original-d5-terminals")
OUT = pathlib.Path("/workspace/scratch/e8e69f9d0f3e/p196-hosted-staging/periodic-d5-terminal-three")
FIXED = [
 ("d5bulk03", "P196_Root190_d5bulk03_Terminal_18169022705.zip", 264558, "f83d3751f67ede037d761ad3cabcf43baf274ce6de19f14b5c97a34c1066eb6d", 55360),
 ("d5bulk04", "P196_Root190_d5bulk04_Terminal_18170235589.zip", 277498, "dc6371a2fb7ac946b96ef07152a542378dc0fa4a1d01bc4a12979f267f22bf97", 70720),
 ("d5bulk05", "P196_Root190_d5bulk05_Terminal_18167773801.zip", 296486, "d9db6b58c376c0159c91c656c5a1b3e79bca7ac403cf8b0daf87630e03089522", 88128),
]
def pin(b):
    return {"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),
            "bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}
def js(b):
    return json.loads(b.decode("utf-8"))
def write_exact(p,b):
    if p.exists():
        assert p.read_bytes()==b, str(p)
    else:
        with p.open("xb") as f:f.write(b)

OUT.mkdir(parents=True, exist_ok=True)
groups=[]
bodies={}
for group,name,size,sha,start in FIXED:
    path=ARCHIVE_ROOT/name
    whole=path.read_bytes()
    assert len(whole)==size and hashlib.sha256(whole).hexdigest()==sha
    short="D5BulkV1Source"+str(start).zfill(6)+"Count001024"
    module="P196.NeutralNineCap.DepthChainProduction.Depth5.BulkV1.Source"+str(start).zfill(6)+"Count001024"
    source_path="input_sources/"+module.replace(".","/")+".lean"
    object_path="new_objects/"+module.replace(".","/")+".olean"
    with zipfile.ZipFile(path) as z:
        entries=z.infolist()
        names=[e.filename for e in entries]
        assert len(names)==len(set(names))
        assert z.testzip() is None
        catalog=[]
        selected=[]
        for e in entries:
            q=pathlib.PurePosixPath(e.filename)
            assert not q.is_absolute() and ".." not in q.parts
            assert not stat.S_ISLNK(e.external_attr>>16)
            assert not e.is_dir()
            b=z.read(e.filename)
            f={"relative":e.filename,**pin(b),"zip_crc":e.CRC,"compressed_bytes":e.compress_size}
            catalog.append(f)
            keep=("/" not in e.filename or e.filename.startswith("controls/") or
                  e.filename.startswith("input_sources/") or e.filename.startswith("evidence/"+short+"/"))
            if keep:
                assert pathlib.PurePosixPath(e.filename).suffix in (".json",".jsonl",".log",".py",".lean")
                txt=b.decode("utf-8")
                assert txt.encode("utf-8")==b
                if f["git_blob"] in bodies:assert bodies[f["git_blob"]]["complete_body"]==txt
                else:bodies[f["git_blob"]]={"pin":pin(b),"complete_body":txt,"original_members":[]}
                bodies[f["git_blob"]]["original_members"].append({"group":group,"member":e.filename,"archive_sha256":sha})
                selected.append(f)
        summary=js(z.read("SUMMARY.json"))
        native=js(z.read("NATIVE_PLAN.json"))
        target=next(r for r in native["modules"] if r["module"]==module)
        summary_row=next(r for r in summary["results"] if r["module"]==module)
        obj=z.read(object_path)
        assert pin(obj)=={k:summary_row["object"][k] for k in ("git_blob","bytes","sha256")}
        assert pin(z.read(source_path))==target["source_pin"]
        packed=zlib.compress(obj,9)
        assert zlib.decompress(packed)==obj
        carrier={"schema":"p196.original-object-transport.v1","original":pin(obj),"encoding":"zlib-base64",
                 "compressed_bytes":len(packed),"compressed_sha256":hashlib.sha256(packed).hexdigest(),
                 "data":base64.b64encode(packed).decode("ascii")}
        carrier_text=json.dumps(carrier,indent=2,ensure_ascii=False)+"\n"
        carrier_name=short+"OriginalObjectTransport01.json"
        write_exact(OUT/carrier_name,carrier_text.encode())
        controller=z.read("controls/controller.py").decode()
        tree=ast.parse(controller)
        functions={n.name:ast.get_source_segment(controller,n) for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in ("run","cleanup_module","publish_or_retain","all_diagnostics","prepare")}
        groups.append({"group":group,"archive":{"name":name,"path":str(path),"bytes":size,"sha256":sha},
          "selected_start":start,"selected_short":short,"selected_module":module,"target":target,
          "member_count":len(catalog),"uncompressed_bytes":sum(f["bytes"] for f in catalog),
          "complete_member_catalog":catalog,"retained_text_members":selected,
          "original_control_functions":functions,"source_member":source_path,"object_member":object_path,
          "actual_object":pin(obj),"object_transport":{"filename":carrier_name,"path":str(OUT/carrier_name),
             "pin":pin(carrier_text.encode()),"complete_body":carrier_text,"decoded_equal_original":True},
          "source_mutations":0,"native_invocations":0,"original_requests":0})
result={"schema":"p196.d5-three-original-terminal-zip-extraction.v1",
        "status":"EXACT_ALREADY_LOCAL_ARCHIVES_EXTRACTED_NO_NATIVE_ACTION",
        "guard":"Root Guard12; no original endpoint requested by this reader",
        "groups":groups,"complete_original_text_bodies_by_git":bodies,
        "binary_gets":0,"accepted_compile":0,"accepted_replay":0,"original_requests":0,"ref_mutations":0}
body=json.dumps(result,indent=2,ensure_ascii=False)+"\n"
write_exact(OUT/"EXTRACTION.json",body.encode())
print(json.dumps({"output":str(OUT/"EXTRACTION.json"),"pin":pin(body.encode()),
 "groups":[{"group":g["group"],"members":g["member_count"],"object":g["actual_object"],
 "carrier":g["object_transport"]["pin"]} for g in groups],"text_bodies":len(bodies)}))

