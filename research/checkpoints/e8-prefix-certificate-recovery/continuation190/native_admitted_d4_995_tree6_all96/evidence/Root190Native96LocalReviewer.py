import base64, hashlib, json, zlib
from pathlib import Path
ROOT=Path("/workspace/scratch/e8e69f9d0f3e")
HELPERS=ROOT/"local-tree6-helpers01"
FACADE=ROOT/"local-tree6-facade01"
inp=json.loads((HELPERS/"ROOT_ORIGINAL96_INPUT.json").read_text())
checks=[]
def check(ok,name):
    if not ok: raise RuntimeError(name)
    checks.append(name)
def pin(b):
    return {"bytes":len(b),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest()}
def eq(a,b):
    return a["bytes"]==b["bytes"] and a["sha256"]==b["sha256"] and a.get("git_blob",a.get("git_blob_sha"))==b.get("git_blob",b.get("git_blob_sha"))
cache={}
def filepin(p):
    p=Path(p);s=p.stat();key=(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns)
    if key not in cache:
        a=hashlib.sha256();g=hashlib.sha1(b"blob "+str(s.st_size).encode()+b"\0")
        with p.open("rb") as f:
            while chunk:=f.read(1024*1024): a.update(chunk);g.update(chunk)
        cache[key]={"bytes":s.st_size,"git_blob":g.hexdigest(),"sha256":a.hexdigest()}
    return cache[key]
source_rows=inp["source_rows"]
check(len(source_rows)==96 and len({r["module"] for r in source_rows})==96,"96 distinct source rows")
records=[]
for row in source_rows:
    root=HELPERS if row["definition_only"] else FACADE
    sp=root/"sources"/row["relative"];op=root/"objects"/str(Path(row["relative"]).with_suffix(".olean"))
    sh=filepin(sp);oh=filepin(op)
    check(eq(sh,row["source"]),row["module"]+": exact source")
    check(oh["bytes"]>0,row["module"]+": actual object")
    records.append({"module":row["module"],"source":sh,"object":oh,"source_local":str(sp),"object_local":str(op)})
carriers=[]
for c in inp["carriers"]:
    text=c["text"].encode()
    check(eq(pin(text),c["pin"]),c["module"]+": ordinary carrier identity")
    o=json.loads(text)
    check(o["schema"]=="p196.original-object-transport.v1" and o["encoding"]=="zlib-base64",c["module"]+": supported carrier")
    check(eq(o["original"],c["object"]),c["module"]+": original object binding")
    packed=base64.b64decode(o["data"],validate=True)
    check(len(packed)==o["compressed_bytes"] and hashlib.sha256(packed).hexdigest()==o["compressed_sha256"],c["module"]+": compressed bytes")
    d=zlib.decompressobj();raw=d.decompress(packed,c["object"]["bytes"]+1)
    check(len(raw)==c["object"]["bytes"] and d.eof and not d.unused_data and not d.unconsumed_tail,c["module"]+": exact bounded decompression")
    check(eq(pin(raw),c["object"]),c["module"]+": decoded Git SHA1/size/SHA256")
    check(Path(c["local"]).read_bytes()==raw,c["module"]+": decoded bytes equal actual checked object")
    carriers.append({"module":c["module"],"carrier":c["pin"],"object":pin(raw),"exact_local_byte_equality":True,"logical_whole_GET":0})
runtime=inp["runtime"]
for name in ["lean","checker"]:
    actual=filepin(runtime[name]["path"]);wanted=runtime[name]
    check(actual["bytes"]==wanted["bytes"] and actual["sha256"]==wanted["sha256"],name+": exact original runtime")
check(eq(filepin(ROOT/"local-tree6-repair"/"gate02.py"),inp["unchanged_gate"]),"unchanged Gate02")
rest=json.loads((FACADE/"RESTORE_RECEIPT.json").read_text())
old=json.loads((ROOT/"local-tree6-repair"/"restore184.json").read_text())
known={(r["module"],r["kind"]):r for r in old["files"]}
for r in records[:95]:
    known[(r["module"],"source")]=r["source"];known[(r["module"],"object")]=r["object"]
check(len(known)==558 and rest["module_count"]==279 and len(rest["files"])==558,"exact279 provider closure")
seen=set()
for r in rest["files"]:
    key=(r["module"],r["kind"])
    check(key in known and key not in seen,str(key)+": selected provider");seen.add(key)
    check(eq(r,known[key]),str(key)+": accepted pin")
    check(eq(filepin(r["local"]),known[key]),str(key)+": actual exact local provider")
check(seen==set(known),"all558 provider files checked")
out={"schema":"p196.root190.original96-local-object-review.v1","status":"PASS_EXACT_NATIVE_SOURCE_OBJECT_RUNTIME_AND_CARRIER_CUSTODY","source_inventory":inp["source_inventory"],"reused_source_inverse_review":inp["source_review"],"records":records,"carriers":carriers,"restoration":{"modules":279,"files":558,"original184":inp["exact184"],"new_helpers":95,"hash_verified":True},"runtime":runtime,"unchanged_gate":inp["unchanged_gate"],"check_count":len(checks),"checks":[{"check":s,"pass":True} for s in checks],"native_reruns":0,"provider_recompiles":0,"logical_binary_requests":0,"new_theorem_credit":0,"P196":"UNRESOLVED"}
outpath=HELPERS/"ROOT_ORIGINAL96_LOCAL_REVIEW.json";outpath.write_text(json.dumps(out,indent=2,ensure_ascii=False)+"\n")
print(json.dumps({"path":str(outpath),"pin":pin(outpath.read_bytes()),"checks":len(checks),"records":len(records),"carriers":len(carriers),"status":out["status"]}))

