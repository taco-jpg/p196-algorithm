import base64,gzip,hashlib,io,json,os,re,tarfile
from pathlib import Path
inp=json.loads(Path(__file__).with_name("INPUT.json").read_text())
src=Path(inp["source_root"]); out=Path(inp["output_root"]); out.mkdir(parents=True,exist_ok=True)
def pin(p):
 n=p.stat().st_size; h=hashlib.sha256(); g=hashlib.sha1(); g.update(("blob "+str(n)+"\0").encode())
 with p.open("rb") as f:
  while b:=f.read(1048576): h.update(b);g.update(b)
 return dict(bytes=n,sha256=h.hexdigest(),git_blob=g.hexdigest())
def rawpin(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(("blob "+str(len(b))+"\0").encode()+b).hexdigest())
files=[]
for p in sorted(src.rglob("*")):
 if not p.is_file(): continue
 rel=p.relative_to(src)
 if "objects" in rel.parts and p.name not in ["ElevenFifthSamePredecessors.olean","ElevenFifthSamePredecessors.ilean"]: continue
 files.append((str(rel),p))
r=json.loads((src/"attempt-0003/audit-repair-0001/RESULT.json").read_text())
assert r["status"]=="THREEPASS_SAME_OBJECT_AUDIT_ONLY_CONTINUATION"
assert r["source_unchanged"] and r["same_object_unchanged"]
assert r["source_compilations_repeated"]==0 and r["kernel_checks_repeated"]==0
stdout=Path(r["new_stage"]["stdout"]["path"]).read_text()
ax=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",stdout,re.S)
assert len(ax)==7
axioms={n:[x.strip() for x in a.split(",")] for n,a in ax}
assert all(set(a)=={"propext","Classical.choice","Quot.sound"} for a in axioms.values())
assert "sorryAx" not in stdout
selected=Path(inp["selected_source"]["path"])
assert pin(selected)["git_blob"]==inp["selected_source"]["git_blob"]
audit=src/"attempt-0003/audit-repair-0001/ImportedAudit.lean"
assert pin(audit)["git_blob"]==inp["audit_history"]["selected_complete7"]
for name in ["olean","ilean"]:
 pp=Path(r["objects_after"][name]["path"]); assert pin(pp)["sha256"]==r["objects_after"][name]["sha256"]
summary={"schema":"p196.eleven-fifth.native-handoff.v1","status":r["status"],"selected_source":pin(selected),"selected_audit":pin(audit),"objects":r["objects_after"],"result":pin(src/"attempt-0003/audit-repair-0001/RESULT.json"),"axioms":axioms,"native_ledger":inp["native_ledger"],"cumulative_active_seconds":inp["cumulative_active_seconds"],"cumulative_cleanup_seconds":0,"claim":inp["claim"],"scope":inp["proof_scope"],"prefix_ancestry_component":inp["prefix_ancestry_component"],"holds":inp["holds"],"nonclaims":inp["nonclaims"]}
(out/"HANDOFF.json").write_text(json.dumps(summary,indent=2)+"\n")
for n in ["INPUT.json","BUILD_CAPSULE.py","HANDOFF.json"]: files.append(("publication/"+n,out/n))
index={"schema":"p196.complete-native-file-index.v1","files":[dict(path=n,**pin(p)) for n,p in files],"member_count":len(files),"reconstruction":"The archive contains only own attempts, exact sources, logs, target products and publication metadata. Existing imported object files are referenced by MATERIALIZATION, not replayed or duplicated. Prefix ancestry accepted9 is a separately pinned portable component."}
(out/"FILE_INDEX.json").write_text(json.dumps(index,indent=2)+"\n")
files.append(("publication/FILE_INDEX.json",out/"FILE_INDEX.json"))
archive=out/"ElevenFifthSamePredecessors.complete.tar.gz"
with archive.open("wb") as af:
 with gzip.GzipFile(filename="",mode="wb",fileobj=af,mtime=0) as gz:
  with tarfile.open(fileobj=gz,mode="w") as tf:
   for n,p in files:
    ti=tarfile.TarInfo(n); ti.size=p.stat().st_size; ti.mode=0o644; ti.mtime=0;ti.uid=ti.gid=0;ti.uname=ti.gname=""
    with p.open("rb") as f:tf.addfile(ti,f)
partroot=out/"archive-parts";partroot.mkdir(exist_ok=True); parts=[]
with archive.open("rb") as f:
 i=0
 while b:=f.read(inp["part_raw_bytes"]):
  i+=1; p=partroot/("part-%03d.b64.txt"%i);p.write_bytes(base64.b64encode(b)+b"\n");parts.append(dict(path=str(p.relative_to(out)),raw_bytes=len(b),**pin(p)))
ah=pin(archive)
with tarfile.open(archive,"r:gz") as tf:
 members=tf.getmembers(); assert len(members)==len(files)
 for ti,(n,p) in zip(members,files):
  assert ti.name==n and ti.size==p.stat().st_size
  f=tf.extractfile(ti);h=hashlib.sha256()
  while b:=f.read(1048576):h.update(b)
  assert h.hexdigest()==pin(p)["sha256"]
manifest={"schema":"p196.encoded-native-archive.v1","archive":dict(path=str(archive),**ah),"tar_members":len(files),"encoding":"base64 per raw chunk, newline terminated, concatenate decoded chunks in listed order","parts":parts,"local_roundtrip_all_members_verified":True,"remote_part_custody":"not yet published by this builder","whole_archive_git_object_created":False,"native_invocations_in_packaging":0}
(out/"ARCHIVE_PARTS.local.json").write_text(json.dumps(manifest,indent=2)+"\n")
print(json.dumps({"status":"COMPLETE_LOCAL_ARCHIVE_VERIFIED","files":len(files),"parts":len(parts),"archive":ah,"root":str(out)}))
