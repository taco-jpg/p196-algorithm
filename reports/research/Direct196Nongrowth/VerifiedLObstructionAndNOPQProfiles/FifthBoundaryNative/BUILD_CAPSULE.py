import base64,gzip,hashlib,json,re,tarfile
from pathlib import Path
out=Path(__file__).parent
src=Path("/workspace/scratch/p196-direct386-original8-L-native-v105/modules/FifthBoundaryPredecessors/attempt-0001")
result=json.loads((src/"RESULT.json").read_text())
assert result["status"]=="THREEPASS_EXACT_SELECTED_TARGET"
assert len(result["stages"])==3 and all(x["status"]=="PASS" for x in result["stages"])
assert result["selected"]["source"]["git_blob"]=="49dd5e64510ef8279e6c860266a7777728c9bf38"
assert result["selected"]["audit"]["git_blob"]=="ee15ff5c5c8ecdbf7cda1a1afd43e3dd63ce64c0"
def pin(p):
 n=p.stat().st_size;h=hashlib.sha256();g=hashlib.sha1(("blob "+str(n)+"\0").encode())
 with p.open("rb") as f:
  while b:=f.read(1048576):h.update(b);g.update(b)
 return dict(bytes=n,sha256=h.hexdigest(),git_blob=g.hexdigest())
for k,p in result["outputs"].items():assert pin(Path(p["path"]))["sha256"]==p["sha256"]
audit=(src/"logs/3-imported_full_audit.stdout").read_text()
axioms={}
for line in audit.splitlines():
 m=re.match(r"'([^']+)' (.*)",line)
 if m:
  tail=m.group(2)
  axioms[m.group(1)]=[] if tail=="does not depend on any axioms" else [x.strip() for x in re.search(r"\[([^\]]*)\]",tail).group(1).split(",")]
assert len(axioms)==3 and not "sorryAx" in audit
assert axioms["Direct196Nongrowth.FifthBoundaryPredecessors.checked_rows"]==[]
assert all(set(x)<= {"propext","Classical.choice","Quot.sound"} for x in axioms.values())
files=[]
for p in sorted(src.rglob("*")):
 if not p.is_file():continue
 rel=p.relative_to(src)
 if "objects" in rel.parts and p.name not in ["FifthBoundaryPredecessors.olean","FifthBoundaryPredecessors.ilean"]:continue
 files.append((str(rel),p))
handoff={"schema":"p196.FifthBoundaryPredecessors.native-handoff.v1","status":result["status"],"selected":result["selected"],"result":pin(src/"RESULT.json"),"publics":"full0/full4/full4","axioms":axioms,"stage_seconds":[x["active_seconds"] for x in result["stages"]],"active_seconds":result["active_seconds"],"cleanup_seconds":result["cleanup_seconds"],"objects":result["outputs"],"source_edits":0,"audit_edits":0,"independent_source_review169_reused":True,"inverse_producer_or_old_rank_replays":0,"accepted_dependency_execution":0,"foreign_history":"Bounded Root/365 negative check only; not global zero","authorization":pin(src/"AUTHORIZATION.json"),"root_claim":result["claim"],"P196":"UNDECIDED","original8_L":"UNCOMPILED"}
(out/"HANDOFF.json").write_text(json.dumps(handoff,indent=2)+"\n")
files.extend([("publication/BUILD_CAPSULE.py",Path(__file__)),("publication/HANDOFF.json",out/"HANDOFF.json")])
index={"schema":"p196.complete-native-file-index.v1","files":[dict(path=n,**pin(p)) for n,p in files],"member_count":len(files),"reused_dependency_object_excluded_from_archive":True}
(out/"FILE_INDEX.json").write_text(json.dumps(index,indent=2)+"\n");files.append(("publication/FILE_INDEX.json",out/"FILE_INDEX.json"))
archive=out/"FifthBoundaryPredecessors.complete.tar.gz"
with archive.open("wb") as f:
 with gzip.GzipFile(filename="",mode="wb",fileobj=f,mtime=0) as gz:
  with tarfile.open(fileobj=gz,mode="w") as tf:
   for n,p in files:
    ti=tarfile.TarInfo(n);ti.size=p.stat().st_size;ti.mode=0o644;ti.mtime=0;ti.uid=ti.gid=0;ti.uname=ti.gname=""
    with p.open("rb") as h:tf.addfile(ti,h)
with tarfile.open(archive,"r:gz") as tf:
 ms=tf.getmembers();assert len(ms)==len(files)
 for m,(n,p) in zip(ms,files):
  assert m.name==n and m.size==p.stat().st_size
  h=hashlib.sha256();f=tf.extractfile(m)
  while b:=f.read(1048576):h.update(b)
  assert h.hexdigest()==pin(p)["sha256"]
parts=[];pr=out/"archive-parts";pr.mkdir(exist_ok=True)
with archive.open("rb") as f:
 i=0
 while b:=f.read(131072):
  i+=1;p=pr/("part-%03d.b64.txt"%i);p.write_bytes(base64.b64encode(b)+b"\n");parts.append(dict(path=str(p.relative_to(out)),raw_bytes=len(b),**pin(p)))
manifest={"schema":"p196.encoded-native-archive.v1","archive":dict(path=str(archive),**pin(archive)),"tar_members":len(files),"parts":parts,"local_roundtrip_all_members_verified":True,"whole_archive_git_object_created":False,"native_invocations_in_packaging":0}
(out/"ARCHIVE_PARTS.local.json").write_text(json.dumps(manifest,indent=2)+"\n")
print(json.dumps({"status":"COMPLETE_LOCAL_ARCHIVE_VERIFIED","files":len(files),"parts":len(parts),"archive":manifest["archive"]}))
