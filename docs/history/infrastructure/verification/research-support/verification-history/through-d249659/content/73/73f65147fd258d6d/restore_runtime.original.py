#!/usr/bin/env python3
"""Exact archive restoration only; no Lean, Lake, or checker invocation."""
from pathlib import Path, PurePosixPath
import hashlib,json,os,stat,subprocess,tarfile,time,zipfile
ROOT=Path("/workspace/scratch/5c8c105226cc")
ARCH=ROOT/"runtime_recovery"
DEST=ROOT/"fresh_restore/runtime"
def sha(path):
 h=hashlib.sha256()
 with path.open("rb") as f:
  for c in iter(lambda:f.read(1024*1024),b""): h.update(c)
 return h.hexdigest()
def safe_relative(name):
 p=PurePosixPath(name)
 if p.is_absolute() or ".." in p.parts or "\\" in name: raise RuntimeError("unsafe archive path")
 return p
def no_link_parents(path,root):
 for p in path.parents:
  if p==root.parent: break
  if p.is_symlink(): raise RuntimeError("symlink parent")
start=time.monotonic_ns()
outer=ARCH/"P196_Lean419_Official_Linux_Runtime_51630362515.zip"
if outer.stat().st_size!=344841850 or sha(outer)!="64af12ff13ae225370c4b32db5dd182b67ca2c5936e00fd5efd27676fec5741a":
 raise RuntimeError("official saved ZIP differs")
manifest_raw=(ARCH/"runtime_manifest.original.json").read_bytes()
if hashlib.sha256(manifest_raw).hexdigest()!="0731067ccc520c6882651ddc8386d1dbb8b9f34634a991a0192d4a3a3ee80283":
 raise RuntimeError("original runtime inventory differs")
m=json.loads(manifest_raw)
rows={r["path"]:r for r in m["files"]}
if len(rows)!=4617: raise RuntimeError("wrong official inventory")
tarpath=ARCH/m["archive"]["name"]
with zipfile.ZipFile(outer) as z:
 info=z.getinfo(tarpath.name)
 if info.file_size!=m["archive"]["bytes"]: raise RuntimeError("tar size differs")
 if not tarpath.exists():
  with z.open(info) as src,tarpath.open("xb") as out:
   for c in iter(lambda:src.read(1024*1024),b""):out.write(c)
if tarpath.stat().st_size!=m["archive"]["bytes"] or sha(tarpath)!=m["archive"]["sha256"]:
 raise RuntimeError("official compressed archive differs")
DEST.mkdir(parents=True,exist_ok=True)
toolchain=DEST/"lean-4.19.0-linux"
if toolchain.exists(): raise RuntimeError("fresh toolchain destination already exists")
seen=set();directories=0;record=[]
p=subprocess.Popen(["zstd","-d","-c",str(tarpath)],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
try:
 with tarfile.open(fileobj=p.stdout,mode="r|") as tar:
  for member in tar:
   parts=safe_relative(member.name).parts
   if not parts or parts[0]!="lean-4.19.0-linux": raise RuntimeError("wrong runtime prefix")
   rel="/".join(parts[1:]);dst=DEST.joinpath(*parts)
   no_link_parents(dst,DEST)
   if member.isdir():
    directories+=1
    if directories>2000: raise RuntimeError("too many runtime directories")
    dst.mkdir(parents=True,exist_ok=True);continue
   if rel not in rows or rel in seen: raise RuntimeError("unknown or duplicate runtime leaf")
   row=rows[rel];dst.parent.mkdir(parents=True,exist_ok=True)
   if row["type"]=="file":
    if not member.isfile() or member.size!=row["bytes"] or member.mode!=row["mode"]:
     raise RuntimeError("runtime file metadata differs: "+rel)
    h=hashlib.sha256();count=0
    with tar.extractfile(member) as src,dst.open("xb") as out:
     for c in iter(lambda:src.read(1024*1024),b""):
      count+=len(c);h.update(c);out.write(c)
    if count!=row["bytes"] or h.hexdigest()!=row["sha256"]:
     raise RuntimeError("runtime file identity differs: "+rel)
    os.chmod(dst,row["mode"])
   elif row["type"]=="symlink":
    if not member.issym() or member.linkname!=row["target"] or "/" in member.linkname or member.linkname in (".",".."):
     raise RuntimeError("runtime symlink differs")
    dst.symlink_to(member.linkname)
   else: raise RuntimeError("unsupported runtime leaf")
   seen.add(rel);record.append({"path":rel,"type":row["type"],"passed":True})
 p.stdout.close()
 err=p.stderr.read(4096)
 if p.wait(timeout=30)!=0: raise RuntimeError("zstd decompression failed")
finally:
 if p.poll() is None: p.kill();p.wait(timeout=5)
if seen!=set(rows): raise RuntimeError("runtime inventory incomplete")
checkerarchive=ARCH/"P196_Lean419_Checker_And_Git_Runtime_000001.tar.gz"
if checkerarchive.stat().st_size!=47912149 or sha(checkerarchive)!="613559ecf9d74176d049a01eda4b9a14b4a7e822139dd23e9488bc06b8da1e50":
 raise RuntimeError("original checker archive differs")
checker=DEST/"checker_git"
if checker.exists(): raise RuntimeError("fresh checker destination already exists")
checked=[]
with tarfile.open(checkerarchive,"r:gz") as tar:
 members=tar.getmembers()
 if len(members)!=63 or sum(x.size for x in members)!=155918236: raise RuntimeError("checker archive scope differs")
 for member in members:
  parts=safe_relative(member.name).parts
  if not parts or parts[0]!="checker_git" or not member.isfile() or member.size>155000000:
   raise RuntimeError("unsafe checker member")
  dst=DEST.joinpath(*parts);no_link_parents(dst,DEST);dst.parent.mkdir(parents=True,exist_ok=True)
  data=tar.extractfile(member).read(member.size+1)
  if len(data)!=member.size: raise RuntimeError("checker member size differs")
  with dst.open("xb") as out:out.write(data)
  os.chmod(dst,member.mode)
  checked.append({"path":member.name,"bytes":member.size,"sha256":hashlib.sha256(data).hexdigest(),"mode":member.mode})
binary=checker/".lake/build/bin/lean4checker"
if binary.stat().st_size!=154840392 or sha(binary)!="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9":
 raise RuntimeError("official checker binary differs")
report={"schema":"p196.fresh-host.original-runtime-restoration.v1","status":"PASS_EXACT_ARCHIVE_RESTORATION_NO_EXECUTION","toolchain":str(toolchain),"checker_root":str(checker),"official_manifest_sha256":hashlib.sha256(manifest_raw).hexdigest(),"official_entries":len(record),"official_records":record,"checker_records":checked,"elapsed_ns":time.monotonic_ns()-start,"runtime_invocations":0,"provider_compilations":0,"provider_replays":0,"qualification":"Byte/mode restoration from the two Library archives named in the original Root94 runtime receipt. Original1471+5+21 readiness equality is a separate subsequent check."}
out=ROOT/"fresh_restore/ACTUAL_RUNTIME_RESTORATION.json";out.write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({"status":report["status"],"official_entries":len(record),"checker_archive_files":len(checked),"elapsed_ns":report["elapsed_ns"],"report":str(out)}),flush=True)
