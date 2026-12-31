#!/usr/bin/env python3
"""Continue original runtime byte restoration after preserving the prefix-guard failure."""
from pathlib import Path,PurePosixPath
import hashlib,json,os,stat,subprocess,tarfile,time
ROOT=Path("/workspace/scratch/5c8c105226cc")
ARCH=ROOT/"runtime_recovery"
DEST=ROOT/"fresh_restore/runtime"
def identity(data):
 return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}
def read_pin(path):
 before=path.lstat()
 if not stat.S_ISREG(before.st_mode) or path.is_symlink(): raise RuntimeError("not a regular input")
 h=hashlib.sha256();g=hashlib.sha1(b"blob "+str(before.st_size).encode()+b"\0")
 with path.open("rb") as f:
  for b in iter(lambda:f.read(1024*1024),b""):h.update(b);g.update(b)
 after=path.lstat()
 if (before.st_size,before.st_mtime_ns,before.st_ino)!=(after.st_size,after.st_mtime_ns,after.st_ino):raise RuntimeError("input changed")
 return {"bytes":after.st_size,"sha256":h.hexdigest(),"git_blob":g.hexdigest(),"mode":stat.S_IMODE(after.st_mode)}
start=time.monotonic_ns()
manifest_raw=(ARCH/"runtime_manifest.original.json").read_bytes()
if hashlib.sha256(manifest_raw).hexdigest()!="0731067ccc520c6882651ddc8386d1dbb8b9f34634a991a0192d4a3a3ee80283":raise RuntimeError("official manifest differs")
official=json.loads(manifest_raw);checks=[]
for row in official["files"]:
 p=DEST/"lean-4.19.0-linux"/row["path"]
 if row["type"]=="file":
  got=read_pin(p)
  if any(got[k]!=row[k] for k in ("bytes","sha256","mode")):raise RuntimeError("official restored file differs: "+row["path"])
 elif row["type"]=="symlink":
  if not p.is_symlink() or os.readlink(p)!=row["target"]:raise RuntimeError("official symlink differs")
 else:raise RuntimeError("unknown official entry")
 checks.append({"path":row["path"],"type":row["type"],"passed":True})
if len(checks)!=4617:raise RuntimeError("wrong official scope")
archive=ARCH/"P196_Lean419_Checker_And_Git_Runtime_000001.tar.gz"
got=read_pin(archive)
if got["bytes"]!=47912149 or got["sha256"]!="613559ecf9d74176d049a01eda4b9a14b4a7e822139dd23e9488bc06b8da1e50":raise RuntimeError("checker archive differs")
with tarfile.open(archive,"r:gz") as tar:
 entries=tar.getmembers()
 if len(entries)!=63 or len({x.name for x in entries})!=63:raise RuntimeError("checker member count differs")
 manifest_member=tar.getmember("ARCHIVE_MANIFEST.json")
 manifest_bytes=tar.extractfile(manifest_member).read()
 index=json.loads(manifest_bytes)
 expected={r["path"]:r for r in index["files"]}
 if len(expected)!=62 or set(expected)|{"ARCHIVE_MANIFEST.json"}!={m.name for m in entries}:raise RuntimeError("checker archive manifest scope differs")
 observed=[]
 for member in entries:
  parts=PurePosixPath(member.name)
  if parts.is_absolute() or ".." in parts.parts or not member.isfile():raise RuntimeError("unsafe checker member")
  if member.name!="ARCHIVE_MANIFEST.json" and parts.parts[0] not in ("checker_git","evidence"):raise RuntimeError("unknown checker prefix")
  raw=tar.extractfile(member).read(member.size+1)
  actual=identity(raw)
  if member.name!="ARCHIVE_MANIFEST.json":
   row=expected[member.name]
   if actual["bytes"]!=row["bytes"] or actual["sha256"]!=row["sha256"] or member.mode!=row["mode"]:raise RuntimeError("checker member differs")
  dest=DEST/member.name
  for par in dest.parents:
   if par==DEST.parent:break
   if par.is_symlink():raise RuntimeError("symlink parent")
  dest.parent.mkdir(parents=True,exist_ok=True)
  if dest.exists():
   if dest.is_symlink() or dest.read_bytes()!=raw:raise RuntimeError("existing checker bytes differ")
  else:
   with dest.open("xb") as out:out.write(raw)
  os.chmod(dest,member.mode)
  observed.append({"path":member.name,**actual,"mode":member.mode})
checker=DEST/"checker_git"
env={k:os.environ[k] for k in ("PATH","LANG","LC_ALL") if k in os.environ}
env.update({"GIT_OPTIONAL_LOCKS":"0","GIT_TERMINAL_PROMPT":"0","GIT_CONFIG_NOSYSTEM":"1","GIT_CONFIG_GLOBAL":"/dev/null","GIT_NO_LAZY_FETCH":"1"})
def git(*args):
 p=subprocess.run(["git","-C",str(checker),*args],env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=30,check=False)
 if p.returncode:raise RuntimeError("read-only Git metadata failed: "+p.stderr.decode(errors="replace"))
 return p.stdout
revision="e11f65c651edd58d68ba260015d2bfde5102cd7f"
if git("rev-parse","HEAD").decode().strip()!=revision:raise RuntimeError("wrong checker HEAD")
old=json.loads((ROOT/"fresh_restore/inputs/ORIGINAL_RUNTIME_READINESS.json").read_text())
source_rows=old["official_checker_source_records"]
actual_tree={}
for line in git("ls-tree","-r",revision).decode().splitlines():
 meta,path=line.split("\t",1);mode,kind,oid=meta.split()
 if kind!="blob":raise RuntimeError("nonblob official source")
 actual_tree[path]=(mode,oid)
if len(source_rows)!=21 or set(actual_tree)!={r["path"] for r in source_rows}:raise RuntimeError("wrong official source scope")
source=[]
for row in source_rows:
 path=row["path"];mode,oid=actual_tree[path]
 if mode!=row["expected_mode"] or oid!=row["expected_git_blob"]:raise RuntimeError("official source tree differs")
 raw=git("cat-file","blob",oid);pin=identity(raw)
 if pin["git_blob"]!=oid or any(pin[k]!=row["actual"][k] for k in ("bytes","sha256")):raise RuntimeError("official source body differs")
 dest=checker/path;dest.parent.mkdir(parents=True,exist_ok=True)
 if dest.exists():
  if dest.is_symlink() or dest.read_bytes()!=raw:raise RuntimeError("existing official source differs")
 else:
  with dest.open("xb") as out:out.write(raw)
 os.chmod(dest,int(mode[-3:],8))
 source.append({"path":path,**pin,"mode":mode,"origin":"original_retained_Git_object"})
binary=read_pin(checker/".lake/build/bin/lean4checker")
if binary["bytes"]!=154840392 or binary["sha256"]!="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9":raise RuntimeError("checker binary differs")
report={"schema":"p196.fresh-host.original-runtime-restoration-continuation.v1","status":"PASS_EXACT_ARCHIVE_RESTORATION_NO_EXECUTION","original_extraction_failure":{"session":57256,"exit_code":1,"reason":"The original checker-only prefix guard reached exact archive member52 evidence/CHECKER_RUNTIME_RESTORE_CONTRACT.json; the archive also contains ten retained evidence files and its exact manifest."},"official_records":checks,"official_entries":len(checks),"checker_archive_records":observed,"official_source_records":source,"toolchain":str(DEST/"lean-4.19.0-linux"),"checker_root":str(checker),"official_checker_revision":revision,"elapsed_ns":time.monotonic_ns()-start,"runtime_invocations":0,"provider_compilations":0,"provider_replays":0,"qualification":"Continues byte custody after the preserved extraction guard failure. No binary or source was rebuilt. All official runtime files and all checker archive members were checked, and the original21 upstream source files were copied from the authentic retained Git objects."}
out=ROOT/"fresh_restore/ACTUAL_RUNTIME_RESTORATION.json";out.write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({"status":report["status"],"official_entries":len(checks),"checker_archive_files":len(observed),"checker_source_files":len(source),"elapsed_ns":report["elapsed_ns"],"report":str(out)}),flush=True)
