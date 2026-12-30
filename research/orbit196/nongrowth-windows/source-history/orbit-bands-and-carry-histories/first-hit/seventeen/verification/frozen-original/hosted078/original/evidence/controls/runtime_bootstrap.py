#!/usr/bin/env python3
"""Verify and restore the existing pinned tools-only runtime artifact."""
from pathlib import Path,PurePosixPath
import hashlib,json,os,shutil,stat,subprocess,tarfile,traceback
BASE=Path(os.environ["RUNNER_TEMP"])/"p196-2fda-native162"
DOWNLOAD=Path(os.environ["P196_RUNTIME_DOWNLOAD"])
OUT=BASE/"evidence";ROOT=BASE/"tools"
COMPILER_SHA="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
CHECKER_REV="e11f65c651edd58d68ba260015d2bfde5102cd7f"
TOOLCHAIN="leanprover/lean4:v4.19.0"
def sha(path):
 h=hashlib.sha256()
 with path.open("rb") as stream:
  for b in iter(lambda:stream.read(1048576),b""):h.update(b)
 return h.hexdigest()
def pin(path):
 raw=path.read_bytes()
 return {"blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),"sha256":hashlib.sha256(raw).hexdigest(),"bytes":len(raw)}
def save(row):
 OUT.mkdir(parents=True,exist_ok=True)
 tmp=OUT/"runtime.json.tmp";tmp.write_text(json.dumps(row,indent=2)+"\n");tmp.replace(OUT/"runtime.json")
def safe_relative(name):
 path=PurePosixPath(name)
 assert name and not path.is_absolute() and ".." not in path.parts and path.parts[0]=="runtime",name
 assert ".git" not in path.parts and "P196" not in path.parts and not any(x.startswith("P196.") for x in path.parts),name
 return path
def main():
 state={"schema":"p196.native162.exact-tool-artifact-restoration.v1","status":"RUNNING",
 "artifact":{"id":17786433755,"run_id":51633588102,"name":"p196-native-runtime-51633588102-1","zip_bytes":563141676,"zip_sha256":"5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8"},
 "toolchain":TOOLCHAIN,"checker_revision":CHECKER_REV,"tool_builds":0,"provider_compilations":0,"provider_replays":0,"host_library_substitution":False}
 save(state)
 try:
  receipt_path=DOWNLOAD/"export_receipt.json";manifest_path=DOWNLOAD/"runtime_manifest.json";bundle=DOWNLOAD/"runtime.tar.gz"
  receipt=json.loads(receipt_path.read_bytes());manifest=json.loads(manifest_path.read_bytes())
  assert receipt["status"]=="PASS_TOOL_EXPORT"
  for obj in (receipt,manifest):
   assert obj["toolchain"]==TOOLCHAIN and obj["checker_commit"]==CHECKER_REV
   assert obj["lean_sha256"]==COMPILER_SHA and obj["checker_sha256"]==CHECKER_SHA
   assert obj["p196_compilations"]==obj["p196_replays"]==0
  assert sha(manifest_path)==receipt["manifest_sha256"]
  assert bundle.stat().st_size==receipt["bundle_bytes"] and sha(bundle)==receipt["bundle_sha256"]
  assert manifest["schema"]=="p196-runtime-export-v1" and manifest["purpose"]=="TOOL_RECOVERY_ONLY"
  assert manifest["lean_path"]=="runtime/toolchain/bin/lean"
  assert manifest["checker_path"]=="runtime/checker/.lake/build/bin/lean4checker"
  assert manifest["source_checkout"]=={"commit":CHECKER_REV,"tracked_changes":[]}
  assert manifest["git_metadata_excluded"] is True
  assert manifest["host_libraries_policy"]=="preserved for provenance; no host-library substitution"
  rows=manifest["files"];wanted={r["path"]:r for r in rows};assert len(wanted)==len(rows)==receipt["file_records"]
  for r in rows:safe_relative(r["path"])
  assert not ROOT.exists();ROOT.mkdir(parents=True)
  observed=set();directories=[]
  with tarfile.open(bundle,"r:gz") as archive:
   for member in archive:
    name=member.name;relative=safe_relative(name);assert name in wanted and name not in observed,name
    observed.add(name);row=wanted[name];path=ROOT/relative
    assert not any(p.is_symlink() for p in path.parents if p!=ROOT.parent),"symlink parent"
    path.parent.mkdir(parents=True,exist_ok=True)
    if row["type"]=="directory":
     assert member.isdir() and member.mode==row["mode"],name
     path.mkdir(exist_ok=True);directories.append((path,row["mode"]))
    elif row["type"]=="symlink":
     assert member.issym() and member.linkname==row["target"] and member.mode==0o777,name
     target=Path(member.linkname);assert not target.is_absolute()
     (path.parent/target).resolve().relative_to(ROOT.resolve())
     assert not path.exists() and not path.is_symlink()
     path.symlink_to(member.linkname)
    else:
     assert row["type"]=="file" and member.isfile() and member.size==row["bytes"] and member.mode==row["mode"],name
     h=hashlib.sha256();count=0
     with archive.extractfile(member) as src,path.open("xb") as dest:
      for b in iter(lambda:src.read(1048576),b""):h.update(b);count+=len(b);dest.write(b)
     assert count==row["bytes"] and h.hexdigest()==row["sha256"],name
     path.chmod(row["mode"])
  assert observed==set(wanted)
  for path,mode in reversed(directories):path.chmod(mode)
  for row in rows:
   path=ROOT/row["path"]
   if row["type"]=="file":assert path.is_file() and not path.is_symlink() and path.stat().st_size==row["bytes"] and stat.S_IMODE(path.stat().st_mode)==row["mode"]
   elif row["type"]=="directory":assert path.is_dir() and not path.is_symlink() and stat.S_IMODE(path.stat().st_mode)==row["mode"]
   else:
    assert path.is_symlink() and os.readlink(path)==row["target"]
    path.resolve(strict=True).relative_to(ROOT.resolve())
  compiler=ROOT/manifest["lean_path"];checker=ROOT/manifest["checker_path"]
  assert compiler.stat().st_size==8880 and sha(compiler)==COMPILER_SHA
  assert checker.stat().st_size==154840392 and sha(checker)==CHECKER_SHA
  assert (ROOT/"runtime/checker/lean-toolchain").read_text().strip()==TOOLCHAIN
  env=dict(os.environ)
  for key in ("GH_TOKEN","GITHUB_TOKEN","LEAN_SYSROOT","LD_LIBRARY_PATH"):env.pop(key,None)
  version=subprocess.run([str(compiler),"--version"],env=env,text=True,capture_output=True,timeout=30)
  assert version.returncode==0 and "version 4.19.0" in version.stdout
  originals=OUT/"runtime-originals";originals.mkdir()
  for source in (receipt_path,manifest_path):shutil.copyfile(source,originals/source.name)
  state.update(status="PASSED",compiler={"path":str(compiler),"sha256":COMPILER_SHA,"bytes":8880},
   checker={"path":str(checker),"sha256":CHECKER_SHA,"bytes":154840392},
   original_export_receipt=pin(receipt_path),original_manifest=pin(manifest_path),
   bundle_sha256=receipt["bundle_sha256"],bundle_bytes=receipt["bundle_bytes"],verified_members=len(rows),compiler_version=version.stdout.strip())
 except BaseException as error:
  state.update(status="FAILED",error={"type":type(error).__name__,"message":str(error),"traceback":traceback.format_exc()})
  raise
 finally:
  save(state);print(json.dumps({k:state.get(k) for k in ("status","verified_members","compiler_version","error")}),flush=True)
if __name__=="__main__":main()
