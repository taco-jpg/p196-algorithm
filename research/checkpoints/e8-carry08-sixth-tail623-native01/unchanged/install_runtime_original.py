#!/usr/bin/env python3
"""Restore pinned runtime files and public source checkouts without invoking Lean."""
from pathlib import Path, PurePosixPath
import hashlib,json,os,resource,shutil,signal,subprocess,tarfile,time,zipfile
import zstandard
ROOT=Path("/workspace/library-files/.scratch-e8e69f9d0f3e-native")
ZIP_SHA="2f1439952fabfd420096a1392c1466d1e2dea76d3ee9e5858f9f94559d5041e0"
MANIFEST_SHA="f6a0e7b5b3d583225951c19c98fd78b540c5622dd617a0bbde413453b4f53e3f"
RUNTIME_MANIFEST_SHA="65493bf59773e996c2c921c53f1c433f3cf71a4347e189d7594a5ff3c86fc999"
COMPILER_SHA="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
B=1048576
def sha(p):
 h=hashlib.sha256()
 with p.open("rb") as s:
  for b in iter(lambda:s.read(B),b""):h.update(b)
 return h.hexdigest()
def atomic(p,obj):
 t=p.with_name(p.name+".tmp")
 with t.open("w") as f:json.dump(obj,f,indent=2,sort_keys=True);f.write("\n");f.flush();os.fsync(f.fileno())
 t.replace(p)
def relative(name):
 p=PurePosixPath(name)
 assert not p.is_absolute() and ".." not in p.parts and "\\" not in name and p.parts
 return p
def safe_parent(path,root):
 assert path.is_relative_to(root)
 for p in path.parents:
  if p==root:break
  assert not p.is_symlink()
 path.parent.mkdir(parents=True,exist_ok=True)
def copy_stream(s,p,n,want):
 safe_parent(p,ROOT);h=hashlib.sha256();count=0
 with p.open("xb") as f:
  for b in iter(lambda:s.read(B),b""):
   count+=len(b);assert count<=n;h.update(b);f.write(b)
  f.flush();os.fsync(f.fileno())
 assert count==n and h.hexdigest()==want
 return {"bytes":count,"sha256":h.hexdigest()}
def export_files():
 out=ROOT/"export_artifact";out.mkdir()
 with zipfile.ZipFile(ROOT/"inputs/original.zip") as z:
  names=z.namelist();assert len(names)==len(set(names))
  raw=z.read("export/MANIFEST.json");assert hashlib.sha256(raw).hexdigest()==MANIFEST_SHA
  m=json.loads(raw);assert m["status"]=="OFFICIAL_RUNTIME_AND_SOURCE_EXPORT_PASSED"
  assert set(names)=={"export/"+n for n in m["files"]}|{"export/MANIFEST.json","driver.log","driver-exit.json","preflight.json"}
  observed={}
  for info in z.infolist():
   p=relative(info.filename);assert not info.is_dir() and not info.flag_bits&1
   dst=out/str(p);want=None
   if info.filename.startswith("export/") and info.filename!="export/MANIFEST.json":
    pin=m["files"][info.filename[7:]];assert info.file_size==pin["bytes"];want=pin["sha256"]
   elif info.filename=="export/MANIFEST.json":want=MANIFEST_SHA
   if want is None:want=hashlib.sha256(z.read(info)).hexdigest()
   with z.open(info) as s:observed[info.filename]=copy_stream(s,dst,info.file_size,want)
   dst.chmod(0o644)
 for n,pin in observed.items():assert (out/n).stat().st_size==pin["bytes"] and sha(out/n)==pin["sha256"]
 e=json.loads((out/"export/execution.json").read_text())
 assert e["status"]=="OFFICIAL_RUNTIME_AND_SOURCE_EXPORT_PASSED"
 assert e["P196_proof_builds"]==e["P196_replays"]==e["data_queries"]==0
 assert e["workflow_source"]=="64b33f91b1209f786f9252980b3fabf8b201c6f8"
 atomic(ROOT/"receipts/export_extraction.json",{"status":"EXACT_EXPORT_EXTRACTION_PASS","members":len(observed),"manifest_members":len(m["files"]),"files":observed,"root":str(out),"original_sha256":ZIP_SHA})
 return out,e
def runtime_files(out):
 mf=out/"export/runtime-files.json";assert sha(mf)==RUNTIME_MANIFEST_SHA
 m=json.loads(mf.read_text());files=m["files"];assert m["compiler_sha256"]==COMPILER_SHA
 name=m["prefix"];assert name=="lean-4.19.0-linux"
 parent=ROOT/"runtime";parent.mkdir();prefix=parent/name
 archive=out/"export/runtime/lean-4.19.0-linux.tar.zst"
 assert archive.stat().st_size==343842845 and sha(archive)=="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"
 seen=set();dirs=set();hardlinks=[];count=0
 with archive.open("rb") as compressed,zstandard.ZstdDecompressor().stream_reader(compressed) as reader:
  with tarfile.open(fileobj=reader,mode="r|") as tar:
   for member in tar:
    count+=1;p=relative(member.name);assert p.parts[0]==name;dst=parent/str(p)
    if member.isdir():
     assert str(p) not in dirs and not dst.is_symlink()
     dirs.add(str(p));dst.mkdir(parents=True,exist_ok=True);dst.chmod(0o755);continue
    rel="/".join(p.parts[1:]);assert rel in files and rel not in seen
    pin=files[rel];safe_parent(dst,parent)
    if member.isreg():
     assert pin["kind"]=="file" and member.size==pin["bytes"]
     s=tar.extractfile(member);assert s is not None
     with s:copy_stream(s,dst,pin["bytes"],pin["sha256"])
     dst.chmod(0o755 if pin["executable"] else 0o644)
    elif member.issym():
     assert pin["kind"]=="symlink" and member.linkname==pin["target"]
     assert not os.path.isabs(member.linkname)
     assert (dst.parent/member.linkname).resolve().is_relative_to(prefix)
     os.symlink(member.linkname,dst)
    elif member.islnk():
     assert pin["kind"]=="file";target=relative(member.linkname);assert target.parts[0]==name
     hardlinks.append((dst,parent/str(target),pin))
    else:raise ValueError("unexpected runtime archive entry")
    seen.add(rel)
  while reader.read(B):pass
 for dst,target,pin in hardlinks:
  assert target.is_file() and not target.is_symlink() and target.resolve().is_relative_to(prefix)
  assert target.stat().st_size==pin["bytes"] and sha(target)==pin["sha256"]
  os.link(target,dst);dst.chmod(0o755 if pin["executable"] else 0o644)
 assert seen==set(files)
 actual={str(p.relative_to(prefix)) for p in prefix.rglob("*") if p.is_file() or p.is_symlink()}
 assert actual==set(files)
 regular=0;links=0;total=0
 for n,pin in files.items():
  p=prefix/n
  if pin["kind"]=="file":
   assert p.is_file() and not p.is_symlink()
   assert p.stat().st_size==pin["bytes"] and sha(p)==pin["sha256"]
   assert bool(p.stat().st_mode&0o111)==pin["executable"]
   regular+=1;total+=pin["bytes"]
  else:
   assert pin["kind"]=="symlink" and p.is_symlink() and os.readlink(p)==pin["target"]
   assert p.resolve().is_relative_to(prefix) and p.exists();links+=1
 assert count==5066 and regular==4605 and links==12 and total==1672908404
 compiler=prefix/"bin/lean";assert sha(compiler)==COMPILER_SHA and os.access(compiler,os.X_OK)
 old=out/"export/runtime/lean4checker";assert sha(old)==CHECKER_SHA
 checker=parent/"bin/lean4checker";checker.parent.mkdir()
 with old.open("rb") as s:copy_stream(s,checker,154840392,CHECKER_SHA)
 checker.chmod(0o755);assert sha(checker)==CHECKER_SHA and os.access(checker,os.X_OK)
 rec={"status":"COMPLETE_OFFICIAL_RUNTIME_INSTALLATION_PASS","runtime_prefix":str(prefix),
      "runtime_archive_members":count,"regular_files":regular,"symlinks":links,"regular_bytes":total,
      "manifest_sha256":RUNTIME_MANIFEST_SHA,"compiler":str(compiler),"compiler_sha256":COMPILER_SHA,
      "checker":str(checker),"checker_sha256":CHECKER_SHA,"compiler_invoked":False,"checker_invoked":False}
 atomic(ROOT/"receipts/runtime_installation.json",rec)
 return rec
def git_env():
 env=dict(os.environ)
 for k in list(env):
  u=k.upper()
  if u.startswith(("GIT_","GITHUB_","ACTIONS_")) or any(t in u for t in ("TOKEN","PASSWORD","SECRET","CREDENTIAL","AUTHORIZATION")):env.pop(k,None)
 env.update(GIT_CONFIG_NOSYSTEM="1",GIT_CONFIG_GLOBAL="/dev/null",GIT_CONFIG_SYSTEM="/dev/null",GIT_TERMINAL_PROMPT="0",GIT_OPTIONAL_LOCKS="0")
 return env
def git_command(name,args,cwd=None):
 git=shutil.which("git");assert git
 cmd=[git,"-c","core.hooksPath=/dev/null","-c","core.autocrlf=false","-c","core.symlinks=true",
      "-c","core.fileMode=true","-c","init.templateDir=","-c","gc.auto=0","-c","maintenance.auto=false",
      "-c","pack.threads=1","-c","submodule.recurse=false",*args]
 logs=ROOT/"receipts/git_logs";logs.mkdir(exist_ok=True)
 stdout=logs/(name+".stdout");stderr=logs/(name+".stderr");start=time.monotonic()
 with stdout.open("xb") as so,stderr.open("xb") as se:
  p=subprocess.Popen(cmd,cwd=cwd,env=git_env(),stdout=so,stderr=se,start_new_session=True)
  try:code=p.wait(timeout=300)
  except subprocess.TimeoutExpired:
   os.killpg(p.pid,signal.SIGTERM)
   try:p.wait(timeout=10)
   except subprocess.TimeoutExpired:os.killpg(p.pid,signal.SIGKILL);p.wait()
   atomic(logs/(name+".json"),{"status":"TIMEOUT","argv":cmd,"exit_code":p.returncode,"seconds":time.monotonic()-start})
   raise
 rec={"status":"PASS" if code==0 else "FAILED","argv":cmd,"cwd":str(cwd) if cwd else None,"exit_code":code,
      "seconds":time.monotonic()-start,"stdout_sha256":sha(stdout),"stderr_sha256":sha(stderr)}
 atomic(logs/(name+".json"),rec);assert code==0,(name,code)
 assert stdout.stat().st_size<=1048576
 return stdout.read_text()
def checkout(out,key,pin,commit,tree,directory):
 assert pin["commit"]==commit and pin["tree"]==tree and pin["prerequisites"]==[]
 bundle=out/"export"/pin["path"]
 assert bundle.stat().st_size==pin["bytes"] and sha(bundle)==pin["sha256"]
 with bundle.open("rb") as f:
  assert f.readline()==b"# v2 git bundle\n";header=[]
  for _ in range(100):
   line=f.readline()
   if line==b"\n":break
   assert line and not line.startswith(b"-");header.append(line.decode().strip())
  else:raise ValueError("oversized bundle header")
 assert header==[commit+" "+pin["ref"]]
 repo=ROOT/directory;assert not repo.exists()
 git_command(key+"-init",["init","--quiet",str(repo)])
 git_command(key+"-bundle-verify",["bundle","verify",str(bundle)],repo)
 git_command(key+"-fetch",["fetch","--no-tags","--no-recurse-submodules",str(bundle),pin["ref"]+":refs/heads/restored"],repo)
 git_command(key+"-checkout",["checkout","--detach",commit],repo)
 head=git_command(key+"-head",["rev-parse","HEAD"],repo).strip()
 actual_tree=git_command(key+"-tree",["rev-parse","HEAD^{tree}"],repo).strip()
 assert head==commit and actual_tree==tree
 git_command(key+"-diff",["diff","--exit-code","HEAD","--"],repo)
 assert git_command(key+"-status",["status","--porcelain=v1","--untracked-files=all"],repo)==""
 rec={"status":"EXACT_CLEAN_PUBLIC_GIT_CHECKOUT_PASS","path":str(repo),"head":head,"tree":actual_tree,
      "bundle":str(bundle),"bundle_bytes":pin["bytes"],"bundle_sha256":pin["sha256"],
      "tracked_diff_empty":True,"untracked_files_empty":True,"compiler_or_checker_invoked":False}
 atomic(ROOT/"receipts"/(key+"_checkout.json"),rec)
 return rec
def main():
 assert __debug__
 resource.setrlimit(resource.RLIMIT_CORE,(0,0))
 resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
 resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
 if hasattr(os,"sched_getaffinity"):
  cpu=min(os.sched_getaffinity(0));os.sched_setaffinity(0,{cpu})
 else:cpu=None
 assert ROOT.is_dir() and not(ROOT/"export_artifact").exists()
 assert shutil.disk_usage(ROOT).free>=10_000_000_000
 relocation=json.loads((ROOT/"receipts/relocation.json").read_text())
 assert relocation["status"]=="VERIFIED_RELOCATION_PASS"
 archive=ROOT/"inputs/original.zip"
 assert archive.stat().st_size==964151560 and sha(archive)==ZIP_SHA
 record={"status":"RUNNING","stage":"export","root":str(ROOT),"helper_sha256":sha(Path(__file__)),
         "cpu":cpu,"scope":"File restoration and local public Git validation only.","compiler_invocations":0,
         "checker_invocations":0,"P196_proof_builds":0,"P196_replays":0,"queries":0}
 receipt=ROOT/"receipts/installation.json";assert not receipt.exists();atomic(receipt,record)
 start=time.monotonic()
 try:
  out,e=export_files();record["stage"]="runtime";atomic(receipt,record)
  runtime=runtime_files(out);record["stage"]="checker_source";atomic(receipt,record)
  checker=checkout(out,"checker",e["bundles"]["checker"],"e11f65c651edd58d68ba260015d2bfde5102cd7f","2153faeae5e2e0fd2a8bc04bde47f0c81174dc20","checker-source")
  record["stage"]="p196_source";atomic(receipt,record)
  p196=checkout(out,"p196",e["bundles"]["p196"],"d788998ed6ac44d7ec5c3549ab48990e47ec417d","920207a90fd9c0209ec66ab9059bd149e27a532f","repo")
  record.update(status="NATIVE_RUNTIME_AND_PUBLIC_CHECKOUT_INSTALLATION_PASS",stage="complete",
                runtime=runtime,checker_source=checker,p196_source=p196,
                original_zip=str(archive),original_zip_bytes=archive.stat().st_size,original_zip_sha256=ZIP_SHA,
                relocation_receipt_sha256=sha(ROOT/"receipts/relocation.json"),
                export_receipt_sha256=sha(ROOT/"receipts/export_extraction.json"),
                free_volume_bytes=shutil.disk_usage(ROOT).free)
 except BaseException as e:
  record.update(status="FAILED",error_type=type(e).__name__,error=str(e)[:1200]);raise
 finally:
  record["seconds"]=time.monotonic()-start;atomic(receipt,record)
  print(json.dumps(record,sort_keys=True),flush=True)
if __name__=="__main__":main()
