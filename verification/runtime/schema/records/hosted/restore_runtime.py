#!/usr/bin/env python3
"""Verify and restore the existing pinned tools-only runtime artifact."""
from pathlib import Path,PurePosixPath
import hashlib,json,os,shutil,stat,tarfile,traceback,zipfile
BASE=Path(os.environ["RUNNER_TEMP"])/"p196-hosted-outercatalog-runtime"
DOWNLOAD=Path(os.environ["P196_RUNTIME_DOWNLOAD"])
OUT=BASE/"evidence";ROOT=BASE/"tools"
COMPILER_SHA="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
CHECKER_REV="e11f65c651edd58d68ba260015d2bfde5102cd7f"
TOOLCHAIN="leanprover/lean4:v4.19.0"
ZIP_CENSUS_BASIS=json.loads("{\"bytes\":11133,\"sha256\":\"67528f324f16e603011990c2d3ef2dffd6d4c16f13b6709f59651b90904fba4e\",\"git_blob\":\"3885944ff2f1d5d7b33ceadada67783b89c1e707\"}")
ZIP_CENSUS_REPORT=json.loads("{\"bytes\":2738635,\"sha256\":\"f850d032b14bb5aa1a088bf8aea519ae443b4755828d985f682182b4ad63a8c0\",\"git_blob\":\"94ce59dba2e2eb9bbc99a9b9d40d0284096fb461\"}")
ZIP_CENSUS=json.loads("[[\"catalog-check.log\",\"catalog-check.log\",false,33188,3,45,20,8,0,72147,72147,2710238083,0,2175008800,0,0,0],[\"catalog_outcomes.json\",\"catalog_outcomes.json\",false,33188,3,45,20,8,0,483,483,3321298076,72210,2175008800,0,0,0],[\"catalog-write.log\",\"catalog-write.log\",false,33188,3,45,20,8,0,72147,72147,2710238083,72760,2175008800,0,0,0],[\"checker-build.log\",\"checker-build.log\",false,33188,3,45,20,8,0,291,291,589233590,144970,2175008800,0,0,0],[\"controls/README.md\",\"controls/README.md\",false,33188,3,45,20,8,0,1605,1605,940391852,145324,2175008800,0,0,0],[\"controls/control.json\",\"controls/control.json\",false,33188,3,45,20,8,0,1770,1770,2266509597,146993,2175008800,0,0,0],[\"controls/export_runtime.py\",\"controls/export_runtime.py\",false,33188,3,45,20,8,0,12210,12210,3410479250,148830,2175008800,0,0,0],[\"controls/first_failure/failure.json\",\"controls/first_failure/failure.json\",false,33188,3,45,20,8,0,854,854,2502317682,161112,2175008800,0,0,0],[\"controls/first_failure/job.log\",\"controls/first_failure/job.log\",false,33188,3,45,20,8,0,97213,97213,2626011292,162047,2175008800,0,0,0],[\"controls/first_failure/job_outcomes.json\",\"controls/first_failure/job_outcomes.json\",false,33188,3,45,20,8,0,368,368,393178878,259336,2175008800,0,0,0],[\"controls/workflow.yml.txt\",\"controls/workflow.yml.txt\",false,33188,3,45,20,8,0,8158,8158,1509189106,259790,2175008800,0,0,0],[\"export_receipt.json\",\"export_receipt.json\",false,33152,3,45,20,8,0,692,692,2543049945,268019,2172649504,0,0,0],[\"generated-catalogs.diff\",\"generated-catalogs.diff\",false,33188,3,45,20,8,0,0,0,0,268776,2175008800,0,0,0],[\"job_outcomes.json\",\"job_outcomes.json\",false,33188,3,45,20,8,0,402,402,1893175338,268845,2175008800,0,0,0],[\"maintenance-tests.log\",\"maintenance-tests.log\",false,33188,3,45,20,8,0,626,626,412740079,269310,2175008800,0,0,0],[\"references-check.log\",\"references-check.log\",false,33188,3,45,20,8,0,937,937,2727757074,270003,2175008800,0,0,0],[\"runtime.tar.gz\",\"runtime.tar.gz\",false,33188,3,45,20,8,0,561113965,561113965,1756061488,271006,2175008800,0,0,0],[\"runtime_manifest.json\",\"runtime_manifest.json\",false,33152,3,45,20,8,0,1755326,1755326,2962281616,561385031,2172649504,0,0,0]]")
SELECTED_RUNTIME_MEMBERS=("export_receipt.json","runtime.tar.gz","runtime_manifest.json")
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
def zip_census_row(item):
 return [item.filename,item.orig_filename,item.is_dir(),item.external_attr>>16,
  item.create_system,item.create_version,item.extract_version,item.flag_bits,
  item.compress_type,item.file_size,item.compress_size,item.CRC,item.header_offset,
  item.external_attr,item.internal_attr,len(item.extra),len(item.comment)]
def verified_runtime_census(infos):
 assert len(infos)==len(ZIP_CENSUS)==18,"exact authenticated eighteen-entry census"
 assert [zip_census_row(item) for item in infos]==ZIP_CENSUS,"runtime ZIP census changed"
 assert len({item.filename for item in infos})==18
 selected=[item for item in infos if item.filename in SELECTED_RUNTIME_MEMBERS]
 assert tuple(item.filename for item in selected)==SELECTED_RUNTIME_MEMBERS
 return selected
def verified_zip_members():
 archive_path=Path(os.environ["P196_RUNTIME_ZIP"])
 st=archive_path.lstat()
 assert stat.S_ISREG(st.st_mode) and st.st_nlink==1 and st.st_uid==os.getuid()
 assert st.st_size==563141676 and sha(archive_path)=="5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8"
 assert not DOWNLOAD.exists();DOWNLOAD.mkdir(mode=0o700)
 expected={"export_receipt.json":1048576,"runtime_manifest.json":16777216,"runtime.tar.gz":805306368}
 observed=[]
 with zipfile.ZipFile(archive_path,"r") as archive:
  infos=archive.infolist()
  assert archive.comment==b""
  selected=verified_runtime_census(infos)
  assert len(selected)==3 and sorted(i.filename for i in selected)==sorted(expected)
  for item in selected:
   assert item.filename==item.orig_filename and not item.is_dir() and not item.flag_bits&1
   assert item.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED)
   mode=item.external_attr>>16
   assert stat.S_IFMT(mode) in (0,stat.S_IFREG)
   assert 0<item.file_size<=expected[item.filename]
   destination=DOWNLOAD/item.filename;count=0;h=hashlib.sha256()
   with archive.open(item,"r") as src,destination.open("xb") as dst:
    while True:
     block=src.read(min(1048576,expected[item.filename]+1-count))
     if not block:break
     count+=len(block);assert count<=expected[item.filename]
     h.update(block);assert dst.write(block)==len(block)
    dst.flush();os.fsync(dst.fileno())
   assert count==item.file_size and sha(destination)==h.hexdigest()
   observed.append({"name":item.filename,"bytes":count,"sha256":h.hexdigest(),"crc32":item.CRC,"complete_crc_checked":True})
 return observed
def bounded_manifest(receipt,manifest,bundle):
 assert type(receipt["file_records"]) is int and 0<receipt["file_records"]<=32768
 assert type(receipt["bundle_bytes"]) is int and 0<receipt["bundle_bytes"]<=805306368
 assert bundle.stat().st_size==receipt["bundle_bytes"]
 rows=manifest["files"];assert isinstance(rows,list) and len(rows)<=32768
 total=0
 for row in rows:
  assert isinstance(row["path"],str) and len(row["path"].encode("utf-8"))<=4096
  safe_relative(row["path"])
  assert row["type"] in ("file","directory","symlink")
  if row["type"] in ("file","directory"):
   assert type(row["mode"]) is int and 0<=row["mode"]<=0o777
  else:
   assert set(row)=={"path","source","source_target","target","type"},"symlink manifest shape"
   for key in ("source","source_target","target"):
    assert isinstance(row[key],str) and row[key] and "\0" not in row[key]
    assert len(row[key].encode("utf-8"))<=4096
   target=PurePosixPath(row["target"])
   assert target.parts and not target.is_absolute() and ".." not in target.parts
   assert target.as_posix()==row["target"],"canonical relative symlink target"
   safe_relative((PurePosixPath(row["path"]).parent/target).as_posix())
  if row["type"]=="file":
   assert type(row["bytes"]) is int and 0<=row["bytes"]<=536870912
   total+=row["bytes"];assert total<=8589934592
 return total
def main():
 state={"schema":"p196.hosted.outercatalog.exact-tool-artifact-restoration.v1","status":"RUNNING",
 "artifact":{"id":17786433755,"run_id":51633588102,"name":"p196-native-runtime-51633588102-1","zip_bytes":563141676,"zip_sha256":"5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8"},
 "toolchain":TOOLCHAIN,"checker_revision":CHECKER_REV,"tool_builds":0,"provider_compilations":0,"provider_replays":0,"host_library_substitution":False}
 save(state)
 try:
  state["zip_members"]=verified_zip_members()
  state["whole_zip_authenticated"]=True
  state["zip_entry_census"]={"basis":ZIP_CENSUS_BASIS,"entry_count":18,"matched_exactly":True,
   "selected_member_count":3,"ancillary_members_extracted":0}
  receipt_path=DOWNLOAD/"export_receipt.json";manifest_path=DOWNLOAD/"runtime_manifest.json";bundle=DOWNLOAD/"runtime.tar.gz"
  receipt=json.loads(receipt_path.read_bytes());manifest=json.loads(manifest_path.read_bytes())
  state["declared_expanded_bytes"]=bounded_manifest(receipt,manifest,bundle)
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
  state["compiler_version_probe"]=None
  state["compiler_version_basis"]="Pinned export receipt and manifest; no extra compiler invocation"
  originals=OUT/"runtime-originals";originals.mkdir()
  for source in (receipt_path,manifest_path):shutil.copyfile(source,originals/source.name)
  state.update(status="PASSED",compiler={"path":str(compiler),"sha256":COMPILER_SHA,"bytes":8880},
   checker={"path":str(checker),"sha256":CHECKER_SHA,"bytes":154840392},
   original_export_receipt=pin(receipt_path),original_manifest=pin(manifest_path),
   bundle_sha256=receipt["bundle_sha256"],bundle_bytes=receipt["bundle_bytes"],verified_members=len(rows),compiler_version=None)
 except BaseException as error:
  state.update(status="FAILED",error={"type":type(error).__name__,"message":str(error),"traceback":traceback.format_exc()})
  raise
 finally:
  save(state);print(json.dumps({k:state.get(k) for k in ("status","verified_members","compiler_version","error")}),flush=True)
if __name__=="__main__":main()
