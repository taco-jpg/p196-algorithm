from pathlib import Path, PurePosixPath
import io,json,hashlib,zipfile,stat
BASE=Path("/workspace/scratch/f86b97150128/root_third_growth51_retry1_original_51852282934")
BASE.mkdir(exist_ok=True)
expected=json.loads((BASE/"EXPECTED.json").read_text())
archive=BASE.parent/"P196_ThirdGrowth51_Retry1_Original_51852282934.zip"
def digest(b): return hashlib.sha256(b).hexdigest()
def need(p,m):
 if not p: raise AssertionError(m)
outer=archive.read_bytes()
need(len(outer)==expected["outer_bytes"] and digest(outer)==expected["outer_sha256"],"outer artifact metadata identity")
with zipfile.ZipFile(io.BytesIO(outer)) as z:
 need(z.testzip() is None,"outer CRC")
 need(z.namelist()==["r64-third-growth-zero-actual-native-evidence.zip"],"one exact inner archive")
 inner=z.read(z.namelist()[0])
need(len(inner)==expected["inner"]["bytes"] and digest(inner)==expected["inner"]["sha256"],"inner original projection binding")
with zipfile.ZipFile(io.BytesIO(inner)) as z:
 need(z.testzip() is None,"inner CRC")
 names=z.namelist()
 need(len(names)==len(set(names)),"unique inner names")
 manifest_path="r64-third-growth-zero-actual-native-export-manifest.json"
 m=json.loads(z.read(manifest_path))
 need(set(names)==set(m["members"])|{manifest_path},"exact current manifest coverage")
 for path,row in m["members"].items():
  b=z.read(path);need(len(b)==row["bytes"] and digest(b)==row["sha256"],"current manifest: "+path)
 for row in expected["projection"]:
  info=z.getinfo(row["path"]);b=z.read(info)
  need(len(b)==row["bytes"] and digest(b)==row["sha256"] and format(info.CRC,"08x")==row["crc32"],"projection bytes "+row["path"])
  need(stat.S_IMODE(info.external_attr>>16)==row["original_zip_mode"],"projection mode "+row["path"])
 for name in names:
  pp=PurePosixPath(name)
  need(not pp.is_absolute() and ".." not in pp.parts,"safe archive path")
  info=z.getinfo(name)
  need(not stat.S_ISLNK(info.external_attr>>16),"no exported symlink")
  dst=BASE/name;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(z.read(info))
 report={"status":"PASS_ORIGINAL_ARCHIVE_AND_LOG_PROJECTION","outer":{"bytes":len(outer),"sha256":digest(outer)},"inner":{"bytes":len(inner),"sha256":digest(inner)},"current_manifest":manifest_path,"manifest_members":len(m["members"]),"exact_inner_members":len(names),"projection_members":len(expected["projection"]),"outer_crc":True,"inner_crc":True,"all_original_projection_modes_exact":True,"native_processes":0,"provider_acquisitions":0}
 (BASE/"ARCHIVE_CHECKS.json").write_text(json.dumps(report,indent=2)+"\n")
 print(json.dumps(report))
 manifest=json.loads((BASE/"r64-third-growth-zero-actual-bootstrap/accepted_imports.json").read_text())
 print(json.dumps({"accepted_keys":list(manifest),"accepted_sample": next(iter(manifest.get("modules",manifest.get("imports",[]))),None)}))
