#!/usr/bin/env python3
"""Restore the exact frozen 124 source/object pairs by byte copy only."""
from pathlib import Path, PurePosixPath
import hashlib, json, os, stat, time, zipfile
ROOT=Path("/workspace/scratch/5c8c105226cc")
MANIFEST=ROOT/"fresh_restore/inputs/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"
OUT=ROOT/"fresh_restore/providers124"
REPORT=ROOT/"fresh_restore/ACTUAL_PROVIDER124_RESTORATION.json"
ARCHIVES=[
 ("P196_Exact120_Accepted_Provider_Recovery_Root94_5c8c_2026-12-23.zip",30629326,"c8f9faa2dae100b0bc316a2c6ccd80351b3a2fe7f6944b5a76117e85989b1106"),
 ("P196_Exact16_Additional_Provider_Recovery_Root95_5c8c_2026-12-23.zip",12622723,"11453611785bf8d18f60c93253ebea2f738e037115f451142dc84053b52de1ce")]
def pin(raw):
 return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def check(raw,expected):
 actual=pin(raw)
 if any(actual[k]!=expected[k] for k in actual): raise RuntimeError("exact byte identity differs")
 return actual
start=time.monotonic_ns()
raw=MANIFEST.read_bytes()
manifest_pin=check(raw,{"bytes":850279,"sha256":"2d723e999ca573143c984065b68378be2bbd4c1d39981ec8bc1454310a37c0b3","git_blob":"bd0737ba6e12b4f0907723c0bba6c13b8203c40d"})
m=json.loads(raw)
if m["provider_count"]!=124 or len(m["rows"])!=124 or len({r["module"] for r in m["rows"]})!=124:
 raise RuntimeError("wrong frozen provider scope")
archives=[]
for name,size,digest in ARCHIVES:
 path=ROOT/"provider_recovery"/name
 data=path.read_bytes()
 if len(data)!=size or hashlib.sha256(data).hexdigest()!=digest: raise RuntimeError("archive identity differs")
 z=zipfile.ZipFile(path)
 if len(set(z.namelist()))!=len(z.namelist()): raise RuntimeError("duplicate archive path")
 archives.append((name,z))
records=[]
try:
 for row in m["rows"]:
  module=row["module"]
  if not module.startswith("P196.") or any(not p.isidentifier() for p in module.split(".")):
   raise RuntimeError("unsafe selected module")
  item={"module":module,"source":None,"object":None}
  for kind,folder,ext in [("source","sources",".lean"),("object","lib",".olean")]:
   expected=row["raw_"+kind]
   original=row["selected_record"][kind]
   if any(original[k]!=expected[k] for k in ["bytes","sha256","git_blob"]):
    raise RuntimeError("literal selected row differs")
   rel=folder+"/"+module.replace(".","/")+ext
   candidates=[]
   for archive,z in archives:
    for member in [rel,"stage/"+rel]:
     if member in z.namelist():
      info=z.getinfo(member)
      parts=PurePosixPath(member)
      if parts.is_absolute() or ".." in parts.parts or stat.S_ISLNK(info.external_attr>>16):
       raise RuntimeError("unsafe archive member")
      if info.file_size!=expected["bytes"]: raise RuntimeError("member size differs")
      data=z.read(info);actual=check(data,expected)
      candidates.append((archive,member,data,actual,info.CRC))
   if not candidates: raise RuntimeError("missing exact selected pair: "+module+" "+kind)
   if any(c[2]!=candidates[0][2] for c in candidates): raise RuntimeError("ambiguous archive bytes")
   archive,member,data,actual,crc=candidates[0]
   path=OUT/rel
   path.parent.mkdir(parents=True,exist_ok=True)
   if path.exists():
    if path.is_symlink() or not path.is_file(): raise RuntimeError("unsafe existing destination")
    check(path.read_bytes(),expected)
    action="EXISTING_EXACT_BYTES_RECHECKED"
   else:
    with path.open("xb") as f: f.write(data)
    os.chmod(path,0o644)
    action="ORIGINAL_BYTES_COPIED"
   check(path.read_bytes(),expected)
   item[kind]={"original_pin":expected,"actual_pin":actual,"archive":archive,"member":member,"zip_crc32":crc,"destination":str(path),"action":action}
  records.append(item)
finally:
 for _,z in archives: z.close()
report={"schema":"p196.fresh-host.exact124-copy-only-restoration.v1","status":"PASS_EXACT_SOURCE_OBJECT_CUSTODY_NO_NATIVE","input_manifest":manifest_pin,"provider_count":124,"complete_pairs":len(records),"destination":str(OUT),"records":records,"elapsed_ns":time.monotonic_ns()-start,"provider_compilations":0,"provider_replays":0,"target_invocations":0,"canonical_admissions":0,"qualification":"Fresh host custody of original accepted bytes only. The original frozen manifest and its historical authority remain unchanged. This does not recover missing old local native evidence or confer any new proof credit."}
REPORT.write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({k:report[k] for k in ["status","complete_pairs","destination","elapsed_ns","provider_compilations","provider_replays","target_invocations"]}|{"report":str(REPORT)}),flush=True)
