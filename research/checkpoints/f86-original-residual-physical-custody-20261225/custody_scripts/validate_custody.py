from pathlib import Path,PurePosixPath
import collections,datetime,hashlib,json,os,stat,zipfile
ROOT=Path(__file__).resolve().parent
ARCHIVE=ROOT/"P196_Original_Residual_51683456150_Artifact.zip"
OUT=ROOT/"extracted"
REPORT=ROOT/"receipts"
REPORT.mkdir(exist_ok=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def write(name,value):
 p=REPORT/name;p.write_text(json.dumps(value,indent=2,sort_keys=True)+"\n");return {"path":str(p),"bytes":p.stat().st_size,"sha256":sha(p.read_bytes())}
expected=json.loads((ROOT/"inputs/SHA256SUMS.json").read_text())
if sha((ROOT/"inputs/SHA256SUMS.json").read_bytes())!="77d7b178edcb84c17d276175474f75bbcfdd751d0c4e78777589795356690d50":raise RuntimeError("Pinned original manifest mismatch")
if ARCHIVE.stat().st_size!=35220883 or sha(ARCHIVE.read_bytes())!="0a703480e0a3326db74a280ed80350b461f113af792927c1037608ba4bf7917f":raise RuntimeError("Original archive mismatch")
if OUT.exists():raise RuntimeError("Extraction target already exists; no automatic rerun")
rows={};errors=[];original_matches=[];original_mismatches=[]
with zipfile.ZipFile(ARCHIVE) as z:
 infos=z.infolist(); names=[i.filename for i in infos]
 if len(names)!=len(set(names)):raise RuntimeError("Duplicate ZIP member")
 if sum(i.file_size for i in infos)>1024**3:raise RuntimeError("Uncompressed size above 1 GiB preservation bound")
 for i in infos:
  pp=PurePosixPath(i.filename);mode=i.external_attr>>16
  if pp.is_absolute() or ".." in pp.parts or "\\" in i.filename:raise RuntimeError("Unsafe ZIP member")
  if i.is_dir():continue
  if stat.S_IFMT(mode) not in (0,stat.S_IFREG):raise RuntimeError("Nonregular ZIP member")
  b=z.read(i); h=sha(b)
  if len(b)!=i.file_size:raise RuntimeError("ZIP member length mismatch")
  rows[i.filename]={"bytes":len(b),"sha256":h,"mode":stat.S_IMODE(mode),"zip_crc32":format(i.CRC,"08x")}
 for path,e in expected.items():
  a=rows.get(path)
  if a is not None and a["bytes"]==e["bytes"] and a["sha256"]==e["sha256"]:original_matches.append(path)
  else:original_mismatches.append({"path":path,"expected":e,"actual":a})
 embedded_manifest=json.loads(z.read("SHA256SUMS.json"))
 embedded_mismatches=[]
 for path,e in embedded_manifest.items():
  a=rows.get(path)
  if a is None or a["bytes"]!=e["bytes"] or a["sha256"]!=e["sha256"]:
   embedded_mismatches.append({"path":path,"expected":e,"actual":a})
 archive_report={"status":"PASS_ALL_ORIGINAL_MANIFEST_MEMBERS" if not original_mismatches else "ORIGINAL_MANIFEST_MISMATCH",
 "source_archive":{"artifact_id":17807318139,"run_id":51683456150,"bytes":35220883,"sha256":"0a703480e0a3326db74a280ed80350b461f113af792927c1037608ba4bf7917f"},
 "original_git_tar_present":"actual-evidence.tar.gz" in rows,"original_git_tar_acquired":False,
 "original_git_tar_expected_sha256":"f2ff97bbdf61c135f969f4b0ba7cdcf471c2bad05f14933e73e42fb798e455ef",
 "git_tar_bytes_reconstructed":False,"original_manifest_sha256":"77d7b178edcb84c17d276175474f75bbcfdd751d0c4e78777589795356690d50",
 "original_manifest_entries":len(expected),"matched_original_members":len(original_matches),"original_mismatches":original_mismatches,
 "original_zip_members":len(infos),"regular_file_count":len(rows),"uncompressed_regular_bytes":sum(v["bytes"] for v in rows.values()),
 "embedded_manifest":rows["SHA256SUMS.json"],"embedded_manifest_entries":len(embedded_manifest),"embedded_manifest_mismatches":embedded_mismatches,
 "extra_zip_members":sorted(set(rows)-set(expected)),"all_member_hashes_computed":True,
 "proof_or_native_execution":False,"read_only_existing_evidence":True}
 write("ARCHIVE_MEMBER_BINDINGS.json",rows);write("ORIGINAL_MANIFEST_COMPARISON.json",archive_report)
 if original_mismatches or embedded_mismatches:raise RuntimeError("Manifest comparison failed; original bytes and diagnostics preserved")
 OUT.mkdir()
 for i in infos:
  if i.is_dir():continue
  target=OUT/i.filename;target.parent.mkdir(parents=True,exist_ok=True)
  b=z.read(i)
  with target.open("xb") as f:f.write(b)
  os.chmod(target,rows[i.filename]["mode"])
  actual=target.read_bytes()
  if sha(actual)!=rows[i.filename]["sha256"] or len(actual)!=rows[i.filename]["bytes"] or stat.S_IMODE(target.stat().st_mode)!=rows[i.filename]["mode"]:raise RuntimeError("Extracted byte/mode mismatch")
ctx=json.loads((ROOT/"inputs/ORIGINAL35_CONTEXT.json").read_text())
miss=json.loads((ROOT/"inputs/MISSING24.json").read_text())
physical=[]
def bind(e):
 a=rows.get(e["path"])
 if a is None or a["bytes"]!=e["bytes"] or a["sha256"]!=e["sha256"]:raise RuntimeError("Context binding mismatch: "+e["path"])
 return dict(e,mode=a["mode"],local_path=str(OUT/e["path"]),original652_manifest_bound=e["path"] in expected)
for r in ctx["records"]:
 sources=[bind(s) for s in r["source_records"]]
 if not sources or any(s["sha256"]!=r["source_sha256"] for s in sources):raise RuntimeError("Source equivalence mismatch")
 obj=bind(r["object"]);tr=bind(r["trace"]) if r["trace"] is not None else None
 kind=r["original_acceptance_kind"]
 if kind=="ORIGINAL_BARE_OBJECT_STRICT_NATIVE_ACCEPTANCE" and (tr is not None or r["original_provider_replay_key"] is not None):raise RuntimeError("Bare null semantics changed")
 if kind=="ORIGINAL_LAKE_TRACE_LEDGER_ACCEPTANCE" and (tr is None or not r["original_provider_replay_key"]):raise RuntimeError("Missing original Lake trace/key")
 physical.append({"module":r["module"],"imports":r["imports"],"source_records":sources,"source_sha256":r["source_sha256"],"object":obj,"trace":tr,
 "original_provider_replay_key":r["original_provider_replay_key"],"original_acceptance_kind":kind,"current212_present":r["current212_present"],
 "new_acceptance":False,"new_ledger_membership":False})
by_module={r["module"]:r for r in physical}
missing_modules={r["module"] for r in miss["records"]}
if len(physical)!=35 or len(missing_modules)!=24:raise RuntimeError("Original 35/24 inventory mismatch")
for r in miss["records"]:
 if r["module"] not in by_module or by_module[r["module"]]["current212_present"]:raise RuntimeError("Missing24 membership mismatch")
 selected=by_module[r["module"]]
 for k in ("source_sha256","original_provider_replay_key","original_acceptance_kind"):
  if selected[k]!=r[k]:raise RuntimeError("Missing24 exact metadata mismatch")
 for k in ("object","trace"):
  if r[k] is None:
   if selected[k] is not None:raise RuntimeError("Missing24 null mismatch")
  else:
   for j in ("path","bytes","sha256"):
    if selected[k][j]!=r[k][j]:raise RuntimeError("Missing24 physical binding mismatch")
def counts(rs):return dict(collections.Counter(r["original_acceptance_kind"] for r in rs))
missing=[r for r in physical if r["module"] in missing_modules]
if counts(missing)!={"ORIGINAL_BARE_OBJECT_STRICT_NATIVE_ACCEPTANCE":17,"ORIGINAL_LAKE_TRACE_LEDGER_ACCEPTANCE":7}:raise RuntimeError("Missing24 seven/17 semantics mismatch")
write("PHYSICAL35_IMPORT_BINDINGS.json",{"schema":1,"status":"PASS_EXISTING_BYTES_CUSTODY_ONLY","records":physical,"counts":counts(physical),"source_or_object_mutation":False,"new_acceptance":False})
write("PHYSICAL24_IMPORT_BINDINGS.json",{"schema":1,"status":"PASS_EXISTING_BYTES_CUSTODY_ONLY","records":missing,"counts":counts(missing),"source_or_object_mutation":False,"new_acceptance":False})
summary={"status":"PASS_PHYSICAL_35_AND_MISSING_24_CUSTODY","archive":archive_report["source_archive"],"original652_matched":len(original_matches),
 "zip_regular_members":len(rows),"zip_embedded_manifest_entries":len(embedded_manifest),"git_tar_acquired":False,"git_tar_reconstructed":False,
 "original35":{"modules":len(physical),"counts":counts(physical)},"missing24":{"modules":len(missing),"counts":counts(missing)},
 "shared_current212_modules":sum(r["current212_present"] for r in physical),"extracted":str(OUT),"original_checker_sha256":"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
 "original_checker_commit":"e11f65c651edd58d68ba260015d2bfde5102cd7f","original_compiler_binary_sha256":None,"original_full_std_inventory":None,
 "original_native_stages":"Previously passed; no new execution in this custody task","original_overall_workflow":"failure at publication",
 "canonical_active_acceptance":False,"current212_ledger_membership_added":False,"proof_or_native_execution":False,"new_acceptance":False,
 "inspection_utc":datetime.datetime.now(datetime.timezone.utc).isoformat()}
write("CUSTODY_SUMMARY.json",summary);print(json.dumps(summary))
