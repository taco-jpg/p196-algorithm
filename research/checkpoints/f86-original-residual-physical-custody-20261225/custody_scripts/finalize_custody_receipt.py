from pathlib import Path
import datetime,hashlib,json,os
R=Path(__file__).resolve().parent;E=R/"extracted";D=R/"receipts"
def sha(b):return hashlib.sha256(b).hexdigest()
def record(p,relative=None):
 b=p.read_bytes();return {"path":relative or str(p),"bytes":len(b),"sha256":sha(b)}
def dump(p,x):p.write_text(json.dumps(x,indent=2,sort_keys=True)+"\n")
a=R/"P196_Original_Residual_51683456150_Artifact.zip";b=R/"library_readback"/a.name
same=True
with a.open("rb") as x,b.open("rb") as y:
 while True:
  bx=x.read(1024*1024);by=y.read(1024*1024)
  if bx!=by:same=False;break
  if not bx:break
if not same:raise RuntimeError("Library bytes differ")
saved=json.loads((R/"LIBRARY_SAVE.json").read_text())
for p in (a,b):
 if os.getxattr(p,"user.library-file-id").decode()!=saved["library_file_id"]:raise RuntimeError("Library identity mismatch")
 if os.getxattr(p,"user.library-file-version").decode()!="0":raise RuntimeError("Library version mismatch")
readback={"status":"PASS_EXACT_LIBRARY_READBACK","library_file_id":saved["library_file_id"],"file_id":saved["file_id"],"version":0,"file_name":a.name,"bytes":b.stat().st_size,"sha256":sha(b.read_bytes()),"byte_for_byte_equal":True,"local_original":str(a),"fresh_readback":str(b),"identity_xattrs_verified":True}
dump(D/"LIBRARY_READBACK.json",readback)
phys=json.loads((D/"PHYSICAL35_IMPORT_BINDINGS.json").read_text())
accept=json.loads((E/"acceptance.json").read_text())
native=json.loads((E/"native-module-results.json").read_text())
post=json.loads((E/"poststate-official_checker.json").read_text())
res="P196.Actual196NongrowthAdjacency.OuterElevenActual196Residual"
rows=[]
for x in phys["records"]:
 mod=x["module"];kind=x["original_acceptance_kind"]
 if kind=="ORIGINAL_LAKE_TRACE_LEDGER_ACCEPTANCE":
  if accept["reused_import_keys"][mod]!=x["original_provider_replay_key"]:raise RuntimeError("Original provider key mismatch")
  if post["dependencies"][mod]["key"]!=x["original_provider_replay_key"]:raise RuntimeError("Poststate original provider key mismatch")
  if post["dependencies"][mod]["source_sha256"]!=x["source_sha256"]:raise RuntimeError("Poststate source mismatch")
  origin="Original acceptance reused_import_keys plus poststate; not a synthesized current ledger"
 else:
  if x["trace"] is not None or x["original_provider_replay_key"] is not None:raise RuntimeError("Bare null semantics")
  if mod==res:
   nr=native[mod]
   if nr["object_sha256"]!=x["object"]["sha256"] or nr["source_sha256"]!=x["source_sha256"]:raise RuntimeError("Original residual target mismatch")
   origin="Original residual strict native target result, exact source/object; trace and replay key remain null"
  else:
   if accept["reused_bare_objects"][mod]!=x["object"]["sha256"]:raise RuntimeError("Original bare object mismatch")
   if post["dependencies"][mod]["object_sha256"]!=x["object"]["sha256"]:raise RuntimeError("Original bare poststate mismatch")
   if post["dependencies"][mod]["source_sha256"]!=x["source_sha256"]:raise RuntimeError("Original bare source mismatch")
   origin="Original acceptance reused_bare_objects plus poststate; trace and replay key remain null"
 rows.append({"module":mod,"origin":origin,"key":x["original_provider_replay_key"],"trace":x["trace"],"source_sha256":x["source_sha256"],"object_sha256":x["object"]["sha256"]})
stages=[]
for n in ("native-build-OuterElevenActual196Residual","native-replay-OuterElevenActual196Residual","native-audit-ImportedAudit.lean"):
 j=json.loads((E/(n+".json")).read_text());lg=E/(n+".log")
 if j["returncode"]!=0 or j["timeout"] or sha(lg.read_bytes())!=j["log_sha256"]:raise RuntimeError("Original native receipt mismatch")
 stages.append({"stage":n,"receipt":record(E/(n+".json"),n+".json"),"log":record(lg,n+".log"),"returncode":j["returncode"],"timeout":j["timeout"],"elapsed_seconds":j["elapsed_seconds"],"new_execution":False})
ledger=record(E/"original-kernel-replay-ok.json","original-kernel-replay-ok.json")
if ledger["sha256"]!=accept["original_ledger_sha256"]:raise RuntimeError("Original ledger authority mismatch")
observed={"status":"PASS_ORIGINAL_ACCEPTANCE_TO_PHYSICAL_BYTES_BINDING","records":rows,"original_stages":stages,"original_ledger":ledger,"original_ledger_changed":False,"new_ledger_created":False,"canonical_active_acceptance":accept["canonical_active_acceptance"],"new_acceptance":False}
dump(D/"ORIGINAL_ACCEPTANCE_BINDINGS.json",observed)
inspected=["official-checker-identity.json","native-lean-version.log","native-lean-location.log","native-lean-sysroot.log","preflight.json","offline-verification.json","native-module-results.json","acceptance.json","poststate-official_checker.json"]+[x["receipt"]["path"] for x in stages]
check=json.loads((E/"official-checker-identity.json").read_text())
runtime={"status":"ORIGINAL_EXPLICIT_RUNTIME_FIELDS_ONLY","inspected_records":[record(E/n,n) for n in inspected],"lean_version_log":(E/"native-lean-version.log").read_text().strip(),"lean_binary_path":(E/"native-lean-location.log").read_text().strip(),"lean_sysroot":(E/"native-lean-sysroot.log").read_text().strip(),"declared_toolchain":check["toolchain"],"checker_binary_sha256":check["executable_sha256"],"checker_commit":check["source_commit"],"checker_tracked_tree_clean":check["tracked_tree_clean"],"original_compiler_binary_sha256":None,"original_full_std_inventory":None,"unknown_reason":"The inspected original records bind the declared release, version output, executable path, and checker binary; no original compiler byte hash or full Std file inventory is established.","current_runtime_binary_equality_inferred":False,"runtime_executed":False}
dump(D/"ORIGINAL_RUNTIME_EVIDENCE.json",runtime)
scope=json.loads((D/"CUSTODY_SUMMARY.json").read_text())
scope["library_readback"]=readback
scope["original_runtime_evidence"]=runtime
scope["mode_authority"]="Original Actions ZIP member attributes; all extracted files match those modes. The unavailable Git tar's mode inventory is not asserted."
scope["source_only010_unchanged"]={"commit":"13862b0e0da6256bf369e2f4a14aab38df822728","readback_commit":"ea4a85c264586513d84885c5614f701253ac1bdc","independent_source_review":"561533d028424b09a1dea6c879ce619a19d5dae7"}
dump(D/"CUSTODY_SUMMARY.json",scope)
all_receipts={p.name:json.loads(p.read_text()) for p in sorted(D.glob("*.json"))}
complete={"schema":"p196-original-residual-custody-v1","status":"PASS_EXISTING_ORIGINAL_MEMBER_CUSTODY_NOT_NEW_ACCEPTANCE","original_archive_library":saved,"receipts":all_receipts,"scope":"Read-only recovery of the existing original archive and exact sources/objects/receipts; no theorem, native run, ledger synthesis, or future-host approval.","recorded_utc":datetime.datetime.now(datetime.timezone.utc).isoformat()}
p=R/"P196_Original_Residual_51683456150_Custody.json";dump(p,complete)
print(json.dumps({"readback":readback,"receipt":record(p),"acceptance_rows":len(rows),"original_stages":stages,"runtime_unknowns":["original_compiler_binary_sha256","original_full_std_inventory"]}))
