#!/usr/bin/env python3
"""Independent intake of the genuine first LengthTransport4 failure. Metadata only."""
import sys
def guard(e,a):
 if e.startswith(("subprocess.","socket.","os.exec","os.spawn")) or e in {"os.system","os.fork","os.posix_spawn"}:raise RuntimeError("METADATA_ONLY:"+e)
sys.addaudithook(guard)
from pathlib import Path,PurePosixPath
import hashlib,json,re,zipfile
R=Path("/workspace/scratch/075963184f49/manager88-k1-window-retention/length4_run_51688138269");E=R/"extracted";MOD="P196.K1WindowRetention.LengthTransport"
C=[];I={}
def h(b):return hashlib.sha256(b).hexdigest()
def ck(n,v):
 C.append({"check":n,"pass":bool(v)})
 if not v:raise AssertionError(n)
def raw(n):
 b=(E/n).read_bytes();I[n]={"bytes":len(b),"sha256":h(b)};return b
def doc(n):return json.loads(raw(n))
out={"status":"NOT_REVIEWED","reviewer":"/root/loaded11_gate_prepare","native_processes_by_reviewer":0,"network_calls":0,"remote_mutations":0,"new_mathematical_acceptance":False}
try:
 archive=(R/"original_artifact.zip").read_bytes()
 ck("exact original ZIP",len(archive)==18823554 and h(archive)=="38f4cdf4a36b94c9f062a437fb963111f6a713ebfbbee078bb168251b71bfb1a")
 inv=[]
 with zipfile.ZipFile(R/"original_artifact.zip") as z:
  ns=z.namelist();ck("115 unique members",len(ns)==len(set(ns))==115)
  ck("safe member paths",all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts and "\\" not in n for n in ns))
  ck("exact extracted inventory",sorted(ns)==sorted(str(p.relative_to(E)) for p in E.rglob("*") if p.is_file()))
  for n in ns:
   b=z.read(n);ck("full CRC and byte equality "+n,b==(E/n).read_bytes());inv.append({"path":n,"bytes":len(b),"sha256":h(b)})
 result=doc("result.json");receipt=doc("01-compile.json");before=doc("before-bindings.json");after=doc("after-bindings.json");workflow=doc("workflow-outcomes.json")
 log=raw("logs/01-compile.log").decode();source=raw("sources/P196/K1WindowRetention/LengthTransport.lean.txt")
 ck("actual strict receipt pin",I["01-compile.json"]["sha256"]=="d9e2ad3ec023bab40603cf1086c31a73575c05f587bbe79087f4e0c0902289b2")
 ck("actual full diagnostic pin",I["logs/01-compile.log"]["sha256"]=="cfdc34e3d2fccea14f8dc60f4af9d0e161c2ebf62f00edb15fe84da53b7235ab")
 ck("original unmodified producer",len(source)==11855 and h(source)=="eaa69dfbbdfe9085bf2e6defbca82900ca777cb6305f31d9fdd5fe48cde144fa")
 ck("source packet and compiled source identical",raw("packet-source/LengthTransport.lean.txt")==source)
 ck("original audit unchanged",h(raw("packet-source/LengthTransportImportedAudit.lean.txt"))=="3630d54c2187988141bc4d2cccf7394ae20ae2f288f854d7dd384ef0f85e88a2")
 ck("executed audit unchanged",h(raw("ImportedAudit.lean.txt"))=="4e395c0a63cf7376210a2451d2cce16356c7e2edf3e5b752ebd7fe6a4d21de31")
 ck("exact source carrier and allocation",result["carrier_commit"]=="ba6b9eaffefaf09db30f087f1bfc8e9321a3922d" and result["allocation"]=="github-actions:51688138269:1")
 ck("one failed compile only",result["status"]=="FAILED_OR_INCOMPLETE" and result["native_processes_started"]==result["stages"]==1 and result["stage_receipts"]==[receipt] and result["failure"]=="RuntimeError: Actual native stage failed: 01-compile")
 ck("no target acceptance",result["target_object_sha256"] is None and result["imported_axioms"] is None and not (E/"length4-acceptance.json").exists() and not (E/"axiom-audit.json").exists())
 ck("no replay or imported-audit receipt/log",sorted(p.name for p in E.glob("[0-9][0-9]-*.json"))==["01-compile.json"] and sorted(p.name for p in (E/"logs").iterdir())==["01-compile.log"])
 ck("no target object anywhere in original artifact",not any(n.endswith("/LengthTransport.olean") for n in ns))
 ck("failed compiler exit without timeout",receipt["status"]=="FAILED_OR_INCOMPLETE" and receipt["kind"]=="compile" and receipt["module"]==MOD and receipt["exit_code"]==1 and receipt["timed_out"] is False and receipt["error_class"] is None and abs(receipt["seconds"]-0.768152795)<1e-8 and "produced_object_sha256" not in receipt)
 flags=["-j1","-s65536","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]
 ck("exact strict compilation argv",receipt["command"]==["/home/runner/work/_temp/p196-r88-length4-51688138269/tools/runtime/toolchain/bin/lean",*flags,"-o","P196/K1WindowRetention/LengthTransport.olean","P196/K1WindowRetention/LengthTransport.lean"])
 ck("strict actual resources",receipt["policy"]=={"allowed_axioms":["propext","Classical.choice","Quot.sound"],"memory_bytes":2147483648,"stage_wall_seconds":30,"threads":1} and len(receipt["cpu_affinity"])==1)
 ck("before/after bindings identical",before==after and raw("before-bindings.json")==raw("after-bindings.json"))
 expected=json.loads((R.parent/"LENGTH4_INDEPENDENT_EXPECTED_INPUTS.json").read_bytes())["pairs"]
 sources={x["module"]:x["source"]["sha256"] for x in expected};objects={x["module"]:x["object"]["sha256"] for x in expected};sources[MOD]=h(source)
 ck("exact eight source/seven object state",before["sources"]==sources and before["objects"]==objects and result["source_hashes"]==sources and result["object_hashes"]==objects and receipt["source_hashes"]==sources and receipt["prior_objects"]==objects)
 for x in expected:
  for kind in ["source","object"]:
   b=raw(x[kind]["archive_member"]);ck("accepted input unchanged "+x["module"]+" "+kind,h(b)==x[kind]["sha256"] and len(b)==x[kind]["bytes"])
 ck("zero old native work",result["dependency_compilations"]==result["dependency_replays"]==0)
 ck("workflow correctly records failure",workflow["controls"]=="success" and workflow["gate"]=="failure" and workflow["carrier_commit"]==result["carrier_commit"])
 locs=re.findall(r"(?m)^P196/K1WindowRetention/LengthTransport\.lean:(\d+):(\d+): error: unsolved goals",log)
 ck("exact three private-helper residual locations",locs==[("152","67"),("207","60"),("195","61")])
 ck("partial-function nextMask residual preserved","else some (nextMask { base := b, width := K, length := u" in log and "else some (nextMask { base := b, width := K, length := v" in log)
 ck("same-base projection residuals preserved","fullMask (programAtLength L A N).base" in log and "fullMask (programAtLength L A M).base" in log and "evenMask (programAtLength L A N).base" in log and "evenMask (programAtLength L A M).base" in log)
 reports={n:[a.strip() for a in aa.split(",") if a.strip()] for n,aa in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log)}
 ck("sorryAx remains failed-elaboration diagnostics only",len(reports)==4 and all("sorryAx" in reports[n] for n in result["endpoints"][2:]) and all("sorryAx" not in reports[n] for n in result["endpoints"][:2]))
 runtime=doc("runtime-bindings.json");old_runtime=json.loads((R.parent/"loaded11_run_51680732175/extracted/runtime-bindings.json").read_bytes())
 ck("same pinned runtime selected records",runtime["selected"]==old_runtime["selected"] and len(runtime["selected"])==1504)
 ck("original problem status remains undecided",result["original_decimal_196_status"]=="UNDECIDED" and result["canonical_integration"] is False)
 out.update({"status":"PASS_FAILURE_INTAKE_NO_LENGTH4_ACCEPTANCE","source_commit":result["carrier_commit"],"run_id":51688138269,"root_supplied_job_id":159779689120,"root_supplied_artifact_id":17810360874,"archive":{"bytes":len(archive),"sha256":h(archive),"members":115},"actual_stage_count":1,"compiler_exit_code":1,"target_objects":0,"replays":0,"imported_audits":0,"source_sha256":h(source),"original_inputs_unchanged":7,"diagnostic_locations":locs,"raw_compile_log":log,"source_diagnostic_axioms_unaccepted":reports,"interpretation":"The entire LengthTransport target remains unaccepted. sorryAx occurs only in the failed elaboration's diagnostic dependency reports; no object, official replay, imported audit, or new accepted theorem exists.","repair_scope":"Private helper proof bodies only: extensional equality for partially applied nextMask; definitional equality of SAME loaded-program base projections. Public contracts, assumptions, definitions, and both audits must remain unchanged.","original_zip_inventory":inv,"original_decimal196_status":"UNDECIDED","canonical_integration":False})
except Exception as e:out["failure"]=type(e).__name__+": "+str(e)
finally:
 out["checks"]=C;out["check_count"]=len(C);out["input_files"]=I;out["executable_sha256"]=h(Path(__file__).read_bytes());p=R/"INDEPENDENT_FAILURE_REVIEW.json";p.write_text(json.dumps(out,indent=2,ensure_ascii=False,sort_keys=True)+"\n");b=p.read_bytes();print(json.dumps({"status":out["status"],"checks":len(C),"failure":out.get("failure"),"path":str(p),"bytes":len(b),"sha256":h(b),"executable_sha256":out["executable_sha256"]}))
if out["status"]!="PASS_FAILURE_INTAKE_NO_LENGTH4_ACCEPTANCE":sys.exit(1)

