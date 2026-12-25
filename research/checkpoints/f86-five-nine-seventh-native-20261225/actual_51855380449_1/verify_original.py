from pathlib import Path, PurePosixPath
import io,json,hashlib,zipfile,stat
BASE=Path("/workspace/scratch/f86b97150128/root_five_nine37_original_51855380449")
BASE.mkdir(exist_ok=True)
archive=BASE.parent/"P196_FiveNine37_Failed_Original_51855380449.zip"
checks=[]
def need(p,m):
 checks.append({"check":m,"passed":bool(p)})
 if not p: raise AssertionError(m)
def sha(b):return hashlib.sha256(b).hexdigest()
outer=archive.read_bytes()
need(len(outer)==15238619 and sha(outer)=="c3c9bb669dc82d23230d3ea717a478779e6b26ad720804acbead4735b8bd1450","outer original identity")
with zipfile.ZipFile(io.BytesIO(outer)) as oz:
 need(oz.testzip() is None,"outer CRC")
 need(oz.namelist()==["r64-five-nine-seventh-native-evidence.zip"],"exact outer member")
 inner=oz.read(oz.namelist()[0])
need(len(inner)==15460480 and sha(inner)=="b1a9cdc4c70b4c64c89398e6e684279e4ac52e0c5058b1355d0399760b503756","inner identity")
with zipfile.ZipFile(io.BytesIO(inner)) as z:
 need(z.testzip() is None,"inner CRC")
 names=z.namelist()
 need(len(names)==len(set(names)),"unique inner paths")
 mp="r64-five-nine-seventh-native-export-manifest.json"
 m=json.loads(z.read(mp))
 need(set(names)==set(m["members"])|{mp},"exact current manifest coverage")
 need(m["job_status"]=="failure" and m["omitted_regular_files"]==[],"failed export complete")
 for name,row in m["members"].items():
  b=z.read(name);need(len(b)==row["bytes"] and sha(b)==row["sha256"],"manifest bytes "+name)
 for name in names:
  pp=PurePosixPath(name);need(not pp.is_absolute() and ".." not in pp.parts,"safe path "+name)
  info=z.getinfo(name);need(not stat.S_ISLNK(info.external_attr>>16),"regular export "+name)
  dst=BASE/"original"/name;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(z.read(info))
 root="r64-five-nine-seventh-native/"
 r=json.loads(z.read(root+"evidence/run.json"))
 need(r["status"]=="failed" and r["source_commit"]=="f5f932c6e0b0e24d98c053846f01dc732c3ea78e","exact failed original receipt")
 need(r["pins_sha256"]=="f9c19d082a38b5fe1f35e12690e85f464e8a5619277e95419c0536e6b3320f12","exact activation pins")
 need(r["accepted_import_count"]==37 and r["original35_count"]==35 and r["original36_count"]==36,"exact restored counts")
 for k in ["old_source_compilations","old_replays","canonical_key_updates","old_middle_source_compilations","old_middle_replays","old_five_nine_source_compilations","old_five_nine_replays","version_probes"]:
  need(r[k]==0,k+" zero")
 need(r["canonical_activation"] is False,"no canonical activation")
 need(r["original_compiler_binary_sha256"] is None and r["original_full_std_inventory"] is None and r["original_unknown_runtime_fields_preserved"] is True,"historical unknowns preserved")
 need(r["native_processes_started"]==r["native_launch_attempts"]==1,"one compile process only")
 need(len(r["stages"])==1,"exactly one stage")
 s=r["stages"][0]
 need(s["stage"]=="compile" and s["status"]=="failed" and s["returncode"]==1,"compile rejected")
 log=z.read(root+"evidence/"+s["log"])
 need(sha(log)==s["log_sha256"]=="d7ea611448c3aa47e207dcf3de51355ef6135904d77dabf2747ea2c431a63b40","original failed compile log")
 need(log.count(b":101:12: error: omega could not prove the goal:")==11,"eleven scalar omega failures")
 need(b"sorryAx" in log,"Lean error recovery explicitly rejected")
 need(not any(n.startswith(root+"objects/") for n in names),"no new accepted object exported")
 p=s["postcheck"]
 need(p["status"]=="passed" and p["failures"]==[] and p["mode_failures"]==[],"all postchecks passed")
 for key,count in [("restored_objects",37),("original35_objects",35),("original36_objects",36)]:
  need(p[key]["status"]=="passed" and p[key]["count"]==count,"object preservation "+key)
 rt=p["runtime"];need(rt["status"]=="passed" and rt["actual_entries"]==5151 and all(rt[k]==[] for k in ["missing","extra","changed"]),"runtime5151 preserved")
 need(rt["expected_records_sha256"]==rt["actual_records_sha256"]=="8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229","runtime records exact")
 for name,expected in [
  ("lean/P196/Actual196NongrowthAdjacency/OuterElevenFiveNineSeventhSupport.lean","32080e7f5ea6475cfce37b942f0bb341874d45a53d5d0982a91e8de205151077"),
  ("lean/Audits/OuterElevenFiveNineSeventhSupport.lean","83040f531a997512de1d63a0d102e748a81199361f82cb7744d3405fbecb803c")]:
  need(sha(z.read(root+name))==expected,"frozen source "+name)
 summary={"status":"PASS_FAILED_ORIGINAL_CUSTODY_AND_REJECTION","checks":len(checks),"outer":{"bytes":len(outer),"sha256":sha(outer)},"inner":{"bytes":len(inner),"sha256":sha(inner)},"manifest_members":len(m["members"]),"inner_members":len(names),"source_commit":r["source_commit"],"native_status":"failed","accepted_new_objects":0,"compile_seconds":s["seconds"],"diagnosis":"11 omega failures at scalar_future_support line101; error-recovery sorryAx rejected; no replay or audit ran.","checks_detail":checks}
 (BASE/"ROOT_CHECKS.json").write_text(json.dumps(summary,indent=2)+"\n")
 print(json.dumps({k:v for k,v in summary.items() if k!="checks_detail"}))
 print(json.dumps({"snapshot_type":type(r["accepted_import_snapshot"]).__name__,"snapshot_keys":list(r["accepted_import_snapshot"])[:6],"failure_postcheck":r["failure_postcheck"],"failure_modes":r["failure_import_modes"]}))
