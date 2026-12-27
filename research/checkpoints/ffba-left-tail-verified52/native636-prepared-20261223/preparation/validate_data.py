from pathlib import Path
import hashlib,json,re
R=Path("/workspace/scratch/ffba608bf883/ffba_recovery91");O=R/"native636";B=R/"native635_reconstructed/sealed_author";P=O/"provider";C=O/"controls"
rows=[]
def ck(name,condition):rows.append({"id":name,"pass":bool(condition)})
def load(p):return json.loads(Path(p).read_bytes())
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}

def run():
 core=load(C/"core652.json");oldcore=load(B/"controls/core648.json");plan=load(C/"target_plan.json");oldplan=load(B/"controls/target_plan.json")
 spec=load(P/"copy635_spec.json");oldspec=load(P/"prior_copy634_spec.json");acc=load(P/"original635_acceptance.json")
 closure=load(C/"accepted317_closure.json");selected=load(P/"selected317_pairs.json");prior=load(P/"prior_selected313_pairs.json");catalog=load(C/"provider_catalog.json")
 ck("core exact pin",pin((C/"core652.json").read_bytes())["sha256"]=="cfcfd0e8f3c373b10d6976fcb8f58046f8c5646a6da5d3e0eb1f2a492f6eb61f")
 ck("652 cardinality",core["accepted_count"]==len(core["pairs"])==652)
 ck("all old648 tuples literal",core["pairs"][:648]==oldcore["pairs"])
 ck("four-prefix status",acc["status"]=="ACCEPTED_EXACT_FOUR_ORIGINAL_PREFIX_BATCH_FAILED")
 ck("four accepted ordinals",acc["previous_accepted_count"]==648 and acc["accepted_count"]==652 and acc["accepted_ordinals"]==[649,650,651,652])
 ck("both batch flags strictly false",type(acc["whole_batch_passed"]) is bool and acc["whole_batch_passed"] is False and type(acc["whole_batch_acceptance"]) is bool and acc["whole_batch_acceptance"] is False)
 ck("four appended exact tuples",acc["new_pairs"]==core["pairs"][648:] and acc["accepted_prefix_unchanged"] is True)
 ck("root fixed base",plan["authority"]["current_native_acceptance_commit"]=="9df3bf616add0d8539184959d627095923b93bb9")
 ck("resource dictionary literal",plan["resources"]==oldplan["resources"])
 ck("acceptance policy literal",plan["acceptance"]==oldplan["acceptance"])
 ck("sole target and eight audits",len(plan["targets"])==1 and len(plan["targets"][0]["expected_audits"])==8)
 target=plan["targets"][0];source=(C/target["source_file"]).read_bytes()
 ck("repaired exact source",pin(source)["sha256"]=="4ba50cfdf25d8a2a35672e7a0879fdbaccd99d062a9f566acf899d54e2c31797" and len(source)==12688)
 printed=re.findall(r"^#print axioms (.+)$",source.decode(),re.M)
 ck("literal raw audit names",printed==re.findall(r"^#print axioms (.+)$",(O/"preparation/source_repair/history/failed_b847.lean.txt").read_text(),re.M))
 ck("qualified eight audit names",["UniformCapLeftTailDynamics.PhaseFortyThreeSevenFiveExclusion."+n for n in printed]==target["expected_audits"]==oldplan["targets"][4]["expected_audits"])
 ck("nine proof bodies",len(re.findall(r"^(?:private )?theorem\s",source.decode(),re.M))==target["theorem_body_count"]==9)
 ck("four million heartbeats",target["max_heartbeats"]=="4000000" and "set_option maxHeartbeats 4000000" in source.decode())
 ck("no holes or new axioms",not re.search(r"^\s*(?:axiom|sorry|admit)\b",source.decode(),re.M))
 imports=re.findall(r"^import[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$",source.decode(),re.M)
 ck("literal repaired imports",imports==target["direct_imports"]==oldplan["targets"][4]["direct_imports"])
 repair=load(O/"preparation/source_repair/repair_delta.json");failed=(O/"preparation/source_repair/history/failed_b847.lean.txt").read_text();f=failed
 for i,x in enumerate(repair["changes"]):
  ck("repair unique before "+str(i),f.count(x["before"])==1);f=f.replace(x["before"],x["after"],1)
 ck("full proof forward",f.encode()==source)
 for x in reversed(repair["changes"]):f=f.replace(x["after"],x["before"],1)
 ck("full proof inverse",f==failed)
 peer=load(C/"adopted_peers/target_01_repair_tail53.json")
 ck("Tail53 current source authority",peer["subject"]["sha256"]==pin(source)["sha256"] and peer["scope"]["independent_source_api_checks"]==53)
 ck("complete unchanged Cap366",pin((C/"adopted_peers/target_01_prior_cap366.json").read_bytes())["sha256"]=="2eda619b4a1b240c3eae1eb2f283cf53ec7bebd10c1e3c01b417f049e372bce6")
 by={r["module"]:(i+1,r) for i,r in enumerate(core["pairs"])};seen=set()
 def visit(m):
  if not m.startswith("P196.") or m in seen:return
  ck("accepted dependency "+m,m in by);seen.add(m)
  for child in by[m][1]["imports"]:visit(child)
 for m in imports:visit(m)
 ck("exact317 recursive closure",len(seen)==317 and seen=={r["module"] for r in closure["pairs"]}=={r["module"] for r in selected})
 ck("new target unaccepted",target["module"] not in by)
 ck("accepted614 outside closure",core["pairs"][613]["module"] not in seen)
 ck("literal prior313 plus four",seen=={r["module"] for r in prior}|{r["module"] for r in core["pairs"][648:]})
 ck("catalog exact provider rows",catalog["providers"]=={"original635":selected} and catalog["union_pairs"]==catalog["selected_pairs"]==317 and catalog["excluded_superset_modules"]==[])
 priorby={r["module"]:r for r in prior};new={r["module"]:r for r in acc["successful_targets"]};op={r["module"]:r for r in oldplan["targets"][:4]}
 last=0;emitted=set();total=0;groups={}
 for row,cl in zip(selected,closure["pairs"]):
  m=row["module"];n,authority=by[m]
  ck("ordinal order "+m,last<row["ordinal"]==cl["ordinal"]==n<=652);last=n
  ck("tuple identity "+m,all(row[k]==cl[k]==authority[k] for k in ["module","imports","source_sha256","object_sha256"]))
  ck("dependency order "+m,all(not x.startswith("P196.") or x in emitted for x in row["imports"]));emitted.add(m)
  provenance="ORIGINAL635_ACCEPTED_PREFIX_TARGET" if m in new else "ORIGINAL635_SELECTED313_INPUT";groups[provenance]=groups.get(provenance,0)+1
  ck("provenance "+m,row["provenance"]==provenance and row["original_location"]=="p196_native635_five_ten_sources_remaining/lean")
  if m in new:
   original=new[m];command=original["original_builder_result"]["steps"][0]["command"]
   ck("new accepted source metadata "+m,n==648+original["position"] and original["source_sha256"]==authority["source_sha256"] and op[m]["direct_imports"]==authority["imports"])
   ck("new accepted object metadata "+m,original["object_sha256"]==authority["object_sha256"] and command[-2]==original["object_path"] and command[-3]=="-o")
  else:ck("literal prior tuple "+m,all(row[k]==priorby[m][k] for k in ["ordinal","module","imports","source_sha256","object_sha256"]))
  for kind,ext in [("source",".lean"),("object",".olean")]:
   item=row[kind];rel=m.replace(".","/")+ext;size=(op[m]["source_bytes"] if kind=="source" else new[m]["object_bytes"]) if m in new else priorby[m][kind]["bytes"]
   ck("member suffix "+m+kind,item["relative"]==rel and item["archive_suffix"]=="p196_native635_five_ten_sources_remaining/lean/"+rel and item["original_absolute_path"]=="/home/runner/work/_temp/"+item["archive_suffix"])
   ck("member hash size "+m+kind,item["bytes"]==size and 0<size<=67108864 and item["sha256"]==authority[kind+"_sha256"])
   ck("member destination mode no observation "+m+kind,item["mode"]=="0444" and item["full_archive_member"] is None)
   total+=size
 ck("fixed proof-byte total",total==230679447==spec["selected_pair_bytes"]==plan["provider_catalog"]["selected_bytes"])
 ck("exact provenance counts",groups==spec["selected_groups"]=={"ORIGINAL635_SELECTED313_INPUT":313,"ORIGINAL635_ACCEPTED_PREFIX_TARGET":4})
 ck("body and byte totals",spec["selected_pairs"]==317 and spec["selected_source_object_members"]==634 and spec["opened_member_body_limit"]==635 and spec["selected_total_bytes"]==total+560416578==791096025)
 rt=spec["auxiliary_runtime_archive"]
 ck("historical saved runtime suffix",rt["archive_suffix"]=="p196_native635_original634_copy313/runtime/P196_Completion36_Runtime_51818078399.zip" and rt["original_absolute_path"]=="/home/runner/work/_temp/"+rt["archive_suffix"])
 ck("literal runtime body identity",all(rt[k]==oldspec["auxiliary_runtime_archive"][k] for k in ["relative","full_archive_member","bytes","sha256","mode","original_artifact_id","original_run_id","execution"]))
 ck("provider plan runtime exact",plan["providers"][0]["runtime_archive"]==rt)
 ck("transport bounds",spec["guards"]["max_archive_members"]==10000 and spec["guards"]["max_archive_expanded_bytes"]==1026860409 and spec["guards"]["max_accepted_source_or_object_member_bytes"]==67108864 and spec["guards"]["transport_disk_free_minimum_bytes"]==1885065298)
 ck("artifact exact",spec["artifact"]["id"]==17947780056 and spec["artifact"]["size_in_bytes"]==1026860409 and spec["artifact"]["sha256"]=="6d96b204c6ee535e75b9134c442fae030851c1576d235f5d27a445e189338ce7")
 ck("run head and prior plan",spec["original"]["run"]==52037595427 and spec["original"]["job"]==160898581164 and spec["original"]["head"]=="4a4d07c5fa53e70c05009dd16b7774d251cf9864" and len(oldplan["targets"])==5 and sum(len(t["expected_audits"]) for t in oldplan["targets"])==30)
 ck("historical original635 provider slot",oldplan["paths"]["provider_work_children"]["original634"]=="p196_native635_original634_copy313")
 ck("original prefix exactly four",len(acc["successful_targets"])==4 and [x["position"] for x in acc["successful_targets"]]==[1,2,3,4] and acc["failed_target"]["position"]==5 and acc["failed_target"]["module"]==target["module"])
 
error=None
try:run()
except Exception as e:error={"type":type(e).__name__,"message":str(e)};ck("validator completed without adapter error",False)
out={"schema":"p196-native636-author-static-data-validation/v1","status":"PASS" if all(r["pass"] for r in rows) and error is None else "FAIL","checks":rows,"check_count":len(rows),"error":error,"subject_imports":0,"subject_execution":0,"provider":0,"native":0,"original_acquisitions":0}
p=O/"preparation/validation/data_checks.json";p.parent.mkdir(parents=True,exist_ok=True)
p.write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps({"status":out["status"],"checks":len(rows),"failures":[r for r in rows if not r["pass"]],"error":error},indent=2))
raise SystemExit(0 if out["status"]=="PASS" else 1)
