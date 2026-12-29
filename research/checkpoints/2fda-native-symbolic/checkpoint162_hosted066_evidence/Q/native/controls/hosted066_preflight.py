#!/usr/bin/env python3
"""Validate the immutable first-run lease and stage every original loader input."""
from pathlib import Path
import ast,hashlib,json,os,shutil,subprocess,traceback
ROOT=Path(os.environ["P196_PACKET"])
BASE=Path(os.environ["RUNNER_TEMP"])/"p196-2fda-native162"
OUT=BASE/"evidence"
REPO="taco-jpg/p196-algorithm"
BRANCH="refs/heads/research/2fda-checkpoint162-native"
def pin(raw):
 return {"blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),"sha256":hashlib.sha256(raw).hexdigest(),"bytes":len(raw)}
def exact(raw,want):
 assert pin(raw)=={k:want[k] for k in ("blob","sha256","bytes")},("identity",want,pin(raw))
 return raw
def save(path,value):
 path.parent.mkdir(parents=True,exist_ok=True)
 temp=path.with_name(path.name+".tmp")
 temp.write_text(json.dumps(value,indent=2)+"\n")
 temp.replace(path)
def main():
 state={"schema":"p196.hosted066.offline-wire-first-run-preflight.v1","status":"RUNNING","native_invocations":0,"provider_compilations":0,"provider_replays":0,"wire_api_downloads":0}
 OUT.mkdir(parents=True,exist_ok=True)
 report=OUT/"preflight.json"
 assert not report.exists()
 save(report,state)
 try:
  controls=json.loads((ROOT/"controls.json").read_bytes())
  for name,want in controls["files"].items():
   path=ROOT/name
   assert path.is_file() and not path.is_symlink()
   raw=exact(path.read_bytes(),want)
   if name.endswith(".py"):ast.parse(raw.decode("utf-8"),filename=name)
  launch=json.loads((ROOT/"launch.json").read_bytes())
  assert launch["enabled"] is True and launch["attempt"]=="066"
  assert launch["controls"]==pin((ROOT/"controls.json").read_bytes())
  exact(Path(".github/workflows/2fda-checkpoint162-hosted066.yml").read_bytes(),launch["workflow"])
  assert os.environ["GITHUB_REPOSITORY"]==REPO
  assert os.environ["GITHUB_EVENT_NAME"]=="push" and os.environ["GITHUB_REF"]==BRANCH
  assert int(os.environ["GITHUB_RUN_ATTEMPT"])==1,"REPEATED_RUN_ATTEMPT"
  event=json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
  assert event["ref"]==BRANCH and event["after"]==os.environ["GITHUB_SHA"]
  assert event["before"]==launch["prepared_commit"]
  assert not event.get("forced") and not event.get("deleted") and not event.get("created")
  env=dict(os.environ,GIT_NO_LAZY_FETCH="1")
  commit=subprocess.run(["git","cat-file","-p",os.environ["GITHUB_SHA"]],env=env,check=True,text=True,capture_output=True).stdout
  header=commit.split("\n\n",1)[0].splitlines()
  assert [s[7:] for s in header if s.startswith("parent ")]==[launch["prepared_commit"]]
  cfg=json.loads((ROOT/"native162-inputs.json").read_bytes())
  slice_name=os.environ["P196_SLICE"]
  selected=json.loads(os.environ["P196_SELECTED_KEYS"])
  assert launch["slices"]==controls["slices"]
  assert launch["slices"][slice_name]==selected
  flattened=[key for keys in launch["slices"].values() for key in keys]
  assert cfg["targets"]
  assert len(flattened)==len(set(flattened))==len(cfg["targets"])
  assert set(flattened)=={row["key"] for row in cfg["targets"]}
  new_modules={row["module"]:row["key"] for row in cfg["targets"]}
  already=set()
  for key in selected:
   row=next(row for row in cfg["targets"] if row["key"]==key)
   assert all(m not in new_modules or new_modules[m] in already for m in row["imports"])
   already.add(key)
  state.update(slice=slice_name,selected_keys=selected)
  assert launch["source_invocations_before_activation"]=={t["source"]["blob"]:0 for t in cfg["targets"]}
  original=json.loads((ROOT/"original-selected-parents066.json").read_bytes())
  inventory=json.loads((ROOT/"wire-inventory.json").read_bytes())
  manifest=json.loads((ROOT/"wire-manifest.json").read_bytes())
  ledger_name=controls.get("accepted_ledger_filename","acceptance-through059.json")
  assert Path(ledger_name).name==ledger_name and ledger_name in controls["files"]
  ledger=json.loads((ROOT/ledger_name).read_bytes())
  assert cfg["provenance"]["source_configuration"]==pin((ROOT/"original-selected-parents066.json").read_bytes())
  assert cfg["provenance"]["accepted_ledger"]==pin((ROOT/ledger_name).read_bytes())
  assert cfg["provenance"]["minimal_loader_inventory"]==pin((ROOT/"wire-inventory.json").read_bytes())
  assert cfg["parents"]==[original["parents"][r["configuration_row"]] for r in inventory["providers"]]
  accepted_sources={r["source"]["blob"] for r in ledger["accepted"]}
  assert all(t["source"]["blob"] not in accepted_sources for t in cfg["targets"])
  assert all(t["prior_source_invocation_count"]==0 for t in cfg["targets"])
  assert all(t["source"]["blob"]!="ba1a44a5f209022ffc635810edec92f9b6623095" for t in cfg["targets"])
  assert len({t["key"] for t in cfg["targets"]})==len(cfg["targets"])
  assert len({t["module"] for t in cfg["targets"]})==len(cfg["targets"])
  assert len(inventory["targets"])==len(cfg["targets"])
  for target,reference in zip(cfg["targets"],inventory["targets"]):
   for key in ("module","source","imports","namespace"):assert target[key]==reference[key]
   assert target["endpoints"]==reference["ordered_public_endpoints"]
  available={"Std","Lean"}
  for row in cfg["parents"]:
   assert row["module"] not in available
   assert all(m in available or m.startswith("Init.") for m in row["imports"])
   available.add(row["module"])
  for row in cfg["targets"]:
   assert row["module"] not in available
   assert all(m in available or m.startswith("Init.") for m in row["imports"])
   available.add(row["module"])
  calls=[]
  def add(p):
   p={k:p[k] for k in ("blob","sha256","bytes")}
   assert len(p["blob"])==40 and len(p["sha256"])==64 and isinstance(p["bytes"],int)
   calls.append(p)
  def locator(loc,expected):
   kind=loc["kind"]
   if kind=="public_git_utf8_source_blob":
    assert loc["pin"]==expected
    add(expected)
   elif kind=="literal_utf8":exact(loc["text"].encode(),expected)
   elif kind=="existing_archive_descriptor":
    raw=exact(loc["complete_descriptor_text"].encode(),loc["descriptor_pin"])
    for p in json.loads(raw)["compressed_transport"]["parts"]:
     add({"blob":p.get("blob",p.get("git_blob_sha1_computed")),"sha256":p["sha256"],"bytes":p["bytes"]})
   elif kind=="existing_exporter04_record_segments":
    for p in loc["complete_record_locator"]["segments"]:add(p["part"])
   elif kind=="existing_original_encoded_record":
    if isinstance(loc["packet"],dict):add(loc["packet"])
    else:
     for p in loc["resolved_packet"]["literal_parts"]:add(p["pin"])
   elif kind in ("existing_gzip_base64_literal_parts","existing_raw_base64_literal_parts"):
    for p in loc["literal_parts"]:add(p["pin"])
   elif kind=="existing_native_zlib_json_packet":add(loc["packet"])
   else:raise AssertionError(("unsupported original loader locator",kind))
  for row in cfg["parents"]:
   for kind in ("source","object"):locator(row["locators"][kind],row[kind])
  for row in cfg["targets"]:add(row["source"])
  distinct={}
  for p in calls:
   if p["blob"] in distinct:assert distinct[p["blob"]]==p
   else:distinct[p["blob"]]=p
  assert list(distinct.values())==manifest["entries"]
  assert len(distinct)==manifest["count"] and manifest["count"]>0
  assert sum(p["bytes"] for p in distinct.values())==manifest["bytes"]
  assert not ({r["object"]["blob"] for r in cfg["parents"]}&set(distinct))
  cache=BASE/"wire"
  assert not cache.exists()
  cache.mkdir()
  for p in distinct.values():
   src=ROOT/"wire"/p["blob"]
   assert src.is_file() and not src.is_symlink()
   raw=exact(src.read_bytes(),p)
   destination=cache/p["blob"]
   with destination.open("xb") as stream:stream.write(raw)
   destination.chmod(0o444)
  for extra in controls.get("already_public_extra_utf8_pins",[]):
   assert set(extra)>={"blob","sha256","bytes"}
   assert len(extra["blob"])==40 and len(extra["sha256"])==64
   assert all(c in "0123456789abcdef" for c in extra["blob"]+extra["sha256"])
   assert isinstance(extra["bytes"],int) and not isinstance(extra["bytes"],bool) and extra["bytes"]>=0
  saved=OUT/"controls"
  saved.mkdir()
  for name in list(controls["files"])+["controls.json","launch.json"]:
   shutil.copyfile(ROOT/name,saved/name)
  shutil.copyfile(".github/workflows/2fda-checkpoint162-hosted066.yml",saved/"workflow.yml.txt")
  state.update(status="PASSED",run_id=int(os.environ["GITHUB_RUN_ID"]),run_attempt=1,commit=os.environ["GITHUB_SHA"],
   first_run_guard="Unique nonforced preparation-to-activation push; immutable source history; run_attempt must equal one; no dispatch or schedule trigger",
   source_lease=launch["native_lease"],controls=pin((ROOT/"controls.json").read_bytes()),
   configuration=pin((ROOT/"native162-inputs.json").read_bytes()),wire_manifest=pin((ROOT/"wire-manifest.json").read_bytes()),
   provider_pairs=len(cfg["parents"]),target_modules=len(cfg["targets"]),wire_files=len(distinct),
   wire_bytes=sum(p["bytes"] for p in distinct.values()),get_blob_argument_occurrences=len(calls),accepted_source_repetitions=0)
 except BaseException as error:
  state.update(status="FAILED",error={"type":type(error).__name__,"message":str(error),"traceback":traceback.format_exc()})
  raise
 finally:
  save(report,state)
  print(json.dumps({k:state.get(k) for k in ("status","provider_pairs","target_modules","wire_files","error")}),flush=True)
if __name__=="__main__":main()
