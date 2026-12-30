import collections, hashlib, json, pathlib, shutil, stat, subprocess, sys, tarfile, zipfile
ROOT=pathlib.Path(sys.argv[1]).resolve()
OUT=ROOT/"authenticated"
OUT.mkdir(exist_ok=False)
B=json.loads((ROOT/"BINDING.json").read_bytes())
FILES={}
def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def pin(data):
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}

def encoded(value):
    return (json.dumps(value,indent=2,sort_keys=True)+"\n").encode()

def safe(name):
    need(isinstance(name,str) and name and "\\" not in name and "\x00" not in name,
         "invalid archive path")
    path=pathlib.PurePosixPath(name)
    need(not path.is_absolute() and ".." not in path.parts and str(path)==name,
         "unsafe archive path")
    return path

def retain(name,data):
    relative=safe(name)
    need(name not in FILES,"duplicate retention path")
    path=OUT.joinpath(*relative.parts)
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)
    FILES[name]=pin(data)
    return FILES[name]


def git_blob(expected):
    assert expected==B["original_foundation_objects"]
    data=(ROOT/"BASELINE_OBJECTS.json").read_bytes()
    need(pin(data)==expected,"baseline object identity differs")
    return data
def zip_inventory(path):
    result={};folded=set();total=0
    with zipfile.ZipFile(path) as archive:
        entries=archive.infolist()
        need(len(entries)<=4096,"too many ZIP members")
        for entry in entries:
            name=entry.filename
            if entry.is_dir():
                safe(name.rstrip("/"))
                continue
            safe(name)
            need(name.casefold() not in folded,"duplicate ZIP member")
            folded.add(name.casefold())
            kind=stat.S_IFMT(entry.external_attr>>16)
            need(kind in (0,stat.S_IFREG),"nonregular ZIP member")
            need(not entry.flag_bits&1 and entry.file_size<=128*(1<<20),
                 "encrypted or oversized ZIP member")
            total+=entry.file_size
            need(total<=1<<30,"ZIP expansion exceeds bound")
            with archive.open(entry) as stream:
                h=hashlib.sha256();count=0
                for block in iter(lambda:stream.read(1<<20),b""):
                    h.update(block);count+=len(block)
            need(count==entry.file_size,"ZIP member length differs")
            result[name]={"bytes":count,"sha256":h.hexdigest()}
        need(archive.testzip() is None,"ZIP CRC failed")
    return result,len(entries)


def inspect_partial(path,inventory,cfg):
    with zipfile.ZipFile(path) as archive:
        read=archive.read
        identity=json.loads(read("artifact-source.json"))
        need(identity["status"]=="UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS"
             and identity["source_commit"]==B["source_commit"]
             and identity["inputs_sha256"]==B["inputs"]["sha256"],
             "original partial identity differs")
        env=identity["environment"]
        need(env["GITHUB_RUN_ID"]==str(B["original_run_id"])
             and env["GITHUB_RUN_ATTEMPT"]==str(B["original_run_attempt"])
             and identity["acceptance_inferred"] is False
             and identity["ledger_modified"] is False,"original environment/label differs")
        need(identity["current_import_closure_sha256"]==cfg["preservation_import_closure_sha256"],
             "original151 source closure differs")
        needed=set(identity["preserved_files"])|{"artifact-source.json","lake.tar.zst"}
        need(set(inventory)==needed,"partial ZIP member set differs from its original manifest")
        for name,p in identity["preserved_files"].items():
            need(inventory[name]==p,"preserved ZIP member hash differs: "+name)
        need(inventory["lake.tar.zst"]=={"bytes":identity["archive_bytes"],
             "sha256":identity["archive_sha256"]},"inner archive pin differs")
        for module,fingerprint in cfg["preservation_import_closure_sha256"].items():
            name="sources/lean/"+module.replace(".","/")+".lean"
            need(inventory[name]["sha256"]==fingerprint,"original source bytes differ")
        need(pin(read("evidence/INPUTS.json"))=={k:B["inputs"][k] for k in ("bytes","sha256","git_blob")},
             "original configuration bytes differ")
        retain("raw/artifact-source.json",read("artifact-source.json"))
        retain("raw/cache-files.json",read("cache-files.json"))
        for name in sorted(identity["preserved_files"]):
            if name.startswith("evidence/") and not name.endswith(".lean"):
                retain("raw/"+name,read(name))
        toolchain=read("evidence/lean-toolchain").decode().strip()
        cache=json.loads(read("cache-files.json"))
        need(cache["status"]=="UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS"
             and cache["ledger"]==".lake/kernel-replay-ok.json","original ledger/partial label differs")
        compressed=ROOT/"original-lake.tar.zst"
        with compressed.open("xb") as target,archive.open("lake.tar.zst") as stream:
            shutil.copyfileobj(stream,target,1<<20)
    expected=cache["files"];seen={};ledger_raw=None
    object_states={};trace_bytes={}
    need(len(expected)<=5000 and sum(p["bytes"] for p in expected.values())<=1<<30,
         "inner archive exceeds bounded retained scope")
    process=subprocess.Popen(["zstd","-q","-d","-c",str(compressed)],stdout=subprocess.PIPE)
    try:
        with tarfile.open(fileobj=process.stdout,mode="r|") as tar:
            for member in tar:
                safe(member.name)
                need(member.isfile() and member.name in expected and member.name not in seen,
                     "unexpected inner archive member")
                need(member.size==expected[member.name]["bytes"],"inner member length differs")
                stream=tar.extractfile(member)
                need(stream is not None,"inner member unreadable")
                h=hashlib.sha256();count=0;pieces=[]
                is_olean=member.name.startswith(".lake/build/lib/lean/") and member.name.endswith(".olean")
                is_trace=member.name.startswith(".lake/build/lib/lean/") and member.name.endswith(".trace")
                object_hash=hashlib.sha256(toolchain.encode()) if is_olean else None
                with stream:
                    for block in iter(lambda:stream.read(1<<20),b""):
                        h.update(block);count+=len(block)
                        if object_hash is not None:
                            object_hash.update(block)
                        if member.name==cache["ledger"] or is_trace:
                            pieces.append(block)
                found={"bytes":count,"sha256":h.hexdigest()}
                need(found=={k:expected[member.name][k] for k in ("bytes","sha256")},
                     "inner member byte hash differs")
                need(member.mode==expected[member.name]["source_mode"],"inner member mode differs")
                seen[member.name]=found
                if member.name==cache["ledger"]:
                    ledger_raw=b"".join(pieces)
                if is_olean:
                    object_states[member.name[:-6]]=object_hash
                if is_trace:
                    trace_bytes[member.name[:-6]]=b"".join(pieces)
        need(not process.stdout.read().strip(b"\0"),"nonzero trailing tar bytes")
        need(process.wait()==0 and set(seen)==set(expected),"inner member set differs")
    except BaseException:
        process.kill();process.wait();raise
    need(ledger_raw is not None,"actual serialized ledger absent")
    retain("raw/actual-ledger.json",ledger_raw)
    ledger_unchanged=pin(ledger_raw)==B["original_accepted_ledger"]
    actual_keys={}
    for stem,h in object_states.items():
        if stem in trace_bytes:
            h.update(trace_bytes[stem])
        actual_keys[stem.removeprefix(".lake/build/lib/lean/").replace("/",".")]=h.hexdigest()
    retain("ACTUAL_OBJECT_KEYS.json",encoded(actual_keys))
    bound=json.loads((OUT/"raw/evidence/w20-downstream-cache-binding.json").read_bytes())
    prebuild=json.loads((OUT/"raw/evidence/w20-prebuild-verification.json").read_bytes())
    resource=json.loads((OUT/"raw/evidence/w20-resource-monitor.json").read_bytes())
    need(prebuild["source_commit"]==resource["source_commit"]==bound["source_commit"]==B["source_commit"],
         "raw receipt source binding differs")
    need(prebuild["inputs_sha256"]==bound["inputs_sha256"]==B["inputs"]["sha256"],
         "raw receipt input binding differs")
    baseline=json.loads(git_blob(B["original_foundation_objects"]))
    need(set(baseline)==set(cfg["expected_existing143_sha256"]),"foundation scope differs")
    foundation_changes={}
    for module,old in baseline.items():
        stem=".lake/build/lib/lean/"+module.replace(".","/")
        for suffix in (".olean",".ilean",".trace"):
            name=stem+suffix
            if seen.get(name)!=old[suffix]:
                foundation_changes[name]={"expected":old[suffix],"actual":seen.get(name)}
    all_output_changes={name:{"expected":{k:p[k] for k in ("bytes","sha256")},"actual":seen.get(name)}
        for name,p in bound["foundation_output_files"].items()
        if seen.get(name)!={k:p[k] for k in ("bytes","sha256")}}
    need(len(bound["foundation_output_files"])==1001,"original foundation output count differs")
    selected={p[5:-5].replace("/",".") for p in cfg["source_files"]}
    actual_modules={}
    for module,names in cache["modules"].items():
        stem=".lake/build/lib/lean/"+module.replace(".","/")
        if stem+".olean" in seen:
            actual_modules[module]={p:seen[p] for p in names}
    rows=prebuild.get("rows",[])
    outcomes={row["module"]:row["status"] for row in rows}
    need(len(outcomes)==len(rows) and set(outcomes)<=selected,"actual target outcomes malformed")
    active=prebuild.get("active_target")
    summary={"schema":"p196-priority8-original-artifact-intake-v1",
        "status":"ORIGINAL_BYTES_AUTHENTICATED_NOT_ACCEPTANCE",
        "original_run_id":B["original_run_id"],"source_commit":B["source_commit"],
        "original_run_conclusion":B["original_run_conclusion"],"raw_prebuild_status":prebuild["status"],
        "canonical_started":prebuild["canonical_started"],
        "actual_canonical_returncode":resource.get("actual_canonical_returncode"),
        "driver_returncode":resource.get("driver_returncode"),
        "observed_completed_target_statuses":outcomes,
        "observed_status_counts":dict(collections.Counter(outcomes.values())),
        "active_target":active,"selected_without_completed_row":sorted(selected-set(outcomes)),
        "objects_present":len(actual_modules),"new_objects_present":sorted(set(actual_modules)&selected),
        "foundation_three_output_changes":foundation_changes,
        "foundation_all_output_changes":all_output_changes,
        "actual_ledger_unchanged":ledger_unchanged,"actual_ledger_entries":len(json.loads(ledger_raw)),
        "selected_keys_present_in_actual_ledger":sorted(selected&set(json.loads(ledger_raw))),
        "original_ledger_pin":pin(ledger_raw),"resource_violations":resource.get("violations"),
        "actual_module_totals_seconds":resource.get("module_totals_seconds"),
        "original_resource_receipt_pin":pin((OUT/"raw/evidence/w20-resource-monitor.json").read_bytes()),
        "inner_member_count":len(seen),"source_count":len(cfg["preservation_import_closure_sha256"]),
        "compiler_invoked_by_retention":False,"kernel_replay_invoked_by_retention":False,
        "cache_installed":False,"ledger_modified_by_retention":False,"acceptance_inferred":False}
    retain("INNER_MEMBERS.json",encoded(seen))
    retain("OBJECT_OUTPUTS.json",encoded(actual_modules))
    retain("DIAGNOSTIC_SUMMARY.json",encoded(summary))
    return summary

cfg_raw=(ROOT/"INPUTS.json").read_bytes()
need(pin(cfg_raw)=={k:B["inputs"][k] for k in ("git_blob","bytes","sha256")},"actual INPUTS differs")
cfg=json.loads(cfg_raw)
need(cfg["schema"]=="p196-priority8-changed-cohort-v1" and cfg["ready"] is True,
     "actual gate/config differs")
need(cfg["counts"]["selected"]=={"modules":8,"projects":8,"endpoints":11},
     "selected priority8 scope differs")
inventories={}
for artifact in B["artifacts"]:
    path=ROOT/(artifact["name"]+".zip")
    data=path.read_bytes()
    need(len(data)==artifact["bytes"] and hashlib.sha256(data).hexdigest()==artifact["sha256"],
         "original ZIP bytes changed")
    del data
    inventory,count=zip_inventory(path)
    inventories[artifact["name"]]=inventory
    retain("ZIP_MEMBERS_"+artifact["name"]+".json",encoded(inventory))
summary=inspect_partial(ROOT/"partial.zip",inventories["partial"],cfg)
res=json.loads((OUT/"raw/evidence/w20-resource-monitor.json").read_bytes())
pre=json.loads((OUT/"raw/evidence/w20-prebuild-verification.json").read_bytes())
bound=json.loads((OUT/"raw/evidence/w20-downstream-cache-binding.json").read_bytes())
baseline_cost_raw=(ROOT/"BASELINE_RESOURCES.json").read_bytes()
need(pin(baseline_cost_raw)==B["original_foundation_resources"],"baseline cost identity differs")
baseline_costs=json.loads(baseline_cost_raw)
baseline_objects=json.loads((ROOT/"BASELINE_OBJECTS.json").read_bytes())
baseline_ledger_raw=(ROOT/"BASELINE_LEDGER.json").read_bytes()
need(pin(baseline_ledger_raw)==B["original_accepted_ledger"],"baseline ledger bytes differ")
baseline_ledger=json.loads(baseline_ledger_raw)
ledger=json.loads((OUT/"raw/actual-ledger.json").read_bytes())
keys=json.loads((OUT/"ACTUAL_OBJECT_KEYS.json").read_bytes())
selected={p[5:-5].replace("/",".") for p in cfg["source_files"]}
foundations=set(cfg["expected_existing143_sha256"])
costs=res["prior_foundation_object_resources"]
need(costs==pre["prior_foundation_object_resources"]==bound["prior_object_resources"],
     "raw original143 resource maps differ")
need(set(costs)==set(baseline_costs)==foundations,"original143 cost scope differs")
for module,old in baseline_costs.items():
    current=costs[module]
    need(current["original_cost_record"]==old,"original cost record changed")
    for key in ("actual_object_key","known_same_object_compile_replay_seconds","earlier_historical_cost_unknown"):
        need(current[key]==old[key],"original cost field changed: "+module)
    for key in ("olean_sha256","trace_sha256","source_sha256"):
        need(current[key]==baseline_objects[module][key],"cost/object binding changed: "+module)
    need(current["source_commit"]==cfg["accepted31"]["source_commit"]
         and current["run_id"]==cfg["accepted31"]["run_id"]
         and current["zero_lifetime_cost_inferred"] is False,"cost provenance differs")
old_entries_preserved=all(ledger.get(m)==k for m,k in baseline_ledger.items())
new_entries=set(ledger)-set(baseline_ledger)
need(new_entries<=selected,"ledger includes an unselected new key")
new_key_matches={m:ledger[m]==keys.get(m) for m in new_entries}
foundation_key_matches={m:keys.get(m)==baseline_objects[m]["actual_object_key"] for m in foundations}
invocations=res.get("invocations",[])
native_counts=dict(collections.Counter(x["kind"] for x in invocations))
native_selected_counts=dict(collections.Counter(x["kind"] for x in invocations if x.get("module") in selected))
foundation_invocations=[x for x in invocations if x.get("module") in foundations]
unexpected_modules=sorted({x["module"] for x in invocations if x.get("module") and x["module"] not in selected|foundations})
duplicates={};different_duplicates={}
for name,p in inventories.get("evidence",{}).items():
    for candidate in (name,"evidence/"+name):
        if candidate in inventories["partial"]:
            duplicates[name]=candidate
            if p!=inventories["partial"][candidate]:
                different_duplicates[name]={"partial":inventories["partial"][candidate],"evidence":p}
            break
retain("DUPLICATE_EVIDENCE.json",encoded({"same_or_compared":duplicates,"different":different_duplicates}))
canonical_path=OUT/"raw/evidence/w20-downstream-verification.json"
canonical=json.loads(canonical_path.read_bytes()) if canonical_path.is_file() else None
accepted_authenticated=False
if "accepted" in inventories:
    expected_zip={"artifact-source.json","cache-files.json","verification.json","source_manifest.json",
                  "cache-binding.json","cohorts.json","resource-monitor.json","lake.tar.zst"}
    need(set(inventories["accepted"])==expected_zip,"compact accepted member set differs")
    with zipfile.ZipFile(ROOT/"accepted.zip") as archive:
        identity=json.loads(archive.read("artifact-source.json"))
        manifest=json.loads(archive.read("cache-files.json"))
        verification=json.loads(archive.read("verification.json"))
        final_binding=json.loads(archive.read("cache-binding.json"))
        need(identity["schema"]==2 and identity["status"]=="accepted-canonical-build-artifact"
             and identity["source_commit"]==B["source_commit"]
             and identity["run_id"]==B["original_run_id"]
             and identity["run_attempt"]==B["original_run_attempt"],"compact original identity differs")
        need(identity["archive_kind"]==manifest["archive_kind"]=="owned-module-builds-and-actual-ledger"
             and set(identity["objects"])==set(manifest["modules"])==selected,
             "compact selected scope differs")
        for name,fingerprint in identity["evidence_sha256"].items():
            need(inventories["accepted"][name]["sha256"]==fingerprint,"compact raw receipt differs")
        need(inventories["accepted"]["lake.tar.zst"]=={"bytes":identity["archive_bytes"],
             "sha256":identity["archive_sha256"]},"compact inner archive hash differs")
        need(verification["status"]=="passed" and verification["errors"]==[]
             and verification["source_commit"]==B["source_commit"]
             and verification["base"]==cfg["comparison_base_commit"]
             and set(verification["requested_build_modules"])==selected
             and set(verification["requested_audit_projects"])==set(cfg["projects"]),
             "original canonical selected identity differs")
        for phase in ("rules","build","kernel_replay","axioms"):
            need(verification["phases"][phase]["status"]=="passed","canonical phase not passed")
        replay=verification["phases"]["kernel_replay"]
        need(replay["module_count"]==replay["requested_replay_count"]==8
             and replay["accepted_unchanged_count"]==replay["incomplete_count"]==0
             and set(replay["accepted_module_keys"])==selected,"eight first replay receipt differs")
        need(verification["phases"]["axioms"]["endpoint_entries_checked"]==11,
             "eleven endpoint audit count differs")
        for project,record in cfg["projects"].items():
            audit=verification["endpoint_audits"][project]
            need(set(audit["requested"])==set(audit["observed_axioms"])==set(record["endpoints"])
                 and all(set(v)<=set(cfg["allowed_axioms"]) for v in audit["observed_axioms"].values()),
                 "exact endpoint/axiom audit differs")
        for module in selected:
            obj=identity["objects"][module]
            stem=".lake/build/lib/lean/"+module.replace(".","/")
            need(obj["accepted_key"]==keys[module]==ledger[module]==replay["accepted_module_keys"][module]
                 and obj["olean_sha256"]==manifest["files"][stem+".olean"]["sha256"]
                 and obj["trace_sha256"]==manifest["files"][stem+".trace"]["sha256"],
                 "compact accepted object/key/ledger mismatch")
            need(verification["source_modules_sha256"][module]==cfg["source_files"]["lean/"+module.replace(".","/")+".lean"]["sha256"],
                 "canonical selected source mismatch")
        need(archive.read("resource-monitor.json")==(OUT/"raw/evidence/w20-resource-monitor.json").read_bytes(),
             "compact original resource differs")
        need(archive.read("verification.json")==canonical_path.read_bytes(),"compact original canonical receipt differs")
        for name in sorted(expected_zip-{"lake.tar.zst"}):
            retain("raw/accepted/"+name,archive.read(name))
        compact=ROOT/"original-accepted-lake.tar.zst"
        with compact.open("xb") as out,archive.open("lake.tar.zst") as stream:
            shutil.copyfileobj(stream,out,1<<20)
    full=json.loads((OUT/"INNER_MEMBERS.json").read_bytes())
    actual={};process=subprocess.Popen(["zstd","-q","-d","-c",str(compact)],stdout=subprocess.PIPE)
    try:
        with tarfile.open(fileobj=process.stdout,mode="r|") as tar:
            for member in tar:
                safe(member.name)
                need(member.isfile() and member.name in manifest["files"] and member.name not in actual,
                     "compact unexpected member")
                source=tar.extractfile(member);h=hashlib.sha256();n=0
                need(source is not None,"compact unreadable member")
                with source:
                    for b in iter(lambda:source.read(1<<20),b""):
                        h.update(b);n+=len(b)
                actual[member.name]={"bytes":n,"sha256":h.hexdigest()}
                expected=manifest["files"][member.name]
                need(actual[member.name]=={k:expected[k] for k in ("bytes","sha256")}
                     and actual[member.name]==full[member.name]
                     and member.mode==expected["source_mode"],"compact/full actual bytes differ")
        need(not process.stdout.read().strip(b"\0") and process.wait()==0
             and set(actual)==set(manifest["files"]),"compact complete member set differs")
    except BaseException:
        process.kill();process.wait();raise
    retain("COMPACT_INNER_MEMBERS.json",encoded(actual))
    accepted_authenticated=True
summary.update(
    accepted_compact_original_receipts_and_actual_objects_authenticated=accepted_authenticated,
    original_zip_pins=B["artifacts"],actual_native_invocation_kind_counts=native_counts,
    actual_selected_native_invocation_kind_counts=native_selected_counts,
    actual_foundation_native_invocations=foundation_invocations,unexpected_native_modules=unexpected_modules,
    original143_cost_histories_preserved=True,all_original_ledger_entries_preserved=old_entries_preserved,
    new_actual_ledger_entries=sorted(new_entries),new_actual_key_matches=new_key_matches,
    all143_original_object_keys_match=all(foundation_key_matches.values()),
    foundation_object_key_mismatches=sorted(m for m,ok in foundation_key_matches.items() if not ok),
    original_canonical_receipt_present=canonical is not None,
    original_canonical_status=None if canonical is None else canonical.get("status"),
    original_canonical_errors=None if canonical is None else canonical.get("errors"),
    original_canonical_source_commit=None if canonical is None else canonical.get("source_commit"),
    actual_workflow_conclusion=B["original_run_conclusion"],original_receipts_unchanged=True,
    cache_installed=False,ledger_mutated=False,source_bytes_changed=False,proof_acceptance_inferred=False,
    raw_files={name:p for name,p in FILES.items() if name.startswith("raw/")},
    read_only_authentication_script=pin(pathlib.Path(__file__).read_bytes()))
(ROOT/"AUTHENTICATION.json").write_bytes(encoded(summary))
(ROOT/"LOCAL_FILE_PINS.json").write_bytes(encoded(FILES))
print(json.dumps({k:summary[k] for k in (
    "status","objects_present","new_objects_present","actual_ledger_entries","actual_ledger_unchanged",
    "canonical_started","original_canonical_status","observed_status_counts","actual_native_invocation_kind_counts",
    "actual_selected_native_invocation_kind_counts","original143_cost_histories_preserved",
    "all_original_ledger_entries_preserved","all143_original_object_keys_match","new_actual_key_matches",
    "resource_violations")}))
