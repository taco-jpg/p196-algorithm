import collections, hashlib, json, pathlib, shutil, stat, subprocess, tarfile, zipfile
ROOT=pathlib.Path("/dev/shm/p196_failed43_51705597188")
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
             "original186 source closure differs")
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
        cache=json.loads(read("cache-files.json"))
        need(cache["status"]=="UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS"
             and cache["ledger"]==".lake/kernel-replay-ok.json","original ledger/partial label differs")
        compressed=ROOT/"original-lake.tar.zst"
        with compressed.open("xb") as target,archive.open("lake.tar.zst") as stream:
            shutil.copyfileobj(stream,target,1<<20)
    expected=cache["files"];seen={};ledger_raw=None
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
                with stream:
                    for block in iter(lambda:stream.read(1<<20),b""):
                        h.update(block);count+=len(block)
                        if member.name==cache["ledger"]:
                            pieces.append(block)
                found={"bytes":count,"sha256":h.hexdigest()}
                need(found=={k:expected[member.name][k] for k in ("bytes","sha256")},
                     "inner member byte hash differs")
                need(member.mode==expected[member.name]["source_mode"],"inner member mode differs")
                seen[member.name]=found
                if member.name==cache["ledger"]:
                    ledger_raw=b"".join(pieces)
        need(not process.stdout.read().strip(b"\0"),"nonzero trailing tar bytes")
        need(process.wait()==0 and set(seen)==set(expected),"inner member set differs")
    except BaseException:
        process.kill();process.wait();raise
    need(ledger_raw is not None,"actual serialized ledger absent")
    retain("raw/actual-ledger.json",ledger_raw)
    ledger_unchanged=pin(ledger_raw)==B["original_accepted_ledger"]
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
    summary={"schema":"p196-fixed43-original-artifact-intake-v1",
        "status":"ORIGINAL_FAILURE_EVIDENCE_AUTHENTICATED_NOT_ACCEPTANCE",
        "original_run_id":B["original_run_id"],"source_commit":B["source_commit"],
        "original_run_conclusion":"failure","raw_prebuild_status":prebuild["status"],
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

cfg_raw=(ROOT/"raw/evidence/INPUTS.json").read_bytes()
need(pin(cfg_raw)=={k:B["inputs"][k] for k in ("git_blob","bytes","sha256")},"actual INPUTS differs")
cfg=json.loads(cfg_raw)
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
need(summary["foundation_three_output_changes"]=={} and summary["foundation_all_output_changes"]=={},
     "foundation outputs changed")
need(summary["actual_ledger_unchanged"] is True and summary["actual_ledger_entries"]==6591
     and summary["selected_keys_present_in_actual_ledger"]==[],"actual ledger changed")
need(summary["objects_present"]==143 and summary["new_objects_present"]==[],"object count differs")
need(summary["canonical_started"] is False and summary["actual_canonical_returncode"] is None,
     "unexpected canonical invocation")
res=json.loads((OUT/"raw/evidence/w20-resource-monitor.json").read_bytes())
pre=json.loads((OUT/"raw/evidence/w20-prebuild-verification.json").read_bytes())
bound=json.loads((OUT/"raw/evidence/w20-downstream-cache-binding.json").read_bytes())
baseline_costs=json.loads((ROOT/"BASELINE_RESOURCES.json").read_bytes())
assert hashlib.sha256((ROOT/"BASELINE_RESOURCES.json").read_bytes()).hexdigest()=="fdb766d32ce605d1190f660ab59c13d406cb2713a869dc5d1895c4d81d7e7a45"
need(res["prior_foundation_object_resources"]==pre["prior_foundation_object_resources"]
     ==bound["prior_object_resources"]==baseline_costs,"original143 cost histories differ")
need(len(res["invocations"])==4 and all(r["kind"]=="compile" for r in res["invocations"]),
     "unexpected native invocation scope")
foundations=set(cfg["expected_existing143_sha256"])
need(not foundations&{r["module"] for r in res["invocations"]},"a foundation was recompiled")
dup={}
for name,p in inventories["evidence"].items():
    for candidate in (name,"evidence/"+name):
        if candidate in inventories["partial"]:
            need(p==inventories["partial"][candidate],"duplicate evidence differs")
            dup[name]=candidate
            break
retain("DUPLICATE_EVIDENCE.json",encoded(dup))
summary.update(original_zip_pins=B["artifacts"],
    actual_native_compiler_invocations=4,actual_native_replays=0,
    accepted_foundation_compiler_invocations=0,all143_foundation_cost_histories_unchanged=True,
    original_prebuild_receipt_retained_without_status_repair=True,
    actual_workflow_success=False,cache_installed=False,ledger_mutated=False,
    source_bytes_changed=False,proof_acceptance_inferred=False,
    raw_files={name:p for name,p in FILES.items() if name.startswith("raw/")},
    read_only_authentication_script=pin(pathlib.Path(__file__).read_bytes()))
(ROOT/"AUTHENTICATION.json").write_bytes(encoded(summary))
(ROOT/"LOCAL_FILE_PINS.json").write_bytes(encoded(FILES))
print(json.dumps({k:summary[k] for k in ("status","objects_present","new_objects_present",
    "actual_ledger_entries","actual_ledger_unchanged","canonical_started",
    "observed_status_counts","actual_native_compiler_invocations","actual_native_replays",
    "all143_foundation_cost_histories_unchanged","resource_violations")}))

