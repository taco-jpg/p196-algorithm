#!/usr/bin/env python3
"""Separate remaining15 gate; restore123 exact originals from one recovered archive."""
import argparse, contextlib, hashlib, importlib.util, json, os, pathlib, re, shutil, subprocess
ROOT=pathlib.Path(os.environ["GITHUB_WORKSPACE"]).resolve()
HERE=pathlib.Path(__file__).resolve().parent
OUT=pathlib.Path(os.environ["RUNNER_TEMP"])/"r94-evidence"
OUT.mkdir(parents=True,exist_ok=True)
CONTRACT_PIN=json.loads("{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c321-remaining15-single-archive123-contract-PREPARATION_ONLY.json\",\"blob\":\"16a538a3cdb5bca7bd4647e90dd8e6c2dd9a6ce2\",\"bytes\":267150,\"sha256\":\"8720d9aead14f2ec44090b774548c84b38a48c1e5caaa541bc54c0a6188e8542\"}")
HISTORICAL_PINS=json.loads("{\"runner\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-one-20261224/gate/run_gate.py\",\"blob\":\"47e9eab429249aa7b66bebe66998fd43ad1d277c\",\"bytes\":804722,\"sha256\":\"0152d384537d9993dbd31dd21e6c105c34b28482b44b52460f7f6587212d5f89\"},\"manifest\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-one-20261224/gate/gate_manifest.json\",\"blob\":\"e290d68895512a2722a394527a5af1bf36d21dd0\",\"bytes\":9178415,\"sha256\":\"b27ca26c0766ce60985fc24772c8778315714a56ca2cf9e38e698fd8a9143df5\"},\"READY\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-one-20261224/gate/dependency-carriers.json\",\"blob\":\"b87bcb5b64db5c9dec8eb1c3991442c00b6cf858\",\"bytes\":1173499,\"sha256\":\"72c1611814503b4d129471ade7f0453b29cac5946b34886630b03cec4f4b1c8e\"},\"registry\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-one-20261224/gate/target-registry.json\",\"blob\":\"f0f8a6df1e781afc12567c880f826e4851fc3c62\",\"bytes\":11673,\"sha256\":\"fd8e9248359a3b4d7fb9b6e7d7439e642c1eba43992f87c1961e2f6de0e8ff47\"},\"workflow\":{\"path\":\".github/workflows/serotine94-ten-seventeen-one.yml\",\"blob\":\"0ba2cea900d8f768ab62d42a4d03bdae9ef97a43\",\"bytes\":14165,\"sha256\":\"f78f6fc759b7c05cac395e0c4e121274cb5478021973781f6529d0967dc0383f\"},\"persist\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-one-20261224/gate/persist.py\",\"blob\":\"56a7a6f0bf78024c5631e3cc29e629c888c52428\",\"bytes\":11397,\"sha256\":\"45e87f5c0fb007b756b98600a7a670235302e100e58c241ce9a0f67c8a2b1369\"}}")

def relative(name):
    assert isinstance(name,str) and name and "\\" not in name
    path=pathlib.PurePosixPath(name)
    assert not path.is_absolute() and all(p not in ("",".","..") for p in name.split("/")),name
    return path

def identity(data,pin,label):
    assert isinstance(pin,dict) and isinstance(pin.get("bytes"),int),label
    assert len(data)==pin["bytes"],label+" byte count"
    assert hashlib.sha256(data).hexdigest()==pin["sha256"],label+" SHA256"
    blob=pin.get("blob") or pin.get("git_blob_sha") or pin.get("git_blob")
    if blob is not None:
        assert hashlib.sha1(b"blob "+str(len(data)).encode("ascii")+b"\0"+data).hexdigest()==blob,label+" Git blob"
    return data

def local_bytes(pin,label,files=None):
    if files is not None:
        assert pin["path"] in files,label+" missing file-map path"
        for key in ("blob","bytes","sha256"):assert files[pin["path"]][key]==pin[key],label+" file-map "+key
    path=ROOT/relative(pin["path"])
    assert path.is_file() and not path.is_symlink(),label
    return identity(path.read_bytes(),pin,label)

def local_json(pin,label,files=None):
    return json.loads(local_bytes(pin,label,files))

def same_tuple(left,right):
    assert left["bytes"]==right["bytes"] and left["sha256"]==right["sha256"]
    a=left.get("blob") or left.get("git_blob_sha") or left.get("git_blob")
    b=right.get("blob") or right.get("git_blob_sha") or right.get("git_blob")
    if a is not None and b is not None:assert a==b

def pointer(document,path):
    assert isinstance(path,str) and (path=="" or path.startswith("/"))
    current=document
    if path:
        for raw in path[1:].split("/"):
            part=raw.replace("~1","/").replace("~0","~")
            current=current[int(part)] if isinstance(current,list) else current[part]
    return current

for _name,_pin in HISTORICAL_PINS.items():
    local_bytes(_pin,"literal historical "+_name)
_old_path=ROOT/relative(HISTORICAL_PINS["runner"]["path"])
_old_spec=importlib.util.spec_from_file_location("r94_c321_untouched_historical16",_old_path)
assert _old_spec is not None and _old_spec.loader is not None
OLD=importlib.util.module_from_spec(_old_spec)
_old_spec.loader.exec_module(OLD)
OLD_MANIFEST,OLD_READY,OLD_TARGETS=OLD.MANIFEST,OLD.DEPS,OLD.TARGETS
assert OLD_MANIFEST==local_json(HISTORICAL_PINS["manifest"],"literal historical manifest")
assert OLD_READY==local_json(HISTORICAL_PINS["READY"],"literal historical READY")
_MANIFEST_RAW=(HERE/"gate_manifest.json").read_bytes()
assert hashlib.sha256(_MANIFEST_RAW).hexdigest()==os.environ["P196_EXPECTED_MANIFEST_SHA256"]
MANIFEST=json.loads(_MANIFEST_RAW)
FILES={r["path"]:r for r in MANIFEST["files"]}
assert len(FILES)==len(MANIFEST["files"])
CONTRACT=local_json(CONTRACT_PIN,"complete c321 contract",FILES)
BINDING=local_json(MANIFEST["recovery_binding"],"exact recovered123 binding",FILES)
assert json.loads((HERE/"dependency-carriers.json").read_bytes())==BINDING
TARGETS=[r["module"] for r in MANIFEST["targets"]]
WORK=OUT/"target-work";SOURCES=WORK/"sources";OBJECTS=WORK/"objects";AUDITS=WORK/"audits"
TOOLCHAIN=OLD.TOOLCHAIN;CHECKER_COMMIT=OLD.CHECKER_COMMIT
for _name in ("module_path","match","sha","save","check_dependencies","run","runtime","official_checker",
              "proof_environment","audit_axioms","active_tree_unchanged","source_parser"):
    globals()[_name]=getattr(OLD,_name)

@contextlib.contextmanager
def historical_context():
    current=(OLD.MANIFEST,OLD.DEPS,OLD.TARGETS,OLD.OUT)
    try:
        OLD.MANIFEST,OLD.DEPS,OLD.TARGETS=OLD_MANIFEST,OLD_READY,OLD_TARGETS
        OLD.OUT=OUT/"historical16-validation"
        OLD.OUT.mkdir(parents=True,exist_ok=True)
        yield
    finally:
        OLD.MANIFEST,OLD.DEPS,OLD.TARGETS,OLD.OUT=current

@contextlib.contextmanager
def current_context():
    current=(OLD.MANIFEST,OLD.DEPS,OLD.TARGETS,OLD.OUT,OLD.WORK,OLD.SOURCES,OLD.OBJECTS,OLD.AUDITS,OLD.ARCHIVES)
    try:
        OLD.MANIFEST,OLD.DEPS,OLD.TARGETS=MANIFEST,{"archives":[BINDING["archive"]]},TARGETS
        OLD.OUT,OLD.WORK,OLD.SOURCES,OLD.OBJECTS,OLD.AUDITS=OUT,WORK,SOURCES,OBJECTS,AUDITS
        OLD.ARCHIVES={}
        yield
    finally:
        (OLD.MANIFEST,OLD.DEPS,OLD.TARGETS,OLD.OUT,OLD.WORK,OLD.SOURCES,OLD.OBJECTS,OLD.AUDITS,OLD.ARCHIVES)=current

def authority(spec,label):
    assert isinstance(spec,dict) and spec.get("pin") is not None,"LAUNCH_BLOCKED: missing "+label
    doc=local_json(spec["pin"],label,FILES)
    assertions=spec["assertions"]
    assert isinstance(assertions,list) and assertions,label+" exact schema assertions required"
    assert len({r["pointer"] for r in assertions})==len(assertions),label
    for row in assertions:assert pointer(doc,row["pointer"])==row["equals"],label+" "+row["pointer"]
    return doc

def c321_binding():
    assert MANIFEST["schema"]=="P196_C321_REMAINING15_SINGLE_ARCHIVE_ACTUAL_V1"
    assert MANIFEST["verification_scope"]=="TARGET_ONLY"
    assert MANIFEST["canonical_active_integration"]=="BLOCKED_SEPARATE_GATE_REQUIRED"
    assert MANIFEST["external_activation_gate"]=="GENUINE_ACTUAL_FINAL_REQUIRED_NO_SELF_REFERENTIAL_RECEIPT"
    assert MANIFEST["targets"]==CONTRACT["targets"] and len(TARGETS)==15
    assert sum(len(r["endpoints"]) for r in MANIFEST["targets"])==18
    assert sum(r["full_explicit_inputs"] for r in MANIFEST["targets"])==146
    assert MANIFEST["execution"]==CONTRACT["execution"]
    for key in ("base_commit","finite_branch","runtime","policy","source_parser"):
        assert MANIFEST[key]==OLD_MANIFEST[key],"unchanged "+key
    assert CONTRACT["historical"]["candidate"]=="87b76720c427ca3612f144f45d0ac4fb661aa8e1"
    assert len(OLD_READY["modules"])==122
    assert OLD_MANIFEST["targets"][0]==CONTRACT["successful_definition_historical_target"]
    recovered=json.loads(json.dumps(MANIFEST["targets"]))
    recovered[0]["source"]=CONTRACT["conservation"]["target_inverse"]["before"]
    recovered.insert(0,CONTRACT["successful_definition_historical_target"])
    assert recovered==OLD_MANIFEST["targets"],"literal old16 target inverse"
    for name,pin in HISTORICAL_PINS.items():
        local_bytes(pin,"historical alias "+name,FILES)
    assert BINDING["schema"]=="P196_C321_RECOVERED123_SINGLE_ARCHIVE_BINDING_V1"
    assert BINDING["status"]=="READY_EXACT123_ORIGINALS_NO_REBUILD"
    assert BINDING["required_pending_bindings"]==[] and BINDING["actual_admission_bound"] is True
    assert BINDING["historical_candidate"]==CONTRACT["historical"]["candidate"]
    assert BINDING["historical_run"]==52485939259 and BINDING["historical_job"]==162371818235
    assert BINDING["historical_attempt"]==1
    assert BINDING["accepted_original_count"]==123
    assert BINDING["historical_original_count"]==122 and BINDING["new_definition_original_count"]==1
    assert BINDING["new_definition_theorem_credit"]==0
    provider=local_json(BINDING["root_provider"],"actual complete123 provider",FILES)
    assert provider["schema"]=="P196.R94.C320.recovered123-provider.v1"
    assert provider["status"]=="ACTUAL123_RESTORE_ONLY_BYTES_BOUND"
    assert provider["counts"]=={"historical":122,"definition":1,"total":123,"new_theorem_credit":0}
    assert provider["proof_reexecutions"]==0 and provider["independent_intake"] is None
    assert provider["source_commit"]==CONTRACT["historical"]["candidate"]
    assert provider["old_READY"]==CONTRACT["historical"]["READY"]
    assert provider["old_intake"]==BINDING["historical_intake"]
    assert len(provider["modules"])==123
    assert {r["module"] for r in provider["modules"]}==set(BINDING["selected_original_order"])
    assert BINDING["accepted_source_rebuilds"]==BINDING["accepted_object_replays"]==0
    assert BINDING["original_endpoint_calls"]==0
    archive=BINDING["archive"]
    assert archive["bytes"]==36309576 and archive["sha256"]=="7e7937cbbe9d7a031626a94bebc373286578aaf2364fb5d3e210a6b40dc3b27b"
    assert archive["format"] in ("zip","tar.gz") and archive.get("parent") is None
    assert archive["parts"] and len({p["path"] for p in archive["parts"]})==len(archive["parts"])
    assert all(p["path"] in FILES for p in archive["parts"])
    assert BINDING["selected_original_order"]==CONTRACT["graph"]["accepted_topological_order"]
    assert BINDING["requested_roots"]==CONTRACT["graph"]["requested_roots"]
    assert len(BINDING["module_members"])==123
    assert [r["module"] for r in BINDING["module_members"]]==BINDING["selected_original_order"]
    assert len({r["module"] for r in BINDING["module_members"]})==123
    assert all(r[k]["archive_id"]==archive["id"] and r[k].get("member") for r in BINDING["module_members"] for k in ("source","object"))
    assert sum(r.get("trace") is not None for r in BINDING["module_members"])==2
    for label in ("recovery","root_intake","independent_intake"):
        authority(BINDING["authorities"][label],"actual original "+label)
    data=authority(MANIFEST["independent_DATA"],"genuine c321 whole DATA")
    assert data["genuine_independent_DATA"] is True and data["all_checks_pass"] is True
    assert data["blocking_findings"]==[] and data["subject_corrections"]==[]
    assert data["scope"]==CONTRACT["scope"]
    same_tuple(data["reviewed_wrapper"],FILES[str(HERE.relative_to(ROOT)/"run_gate.py")])
    assert data["reviewed_recovery_binding"]==MANIFEST["recovery_binding"]
    peer=local_json(CONTRACT["source_repair"]["genuine_source_review"],"clock SOURCE65",FILES)
    assert peer["genuine_independent_source_review"] is True and peer["all_checks_pass"] is True
    assert peer["check_count"]==65 and peer["blocking_findings"]==[] and peer["source_corrections"]==[]
    assert peer["source"]==MANIFEST["targets"][0]["source"] and peer["audit"]==MANIFEST["targets"][0]["audit"]
    with historical_context():
        OLD.next16_runtime122_binding()
    assert OLD.MANIFEST is OLD_MANIFEST and OLD.DEPS is OLD_READY and OLD.TARGETS is OLD_TARGETS
    save("c321-current-binding.json",{"status":"passed","scope":CONTRACT["scope"],
      "old_gate_and_metadata_literal":True,"complete_historical_binding_invoked":True,
      "one_archive_transport":archive,"old_originals":122,"new_definition_originals":1,
      "definition_new_theorem_credit":0,"fresh_target_modules":15,
      "accepted_source_rebuilds":0,"accepted_object_replays":0,
      "historical_restore_invoked":False,"historical_verify_invoked":False,
      "original_endpoint_calls":0,"p196":"UNRESOLVED"})

def preflight():
    assert os.environ["GITHUB_REF_NAME"]==MANIFEST["finite_branch"]
    assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=ROOT,text=True).strip()==os.environ["GITHUB_SHA"]
    for pin in MANIFEST["files"]:local_bytes(pin,"complete current file "+pin["path"],FILES)
    registry=json.loads((HERE/"target-registry.json").read_bytes())
    assert registry["verification_scope"]=="TARGET_ONLY" and registry["active_registry_modified"] is False
    assert registry["modules"]==registry["roots"]==TARGETS
    assert registry["endpoints"]==[n for row in MANIFEST["targets"] for n in row["endpoints"]]
    assert registry["endpoint_modules"]=={n:row["module"] for row in MANIFEST["targets"] for n in row["endpoints"]}
    assert registry["full_explicit_inputs"]==146
    active_tree_unchanged()
    seen=set(BINDING["selected_original_order"])|{"Std","Lean"}
    for row in MANIFEST["targets"]:
        assert set(row["imports"])<=seen,"New target order must be topological"
        seen.add(row["module"])
    parser=source_parser()
    for row in MANIFEST["targets"]:
        assert not (ROOT/"lean"/(row["module"].replace(".","/")+".lean")).exists(),"Target must remain excluded checkpoint source"
        for label in ["source","audit"]:
            raw=(ROOT/relative(row[label]["path"])).read_bytes();match(raw,row[label],row["module"]+" "+label)
            text=raw.decode("utf-8");clean=parser.strip(text)
            assert not list(parser.banned_matches(clean)) and not list(parser.meta_matches(clean)),row["module"]+" "+label
        text=(ROOT/relative(row["source"]["path"])).read_text()
        assert parser.imports(text)==row["imports"]
        audit=(ROOT/relative(row["audit"]["path"])).read_text()
        assert parser.imports(audit)==[row["module"]]
        assert re.findall(r"(?m)^#print axioms\s+([\w.]+)\s*$",audit)==row["endpoints"]
        assert len(re.findall(r"(?m)^example\b",audit))==len(row["endpoints"])
    assert not WORK.exists(),"Fresh isolated object overlay required"
    assert "LEAN4CHECKER" not in os.environ
    save("preflight.json",{"status":"passed","verification_scope":"TARGET_ONLY",
      "source_commit":os.environ["GITHUB_SHA"],"fresh_modules":15,"endpoints":18,"full_explicit_inputs":146,
      "restore_only_originals":123,"historical_originals":122,"successful_definition_originals":1,
      "definition_new_theorem_credit":0,"canonical_active_tree_changed":False})

def archive_bytes(pin,label):
    assert pin["archive_id"]==BINDING["archive"]["id"] and pin.get("member"),label
    data,actual=OLD.read_member(pin)
    assert actual["member"]==pin["member"],label
    identity(data,pin,label)
    return data

def archive_json(pin,label):
    return json.loads(archive_bytes(pin,label))

def validate_old_intake():
    saved=local_json(BINDING["historical_intake"],"recovered old122 original intake",FILES)
    archived=archive_json(BINDING["historical_intake_member"],"same old122 archive intake")
    assert saved==archived
    assert saved["status"]=="EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE"
    assert saved["accepted_dependency_rebuilds"]==saved["accepted_dependency_replays"]==0
    assert saved["replay_ledger_written"] is False
    originals={r["module"]:r for r in OLD_READY["modules"]}
    assert set(saved["module_bindings"])==set(saved["selected_modules"])==set(originals)
    assert len(originals)==122
    provider=local_json(BINDING["root_provider"],"old122 provider rows",FILES)
    rows={r["module"]:r for r in provider["modules"]}
    for index,row in enumerate(OLD_READY["modules"]):
        module=row["module"];original=rows[module]
        assert original["historical_READY_index"]==index
        assert original["historical_READY_row"]==row
        assert original["source_recompiled"] is False and original["object_replayed"] is False
        assert original["new_mathematical_acceptance"] is False
        provenance=saved["module_bindings"][module]
        assert provenance["direct_imports"]==row["direct_imports"]
        assert provenance["acceptance_kind"]==row["acceptance_kind"]
        assert provenance["source_recompiled"] is False and provenance["object_replayed"] is False
        for kind in ("source","object"):same_tuple(provenance[kind],row[kind])
        if row["trace"] is None:
            assert provenance["original_trace"] is None and provenance["original_accepted_key"] is None
        else:
            assert provenance["original_trace"] is not None
            same_tuple(provenance["original_trace"],row["trace"])
            assert provenance["original_accepted_key"]==row["replay_key"]
    for role in ("historical_preflight","historical_postcheck"):
        value=local_json(BINDING[role],role,FILES)
        actual=archive_json(BINDING[role+"_member"],"archived "+role)
        assert actual==value and value["status"]=="passed",role
    return saved

def validate_definition(saved):
    target=CONTRACT["successful_definition_historical_target"]
    definition=BINDING["definition"]
    assert definition["module"]==target["module"] and definition["imports"]==target["imports"]
    assert definition["source"]==target["source"] and definition["audit"]==target["audit"]
    assert definition["endpoints"]==target["endpoints"] and definition["full_explicit_inputs"]==102
    acceptance=local_json(definition["acceptance"],"original definition acceptance",FILES)
    assert acceptance==archive_json(definition["acceptance_member"],"archived definition acceptance")
    assert acceptance["status"]=="passed" and acceptance["verification_scope"]=="TARGET_ONLY"
    assert acceptance["source_commit"]==CONTRACT["historical"]["candidate"]
    assert str(acceptance["run_id"])=="52485939259" and str(acceptance["attempt"])=="1"
    assert acceptance["module"]==target["module"] and acceptance["source"]==target["source"]
    assert acceptance["imported_audit_source"]==target["audit"] and acceptance["endpoints"]==target["endpoints"]
    assert acceptance["same_object_preserved"] is True
    assert acceptance["target_lake_trace"] is None and acceptance["canonical_accepted_module_key"] is None
    assert acceptance["accepted_dependency_rebuilds"]==acceptance["accepted_dependency_replays"]==0
    assert acceptance["original_dependency_intake_sha256"]==BINDING["historical_intake"]["sha256"]
    same_tuple(acceptance["object"],definition["object"])
    source_bytes=archive_bytes(definition["source_member"],"original definition exact source")
    identity(source_bytes,target["source"],"original definition source identity")
    audit_bytes=archive_bytes(definition["audit_member"],"original definition exact imported audit")
    identity(audit_bytes,target["audit"],"original definition audit identity")
    same_tuple(definition["audit_object_member"],acceptance["audit_object"])
    archive_bytes(definition["audit_object_member"],"original imported audit object")
    original_runtime=archive_json(BINDING["runtime_identity_member"],"original official runtime identity")
    assert original_runtime["files"]=={
      "bin/lean":OLD_MANIFEST["runtime"]["compiler_sha256"],
      "lib/lean/libleanshared.so":OLD_MANIFEST["runtime"]["libleanshared_sha256"]}
    assert original_runtime["version"]=="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"
    original_download=archive_json(BINDING["runtime_download_member"],"original official runtime archive")
    assert original_download["archive_bytes"]==343842845
    assert original_download["archive_sha256"]=="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"
    checker=acceptance["official_checker"]
    assert checker==archive_json(BINDING["official_checker_member"],"original official checker identity")
    assert checker["executable_sha256"]==OLD_READY["current_checker_identity"]
    assert checker["source_commit"]==CHECKER_COMMIT and checker["toolchain"]==TOOLCHAIN
    provider=local_json(definition["provider"],"actual definition provider",FILES)
    provider_row=pointer(provider,definition["provider_pointer"])
    assert provider_row==definition["provider_record"]
    assert provider_row["kind"]=="ACTUAL_VERIFIED_RELOCATED_DEFINITION_ORIGINAL"
    assert provider_row["module"]==target["module"] and provider_row["historical_target"]==target
    assert provider_row["acceptance"]==acceptance
    assert provider_row["source"]==target["source"] and provider_row["audit"]==target["audit"]
    assert provider_row["direct_imports"]==target["imports"]
    assert provider_row["source_recompiled_in_recovery"] is False
    assert provider_row["object_replayed_in_recovery"] is False and provider_row["new_theorem_credit"]==0
    for key in ("source","object"):same_tuple(provider_row["archive_members"][key],definition[key])
    same_tuple(provider_row["archive_members"]["audit_source"],target["audit"])
    same_tuple(provider_row["archive_members"]["audit_object"],acceptance["audit_object"])
    stage_names=["compile-"+target["name"],"official-replay-"+target["name"],"imported-type-audit-"+target["name"]]
    assert set(definition["stages"])==set(stage_names)
    for name in stage_names:
        pins=definition["stages"][name]
        record=archive_json(pins["record"],"original "+name+" record")
        log=archive_bytes(pins["log"],"original "+name+" log")
        same_tuple(pins["record"],acceptance["actual_stage_receipts"][name+".json"])
        same_tuple(pins["log"],acceptance["actual_stage_receipts"][name+".log"])
        assert record["status"]=="passed" and record["returncode"]==0
        assert not record.get("timeout",False) and "launch_error" not in record
        assert record["wall_seconds_limit"]==1200 and record["address_space_bytes"]==8589934592
        assert record["stack_bytes"]==67108864 and len(record["cpu_affinity"])==1
        assert record["log_bytes"]==len(log) and record["log_sha256"]==sha(log)
        command=record["command"]
        if name.startswith("official-replay-"):
            assert len(command)==2 and command[1]==target["module"]
        else:
            for flag in ("-j1","-s65536","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false"):
                assert flag in command,name+" strict flag "+flag
            assert "-o" in command and any(x.startswith("--root=") for x in command)
        if name.startswith("imported-type-audit-"):
            assert audit_axioms(log.decode("utf-8"),target["endpoints"])==acceptance["observed_axioms"]
    receipt={"status":"passed","module":target["module"],"acceptance_kind":"RAW_OFFICIAL_CHECKER_RECEIPTS",
      "acceptance":definition["acceptance"],"provider":definition["provider"],
      "source":definition["source"],"object":definition["object"],
      "imported_audit_source":definition["audit"],"full_definition_endpoints":7,"full_explicit_inputs":102,
      "genuine_original_intake":BINDING["authorities"]["independent_intake"],
      "source_recompiled":False,"object_replayed":False,"new_native_acceptance":False,
      "definition_new_theorem_credit":0,"trace_restored":False}
    provenance={"source":definition["source"],"object":definition["object"],"original_trace":None,
      "direct_imports":definition["imports"],"original_report_id":None,"original_accepted_key":None,
      "acceptance_kind":"RAW_OFFICIAL_CHECKER_RECEIPTS","original_raw_receipt":receipt,
      "original_compiled_cache_provenance":None,"original_schema_binding":receipt,
      "source_recompiled":False,"object_replayed":False}
    return target["module"],provenance

def restore():
    assert not WORK.exists(),"Fresh original materialization only"
    archive=OLD.archive_index(BINDING["archive"]["id"])
    assert archive["row"]==BINDING["archive"]
    saved=validate_old_intake()
    new_module,new_record=validate_definition(saved)
    bindings=dict(saved["module_bindings"]);assert new_module not in bindings
    bindings[new_module]=new_record
    members={r["module"]:r for r in BINDING["module_members"]}
    assert set(bindings)==set(members)==set(BINDING["selected_original_order"]) and len(bindings)==123
    parser=source_parser();payloads={};external=set()
    for module in BINDING["selected_original_order"]:
        row=bindings[module];member=members[module];parts=[]
        for kind in ("source","object"):
            same_tuple(member[kind],row[kind])
            data=archive_bytes(member[kind],module+" "+kind)
            identity(data,row[kind],module+" original "+kind)
            parts.append(data)
        imports=parser.imports(parts[0].decode("utf-8"))
        assert imports==row["direct_imports"],module
        for dep in imports:
            if dep.startswith("P196."):
                assert dep in bindings and dep not in TARGETS,module+" unbound original import"
            else:
                assert dep.split(".")[0] in {"Init","Lean","Std"}
                external.add(dep)
        trace=None
        if row["original_trace"] is not None:
            assert member["trace"] is not None
            same_tuple(member["trace"],row["original_trace"])
            trace=archive_bytes(member["trace"],module+" retained original trace")
            assert hashlib.sha256(TOOLCHAIN.encode()+parts[1]+trace).hexdigest()==row["original_accepted_key"]
        else:assert member.get("trace") is None
        payloads[module]=(parts[0],parts[1],trace)
    reached=set();active=set()
    def visit(module):
        if module in reached:return
        assert module not in active,"Original import cycle"
        active.add(module)
        for dep in bindings[module]["direct_imports"]:
            if dep.startswith("P196."):visit(dep)
        active.remove(module);reached.add(module)
    for module in BINDING["requested_roots"]:visit(module)
    assert reached==set(bindings),"Exact reachable123 originals only"
    original_bytes=local_bytes(BINDING["historical_intake"],"old122 intake conservation",FILES)
    dest=OUT/"original-transport-history"/"historical122-selected-dependency-intake.json"
    dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(original_bytes)
    for module,row in saved["module_bindings"].items():assert bindings[module]==row
    save("selected-dependency-intake.json",{"status":"EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE",
      "requested_roots":BINDING["requested_roots"],"selected_modules":sorted(bindings),
      "module_bindings":bindings,"toolchain_imports":sorted(external),
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"replay_ledger_written":False,
      "single_recovered_archive":BINDING["archive"],"historical122_intake":BINDING["historical_intake"],
      "new_definition_original":new_module,"definition_new_theorem_credit":0})
    for module,(source,obj,trace) in payloads.items():
        paths=[(module_path(SOURCES,module,".lean"),source),(module_path(OBJECTS,module,".olean"),obj)]
        if trace is not None:paths.append((module_path(OUT/"original-trace-evidence",module,".trace"),trace))
        for path,data in paths:
            assert not path.exists(),str(path)
            path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(data)
    for row in MANIFEST["targets"]:
        dest=module_path(SOURCES,row["module"],".lean");assert not dest.exists()
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(local_bytes(row["source"],row["module"]+" pending source",FILES))
    check_dependencies()
    save("import-intake.json",{"status":"passed","verification_scope":"TARGET_ONLY",
      "selected_modules":sorted(bindings),"selected_bindings_sha256":sha((OUT/"selected-dependency-intake.json").read_bytes()),
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"lake_companions_created":False,
      "replay_ledger_written":False,"one_archive_transport":True,"selected_original_count":123})

def verify():
    sysroot=runtime();active_tree_unchanged();environment=proof_environment()
    executable=ROOT/"lean/.lake/lean4checker/.lake/build/bin/lean4checker"
    identity=json.loads((OUT/"official-checker-identity.json").read_text())
    assert identity["source_commit"]==CHECKER_COMMIT and identity["toolchain"]==TOOLCHAIN
    assert sha(executable.read_bytes())==identity["executable_sha256"]
    lean=str(sysroot/"bin/lean")
    accepted=[]
    for row in MANIFEST["targets"]:
        module=row["module"];name=row["name"]
        source=module_path(SOURCES,module,".lean");object_path=module_path(OBJECTS,module,".olean")
        match(source.read_bytes(),row["source"],module+" new source")
        assert not object_path.exists(),"Target object must be newly compiled in this attempt"
        object_path.parent.mkdir(parents=True,exist_ok=True)
        check_dependencies()
        run("compile-"+name,[lean,"-j1","-s65536","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false",
          "--root="+str(SOURCES),"-o",str(object_path),str(source)],cwd=SOURCES,environment=environment)
        match(source.read_bytes(),row["source"],module+" source after compilation")
        assert object_path.is_file() and not object_path.is_symlink()
        object_pin={"bytes":object_path.stat().st_size,"sha256":sha(object_path.read_bytes())}
        check_dependencies()
        run("official-replay-"+name,[str(executable),module],cwd=SOURCES,environment=environment)
        match(object_path.read_bytes(),object_pin,module+" same-object official replay")
        check_dependencies()
        AUDITS.mkdir(parents=True,exist_ok=True)
        audit_source=AUDITS/("Audit_"+name+".lean")
        shutil.copyfile(ROOT/relative(row["audit"]["path"]),audit_source)
        match(audit_source.read_bytes(),row["audit"],module+" exact imported audit")
        audit_object=AUDITS/("Audit_"+name+".olean")
        log=run("imported-type-audit-"+name,[lean,"-j1","-s65536","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false",
          "--root="+str(AUDITS),"-o",str(audit_object),str(audit_source)],cwd=SOURCES,environment=environment)
        observed=audit_axioms(log,row["endpoints"])
        match(source.read_bytes(),row["source"],module+" source after imported audit")
        match(object_path.read_bytes(),object_pin,module+" same object after imported audit")
        check_dependencies()
        assert sha(executable.read_bytes())==identity["executable_sha256"]
        receipt_files={}
        for stage in ["compile-","official-replay-","imported-type-audit-"]:
            for suffix in [".json",".log"]:
                path=OUT/(stage+name+suffix)
                receipt_files[path.name]={"bytes":path.stat().st_size,"sha256":sha(path.read_bytes())}
        result={"status":"passed","verification_scope":"TARGET_ONLY","module":module,
          "source_commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],"attempt":os.environ["GITHUB_RUN_ATTEMPT"],
          "source":row["source"],"object":object_pin,"endpoints":row["endpoints"],"observed_axioms":observed,
          "official_checker":identity,"actual_stage_receipts":receipt_files,"same_object_preserved":True,
          "imported_audit_source":row["audit"],"audit_object":{"bytes":audit_object.stat().st_size,"sha256":sha(audit_object.read_bytes())},
          "original_dependency_intake_sha256":sha((OUT/"selected-dependency-intake.json").read_bytes()),
          "canonical_active_integration":"BLOCKED_SEPARATE_GATE_REQUIRED","target_lake_trace":None,
          "canonical_accepted_module_key":None,"accepted_dependency_rebuilds":0,"accepted_dependency_replays":0}
        save("acceptance-"+name+".json",result);accepted.append(result)
    active_tree_unchanged();check_dependencies()
    assert [r["module"] for r in accepted]==TARGETS and sum(len(r["endpoints"]) for r in accepted)==18
    save("acceptance.json",{"status":"passed","verification_scope":"TARGET_ONLY","source_commit":os.environ["GITHUB_SHA"],
      "base":MANIFEST["base_commit"],"targets":TARGETS,"modules":accepted,"endpoint_count":18,
      "fresh_target_compilations":15,"fresh_target_official_replays":15,"explicit_imported_type_audits":18,
      "fresh_target_imported_audit_processes":15,"explicit_imported_type_examples":18,
      "theorem_endpoints":18,"relocated_definition_endpoints":0,"relocated_definition_new_theorem_credit":0,
      "full_explicit_audit_arguments":146,
      "canonical_verifier_invoked":False,"canonical_active_integration":"BLOCKED_SEPARATE_GATE_REQUIRED",
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"p196":"UNRESOLVED"})


def collect():
    controls=[HERE/"run_gate.py",HERE/"persist.py",HERE/"gate_manifest.json",HERE/"target-registry.json"]
    controls.extend(ROOT/relative(p["path"]) for p in HISTORICAL_PINS.values())
    controls.extend(ROOT/relative(p["path"]) for p in (CONTRACT_PIN,MANIFEST["recovery_binding"]))
    controls.extend(ROOT/relative(r[label]["path"]) for r in MANIFEST["targets"] for label in ("source","audit"))
    for path in controls:
        if path.is_file() and not path.is_symlink():
            dest=OUT/"actual-controls"/path.relative_to(ROOT)
            dest.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(path,dest)
    if (OUT/"selected-dependency-intake.json").exists():
        try:
            intake=check_dependencies();active_tree_unchanged()
            save("import-postcheck.json",{"status":"passed","selected_modules":intake["selected_modules"],
              "verification_scope":"TARGET_ONLY","canonical_active_tree_changed":False})
        except Exception as exc:
            save("import-postcheck.json",{"status":"failed","error":str(exc)})
            for path in list(OUT.glob("acceptance*.json")):
                path.rename(path.with_name(path.stem+"-invalidated.json"))
    executable=ROOT/"lean/.lake/lean4checker/.lake/build/bin/lean4checker"
    omission={"status":"DUPLICATE_TOOLING_EXECUTABLE_NOT_COPIED","expected_source_commit":CHECKER_COMMIT,
      "identity_receipt":"official-checker-identity.json","build_log":"official-checker-build.log",
      "mathematical_files_omitted":[],"scope":"Only duplicate official checker executable bytes are omitted."}
    if executable.is_file():omission.update(binary_bytes=executable.stat().st_size,binary_sha256=sha(executable.read_bytes()))
    else:omission["status"]="TOOLING_EXECUTABLE_NOT_AVAILABLE"
    save("tooling-byte-omission.json",omission)
    save("SHA256SUMS.json",{str(p.relative_to(OUT)):{"bytes":p.stat().st_size,"sha256":sha(p.read_bytes())}
      for p in sorted(OUT.rglob("*")) if p.is_file() and not p.is_symlink() and p.name!="SHA256SUMS.json"})
    print(json.dumps({"evidence_directory":str(OUT),"verification_scope":"TARGET_ONLY",
      "mathematical_acceptance_present":(OUT/"acceptance.json").exists(),"p196":"UNRESOLVED"}),flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("stage",choices=["preflight","restore","official_checker","verify","collect"])
    args=parser.parse_args()
    try:
        c321_binding()
        with current_context():
            {"preflight":preflight,"restore":restore,"official_checker":official_checker,
             "verify":verify,"collect":collect}[args.stage]()
    except Exception as exc:
        save(args.stage+"-failure.json",{"status":"blocked" if str(exc).startswith("LAUNCH_BLOCKED:") else "failed",
          "stage":args.stage,"exception":type(exc).__name__,"message":str(exc),"verification_scope":"TARGET_ONLY"})
        raise
