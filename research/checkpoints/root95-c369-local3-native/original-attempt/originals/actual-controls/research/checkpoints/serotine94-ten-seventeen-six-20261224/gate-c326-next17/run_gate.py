#!/usr/bin/env python3
"""Separate next17 gate; restore134 exact originals from the current partial10 archive."""
import argparse, contextlib, hashlib, importlib.util, json, os, pathlib, re, shutil, subprocess
ROOT=pathlib.Path(os.environ["GITHUB_WORKSPACE"]).resolve()
HERE=pathlib.Path(__file__).resolve().parent
OUT=pathlib.Path(os.environ["RUNNER_TEMP"])/"r94-evidence"
OUT.mkdir(parents=True,exist_ok=True)
PREVIOUS_PINS=json.loads("{\"runner\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c322-remaining14/run_gate.py\",\"blob\":\"3db00852096c4b63b11001376f5a219c56db0e22\",\"bytes\":36364,\"sha256\":\"0ff1cd2a8da6d4d061e9b34813948396ec25d742ab156118a6cceafbc72e774c\"},\"manifest\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c322-remaining14/gate_manifest.json\",\"blob\":\"ca3cf11b0e848e5feb35261fe940a98c84155bdb\",\"bytes\":163952,\"sha256\":\"08443a47d9affca051fa1562aa841dcfb0fa716b2cfe3a20fac58d927320acfa\"},\"READY\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c322-remaining14/dependency-carriers.json\",\"blob\":\"89d4a8f7864b5056d59a1ec345d055bb7fdf21ad\",\"bytes\":137840,\"sha256\":\"c6c22ebb3939840d89ab291ffc3f3aeeda2345bf9b211d32e591944513d8fb12\"},\"registry\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c322-remaining14/target-registry.json\",\"blob\":\"aadeb33a887dc76541ebf8828834440e72f959f2\",\"bytes\":6475,\"sha256\":\"f6c6062eab64a21f396b5a548cb9bf45481800d672f5d709d1487d0dddab4c5c\"},\"persist\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c322-remaining14/persist.py\",\"blob\":\"e752d285ac1b85b1d959606bd0ed28bfca744eac\",\"bytes\":10795,\"sha256\":\"cdc867ce1c93041c2ddbeb9d2bf4bb31b5983323fd68e9bffd829c304d5e26f2\"},\"workflow\":{\"path\":\".github/workflows/serotine94-c322-remaining14.yml\",\"blob\":\"77116fc6238c7109545e2a20f9396fa60fa30200\",\"bytes\":13691,\"sha256\":\"ca16b1e4b19e1e0cd2b21d7041f3649449e7d2f6e67dc243bb814f6532c9268f\"}}")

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

for _name,_pin in PREVIOUS_PINS.items():
    local_bytes(_pin,"literal previous14 "+_name)
_prior_manifest_sha=os.environ.get("P196_EXPECTED_MANIFEST_SHA256")
try:
    os.environ["P196_EXPECTED_MANIFEST_SHA256"]=PREVIOUS_PINS["manifest"]["sha256"]
    _spec=importlib.util.spec_from_file_location("r94_c326_literal_previous14",ROOT/relative(PREVIOUS_PINS["runner"]["path"]))
    assert _spec is not None and _spec.loader is not None
    PREVIOUS=importlib.util.module_from_spec(_spec)
    _spec.loader.exec_module(PREVIOUS)
finally:
    if _prior_manifest_sha is None:os.environ.pop("P196_EXPECTED_MANIFEST_SHA256",None)
    else:os.environ["P196_EXPECTED_MANIFEST_SHA256"]=_prior_manifest_sha
OLD=PREVIOUS.OLD
OLD_MANIFEST,OLD_BINDING,OLD_TARGETS=PREVIOUS.MANIFEST,PREVIOUS.BINDING,PREVIOUS.TARGETS
assert OLD_MANIFEST==local_json(PREVIOUS_PINS["manifest"],"previous actual14 manifest")
assert OLD_BINDING==local_json(PREVIOUS_PINS["READY"],"previous actual124 binding")
_MANIFEST_RAW=(HERE/"gate_manifest.json").read_bytes()
assert hashlib.sha256(_MANIFEST_RAW).hexdigest()==os.environ["P196_EXPECTED_MANIFEST_SHA256"]
MANIFEST=json.loads(_MANIFEST_RAW)
FILES={r["path"]:r for r in MANIFEST["files"]}
assert len(FILES)==len(MANIFEST["files"])
CONTRACT_PIN=MANIFEST["contract"]
CONTRACT=local_json(CONTRACT_PIN,"complete c326 contract",FILES)
BINDING=local_json(MANIFEST["recovery_binding"],"exact current134 binding",FILES)
assert json.loads((HERE/"dependency-carriers.json").read_bytes())==BINDING
TARGETS=[r["module"] for r in MANIFEST["targets"]]
WORK=OUT/"target-work";SOURCES=WORK/"sources";OBJECTS=WORK/"objects";AUDITS=WORK/"audits"
TOOLCHAIN=OLD.TOOLCHAIN;CHECKER_COMMIT=OLD.CHECKER_COMMIT
for _name in ("module_path","match","sha","save","check_dependencies","run","runtime","official_checker",
              "proof_environment","audit_axioms","active_tree_unchanged","source_parser"):
    globals()[_name]=getattr(OLD,_name)
HISTORICAL_PINS={**PREVIOUS.HISTORICAL_PINS,**{"previous14_"+k:v for k,v in PREVIOUS_PINS.items()}}

@contextlib.contextmanager
def historical_context():
    current=(PREVIOUS.OUT,OLD.OUT)
    try:
        PREVIOUS.OUT=OUT/"historical14-validation"
        PREVIOUS.OUT.mkdir(parents=True,exist_ok=True)
        OLD.OUT=PREVIOUS.OUT
        yield
    finally:
        PREVIOUS.OUT,OLD.OUT=current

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

def archive_bytes(pin,label):
    assert pin["archive_id"]==BINDING["archive"]["id"] and pin.get("member"),label
    data,actual=OLD.read_member(pin)
    assert actual["member"]==pin["member"],label
    identity(data,pin,label)
    return data

def archive_json(pin,label):
    return json.loads(archive_bytes(pin,label))

def c326_binding():
    assert MANIFEST["schema"]=="P196_C326_NEXT17_ORIGINAL134_ACTUAL_V1"
    assert MANIFEST["verification_scope"]=="TARGET_ONLY"
    assert MANIFEST["canonical_active_integration"]=="BLOCKED_SEPARATE_GATE_REQUIRED"
    assert MANIFEST["external_activation_gate"]=="GENUINE_ACTUAL_FINAL_REQUIRED_NO_SELF_REFERENTIAL_RECEIPT"
    assert CONTRACT["schema"]=="P196_C326_NEXT17_ORIGINAL134_SEPARATE_WRAPPER_CONTRACT_V1"
    assert MANIFEST["targets"]==CONTRACT["targets"] and len(TARGETS)==17
    assert sum(len(r["endpoints"]) for r in MANIFEST["targets"])==24
    assert sum(r["full_explicit_inputs"] for r in MANIFEST["targets"])==216
    assert MANIFEST["execution"]==CONTRACT["execution"]
    for key in ("base_commit","finite_branch","runtime","policy","source_parser"):
        assert MANIFEST[key]==OLD_MANIFEST[key],"unchanged "+key
    assert CONTRACT["historical"]["previous_controls"]==PREVIOUS_PINS
    assert CONTRACT["previous_successful_targets"]==OLD_MANIFEST["targets"][:10]
    residual=json.loads(json.dumps(MANIFEST["targets"][:4]))
    residual[0]=CONTRACT["historical_residual_targets"][0]
    assert CONTRACT["historical_residual_targets"]==OLD_MANIFEST["targets"][10:]
    for i in range(1,4):
        for key in ("module","name","source","audit","imports","endpoints","full_explicit_inputs"):
            assert residual[i][key]==OLD_MANIFEST["targets"][10+i][key]
    repair=CONTRACT["residual_source_audit_overlay"]
    assert repair["before_source"]==OLD_MANIFEST["targets"][10]["source"]
    assert repair["before_audit"]==OLD_MANIFEST["targets"][10]["audit"]
    assert repair["after_source"]==MANIFEST["targets"][0]["source"]
    assert repair["after_audit"]==MANIFEST["targets"][0]["audit"]
    for name,pin in HISTORICAL_PINS.items():
        local_bytes(pin,"literal historical "+name,FILES)
    with historical_context():
        PREVIOUS.c322_binding()
    assert PREVIOUS.MANIFEST is OLD_MANIFEST and PREVIOUS.BINDING is OLD_BINDING
    selection=local_json(CONTRACT["source_selection"],"frozen complete17 source selection",FILES)
    assert selection["scope"]["pending_modules"]==17
    assert selection["scope"]["theorem_endpoints"]==24 and selection["scope"]["full_explicit_inputs"]==216
    assert len(selection["ordered_targets"])==17
    for row,frozen in zip(MANIFEST["targets"],selection["ordered_targets"]):
        for key in ("module","source","audit","imports"):
            assert row[key]==frozen[key]
        assert row["endpoints"]==[r["public_endpoint"] for r in frozen["endpoints"]]
        assert row["full_explicit_inputs"]==frozen["full_explicit_input_count"]
        assert frozen["native_acceptance"] is None
    assert BINDING["schema"]=="P196_C326_ORIGINAL134_SINGLE_ARCHIVE_BINDING_V1"
    assert BINDING["status"]=="READY_EXACT134_ORIGINALS_NO_REBUILD"
    assert BINDING["actual_admission_bound"] is True and BINDING["required_pending_bindings"]==[]
    assert BINDING["scope"]==CONTRACT["scope"]
    assert BINDING["accepted_original_count"]==134
    assert BINDING["historical_original_count"]==124 and BINDING["new_original_count"]==10
    assert BINDING["accepted_source_rebuilds"]==BINDING["accepted_object_replays"]==0
    assert BINDING["original_endpoint_calls"]==0
    archive=BINDING["archive"]
    assert archive["format"]=="tar.gz" and archive.get("parent") is None
    assert archive["bytes"]==31357794 and archive["sha256"]=="fd193d1b58276c9161fa7217774404715c3aa2243a13c3b5c1f36fcd4df9409b"
    assert len(archive["parts"])==8 and sum(p["bytes"] for p in archive["parts"])==archive["bytes"]
    assert len({p["path"] for p in archive["parts"]})==8
    for i,pin in enumerate(archive["parts"]):
        assert pin["index"]==i and pin["offset"]==sum(p["bytes"] for p in archive["parts"][:i])
        assert pin["path"] in FILES
        same_tuple(FILES[pin["path"]],pin)
    assert BINDING["selected_original_order"]==CONTRACT["graph"]["accepted_topological_order"]
    assert BINDING["requested_roots"]==CONTRACT["graph"]["requested_roots"]
    assert [r["module"] for r in BINDING["module_members"]]==BINDING["selected_original_order"]
    assert len(BINDING["module_members"])==len(set(BINDING["selected_original_order"]))==134
    assert all(r[k]["archive_id"]==archive["id"] and r[k].get("member") for r in BINDING["module_members"] for k in ("source","object"))
    assert sum(r.get("trace") is not None for r in BINDING["module_members"])==2
    provider=authority(BINDING["authorities"]["provider"],"actual complete134 provider")
    peer=authority(BINDING["authorities"]["independent_intake"],"actual original134 independent intake")
    root=authority(BINDING["authorities"]["root_composition"],"actual original134 root composition")
    assert provider["schema"]=="R94_C324_ORIGINAL134_INCREMENTAL_RESTORATION_PROVIDER_V1"
    assert provider["status"]=="TEN_NEW_ORIGINALS_ADMITTED_RESTORE_ONLY_OVERALL_RUN_FAILED"
    assert provider["accepted_original_count"]==134 and provider["historical_original_count"]==124
    assert provider["new_original_count"]==10 and provider["independent_intake"] is None
    assert provider["selected_original_order"]==BINDING["selected_original_order"]
    assert provider["requested_roots"]==BINDING["requested_roots"]
    assert provider["archive"]==archive and provider["module_members"]==BINDING["module_members"]
    assert provider["new_originals"]==BINDING["new_originals"]
    assert provider["prior_provider"]==OLD_BINDING["authorities"]["provider"]["pin"]
    prior=local_json(provider["prior_provider"],"whole literal124 provider",FILES)
    assert {k:provider["original_records"][k] for k in prior["selected_original_order"]}==prior["original_records"]
    assert provider["inverse"]["old_module_members"]==prior["module_members"]
    assert provider["inverse"]["old_archive"]==prior["archive"]
    assert provider["inverse"]["old_selected_original_order"]==prior["selected_original_order"]
    assert provider["old_original_rebuilds"]==provider["old_original_replays"]==0
    assert peer["reviewed_provider"]==BINDING["authorities"]["provider"]["pin"]
    same_tuple(root["provider"],BINDING["authorities"]["provider"]["pin"])
    same_tuple(root["peer"],BINDING["authorities"]["independent_intake"]["pin"])
    assert peer["accepted_module_names"]==[r["module"] for r in BINDING["new_originals"]]
    assert [r["module"] for r in BINDING["new_originals"]]==[r["module"] for r in OLD_MANIFEST["targets"][:10]]
    assert not set(TARGETS)&set(BINDING["selected_original_order"])
    records=provider["original_records"]
    assert set(records)==set(BINDING["selected_original_order"]) and len(records)==134
    members={r["module"]:r for r in BINDING["module_members"]}
    imports={r["module"]:r["imports"] for r in CONTRACT["graph"]["nodes"]}
    assert len(imports)==151 and len(CONTRACT["graph"]["project_edges"])==252
    for module,row in records.items():
        for key in ("source","object"):
            same_tuple(row[key],members[module][key])
        assert row["direct_imports"]==imports[module]
        assert row["source_recompiled"] is False and row["object_replayed"] is False
    assert len(CONTRACT["source_authorities"])==17
    for row,spec in zip(MANIFEST["targets"],CONTRACT["source_authorities"]):
        assert spec["module"]==row["module"] and spec["source"]==row["source"] and spec["audit"]==row["audit"]
        authority(spec,"genuine source authority "+row["module"])
    data=authority(MANIFEST["independent_DATA"],"genuine c326 whole DATA")
    assert data["genuine_independent_DATA"] is True and data["whole_DATA"] is True
    assert data["all_checks_pass"] is True and data["blocking_findings"]==[] and data["subject_corrections"]==[]
    assert data["scope"]==CONTRACT["scope"]
    same_tuple(data["reviewed_wrapper"],FILES[str(HERE.relative_to(ROOT)/"run_gate.py")])
    assert data["reviewed_contract"]==CONTRACT_PIN
    assert data["reviewed_recovery_binding"]==MANIFEST["recovery_binding"]
    save("c326-current-binding.json",{"status":"passed","scope":CONTRACT["scope"],
      "old14_and_older_controls_literal":True,"complete_previous_binding_invoked":True,
      "single_archive_transport":archive,"historical_originals":124,"new_originals":10,
      "fresh_target_modules":17,"accepted_source_rebuilds":0,"accepted_object_replays":0,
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
    assert registry["full_explicit_inputs"]==216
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
      "source_commit":os.environ["GITHUB_SHA"],"fresh_modules":17,"endpoints":24,"full_explicit_inputs":216,
      "restore_only_originals":134,"historical_originals":124,"new_originals":10,"successful_definition_originals":1,"new_clock_originals":0,
      "definition_new_theorem_credit":0,"canonical_active_tree_changed":False})

def validate_previous_intake():
    saved=local_json(BINDING["historical124"]["intake"],"original previous124 intake",FILES)
    assert saved==archive_json(BINDING["historical124"]["intake_member"],"archived previous124 intake")
    assert saved["status"]=="EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE"
    assert saved["accepted_dependency_rebuilds"]==saved["accepted_dependency_replays"]==0
    assert saved["replay_ledger_written"] is False
    assert set(saved["module_bindings"])==set(saved["selected_modules"])==set(OLD_BINDING["selected_original_order"])
    assert len(saved["module_bindings"])==124
    assert saved["single_recovered_archive"]==OLD_BINDING["archive"]
    assert saved["historical123_intake"]==OLD_BINDING["historical123"]["intake"]
    assert saved["new_clock_original"]==OLD_BINDING["clock"]["module"]
    assert saved["accepted_clock_recompiled"] is False and saved["accepted_clock_replayed"] is False
    previous_members={r["module"]:r for r in OLD_BINDING["module_members"]}
    imports={r["module"]:r["imports"] for r in CONTRACT["graph"]["nodes"]}
    provider=local_json(BINDING["authorities"]["provider"]["pin"],"actual134 original provider",FILES)
    clock=OLD_BINDING["clock"]["module"]
    for module,row in saved["module_bindings"].items():
        original=provider["original_records"][module]
        if module==clock:
            assert original["acceptance_kind"]=="C321_ORIGINAL_STRICT_CLOCK_TARGET"
            assert row["acceptance_kind"]=="RAW_OFFICIAL_CHECKER_RECEIPTS"
            assert row["original_raw_receipt"]["complete_original_provider_record"]==original
            assert row["original_schema_binding"]==row["original_raw_receipt"]
            assert row["original_raw_receipt"]["acceptance"]==OLD_BINDING["clock"]["acceptance"]
            assert row["original_raw_receipt"]["status"]=="passed"
            assert row["original_raw_receipt"]["new_native_acceptance"] is False
            assert row["original_raw_receipt"]["source_recompiled"] is False
            assert row["original_raw_receipt"]["object_replayed"] is False
        else:
            assert original==row
        assert row["source_recompiled"] is False and row["object_replayed"] is False
        assert row["direct_imports"]==imports[module]
        for key in ("source","object"):
            same_tuple(row[key],previous_members[module][key])
            same_tuple(row[key],original[key])
        previous_trace=previous_members[module].get("trace")
        if previous_trace is None:
            assert row["original_trace"] is None and row["original_accepted_key"] is None
        else:
            same_tuple(row["original_trace"],previous_trace)
            assert row["original_accepted_key"] is not None
    for key in ("preflight","postcheck"):
        doc=local_json(BINDING["historical124"][key],"previous124 "+key,FILES)
        assert doc==archive_json(BINDING["historical124"][key+"_member"],"archived previous124 "+key)
        assert doc["status"]=="passed"
    return saved

def validate_new_originals(saved):
    provider=local_json(BINDING["authorities"]["provider"]["pin"],"actual134 original provider",FILES)
    original_runtime=archive_json(BINDING["runtime_identity_member"],"original official runtime identity")
    assert original_runtime["files"]=={
      "bin/lean":OLD_MANIFEST["runtime"]["compiler_sha256"],
      "lib/lean/libleanshared.so":OLD_MANIFEST["runtime"]["libleanshared_sha256"]}
    assert original_runtime["version"]=="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"
    original_download=archive_json(BINDING["runtime_download_member"],"original official runtime archive")
    assert original_download["archive_bytes"]==343842845
    assert original_download["archive_sha256"]=="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"
    checker=archive_json(BINDING["official_checker_member"],"original official checker identity")
    assert checker["source_commit"]==CHECKER_COMMIT and checker["toolchain"]==TOOLCHAIN
    new_bindings={}
    for target,row in zip(OLD_MANIFEST["targets"][:10],BINDING["new_originals"]):
        module=target["module"]
        assert row["module"]==module and module not in saved["module_bindings"]
        assert row["source"]==target["source"] and row["audit"]==target["audit"]
        assert row["endpoints"]==target["endpoints"] and row["full_explicit_inputs"]==target["full_explicit_inputs"]
        transport=BINDING["new_original_transport"][module]
        acceptance=local_json(row["acceptance"],"original acceptance "+module,FILES)
        assert acceptance==archive_json(transport["acceptance_member"],"archived acceptance "+module)
        assert acceptance["status"]=="passed" and acceptance["verification_scope"]=="TARGET_ONLY"
        assert acceptance["source_commit"]=="eee96ae444b7662ac67bd3025813059fcc303487"
        assert str(acceptance["run_id"])=="52507737231" and str(acceptance["attempt"])=="1"
        assert acceptance["module"]==module and acceptance["source"]==target["source"]
        assert acceptance["imported_audit_source"]==target["audit"] and acceptance["endpoints"]==target["endpoints"]
        assert acceptance["same_object_preserved"] is True
        assert acceptance["target_lake_trace"] is None and acceptance["canonical_accepted_module_key"] is None
        assert acceptance["accepted_dependency_rebuilds"]==acceptance["accepted_dependency_replays"]==0
        assert acceptance["original_dependency_intake_sha256"]==BINDING["historical124"]["intake"]["sha256"]
        same_tuple(acceptance["object"],row["object"])
        identity(archive_bytes(transport["source_member"],"original source "+module),target["source"],"original source identity "+module)
        identity(archive_bytes(transport["audit_member"],"original full imported audit "+module),target["audit"],"original audit identity "+module)
        same_tuple(transport["audit_object_member"],acceptance["audit_object"])
        archive_bytes(transport["audit_object_member"],"original imported audit object "+module)
        assert acceptance["official_checker"]==checker
        names=["compile-"+target["name"],"official-replay-"+target["name"],"imported-type-audit-"+target["name"]]
        assert set(transport["stages"])==set(names)
        for name in names:
            pins=transport["stages"][name]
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
                assert len(command)==2 and command[1]==module
            else:
                for flag in ("-j1","-s65536","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false"):
                    assert flag in command,name+" strict flag "+flag
                assert "-o" in command and any(x.startswith("--root=") for x in command)
            if name.startswith("imported-type-audit-"):
                assert audit_axioms(log.decode("utf-8"),target["endpoints"])==acceptance["observed_axioms"]
        original=provider["original_records"][module]
        assert original["acceptance_kind"]=="C324_ORIGINAL_STRICT_TARGET"
        assert original["original_raw_receipt"]==acceptance and original["original_acceptance_pin"]==row["acceptance"]
        assert original["direct_imports"]==target["imports"]
        assert original["source_recompiled"] is False and original["object_replayed"] is False
        assert original["original_trace"] is None
        same_tuple(original["source"],row["source"]);same_tuple(original["object"],row["object"])
        receipt={"status":"passed","module":module,"acceptance_kind":"RAW_OFFICIAL_CHECKER_RECEIPTS",
          "acceptance":row["acceptance"],"provider":BINDING["authorities"]["provider"]["pin"],
          "source":row["source"],"object":row["object"],"imported_audit_source":row["audit"],
          "full_theorem_endpoints":len(row["endpoints"]),"full_explicit_inputs":row["full_explicit_inputs"],
          "genuine_original_intake":BINDING["authorities"]["independent_intake"],
          "source_recompiled":False,"object_replayed":False,"new_native_acceptance":False,
          "trace_restored":False,"complete_original_provider_record":original}
        new_bindings[module]={"source":row["source"],"object":row["object"],"original_trace":None,
          "direct_imports":target["imports"],"original_report_id":None,"original_accepted_key":None,
          "acceptance_kind":"RAW_OFFICIAL_CHECKER_RECEIPTS","original_raw_receipt":receipt,
          "original_compiled_cache_provenance":None,"original_schema_binding":receipt,
          "source_recompiled":False,"object_replayed":False}
    assert len(new_bindings)==10
    return new_bindings

def restore():
    assert not WORK.exists(),"Fresh original materialization only"
    archive=OLD.archive_index(BINDING["archive"]["id"])
    assert archive["row"]==BINDING["archive"]
    saved=validate_previous_intake()
    new_bindings=validate_new_originals(saved)
    bindings=dict(saved["module_bindings"]);assert not set(bindings)&set(new_bindings)
    bindings.update(new_bindings)
    members={r["module"]:r for r in BINDING["module_members"]}
    assert set(bindings)==set(members)==set(BINDING["selected_original_order"]) and len(bindings)==134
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
    assert reached==set(bindings),"Exact reachable134 originals only"
    original_bytes=local_bytes(BINDING["historical124"]["intake"],"previous124 intake conservation",FILES)
    dest=OUT/"original-transport-history"/"historical124-selected-dependency-intake.json"
    dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(original_bytes)
    for module,row in saved["module_bindings"].items():assert bindings[module]==row
    save("selected-dependency-intake.json",{"status":"EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE",
      "requested_roots":BINDING["requested_roots"],"selected_modules":sorted(bindings),
      "module_bindings":bindings,"toolchain_imports":sorted(external),
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"replay_ledger_written":False,
      "single_recovered_archive":BINDING["archive"],"historical124_intake":BINDING["historical124"]["intake"],
      "new_original_modules":list(new_bindings),"new_original_count":10,
      "accepted_original_sources_recompiled":False,"accepted_original_objects_replayed":False})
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
      "replay_ledger_written":False,"one_archive_transport":True,"selected_original_count":134})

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
    assert [r["module"] for r in accepted]==TARGETS and sum(len(r["endpoints"]) for r in accepted)==24
    save("acceptance.json",{"status":"passed","verification_scope":"TARGET_ONLY","source_commit":os.environ["GITHUB_SHA"],
      "base":MANIFEST["base_commit"],"targets":TARGETS,"modules":accepted,"endpoint_count":24,
      "fresh_target_compilations":17,"fresh_target_official_replays":17,"explicit_imported_type_audits":24,
      "fresh_target_imported_audit_processes":17,"explicit_imported_type_examples":24,
      "theorem_endpoints":24,"relocated_definition_endpoints":0,"relocated_definition_new_theorem_credit":0,
      "full_explicit_audit_arguments":216,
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
        c326_binding()
        with current_context():
            {"preflight":preflight,"restore":restore,"official_checker":official_checker,
             "verify":verify,"collect":collect}[args.stage]()
    except Exception as exc:
        save(args.stage+"-failure.json",{"status":"blocked" if str(exc).startswith("LAUNCH_BLOCKED:") else "failed",
          "stage":args.stage,"exception":type(exc).__name__,"message":str(exc),"verification_scope":"TARGET_ONLY"})
        raise
