#!/usr/bin/env python3
"""Separate next12 gate; restore159 exact originals from one pinned archive group."""
import argparse, contextlib, hashlib, importlib.util, json, os, pathlib, re, shutil, subprocess
ROOT=pathlib.Path(os.environ["GITHUB_WORKSPACE"]).resolve()
HERE=pathlib.Path(__file__).resolve().parent
OUT=pathlib.Path(os.environ["RUNNER_TEMP"])/"r94-evidence"
OUT.mkdir(parents=True,exist_ok=True)
PREVIOUS_PINS=json.loads("{\"runner\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c326-next17/run_gate.py\",\"blob\":\"0ba338310d38fa6e6a70b8bbcb470b3591193ccc\",\"bytes\":39968,\"sha256\":\"4ebbf26afde2141f70278ab2dad544aff212d4450289494a985f6cd4d11129ca\"},\"READY\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c326-next17/dependency-carriers.json\",\"blob\":\"e49bd8e4c3940df7a833a831fef5e2d7807cdb42\",\"bytes\":322859,\"sha256\":\"75ce1703961ef73f36f5de8acace899814332c9a698a6a2f7731586e3eb8b4cb\"},\"registry\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c326-next17/target-registry.json\",\"blob\":\"29e80c9b52a4149c70bfbf940a183237240f1934\",\"bytes\":9289,\"sha256\":\"611db3db1e0c3a1f0f730b2f3c15ff4dde789bcfde13c14b1af51b4df7345718\"},\"persist\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c326-next17/persist.py\",\"blob\":\"c68a31b14a00bbdd5f68e4a51684dc6742d3c5d0\",\"bytes\":10772,\"sha256\":\"d17627b00562ba407e2090283fb56a4e6a4eb893c945e00cf2bfec46e0e1a7d7\"},\"manifest\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c326-next17/gate_manifest.json\",\"blob\":\"99f4b55c6823524b58e33364871343fc3f5934e3\",\"bytes\":191745,\"sha256\":\"3ab28d3da62350285efb112b40a063e8431d7c5a2e374d51abecce7a7a7e9cab\"},\"workflow\":{\"path\":\".github/workflows/serotine94-c326-next17.yml\",\"blob\":\"95f73940c3fbfbf13267eaa803359799a5e96d90\",\"bytes\":14610,\"sha256\":\"3cafa5ed580c5afa651a91b750d41665c2b0f970b86fe6c11b40218acccb9b9d\"}}")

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
    local_bytes(_pin,"literal previous17 "+_name)
_prior_manifest_sha=os.environ.get("P196_EXPECTED_MANIFEST_SHA256")
try:
    os.environ["P196_EXPECTED_MANIFEST_SHA256"]=PREVIOUS_PINS["manifest"]["sha256"]
    _spec=importlib.util.spec_from_file_location("r94_c329_literal_previous17",ROOT/relative(PREVIOUS_PINS["runner"]["path"]))
    assert _spec is not None and _spec.loader is not None
    PREVIOUS=importlib.util.module_from_spec(_spec)
    _spec.loader.exec_module(PREVIOUS)
finally:
    if _prior_manifest_sha is None:os.environ.pop("P196_EXPECTED_MANIFEST_SHA256",None)
    else:os.environ["P196_EXPECTED_MANIFEST_SHA256"]=_prior_manifest_sha
OLD=PREVIOUS.OLD
OLD_MANIFEST,OLD_BINDING,OLD_TARGETS=PREVIOUS.MANIFEST,PREVIOUS.BINDING,PREVIOUS.TARGETS
assert OLD_MANIFEST==local_json(PREVIOUS_PINS["manifest"],"previous actual17 R2 manifest")
assert OLD_BINDING==local_json(PREVIOUS_PINS["READY"],"previous actual134 binding")
_MANIFEST_RAW=(HERE/"gate_manifest.json").read_bytes()
assert hashlib.sha256(_MANIFEST_RAW).hexdigest()==os.environ["P196_EXPECTED_MANIFEST_SHA256"]
MANIFEST=json.loads(_MANIFEST_RAW)
FILES={r["path"]:r for r in MANIFEST["files"]}
assert len(FILES)==len(MANIFEST["files"])
CONTRACT_PIN=MANIFEST["contract"]
CONTRACT=local_json(CONTRACT_PIN,"complete c351 contract",FILES)
BINDING=local_json(MANIFEST["recovery_binding"],"exact current159 binding",FILES)
assert json.loads((HERE/"dependency-carriers.json").read_bytes())==BINDING
BASE26_MANIFEST=local_json(CONTRACT["previous_native26_manifest"],"literal previous26 actual manifest",FILES)
BASE26_CONTRACT=local_json(CONTRACT["previous_native26_contract"],"literal previous26 contract",FILES)
BASE142_BINDING=local_json(BINDING["prior142_binding"],"literal previous142 binding",FILES)
BASE24_MANIFEST=local_json(CONTRACT["previous_native24_manifest"],"literal previous24 actual manifest",FILES)
BASE24_CONTRACT=local_json(BASE24_MANIFEST["contract"],"literal previous24 contract",FILES)
BASE144_BINDING=local_json(BINDING["prior144_binding"],"literal previous144 binding",FILES)
BASE21_MANIFEST=local_json(CONTRACT["previous_native21_manifest"],"literal previous21 actual manifest",FILES)
BASE21_CONTRACT=local_json(BASE21_MANIFEST["contract"],"literal previous21 contract",FILES)
BASE147_BINDING=local_json(BINDING["prior147_binding"],"literal previous147 binding",FILES)
BASE19_MANIFEST=local_json(CONTRACT["previous_native19_manifest"],"literal previous19 actual manifest",FILES)
BASE19_CONTRACT=local_json(BASE19_MANIFEST["contract"],"literal previous19 contract",FILES)
BASE149_BINDING=local_json(BINDING["prior149_binding"],"literal previous149 binding",FILES)
BASE18_MANIFEST=local_json(CONTRACT["previous_native18_manifest"],"literal previous18 actual manifest",FILES)
BASE18_CONTRACT=local_json(BASE18_MANIFEST["contract"],"literal previous18 contract",FILES)
BASE150_BINDING=local_json(BINDING["prior150_binding"],"literal previous150 binding",FILES)
BASE15_MANIFEST=local_json(CONTRACT["previous_native15_manifest"],"literal previous15 actual manifest",FILES)
BASE15_CONTRACT=local_json(BASE15_MANIFEST["contract"],"literal previous15 contract",FILES)
BASE153_BINDING=local_json(BINDING["prior153_binding"],"literal previous153 binding",FILES)
BASE12_MANIFEST=local_json(CONTRACT["previous_native12_manifest"],"literal previous12 actual manifest",FILES)
BASE12_CONTRACT=local_json(CONTRACT["previous_native12_contract"],"literal previous12 contract",FILES)
BASE159_BINDING=BINDING
TARGETS=[r["module"] for r in MANIFEST["targets"]]
WORK=OUT/"target-work";SOURCES=WORK/"sources";OBJECTS=WORK/"objects";AUDITS=WORK/"audits"
TOOLCHAIN=OLD.TOOLCHAIN;CHECKER_COMMIT=OLD.CHECKER_COMMIT
for _name in ("module_path","match","sha","save","check_dependencies","run","runtime","official_checker",
              "proof_environment","audit_axioms","active_tree_unchanged","source_parser"):
    globals()[_name]=getattr(OLD,_name)
HISTORICAL_PINS={**PREVIOUS.HISTORICAL_PINS,**{"previous17_"+k:v for k,v in PREVIOUS_PINS.items()}}

@contextlib.contextmanager
def historical_context():
    current=(PREVIOUS.OUT,OLD.OUT)
    try:
        PREVIOUS.OUT=OUT/"historical17-validation"
        PREVIOUS.OUT.mkdir(parents=True,exist_ok=True)
        OLD.OUT=PREVIOUS.OUT
        yield
    finally:
        PREVIOUS.OUT,OLD.OUT=current

@contextlib.contextmanager
def current_context():
    current=(OLD.MANIFEST,OLD.DEPS,OLD.TARGETS,OLD.OUT,OLD.WORK,OLD.SOURCES,OLD.OBJECTS,OLD.AUDITS,OLD.ARCHIVES)
    try:
        OLD.MANIFEST,OLD.DEPS,OLD.TARGETS=MANIFEST,{"archives":BINDING["archives"],"raw_intakes":BINDING["raw_intakes"]},TARGETS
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
    assert pin["archive_id"] in {r["id"] for r in BINDING["archives"]} and pin.get("member"),label
    data,actual=OLD.read_member(pin)
    assert actual["member"]==pin["member"],label
    identity(data,pin,label)
    return data

def archive_json(pin,label):
    return json.loads(archive_bytes(pin,label))

def c332_binding():
    assert MANIFEST["schema"]=="P196_C332_REMAINING24_ORIGINAL144_ACTUAL_V1"
    assert MANIFEST["verification_scope"]=="TARGET_ONLY"
    assert MANIFEST["canonical_active_integration"]=="BLOCKED_SEPARATE_GATE_REQUIRED"
    assert MANIFEST["external_activation_gate"]=="GENUINE_ACTUAL_FINAL_REQUIRED_NO_SELF_REFERENTIAL_RECEIPT"
    assert CONTRACT["schema"]=="P196_C332_REMAINING24_ORIGINAL144_SEPARATE_WRAPPER_CONTRACT_V1"
    assert MANIFEST["targets"]==CONTRACT["targets"] and len(TARGETS)==24
    assert sum(len(r["endpoints"]) for r in MANIFEST["targets"])==37
    assert sum(r["full_explicit_inputs"] for r in MANIFEST["targets"])==330
    assert MANIFEST["execution"]==CONTRACT["execution"]
    for key in ("base_commit","finite_branch","runtime","policy","source_parser"):
        assert MANIFEST[key]==OLD_MANIFEST[key],"unchanged "+key
    assert CONTRACT["historical"]["previous_controls"]==PREVIOUS_PINS
    assert CONTRACT["previous_successful_targets"]==OLD_MANIFEST["targets"][:5]
    assert CONTRACT["historical_residual_targets"]==OLD_MANIFEST["targets"][5:]
    assert BASE26_MANIFEST["targets"]==BASE26_CONTRACT["targets"]
    assert BASE26_MANIFEST["recovery_binding"]==BINDING["prior142_binding"]
    assert CONTRACT["successful_prefix_targets"]==BASE26_MANIFEST["targets"][:2]
    current_residual=json.loads(json.dumps(MANIFEST["targets"]))
    repair=CONTRACT["current_source_overlay"]
    assert repair["residual_index"]==0 and repair["module"]==current_residual[0]["module"]
    assert repair["before_source"]==BASE26_MANIFEST["targets"][2]["source"]
    assert repair["after_source"]==current_residual[0]["source"]
    assert repair["unchanged_audit"]==current_residual[0]["audit"]==BASE26_MANIFEST["targets"][2]["audit"]
    current_residual[0]["source"]=repair["before_source"]
    assert current_residual==BASE26_MANIFEST["targets"][2:],"Complete remaining24 target inverse"
    assert CONTRACT["residual_source_overlays"]==BASE26_CONTRACT["residual_source_overlays"]
    residual=json.loads(json.dumps(BASE26_MANIFEST["targets"][:12]))
    for repair in CONTRACT["residual_source_overlays"]:
        index=repair["residual_index"]
        assert residual[index]["module"]==repair["module"]
        assert repair["before_source"]==OLD_MANIFEST["targets"][5+index]["source"]
        assert repair["after_source"]==residual[index]["source"]
        assert repair["unchanged_audit"]==residual[index]["audit"]==OLD_MANIFEST["targets"][5+index]["audit"]
        residual[index]["source"]=repair["before_source"]
    assert residual==OLD_MANIFEST["targets"][5:],"Complete residual target inverse"
    for name,pin in HISTORICAL_PINS.items():
        local_bytes(pin,"literal historical "+name,FILES)
    with historical_context():
        PREVIOUS.c326_binding()
    assert PREVIOUS.MANIFEST is OLD_MANIFEST and PREVIOUS.BINDING is OLD_BINDING
    selection=local_json(CONTRACT["source_selection"],"frozen complete24 source selection",FILES)
    assert selection["targets"]==MANIFEST["targets"] and selection["scope"]==CONTRACT["scope"]
    assert selection["graph"]==CONTRACT["graph"] and selection["native_acceptance"] is None
    assert selection["all_target_acceptance_slots"]==[{"module":m,"acceptance":None} for m in TARGETS]
    assert BINDING["schema"]=="P196_C332_ORIGINAL144_FOUR_ARCHIVE_BINDING_V1"
    assert BINDING["status"]=="READY_EXACT144_ORIGINALS_NO_REBUILD"
    assert BINDING["actual_admission_bound"] is True and BINDING["required_pending_bindings"]==[]
    assert BINDING["scope"]==CONTRACT["scope"]
    assert BINDING["accepted_original_count"]==144 and BINDING["current_original_count"]==141
    assert BINDING["historical_original_count"]==134 and BINDING["new_original_count"]==5
    assert BINDING["additional_historical_original_count"]==3 and BINDING["incremental_original_count"]==2
    assert BINDING["accepted_source_rebuilds"]==BINDING["accepted_object_replays"]==0
    assert BINDING["original_endpoint_calls"]==0
    archives=BINDING["archives"]
    assert len(archives)==len({r["id"] for r in archives})==4
    assert archives[:3]==BASE142_BINDING["archives"]
    assert BINDING["archive"]==archives[0]
    assert BINDING["archive"]["bytes"]==32281051
    assert BINDING["archive"]["sha256"]=="31c5eb0f9217c79c7b6465566dd1613ba32cd3f895bb7a0501f87d3ca4bdf09e"
    for archive in archives:
        assert archive["format"]=="tar.gz" and archive.get("parent") is None
        assert sum(p["bytes"] for p in archive["parts"])==archive["bytes"]
        assert len({p["path"] for p in archive["parts"]})==len(archive["parts"])
        for i,pin in enumerate(archive["parts"]):
            assert pin["index"]==i and pin["offset"]==sum(p["bytes"] for p in archive["parts"][:i])
            assert pin["path"] in FILES
            same_tuple(FILES[pin["path"]],pin)
    assert len(BINDING["raw_intakes"])==len({r["id"] for r in BINDING["raw_intakes"]})==2
    for row in BINDING["raw_intakes"]:
        assert local_json(row,"historical RAW publication "+row["id"],FILES)==row["raw"]
    assert BINDING["selected_original_order"]==CONTRACT["graph"]["accepted_topological_order"]
    assert BINDING["requested_roots"]==CONTRACT["graph"]["requested_roots"]
    assert [r["module"] for r in BINDING["module_members"]]==BINDING["selected_original_order"]
    assert len(BINDING["module_members"])==len(set(BINDING["selected_original_order"]))==144
    assert BINDING["module_members"][:142]==BASE142_BINDING["module_members"]
    assert BINDING["selected_original_order"][:142]==BASE142_BINDING["selected_original_order"]
    for field in ("archive","raw_intakes","new_originals","new_original_transport","additional_originals",
                  "historical134","runtime_schema_qualification","runtime_identity_member","runtime_download_member",
                  "official_checker_member","authorities","explicit_repository_mount_aliases"):
        assert BINDING[field]==BASE142_BINDING[field],"literal previous142 "+field
    incremental=authority(BINDING["incremental_provider"],"complete original144 append-only projection")
    incremental_root=authority(BINDING["incremental_authorities"]["root_intake"],"actual original2 root intake")
    incremental_peer=authority(BINDING["incremental_authorities"]["independent_intake"],"actual original2 independent intake")
    assert incremental["independent_intake"] is None
    assert incremental["prior142_binding"]==BINDING["prior142_binding"]
    assert incremental["prior26_manifest"]==CONTRACT["previous_native26_manifest"]
    assert incremental["root_intake"]==BINDING["incremental_authorities"]["root_intake"]["pin"]
    assert incremental["new_originals"]==incremental_root["admitted"]==BINDING["incremental_originals"]
    assert incremental["new_original_records"]==BINDING["incremental_original_records"]
    assert incremental["selected_original_count"]==144 and incremental["historical_original_count"]==142
    assert incremental["new_original_count"]==2
    for field in ("module_members","selected_original_order","requested_roots","archives","raw_intakes"):
        assert incremental[field]==BINDING[field],"actual original144 "+field
    assert incremental["historical142_inverse"]["module_members"]==BASE142_BINDING["module_members"]
    assert incremental["historical142_inverse"]["selected_original_order"]==BASE142_BINDING["selected_original_order"]
    for target,row in zip(BASE26_MANIFEST["targets"][:2],BINDING["incremental_originals"]):
        assert row["module"]==target["module"] and row["source"]==target["source"] and row["audit"]==target["audit"]
        assert row["endpoints"]==target["endpoints"] and row["interfaces"]==target["interfaces"]
    assert incremental_root["all_checks_pass"] is True and incremental_peer["all_checks_pass"] is True
    assert sum(r.get("trace") is not None for r in BINDING["module_members"])==2
    provider=authority(BINDING["authorities"]["provider"],"actual complete139 provider")
    peer=authority(BINDING["authorities"]["independent_intake"],"actual original139 independent intake")
    root=authority(BINDING["authorities"]["root_intake"],"actual original139 root intake")
    prior=local_json(OLD_BINDING["authorities"]["provider"]["pin"],"whole literal134 provider",FILES)
    same_tuple(provider["prior_provider"],OLD_BINDING["authorities"]["provider"]["pin"])
    assert provider["archive"]==BINDING["archive"]
    assert provider["module_members"]==BINDING["module_members"][:139]
    assert provider["selected_original_order"]==BINDING["selected_original_order"][:139]
    assert provider["new_originals"]==BINDING["new_originals"]
    assert provider["runtime_schema_qualification"]==BINDING["runtime_schema_qualification"]
    assert {m:provider["original_records"][m] for m in prior["selected_original_order"]}==prior["original_records"]
    assert provider["inverse"]["old_module_members"]==prior["module_members"]
    assert provider["inverse"]["old_selected_original_order"]==prior["selected_original_order"]
    assert provider["independent_intake"] is None
    assert provider["old_original_rebuilds"]==provider["old_original_replays"]==0
    assert peer["reviewed_provider"]==BINDING["authorities"]["provider"]["pin"]
    same_tuple(peer["reviewed_root_receipt"],BINDING["authorities"]["root_intake"]["pin"])
    assert root["accepted_modules"]==5 and root["provider_count"]==139
    assert [r["module"] for r in peer["accepted_modules"]]==[r["module"] for r in provider["new_originals"]]
    assert [r["module"] for r in BINDING["new_originals"]]==[r["module"] for r in OLD_MANIFEST["targets"][:5]]
    assert not set(TARGETS)&set(BINDING["selected_original_order"])
    records=provider["original_records"]
    assert set(records)==set(provider["selected_original_order"]) and len(records)==139
    members={r["module"]:r for r in BINDING["module_members"]}
    imports={r["module"]:r["imports"] for r in CONTRACT["graph"]["nodes"]}
    assert len(imports)==168 and len(CONTRACT["graph"]["project_edges"])==281
    for module,row in records.items():
        for key in ("source","object"):same_tuple(row[key],members[module][key])
        assert row["direct_imports"]==imports[module]
        assert row["source_recompiled"] is False and row["object_replayed"] is False
    assert len(BINDING["additional_originals"])==3
    for supplemental in BINDING["additional_originals"]:
        projection=local_json(supplemental["projection"],"complete original projection",FILES)
        row=projection["record"];module=row["module"]
        assert row==supplemental["record"] and module not in records
        assert row["acceptance_kind"]=="RAW_OFFICIAL_CHECKER_RECEIPTS"
        assert row["direct_imports"]==imports[module] and row["raw_provenance"]["kind"]=="partial94"
        for key in ("source","object"):assert row[key]==members[module][key]
        assert row["trace"] is None and members[module]["trace"] is None
        for dep in row["direct_imports"]:
            if dep.startswith("P196."):assert dep in records
        expected_archives=projection["archives"] if "archives" in projection else [projection["archive"]]
        for archive in expected_archives:assert archive in archives
        for raw in projection["raw_intakes"]:assert raw in BINDING["raw_intakes"]
    for alias in BINDING["explicit_repository_mount_aliases"]:
        historical=provider[alias["provider_field"]]
        assert historical==alias["historical_pin"]
        same_tuple(historical,alias["mounted_pin"])
        assert historical["path"].startswith("six/")
        assert alias["mounted_pin"]["path"]=="research/checkpoints/serotine94-ten-seventeen-six-20261224/"+historical["path"][4:]
        local_bytes(alias["mounted_pin"],"actual mounted original custody alias",FILES)
    assert len(CONTRACT["source_authorities"])==24
    for row,spec in zip(MANIFEST["targets"],CONTRACT["source_authorities"]):
        assert spec["module"]==row["module"] and spec["source"]==row["source"] and spec["audit"]==row["audit"]
        authority(spec,"genuine source authority "+row["module"])
    data=authority(MANIFEST["independent_DATA"],"genuine c332 delta DATA")
    assert data["genuine_independent_DATA"] is True and data["whole_DATA"] is True
    assert data["all_checks_pass"] is True and data["blocking_findings"]==[] and data["subject_corrections"]==[]
    assert data["scope"]==CONTRACT["scope"]
    same_tuple(data["reviewed_wrapper"],FILES[str(HERE.relative_to(ROOT)/"run_gate.py")])
    assert data["reviewed_contract"]==CONTRACT_PIN
    assert data["reviewed_recovery_binding"]==MANIFEST["recovery_binding"]
    save("c332-current-binding.json",{"status":"passed","scope":CONTRACT["scope"],
      "old17_R2_and_older_controls_literal":True,"complete_previous_binding_invoked":True,
      "four_archive_transport":archives,"historical_originals":134,"historical_new_originals":5,"incremental_originals":2,"additional_historical_originals":3,
      "fresh_target_modules":24,"accepted_source_rebuilds":0,"accepted_object_replays":0,
      "historical_restore_invoked":False,"historical_verify_invoked":False,
      "original_endpoint_calls":0,"p196":"UNRESOLVED"})

@contextlib.contextmanager
def previous24_context():
    global MANIFEST,CONTRACT,CONTRACT_PIN,BINDING,TARGETS,FILES,HERE,OUT
    current=(MANIFEST,CONTRACT,CONTRACT_PIN,BINDING,TARGETS,FILES,HERE,OUT)
    try:
        MANIFEST,CONTRACT,CONTRACT_PIN=BASE24_MANIFEST,BASE24_CONTRACT,BASE24_MANIFEST["contract"]
        BINDING=BASE144_BINDING
        TARGETS=[r["module"] for r in MANIFEST["targets"]]
        FILES={r["path"]:r for r in MANIFEST["files"]}
        HERE=ROOT/relative(current[1]["previous_native24_gate_directory"])
        OUT=current[7]/"historical24-validation"
        OUT.mkdir(parents=True,exist_ok=True)
        yield
    finally:
        MANIFEST,CONTRACT,CONTRACT_PIN,BINDING,TARGETS,FILES,HERE,OUT=current

def c335_binding():
    assert MANIFEST["schema"]=="P196_C335_REMAINING21_ORIGINAL147_ACTUAL_V1"
    assert CONTRACT["schema"]=="P196_C335_REMAINING21_ORIGINAL147_SEPARATE_WRAPPER_CONTRACT_V1"
    assert MANIFEST["verification_scope"]=="TARGET_ONLY"
    assert MANIFEST["canonical_active_integration"]=="BLOCKED_SEPARATE_GATE_REQUIRED"
    assert MANIFEST["external_activation_gate"]=="GENUINE_ACTUAL_FINAL_REQUIRED_NO_SELF_REFERENTIAL_RECEIPT"
    assert MANIFEST["targets"]==CONTRACT["targets"] and len(TARGETS)==21
    assert sum(len(r["endpoints"]) for r in MANIFEST["targets"])==33
    assert sum(r["full_explicit_inputs"] for r in MANIFEST["targets"])==307
    assert MANIFEST["execution"]==CONTRACT["execution"]
    for key in ("base_commit","finite_branch","runtime","policy","source_parser"):
        assert MANIFEST[key]==BASE24_MANIFEST[key],"literal preceding runtime "+key
    for pin in BASE24_MANIFEST["files"]:
        assert FILES[pin["path"]]==pin,"literal preceding runtime file "+pin["path"]
    assert BASE24_MANIFEST["targets"]==BASE24_CONTRACT["targets"]
    assert BASE24_MANIFEST["recovery_binding"]==BINDING["prior144_binding"]
    assert BASE24_CONTRACT["source_selection"]==CONTRACT["previous_native24_selection"]
    assert BASE24_MANIFEST["independent_DATA"]==CONTRACT["prior_runtime_DATA"]
    with previous24_context():
        c332_binding()
    selection=local_json(CONTRACT["source_selection"],"frozen complete21 source selection",FILES)
    assert selection["targets"]==MANIFEST["targets"] and selection["scope"]==CONTRACT["scope"]
    assert selection["graph"]==CONTRACT["graph"] and selection["native_acceptance"] is None
    assert selection["all_target_acceptance_slots"]==[{"module":m,"acceptance":None} for m in TARGETS]
    assert CONTRACT["previous24_successful_prefix_targets"]==BASE24_MANIFEST["targets"][:3]
    current_residual=json.loads(json.dumps(MANIFEST["targets"]))
    repair=CONTRACT["recovered_source_overlay"]
    assert repair["residual_index"]==0 and repair["module"]==current_residual[0]["module"]
    assert repair["before_source"]==BASE24_MANIFEST["targets"][3]["source"]
    assert repair["after_source"]==current_residual[0]["source"]
    assert repair["unchanged_audit"]==current_residual[0]["audit"]==BASE24_MANIFEST["targets"][3]["audit"]
    current_residual[0]["source"]=repair["before_source"]
    assert current_residual==BASE24_MANIFEST["targets"][3:],"Complete remaining21 target inverse"
    assert BINDING["schema"]=="P196_C335_ORIGINAL147_FIVE_ARCHIVE_BINDING_V1"
    assert BINDING["status"]=="READY_EXACT147_ORIGINALS_NO_REBUILD"
    assert BINDING["actual_admission_bound"] is True and BINDING["required_pending_bindings"]==[]
    assert BINDING["scope"]==CONTRACT["scope"]
    assert BINDING["accepted_original_count"]==147 and BINDING["current_original_count"]==144
    assert BINDING["recovered_original_count"]==3
    for field,value in BASE144_BINDING.items():
        if field not in CONTRACT["binding_current_fields"]:
            assert BINDING[field]==value,"literal old144 binding field "+field
    assert BINDING["archives"][:4]==BASE144_BINDING["archives"]
    assert BINDING["raw_intakes"][:2]==BASE144_BINDING["raw_intakes"]
    assert len(BINDING["raw_intakes"])==len({r["id"] for r in BINDING["raw_intakes"]})==3
    for row in BINDING["raw_intakes"]:
        expected=json.loads(row["raw"]) if isinstance(row["raw"],str) else row["raw"]
        assert local_json(row,"historical RAW publication "+row["id"],FILES)==expected
    assert BINDING["module_members"][:144]==BASE144_BINDING["module_members"]
    assert BINDING["selected_original_order"][:144]==BASE144_BINDING["selected_original_order"]
    assert len(BINDING["archives"])==len({r["id"] for r in BINDING["archives"]})==5
    assert len(BINDING["module_members"])==len(set(BINDING["selected_original_order"]))==147
    assert [r["module"] for r in BINDING["module_members"]]==BINDING["selected_original_order"]
    assert BINDING["selected_original_order"]==CONTRACT["graph"]["accepted_topological_order"]
    assert BINDING["requested_roots"]==CONTRACT["graph"]["requested_roots"]
    assert not set(TARGETS)&set(BINDING["selected_original_order"])
    for archive in BINDING["archives"]:
        assert archive["format"]=="tar.gz" and archive.get("parent") is None
        assert sum(p["bytes"] for p in archive["parts"])==archive["bytes"]
        assert len({p["path"] for p in archive["parts"]})==len(archive["parts"])
        for i,pin in enumerate(archive["parts"]):
            assert pin["index"]==i and pin["offset"]==sum(p["bytes"] for p in archive["parts"][:i])
            same_tuple(FILES[pin["path"]],pin)
    projection=authority(BINDING["recovered_provider"],"complete original147 projection")
    root=authority(BINDING["recovered_authorities"]["root_intake"],"actual original3 root admission")
    peer=authority(BINDING["recovered_authorities"]["independent_intake"],"actual original3 independent admission")
    provider_review=authority(BINDING["recovered_authorities"]["provider_review"],"genuine original147 provider review")
    assert provider_review["schema"]=="R94_C335_ORIGINAL147_ROOT_INDEPENDENT_PROVIDER_REVIEW_V1"
    assert provider_review["reviewer"]=="root" and provider_review["status"]=="PASS_ORIGINAL147_RESTORE_ONLY_PROVIDER"
    assert provider_review["subjects"]["provider"]==BINDING["recovered_provider"]["pin"]
    assert len(provider_review["checks"])==provider_review["check_count"]==309 and all(r["pass"] is True for r in provider_review["checks"])
    assert root["schema"]=="R94_C334_ROOT_ORIGINAL3_INTAKE_AND_147_ADMISSION_V1"
    assert root["status"]=="ORIGINAL3_NATIVE_INTAKE_PASS_ORIGINAL147_ADMITTED"
    assert root["old_count"]==144 and root["new_count"]==3 and root["total_original_count"]==147
    assert root["new_endpoints"]==4 and root["new_explicit_inputs"]==23 and root["successful_original_stages"]==9
    assert len(root["checks"])==root["check_count"]==433 and all(r["pass"] is True for r in root["checks"])
    assert root["new_originals"]==BINDING["recovered_originals"]
    assert peer["genuine_independent_intake"] is True and peer["all_checks_pass"] is True
    assert peer["blocking_findings"]==[] and peer["subject_corrections"]==[]
    for field in ("module_members","selected_original_order","requested_roots","archives"):
        assert projection[field]==BINDING[field],"actual original147 "+field
    assert BINDING["recovered_transport"]==projection["new_original_transport"]
    runtime_copy=dict(BINDING["recovered_runtime_bindings"])
    download=runtime_copy.pop("runtime-download.json")
    assert runtime_copy==projection["original_runtime_bindings"]
    assert download["pin"]==BINDING["recovered_runtime_download_supplement"]["pin"]
    assert download["member"]==BINDING["recovered_runtime_download_supplement"]["member"]
    index=local_json(BINDING["recovered_runtime_download_supplement"]["member_index"],"recovered complete member index",FILES)
    assert index["runtime-download.json"]=={"bytes":download["member"]["bytes"],"sha256":download["member"]["sha256"]}
    for key,spec in BINDING["recovered_projection_bindings"].items():
        assert pointer(projection,spec["pointer"])==spec["equals"],"exact147 provider "+key
    for target,row in zip(BASE24_MANIFEST["targets"][:3],BINDING["recovered_originals"]):
        assert row["module"]==target["module"] and row["source"]==target["source"]
        assert row["audit_source"]==target["audit"] and row["endpoints"]==target["endpoints"]
        assert row["direct_imports"]==target["imports"]
    imports={r["module"]:r["imports"] for r in CONTRACT["graph"]["nodes"]}
    assert len(imports)==168 and len(CONTRACT["graph"]["project_edges"])==281
    assert CONTRACT["graph"]["project_edges"]==BASE24_CONTRACT["graph"]["project_edges"]
    assert CONTRACT["graph"]["external_import_edges"]==BASE24_CONTRACT["graph"]["external_import_edges"]
    assert len(CONTRACT["source_authorities"])==21
    for row,spec in zip(MANIFEST["targets"],CONTRACT["source_authorities"]):
        assert spec["module"]==row["module"] and spec["source"]==row["source"] and spec["audit"]==row["audit"]
        authority(spec,"genuine source authority "+row["module"])
    assert MANIFEST["evidence_prefix"]==CONTRACT["publication"]["evidence_prefix"]
    assert MANIFEST["schema"]==CONTRACT["publication"]["manifest_schema"]
    publisher=local_bytes(CONTRACT["publication"]["publisher"],"current publisher",FILES).decode("utf-8")
    assert 'PREFIX="'+MANIFEST["evidence_prefix"]+'"' in publisher
    assert 'require(manifest["schema"]=="'+MANIFEST["schema"]+'"' in publisher
    assert 'require(manifest["evidence_prefix"]==PREFIX,"Exact new evidence prefix")' in publisher
    data=authority(MANIFEST["independent_DATA"],"genuine c335 delta DATA")
    assert data["genuine_independent_DATA"] is True and data["whole_DATA"] is True
    assert data["all_checks_pass"] is True and data["blocking_findings"]==[] and data["subject_corrections"]==[]
    assert data["scope"]==CONTRACT["scope"]
    same_tuple(data["reviewed_wrapper"],FILES[str(HERE.relative_to(ROOT)/"run_gate.py")])
    assert data["reviewed_contract"]==CONTRACT_PIN
    assert data["reviewed_recovery_binding"]==MANIFEST["recovery_binding"]
    save("c335-current-binding.json",{"status":"passed","scope":CONTRACT["scope"],
      "complete_c332_binding_body_literal_and_invoked":True,"five_archive_transport":BINDING["archives"],
      "historical_originals":144,"recovered_originals":3,"fresh_target_modules":21,
      "publisher_schema_and_prefix_equal":True,"accepted_source_rebuilds":0,"accepted_object_replays":0,
      "historical_restore_invoked":False,"historical_verify_invoked":False,"original_endpoint_calls":0,"p196":"UNRESOLVED"})

@contextlib.contextmanager
def previous21_context():
    global MANIFEST,CONTRACT,CONTRACT_PIN,BINDING,TARGETS,FILES,HERE,OUT
    current=(MANIFEST,CONTRACT,CONTRACT_PIN,BINDING,TARGETS,FILES,HERE,OUT)
    try:
        MANIFEST,CONTRACT,CONTRACT_PIN=BASE21_MANIFEST,BASE21_CONTRACT,BASE21_MANIFEST["contract"]
        BINDING=BASE147_BINDING
        TARGETS=[r["module"] for r in MANIFEST["targets"]]
        FILES={r["path"]:r for r in MANIFEST["files"]}
        HERE=ROOT/relative(current[1]["previous_native21_gate_directory"])
        OUT=current[7]/"historical21-validation"
        OUT.mkdir(parents=True,exist_ok=True)
        yield
    finally:
        MANIFEST,CONTRACT,CONTRACT_PIN,BINDING,TARGETS,FILES,HERE,OUT=current

def c337_binding():
    assert MANIFEST["schema"]=="P196_C337_REMAINING19_ORIGINAL149_ACTUAL_V1"
    assert CONTRACT["schema"]=="P196_C337_REMAINING19_ORIGINAL149_SEPARATE_WRAPPER_CONTRACT_V1"
    assert MANIFEST["verification_scope"]=="TARGET_ONLY"
    assert MANIFEST["canonical_active_integration"]=="BLOCKED_SEPARATE_GATE_REQUIRED"
    assert MANIFEST["external_activation_gate"]=="GENUINE_ACTUAL_FINAL_REQUIRED_NO_SELF_REFERENTIAL_RECEIPT"
    assert MANIFEST["targets"]==CONTRACT["targets"] and len(TARGETS)==19
    assert sum(len(r["endpoints"]) for r in MANIFEST["targets"])==29
    assert sum(r["full_explicit_inputs"] for r in MANIFEST["targets"])==259
    assert MANIFEST["execution"]==CONTRACT["execution"]
    for key in ("base_commit","finite_branch","runtime","policy","source_parser"):
        assert MANIFEST[key]==BASE21_MANIFEST[key],"literal preceding runtime "+key
    for pin in BASE21_MANIFEST["files"]:
        assert FILES[pin["path"]]==pin,"literal preceding runtime file "+pin["path"]
    assert BASE21_MANIFEST["targets"]==BASE21_CONTRACT["targets"]
    assert BASE21_MANIFEST["recovery_binding"]==BINDING["prior147_binding"]
    assert BASE21_CONTRACT["source_selection"]==CONTRACT["previous_native21_selection"]
    assert BASE21_MANIFEST["independent_DATA"]==CONTRACT["prior_runtime_DATA"]
    with previous21_context():
        c335_binding()
    selection=local_json(CONTRACT["source_selection"],"frozen complete19 source selection",FILES)
    assert selection["targets"]==MANIFEST["targets"] and selection["scope"]==CONTRACT["scope"]
    assert selection["graph"]==CONTRACT["graph"] and selection["native_acceptance"] is None
    assert selection["all_target_acceptance_slots"]==[{"module":m,"acceptance":None} for m in TARGETS]
    assert CONTRACT["previous21_successful_prefix_targets"]==BASE21_MANIFEST["targets"][:2]
    current_residual=json.loads(json.dumps(MANIFEST["targets"]))
    repair=CONTRACT["appended_source_overlay"]
    assert repair["residual_index"]==0 and repair["module"]==current_residual[0]["module"]
    assert repair["before_source"]==BASE21_MANIFEST["targets"][2]["source"]
    assert repair["after_source"]==current_residual[0]["source"]
    assert repair["unchanged_audit"]==current_residual[0]["audit"]==BASE21_MANIFEST["targets"][2]["audit"]
    current_residual[0]["source"]=repair["before_source"]
    assert current_residual==BASE21_MANIFEST["targets"][2:],"Complete remaining19 target inverse"
    assert BINDING["schema"]=="P196_C337_ORIGINAL149_SIX_ARCHIVE_BINDING_V1"
    assert BINDING["status"]=="READY_EXACT149_ORIGINALS_NO_REBUILD"
    assert BINDING["actual_admission_bound"] is True and BINDING["required_pending_bindings"]==[]
    assert BINDING["scope"]==CONTRACT["scope"]
    assert BINDING["accepted_original_count"]==149 and BINDING["current_original_count"]==146
    assert BINDING["appended_original_count"]==2
    for field,value in BASE147_BINDING.items():
        if field not in CONTRACT["binding_current_fields"]:
            assert BINDING[field]==value,"literal old147 binding field "+field
    assert BINDING["archives"][:5]==BASE147_BINDING["archives"]
    assert BINDING["raw_intakes"][:3]==BASE147_BINDING["raw_intakes"]
    for row in BINDING["raw_intakes"]:
        expected=json.loads(row["raw"]) if isinstance(row["raw"],str) else row["raw"]
        assert local_json(row,"historical RAW publication "+row["id"],FILES)==expected
    assert BINDING["module_members"][:147]==BASE147_BINDING["module_members"]
    assert BINDING["selected_original_order"][:147]==BASE147_BINDING["selected_original_order"]
    assert len(BINDING["archives"])==len({r["id"] for r in BINDING["archives"]})==6
    assert len(BINDING["module_members"])==len(set(BINDING["selected_original_order"]))==149
    assert [r["module"] for r in BINDING["module_members"]]==BINDING["selected_original_order"]
    assert BINDING["selected_original_order"]==CONTRACT["graph"]["accepted_topological_order"]
    assert BINDING["requested_roots"]==CONTRACT["graph"]["requested_roots"]
    assert not set(TARGETS)&set(BINDING["selected_original_order"])
    for archive in BINDING["archives"]:
        assert archive["format"]=="tar.gz" and archive.get("parent") is None
        assert sum(p["bytes"] for p in archive["parts"])==archive["bytes"]
        assert len({p["path"] for p in archive["parts"]})==len(archive["parts"])
        for i,pin in enumerate(archive["parts"]):
            assert pin["index"]==i and pin["offset"]==sum(p["bytes"] for p in archive["parts"][:i])
            same_tuple(FILES[pin["path"]],pin)
    projection=authority(BINDING["appended_provider"],"complete original149 projection")
    root=authority(BINDING["appended_authorities"]["root_intake"],"actual original2 root admission")
    peer=authority(BINDING["appended_authorities"]["independent_intake"],"actual original2 independent admission")
    assert peer["genuine_independent_intake"] is True and peer["all_checks_pass"] is True
    assert peer["blocking_findings"]==[] and peer["subject_corrections"]==[]
    for field in ("module_members","selected_original_order","requested_roots","archives"):
        assert projection[field]==BINDING[field],"actual original149 "+field
    for key,spec in BINDING["appended_projection_bindings"].items():
        assert pointer(projection,spec["pointer"])==spec["equals"],"exact149 provider "+key
    for target,row in zip(BASE21_MANIFEST["targets"][:2],BINDING["appended_originals"]):
        assert row["target"]==target
        assert row["source"]==target["source"] and row["audit"]==target["audit"]
        assert row["endpoints"]==target["endpoints"] and row["direct_imports"]==target["imports"]
    assert len(BINDING["appended_originals"])==2
    assert sum(len(r["endpoints"]) for r in BINDING["appended_originals"])==4
    assert sum(r["target"]["full_explicit_inputs"] for r in BINDING["appended_originals"])==48
    imports={r["module"]:r["imports"] for r in CONTRACT["graph"]["nodes"]}
    assert len(imports)==168 and len(CONTRACT["graph"]["project_edges"])==281
    assert CONTRACT["graph"]["project_edges"]==BASE21_CONTRACT["graph"]["project_edges"]
    assert CONTRACT["graph"]["external_import_edges"]==BASE21_CONTRACT["graph"]["external_import_edges"]
    assert len(CONTRACT["source_authorities"])==19
    for row,spec in zip(MANIFEST["targets"],CONTRACT["source_authorities"]):
        assert spec["module"]==row["module"] and spec["source"]==row["source"] and spec["audit"]==row["audit"]
        authority(spec,"genuine source authority "+row["module"])
    assert MANIFEST["evidence_prefix"]==CONTRACT["publication"]["evidence_prefix"]
    assert MANIFEST["schema"]==CONTRACT["publication"]["manifest_schema"]
    publisher=local_bytes(CONTRACT["publication"]["publisher"],"current publisher",FILES).decode("utf-8")
    assert 'PREFIX="'+MANIFEST["evidence_prefix"]+'"' in publisher
    assert 'require(manifest["schema"]=="'+MANIFEST["schema"]+'"' in publisher
    assert 'require(manifest["evidence_prefix"]==PREFIX,"Exact new evidence prefix")' in publisher
    data=authority(MANIFEST["independent_DATA"],"genuine c337 delta DATA")
    assert data["genuine_independent_DATA"] is True and data["whole_DATA"] is True
    assert data["all_checks_pass"] is True and data["blocking_findings"]==[] and data["subject_corrections"]==[]
    assert data["scope"]==CONTRACT["scope"]
    same_tuple(data["reviewed_wrapper"],FILES[str(HERE.relative_to(ROOT)/"run_gate.py")])
    assert data["reviewed_contract"]==CONTRACT_PIN
    assert data["reviewed_recovery_binding"]==MANIFEST["recovery_binding"]
    save("c337-current-binding.json",{"status":"passed","scope":CONTRACT["scope"],
      "complete_c335_binding_body_literal_and_invoked":True,"six_archive_transport":BINDING["archives"],
      "historical_originals":147,"appended_originals":2,"fresh_target_modules":19,
      "publisher_schema_and_prefix_equal":True,"accepted_source_rebuilds":0,"accepted_object_replays":0,
      "historical_restore_invoked":False,"historical_verify_invoked":False,"original_endpoint_calls":0,"p196":"UNRESOLVED"})

@contextlib.contextmanager
def previous19_context():
    global MANIFEST,CONTRACT,CONTRACT_PIN,BINDING,TARGETS,FILES,HERE,OUT
    current=(MANIFEST,CONTRACT,CONTRACT_PIN,BINDING,TARGETS,FILES,HERE,OUT)
    try:
        MANIFEST,CONTRACT,CONTRACT_PIN=BASE19_MANIFEST,BASE19_CONTRACT,BASE19_MANIFEST["contract"]
        BINDING=BASE149_BINDING
        TARGETS=[r["module"] for r in MANIFEST["targets"]]
        FILES={r["path"]:r for r in MANIFEST["files"]}
        HERE=ROOT/relative(current[1]["previous_native19_gate_directory"])
        OUT=current[7]/"historical19-validation"
        OUT.mkdir(parents=True,exist_ok=True)
        yield
    finally:
        MANIFEST,CONTRACT,CONTRACT_PIN,BINDING,TARGETS,FILES,HERE,OUT=current

def c340_binding():
    assert MANIFEST["schema"]=="P196_C340_REMAINING18_ORIGINAL150_ACTUAL_V1"
    assert CONTRACT["schema"]=="P196_C340_REMAINING18_ORIGINAL150_SEPARATE_WRAPPER_CONTRACT_V1"
    assert MANIFEST["verification_scope"]=="TARGET_ONLY"
    assert MANIFEST["canonical_active_integration"]=="BLOCKED_SEPARATE_GATE_REQUIRED"
    assert MANIFEST["external_activation_gate"]=="GENUINE_ACTUAL_FINAL_REQUIRED_NO_SELF_REFERENTIAL_RECEIPT"
    assert MANIFEST["targets"]==CONTRACT["targets"] and len(TARGETS)==18
    assert sum(len(r["endpoints"]) for r in MANIFEST["targets"])==27
    assert sum(r["full_explicit_inputs"] for r in MANIFEST["targets"])==243
    assert MANIFEST["execution"]==CONTRACT["execution"]
    for key in ("base_commit","finite_branch","runtime","policy","source_parser"):
        assert MANIFEST[key]==BASE19_MANIFEST[key],"literal preceding runtime "+key
    for pin in BASE19_MANIFEST["files"]:
        assert FILES[pin["path"]]==pin,"literal preceding runtime file "+pin["path"]
    assert BASE19_MANIFEST["targets"]==BASE19_CONTRACT["targets"]
    assert BASE19_MANIFEST["recovery_binding"]==BINDING["prior149_binding"]
    assert BASE19_CONTRACT["source_selection"]==CONTRACT["previous_native19_selection"]
    assert BASE19_MANIFEST["independent_DATA"]==CONTRACT["prior_runtime_DATA"]
    with previous19_context():
        c337_binding()
    selection=local_json(CONTRACT["source_selection"],"frozen complete18 source selection",FILES)
    assert selection["targets"]==MANIFEST["targets"] and selection["scope"]==CONTRACT["scope"]
    assert selection["graph"]==CONTRACT["graph"] and selection["native_acceptance"] is None
    assert selection["all_target_acceptance_slots"]==[{"module":m,"acceptance":None} for m in TARGETS]
    assert CONTRACT["previous19_successful_prefix_targets"]==BASE19_MANIFEST["targets"][:1]
    current_residual=json.loads(json.dumps(MANIFEST["targets"]))
    repair=CONTRACT["latest_source_overlay"]
    assert repair["residual_index"]==0 and repair["module"]==current_residual[0]["module"]
    assert repair["before_source"]==BASE19_MANIFEST["targets"][1]["source"]
    assert repair["after_source"]==current_residual[0]["source"]
    assert repair["unchanged_audit"]==current_residual[0]["audit"]==BASE19_MANIFEST["targets"][1]["audit"]
    current_residual[0]["source"]=repair["before_source"]
    assert current_residual==BASE19_MANIFEST["targets"][1:],"Complete remaining18 target inverse"
    assert BINDING["schema"]=="P196_C340_ORIGINAL150_SEVEN_ARCHIVE_BINDING_V1"
    assert BINDING["status"]=="READY_EXACT150_ORIGINALS_NO_REBUILD"
    assert BINDING["actual_admission_bound"] is True and BINDING["required_pending_bindings"]==[]
    assert BINDING["scope"]==CONTRACT["scope"]
    assert BINDING["accepted_original_count"]==150 and BINDING["current_original_count"]==147
    assert BINDING["latest_original_count"]==1
    for field,value in BASE149_BINDING.items():
        if field not in CONTRACT["binding_current_fields"]:
            assert BINDING[field]==value,"literal old149 binding field "+field
    assert BINDING["archives"][:6]==BASE149_BINDING["archives"]
    assert BINDING["raw_intakes"][:len(BASE149_BINDING["raw_intakes"])]==BASE149_BINDING["raw_intakes"]
    for row in BINDING["raw_intakes"]:
        expected=json.loads(row["raw"]) if isinstance(row["raw"],str) else row["raw"]
        assert local_json(row,"historical RAW publication "+row["id"],FILES)==expected
    assert BINDING["module_members"][:149]==BASE149_BINDING["module_members"]
    assert BINDING["selected_original_order"][:149]==BASE149_BINDING["selected_original_order"]
    assert len(BINDING["archives"])==len({r["id"] for r in BINDING["archives"]})==7
    assert len(BINDING["module_members"])==len(set(BINDING["selected_original_order"]))==150
    assert [r["module"] for r in BINDING["module_members"]]==BINDING["selected_original_order"]
    assert BINDING["selected_original_order"]==CONTRACT["graph"]["accepted_topological_order"]
    assert BINDING["requested_roots"]==CONTRACT["graph"]["requested_roots"]
    assert not set(TARGETS)&set(BINDING["selected_original_order"])
    for archive in BINDING["archives"]:
        assert archive["format"]=="tar.gz" and archive.get("parent") is None
        assert sum(p["bytes"] for p in archive["parts"])==archive["bytes"]
        assert len({p["path"] for p in archive["parts"]})==len(archive["parts"])
        for i,pin in enumerate(archive["parts"]):
            assert pin["index"]==i and pin["offset"]==sum(p["bytes"] for p in archive["parts"][:i])
            same_tuple(FILES[pin["path"]],pin)
    projection=authority(BINDING["latest_provider"],"complete original150 projection")
    root=authority(BINDING["latest_authorities"]["root_intake"],"actual original1 root admission")
    peer=authority(BINDING["latest_authorities"]["independent_intake"],"actual original1 independent admission")
    assert peer["genuine_independent_intake"] is True and peer["all_checks_pass"] is True
    assert peer["blocking_findings"]==[] and peer["subject_corrections"]==[]
    for field in ("module_members","selected_original_order","requested_roots","archives"):
        assert projection[field]==BINDING[field],"actual original150 "+field
    for key,spec in BINDING["latest_projection_bindings"].items():
        assert pointer(projection,spec["pointer"])==spec["equals"],"exact150 provider "+key
    for target,row in zip(BASE19_MANIFEST["targets"][:1],BINDING["latest_originals"]):
        assert row["target"]==target
        assert row["source"]==target["source"] and row["audit"]==target["audit"]
        assert row["endpoints"]==target["endpoints"] and row["direct_imports"]==target["imports"]
    assert len(BINDING["latest_originals"])==1
    assert sum(len(r["endpoints"]) for r in BINDING["latest_originals"])==2
    assert sum(r["target"]["full_explicit_inputs"] for r in BINDING["latest_originals"])==16
    imports={r["module"]:r["imports"] for r in CONTRACT["graph"]["nodes"]}
    assert len(imports)==168 and len(CONTRACT["graph"]["project_edges"])==281
    assert CONTRACT["graph"]["project_edges"]==BASE19_CONTRACT["graph"]["project_edges"]
    assert CONTRACT["graph"]["external_import_edges"]==BASE19_CONTRACT["graph"]["external_import_edges"]
    assert len(CONTRACT["source_authorities"])==18
    for row,spec in zip(MANIFEST["targets"],CONTRACT["source_authorities"]):
        assert spec["module"]==row["module"] and spec["source"]==row["source"] and spec["audit"]==row["audit"]
        authority(spec,"genuine source authority "+row["module"])
    assert MANIFEST["evidence_prefix"]==CONTRACT["publication"]["evidence_prefix"]
    assert MANIFEST["schema"]==CONTRACT["publication"]["manifest_schema"]
    publisher=local_bytes(CONTRACT["publication"]["publisher"],"current publisher",FILES).decode("utf-8")
    assert 'PREFIX="'+MANIFEST["evidence_prefix"]+'"' in publisher
    assert 'require(manifest["schema"]=="'+MANIFEST["schema"]+'"' in publisher
    assert 'require(manifest["evidence_prefix"]==PREFIX,"Exact new evidence prefix")' in publisher
    data=authority(MANIFEST["independent_DATA"],"genuine c340 delta DATA")
    assert data["genuine_independent_DATA"] is True and data["whole_DATA"] is True
    assert data["all_checks_pass"] is True and data["blocking_findings"]==[] and data["subject_corrections"]==[]
    assert data["scope"]==CONTRACT["scope"]
    same_tuple(data["reviewed_wrapper"],FILES[str(HERE.relative_to(ROOT)/"run_gate.py")])
    assert data["reviewed_contract"]==CONTRACT_PIN
    assert data["reviewed_recovery_binding"]==MANIFEST["recovery_binding"]
    save("c340-current-binding.json",{"status":"passed","scope":CONTRACT["scope"],
      "complete_c337_binding_body_literal_and_invoked":True,"seven_archive_transport":BINDING["archives"],
      "historical_originals":149,"latest_originals":1,"fresh_target_modules":18,
      "publisher_schema_and_prefix_equal":True,"accepted_source_rebuilds":0,"accepted_object_replays":0,
      "historical_restore_invoked":False,"historical_verify_invoked":False,"original_endpoint_calls":0,"p196":"UNRESOLVED"})


@contextlib.contextmanager
def previous18_context():
    global MANIFEST,CONTRACT,CONTRACT_PIN,BINDING,TARGETS,FILES,HERE,OUT
    current=(MANIFEST,CONTRACT,CONTRACT_PIN,BINDING,TARGETS,FILES,HERE,OUT)
    try:
        MANIFEST,CONTRACT,CONTRACT_PIN=BASE18_MANIFEST,BASE18_CONTRACT,BASE18_MANIFEST["contract"]
        BINDING=BASE150_BINDING
        TARGETS=[r["module"] for r in MANIFEST["targets"]]
        FILES={r["path"]:r for r in MANIFEST["files"]}
        HERE=ROOT/relative(current[1]["previous_native18_gate_directory"])
        OUT=current[7]/"historical18-validation"
        OUT.mkdir(parents=True,exist_ok=True)
        yield
    finally:
        MANIFEST,CONTRACT,CONTRACT_PIN,BINDING,TARGETS,FILES,HERE,OUT=current

def c347_binding():
    assert MANIFEST["schema"]=="P196_C347_REMAINING15_ORIGINAL153_ACTUAL_V1"
    assert CONTRACT["schema"]=="P196_C347_REMAINING15_ORIGINAL153_SEPARATE_WRAPPER_CONTRACT_V1"
    assert MANIFEST["verification_scope"]=="TARGET_ONLY"
    assert MANIFEST["canonical_active_integration"]=="BLOCKED_SEPARATE_GATE_REQUIRED"
    assert MANIFEST["external_activation_gate"]=="GENUINE_ACTUAL_FINAL_REQUIRED_NO_SELF_REFERENTIAL_RECEIPT"
    assert MANIFEST["targets"]==CONTRACT["targets"] and len(TARGETS)==15
    assert sum(len(r["endpoints"]) for r in MANIFEST["targets"])==22
    assert sum(r["full_explicit_inputs"] for r in MANIFEST["targets"])==195
    assert MANIFEST["execution"]==CONTRACT["execution"]
    for key in ("base_commit","finite_branch","runtime","policy","source_parser"):
        assert MANIFEST[key]==BASE18_MANIFEST[key],"literal preceding runtime "+key
    for pin in BASE18_MANIFEST["files"]:
        assert FILES[pin["path"]]==pin,"literal preceding runtime file "+pin["path"]
    assert BASE18_MANIFEST["targets"]==BASE18_CONTRACT["targets"]
    assert BASE18_MANIFEST["recovery_binding"]==BINDING["prior150_binding"]
    assert BASE18_CONTRACT["source_selection"]==CONTRACT["previous_native18_selection"]
    assert BASE18_MANIFEST["independent_DATA"]==CONTRACT["prior_runtime_DATA"]
    with previous18_context():
        c340_binding()
    selection=local_json(CONTRACT["source_selection"],"frozen complete15 source selection",FILES)
    assert selection["targets"]==MANIFEST["targets"] and selection["scope"]==CONTRACT["scope"]
    assert selection["graph"]==CONTRACT["graph"] and selection["native_acceptance"] is None
    assert selection["all_target_acceptance_slots"]==[{"module":m,"acceptance":None} for m in TARGETS]
    assert CONTRACT["previous18_successful_prefix_targets"]==BASE18_MANIFEST["targets"][:3]
    current_residual=json.loads(json.dumps(MANIFEST["targets"]))
    repair=CONTRACT["recent_source_overlay"]
    assert repair["residual_index"]==0 and repair["module"]==current_residual[0]["module"]
    assert repair["before_source"]==BASE18_MANIFEST["targets"][3]["source"]
    assert repair["after_source"]==current_residual[0]["source"]
    assert repair["unchanged_audit"]==current_residual[0]["audit"]==BASE18_MANIFEST["targets"][3]["audit"]
    current_residual[0]["source"]=repair["before_source"]
    assert current_residual==BASE18_MANIFEST["targets"][3:],"Complete remaining15 target inverse"
    assert BINDING["schema"]=="P196_C347_ORIGINAL153_EIGHT_ARCHIVE_BINDING_V1"
    assert BINDING["status"]=="READY_EXACT153_ORIGINALS_NO_REBUILD"
    assert BINDING["actual_admission_bound"] is True and BINDING["required_pending_bindings"]==[]
    assert BINDING["scope"]==CONTRACT["scope"]
    assert BINDING["accepted_original_count"]==153 and BINDING["current_original_count"]==150
    assert BINDING["recent_original_count"]==3
    for field,value in BASE150_BINDING.items():
        if field not in CONTRACT["binding_current_fields"]:
            assert BINDING[field]==value,"literal old150 binding field "+field
    assert BINDING["archives"][:7]==BASE150_BINDING["archives"]
    assert BINDING["raw_intakes"][:len(BASE150_BINDING["raw_intakes"])]==BASE150_BINDING["raw_intakes"]
    for row in BINDING["raw_intakes"]:
        expected=json.loads(row["raw"]) if isinstance(row["raw"],str) else row["raw"]
        assert local_json(row,"historical RAW publication "+row["id"],FILES)==expected
    assert BINDING["module_members"][:150]==BASE150_BINDING["module_members"]
    assert BINDING["selected_original_order"][:150]==BASE150_BINDING["selected_original_order"]
    assert len(BINDING["archives"])==len({r["id"] for r in BINDING["archives"]})==8
    assert len(BINDING["module_members"])==len(set(BINDING["selected_original_order"]))==153
    assert [r["module"] for r in BINDING["module_members"]]==BINDING["selected_original_order"]
    assert BINDING["selected_original_order"]==CONTRACT["graph"]["accepted_topological_order"]
    assert BINDING["requested_roots"]==CONTRACT["graph"]["requested_roots"]
    assert not set(TARGETS)&set(BINDING["selected_original_order"])
    for archive in BINDING["archives"]:
        assert archive["format"]=="tar.gz" and archive.get("parent") is None
        assert sum(p["bytes"] for p in archive["parts"])==archive["bytes"]
        assert len({p["path"] for p in archive["parts"]})==len(archive["parts"])
        for i,pin in enumerate(archive["parts"]):
            assert pin["index"]==i and pin["offset"]==sum(p["bytes"] for p in archive["parts"][:i])
            same_tuple(FILES[pin["path"]],pin)
    projection=authority(BINDING["recent_provider"],"complete original153 projection")
    root=authority(BINDING["recent_authorities"]["root_intake"],"actual original3 root admission")
    peer=authority(BINDING["recent_authorities"]["independent_intake"],"actual original3 independent admission")
    assert peer["genuine_independent_intake"] is True and peer["all_checks_pass"] is True
    assert peer["blocking_findings"]==[] and peer["subject_corrections"]==[]
    provider_peer=authority(BINDING["recent_authorities"]["provider_review"],"independent original153 provider review")
    assert provider_peer["genuine_independent_provider_review"] is True and provider_peer["all_checks_pass"] is True
    assert provider_peer["blocking_findings"]==[] and provider_peer["subject_corrections"]==[]
    same_tuple(provider_peer["reviewed_provider"],BINDING["recent_provider"]["pin"])
    for field in ("module_members","selected_original_order","requested_roots","archives"):
        assert projection[field]==BINDING[field],"actual original353 "+field
    for key,spec in BINDING["recent_projection_bindings"].items():
        assert pointer(projection,spec["pointer"])==spec["equals"],"exact153 provider "+key
    for target,row in zip(BASE18_MANIFEST["targets"][:3],BINDING["recent_originals"]):
        assert row["target"]==target
        assert row["source"]==target["source"] and row["audit"]==target["audit"]
        assert row["endpoints"]==target["endpoints"] and row["direct_imports"]==target["imports"]
    assert len(BINDING["recent_originals"])==3
    assert sum(len(r["endpoints"]) for r in BINDING["recent_originals"])==5
    assert sum(r["target"]["full_explicit_inputs"] for r in BINDING["recent_originals"])==48
    imports={r["module"]:r["imports"] for r in CONTRACT["graph"]["nodes"]}
    assert len(imports)==168 and len(CONTRACT["graph"]["project_edges"])==281
    assert CONTRACT["graph"]["project_edges"]==BASE18_CONTRACT["graph"]["project_edges"]
    assert CONTRACT["graph"]["external_import_edges"]==BASE18_CONTRACT["graph"]["external_import_edges"]
    assert len(CONTRACT["source_authorities"])==15
    for row,spec in zip(MANIFEST["targets"],CONTRACT["source_authorities"]):
        assert spec["module"]==row["module"] and spec["source"]==row["source"] and spec["audit"]==row["audit"]
        authority(spec,"genuine source authority "+row["module"])
    assert MANIFEST["evidence_prefix"]==CONTRACT["publication"]["evidence_prefix"]
    assert MANIFEST["schema"]==CONTRACT["publication"]["manifest_schema"]
    publisher=local_bytes(CONTRACT["publication"]["publisher"],"current publisher",FILES).decode("utf-8")
    assert 'PREFIX="'+MANIFEST["evidence_prefix"]+'"' in publisher
    assert 'require(manifest["schema"]=="'+MANIFEST["schema"]+'"' in publisher
    assert 'require(manifest["evidence_prefix"]==PREFIX,"Exact new evidence prefix")' in publisher
    data=authority(MANIFEST["independent_DATA"],"genuine c347 delta DATA")
    assert data["genuine_independent_DATA"] is True and data["whole_DATA"] is True
    assert data["all_checks_pass"] is True and data["blocking_findings"]==[] and data["subject_corrections"]==[]
    assert data["scope"]==CONTRACT["scope"]
    same_tuple(data["reviewed_wrapper"],FILES[str(HERE.relative_to(ROOT)/"run_gate.py")])
    assert data["reviewed_contract"]==CONTRACT_PIN
    assert data["reviewed_recovery_binding"]==MANIFEST["recovery_binding"]
    save("c347-current-binding.json",{"status":"passed","scope":CONTRACT["scope"],
      "complete_c340_binding_body_literal_and_invoked":True,"eight_archive_transport":BINDING["archives"],
      "historical_originals":150,"recent_originals":3,"fresh_target_modules":15,
      "publisher_schema_and_prefix_equal":True,"accepted_source_rebuilds":0,"accepted_object_replays":0,
      "historical_restore_invoked":False,"historical_verify_invoked":False,"original_endpoint_calls":0,"p196":"UNRESOLVED"})


@contextlib.contextmanager
def previous15_context():
    global MANIFEST,CONTRACT,CONTRACT_PIN,BINDING,TARGETS,FILES,HERE,OUT
    current=(MANIFEST,CONTRACT,CONTRACT_PIN,BINDING,TARGETS,FILES,HERE,OUT)
    try:
        MANIFEST,CONTRACT,CONTRACT_PIN=BASE15_MANIFEST,BASE15_CONTRACT,BASE15_MANIFEST["contract"]
        BINDING=BASE153_BINDING
        TARGETS=[r["module"] for r in MANIFEST["targets"]]
        FILES={r["path"]:r for r in MANIFEST["files"]}
        HERE=ROOT/relative(current[1]["previous_native15_gate_directory"])
        OUT=current[7]/"historical15-validation"
        OUT.mkdir(parents=True,exist_ok=True)
        yield
    finally:
        MANIFEST,CONTRACT,CONTRACT_PIN,BINDING,TARGETS,FILES,HERE,OUT=current

def c351_binding():
    assert MANIFEST["schema"]=="P196_C351_NEXT12_ORIGINAL159_ACTUAL_V1"
    assert CONTRACT["schema"]=="P196_C351_NEXT12_ORIGINAL159_SEPARATE_WRAPPER_CONTRACT_V1"
    assert MANIFEST["verification_scope"]=="TARGET_ONLY"
    assert MANIFEST["canonical_active_integration"]=="BLOCKED_SEPARATE_GATE_REQUIRED"
    assert MANIFEST["external_activation_gate"]=="GENUINE_ACTUAL_FINAL_REQUIRED_NO_SELF_REFERENTIAL_RECEIPT"
    assert MANIFEST["targets"]==CONTRACT["targets"] and len(TARGETS)==12
    assert sum(len(r["endpoints"]) for r in MANIFEST["targets"])==18
    assert sum(r["full_explicit_inputs"] for r in MANIFEST["targets"])==135
    assert MANIFEST["execution"]==CONTRACT["execution"]
    for key in ("base_commit","finite_branch","runtime","policy","source_parser"):
        assert MANIFEST[key]==BASE15_MANIFEST[key],"literal preceding runtime "+key
    for pin in BASE15_MANIFEST["files"]:
        assert FILES[pin["path"]]==pin,"literal preceding runtime file "+pin["path"]
    assert BASE15_MANIFEST["targets"]==BASE15_CONTRACT["targets"]
    assert BASE15_MANIFEST["recovery_binding"]==BINDING["prior153_binding"]
    assert BASE15_CONTRACT["source_selection"]==CONTRACT["previous_native15_selection"]
    assert BASE15_MANIFEST["independent_DATA"]==CONTRACT["prior_runtime_DATA"]
    with previous15_context():
        c347_binding()
    selection=local_json(CONTRACT["source_selection"],"complete next12 source selection",FILES)
    assert selection["targets"]==MANIFEST["targets"] and selection["scope"]==CONTRACT["scope"]
    assert selection["graph"]==CONTRACT["graph"] and selection["native_acceptance"] is None
    assert selection["all_target_acceptance_slots"]==[{"module":m,"acceptance":None} for m in TARGETS]
    assert CONTRACT["new_three_targets"]==MANIFEST["targets"][:3]
    assert CONTRACT["previous15_successful_prefix_targets"]==BASE15_MANIFEST["targets"][:6]
    current_residual=json.loads(json.dumps(MANIFEST["targets"][3:]))
    repair=CONTRACT["witness_source_overlay"]
    assert repair["index"]==3 and repair["residual_index"]==0 and repair["module"]==current_residual[0]["module"]
    assert repair["before_source"]==BASE15_MANIFEST["targets"][6]["source"]
    assert repair["after_source"]==current_residual[0]["source"]
    assert repair["unchanged_audit"]==current_residual[0]["audit"]==BASE15_MANIFEST["targets"][6]["audit"]
    current_residual[0]["source"]=repair["before_source"]
    assert current_residual==BASE15_MANIFEST["targets"][6:],"Complete residual9 target inverse"
    assert BINDING["schema"]=="P196_C351_ORIGINAL159_SINGLE_ARCHIVE_BINDING_V1"
    assert BINDING["status"]=="READY_EXACT159_ORIGINALS_NO_REBUILD"
    assert BINDING["actual_admission_bound"] is True and BINDING["required_pending_bindings"]==[]
    assert BINDING["scope"]==CONTRACT["scope"]
    assert BINDING["accepted_original_count"]==159 and BINDING["current_original_count"]==153
    assert BINDING["current159_added_original_count"]==6
    for field,value in BASE153_BINDING.items():
        if field not in CONTRACT["binding_current_fields"]:
            assert BINDING[field]==value,"literal old153 binding field "+field
    assert BINDING["historical153_member_rows"]==BASE153_BINDING["module_members"]
    assert BINDING["historical153_archives"]==BASE153_BINDING["archives"]
    assert BINDING["raw_intakes"]==BASE153_BINDING["raw_intakes"]
    assert BINDING["selected_original_order"][:153]==BASE153_BINDING["selected_original_order"]
    for row in BINDING["raw_intakes"]:
        expected=json.loads(row["raw"]) if isinstance(row["raw"],str) else row["raw"]
        assert local_json(row,"historical RAW publication "+row["id"],FILES)==expected
    assert len(BINDING["archives"])==1 and BINDING["archive"]==BINDING["archives"][0]
    archive=BINDING["archive"]
    assert archive["id"]=="c349-original159-single-archive" and archive["format"]=="tar.gz"
    assert archive["bytes"]==43184070 and archive["sha256"]=="f34da4d4e3db65aa1b66b2c6f6ba7d44252ffb50bbb7379386391a84d8f195eb"
    assert archive.get("parent") is None and archive["member_root"]==""
    assert archive["source_root"]=="target-work/sources" and archive["object_root"]=="target-work/objects"
    assert archive["audit_root"]=="target-work/audits" and len(archive["parts"])==11
    assert sum(p["bytes"] for p in archive["parts"])==archive["bytes"]
    assert len({p["path"] for p in archive["parts"]})==11
    for i,pin in enumerate(archive["parts"]):
        assert pin["index"]==i and pin["offset"]==sum(p["bytes"] for p in archive["parts"][:i])
        same_tuple(FILES[pin["path"]],pin)
    assert len(BINDING["module_members"])==len(set(BINDING["selected_original_order"]))==159
    assert [r["module"] for r in BINDING["module_members"]]==BINDING["selected_original_order"]
    assert BINDING["selected_original_order"]==CONTRACT["graph"]["accepted_topological_order"]
    assert BINDING["requested_roots"]==CONTRACT["graph"]["restoration_requested_roots"]
    assert CONTRACT["graph"]["requested_roots"]==TARGETS==CONTRACT["graph"]["fresh_topological_order"]
    assert CONTRACT["graph"]["existing_originals"]==159 and CONTRACT["graph"]["pending_targets"]==12
    assert not set(TARGETS)&set(BINDING["selected_original_order"])
    for old,current in zip(BASE153_BINDING["module_members"],BINDING["module_members"][:153]):
        assert old["module"]==current["module"]
        expected=json.loads(json.dumps(old))
        for field in ("source","object","trace"):
            if expected.get(field) is not None:expected[field]["archive_id"]=archive["id"]
        assert expected==current,"Only original153 archive_id changes"
    projection=authority(BINDING["current159_provider"],"complete original159 projection")
    intake=authority(BINDING["current159_authorities"]["independent_intake"],"genuine original6 intake")
    assert intake["genuine_independent_intake"] is True and intake["all_checks_pass"] is True
    assert intake["blocking_findings"]==[] and intake["subject_corrections"]==[]
    peer=authority(BINDING["current159_authorities"]["provider_review"],"independent original159 provider review")
    assert peer["genuine_independent_provider_review"] is True and peer["all_checks_pass"] is True
    assert peer["blocking_findings"]==[] and peer["subject_corrections"]==[]
    for field in ("module_members","selected_original_order","requested_roots","archives","raw_intakes"):
        assert projection[field]==BINDING[field],"Exact current159 projection "+field
    for spec in BINDING["current159_projection_bindings"]:
        assert pointer(projection,spec["provider_pointer"])==pointer(BINDING,spec["binding_pointer"])
    old_provider_raw=local_bytes(BASE153_BINDING["recent_provider"]["pin"],"literal original153 provider",FILES)
    assert projection["historical153_complete_raw"].encode("utf-8")==old_provider_raw
    assert projection["historical153_module_members"]==BASE153_BINDING["module_members"]
    assert projection["historical153_archives"]==BASE153_BINDING["archives"]
    assert projection["new_original_records"]==[r["original_intake_record"] for r in BINDING["current159_originals"]]
    assert len(BINDING["current159_originals"])==6
    for target,row in zip(BASE15_MANIFEST["targets"][:6],BINDING["current159_originals"]):
        assert row["target"]==target and row["source"]==target["source"] and row["audit"]==target["audit"]
        assert row["endpoints"]==target["endpoints"] and row["direct_imports"]==target["imports"]
    assert sum(len(r["endpoints"]) for r in BINDING["current159_originals"])==9
    assert sum(r["target"]["full_explicit_inputs"] for r in BINDING["current159_originals"])==97
    imports={r["module"]:r["imports"] for r in CONTRACT["graph"]["nodes"]}
    assert len(imports)==171 and len(CONTRACT["graph"]["project_edges"])==287
    assert CONTRACT["graph"]["project_edges"][:281]==BASE15_CONTRACT["graph"]["project_edges"]
    assert CONTRACT["graph"]["external_import_edges"]==BASE15_CONTRACT["graph"]["external_import_edges"]
    assert len(CONTRACT["source_authorities"])==12
    for row,spec in zip(MANIFEST["targets"],CONTRACT["source_authorities"]):
        assert spec["module"]==row["module"] and spec["source"]==row["source"] and spec["audit"]==row["audit"]
        authority(spec,"genuine source authority "+row["module"])
    assert MANIFEST["evidence_prefix"]==CONTRACT["publication"]["evidence_prefix"]
    assert MANIFEST["schema"]==CONTRACT["publication"]["manifest_schema"]
    publisher=local_bytes(CONTRACT["publication"]["publisher"],"current publisher",FILES).decode("utf-8")
    assert 'PREFIX="'+MANIFEST["evidence_prefix"]+'"' in publisher
    assert 'require(manifest["schema"]=="'+MANIFEST["schema"]+'"' in publisher
    assert 'require(manifest["evidence_prefix"]==PREFIX,"Exact new evidence prefix")' in publisher
    data=authority(MANIFEST["independent_DATA"],"genuine c351 delta DATA")
    assert data["genuine_independent_DATA"] is True and data["whole_DATA"] is True
    assert data["all_checks_pass"] is True and data["blocking_findings"]==[] and data["subject_corrections"]==[]
    assert data["scope"]==CONTRACT["scope"]
    same_tuple(data["reviewed_wrapper"],FILES[str(HERE.relative_to(ROOT)/"run_gate.py")])
    assert data["reviewed_contract"]==CONTRACT_PIN and data["reviewed_recovery_binding"]==MANIFEST["recovery_binding"]
    save("c351-current-binding.json",{"status":"passed","scope":CONTRACT["scope"],
      "complete_c347_binding_body_literal_and_invoked":True,"single_archive_transport":BINDING["archives"],
      "historical_originals":153,"new_originals":6,"fresh_target_modules":12,
      "publisher_schema_and_prefix_equal":True,"accepted_source_rebuilds":0,"accepted_object_replays":0,
      "historical_restore_invoked":False,"historical_verify_invoked":False,"original_endpoint_calls":0,"p196":"UNRESOLVED"})

@contextlib.contextmanager
def previous12_context():
    global MANIFEST,CONTRACT,CONTRACT_PIN,BINDING,TARGETS,FILES,HERE,OUT
    current=(MANIFEST,CONTRACT,CONTRACT_PIN,BINDING,TARGETS,FILES,HERE,OUT)
    try:
        MANIFEST,CONTRACT,CONTRACT_PIN=BASE12_MANIFEST,BASE12_CONTRACT,BASE12_MANIFEST["contract"]
        BINDING=BASE159_BINDING
        TARGETS=[r["module"] for r in MANIFEST["targets"]]
        FILES={r["path"]:r for r in MANIFEST["files"]}
        HERE=ROOT/relative(current[1]["previous_native12_gate_directory"])
        OUT=current[7]/"historical12-validation"
        OUT.mkdir(parents=True,exist_ok=True)
        yield
    finally:
        MANIFEST,CONTRACT,CONTRACT_PIN,BINDING,TARGETS,FILES,HERE,OUT=current

def c356_binding():
    assert MANIFEST["schema"]=="P196_C356_NEXT12_PROOF_R2_ORIGINAL159_ACTUAL_V1"
    assert CONTRACT["schema"]=="P196_C356_NEXT12_PROOF_R2_SEPARATE_WRAPPER_CONTRACT_V1"
    assert MANIFEST["verification_scope"]=="TARGET_ONLY"
    assert MANIFEST["canonical_active_integration"]=="BLOCKED_SEPARATE_GATE_REQUIRED"
    assert MANIFEST["external_activation_gate"]=="GENUINE_ACTUAL_FINAL_REQUIRED_NO_SELF_REFERENTIAL_RECEIPT"
    assert MANIFEST["targets"]==CONTRACT["targets"] and len(TARGETS)==12
    assert sum(len(row["endpoints"]) for row in MANIFEST["targets"])==18
    assert sum(row["full_explicit_inputs"] for row in MANIFEST["targets"])==135
    for key in ("execution","recovery_binding","base_commit","finite_branch","runtime","policy","source_parser","original_admission"):
        assert MANIFEST[key]==BASE12_MANIFEST[key],"Literal previous12 runtime "+key
    for key in ("scope","graph","execution","restoration","original_admission","current159_original_admission","historical_original_admission"):
        assert CONTRACT[key]==BASE12_CONTRACT[key],"Literal previous12 contract "+key
    for pin in BASE12_MANIFEST["files"]:
        assert FILES[pin["path"]]==pin,"Literal previous12 file "+pin["path"]
    assert CONTRACT["previous_native12_contract"]==BASE12_MANIFEST["contract"]
    assert CONTRACT["previous_native12_runtime_DATA"]==BASE12_MANIFEST["independent_DATA"]
    assert MANIFEST["recovery_binding"]==BASE12_MANIFEST["recovery_binding"]
    assert BINDING==BASE159_BINDING
    with previous12_context():
        c351_binding()
    repair=CONTRACT["proof_repair"]
    assert repair["kind"]=="MEASURED_STRICT_LINT_SINGLE_LINE"
    assert repair["index"]==0 and repair["module"]==TARGETS[0]
    assert repair["before_source"]==BASE12_MANIFEST["targets"][0]["source"]
    assert repair["after_source"]==MANIFEST["targets"][0]["source"]
    assert repair["unchanged_audit"]==MANIFEST["targets"][0]["audit"]==BASE12_MANIFEST["targets"][0]["audit"]
    expected=json.loads(json.dumps(MANIFEST["targets"]))
    expected[0]["source"]=repair["before_source"]
    assert expected==BASE12_MANIFEST["targets"],"Whole12 target inverse; other11 sources and all12 audits literal"
    assert CONTRACT["new_three_targets"]==MANIFEST["targets"][:3]
    assert CONTRACT["source_authorities"][1:]==BASE12_CONTRACT["source_authorities"][1:]
    assert MANIFEST["source_authorities"]==CONTRACT["source_authorities"]
    assert CONTRACT["source_selection"]==BASE12_CONTRACT["source_selection"]
    assert CONTRACT["source_inventory"]==BASE12_CONTRACT["source_inventory"]
    assert repair["historical_selection_qualification"]=="Old selection/inventory are literal R1 history; current targets use only this checked source overlay."
    inverse=local_json(repair["whole_source_inverse"],"whole source R1 to R2 inverse",FILES)
    old=local_bytes(repair["before_source"],"literal failed R1 source",FILES).decode("utf-8")
    new=local_bytes(repair["after_source"],"selected R2 source",FILES).decode("utf-8")
    audit=local_bytes(repair["unchanged_audit"],"literal full6 audit",FILES).decode("utf-8")
    before="  simpa only [List.not_mem_nil] using memberR\n"
    after="  simp only [List.not_mem_nil] at memberR\n"
    assert old.count(before)==1 and new.count(after)==1
    assert new==old.replace(before,after,1) and old==new.replace(after,before,1)
    assert inverse["complete_before_source"]==old and inverse["complete_after_source"]==new
    assert inverse["complete_unchanged_audit"]==audit
    assert inverse["whole_forward_exact"] is True and inverse["whole_inverse_exact"] is True
    assert inverse["all_other_proof_bytes_literal"] is True and inverse["private_declarations_literal"] is True
    peer=authority(CONTRACT["source_authorities"][0],"genuine R2 source repair review")
    assert peer["schema"]=="R94_C356_TWO_SIXTEEN_EIGHTEEN_ONE_R2_GENUINE_SOURCE_REVIEW_V1"
    assert peer["reviewer"]=="root" and peer["genuine_independent_source_review"] is True
    assert peer["genuine_independent_API_review"] is True and peer["all_checks_pass"] is True
    assert peer["blocking_findings"]==[] and peer["subject_corrections"]==[]
    assert peer["scope"]=={"modules":1,"endpoints":1,"full_explicit_inputs":6}
    same_tuple(peer["reviewed_source"],repair["after_source"])
    same_tuple(peer["reviewed_audit"],repair["unchanged_audit"])
    same_tuple(peer["historical_source"],repair["before_source"])
    same_tuple(peer["whole_source_inverse"],repair["whole_source_inverse"])
    same_tuple(peer["original_diagnostic"],repair["original_diagnostic"])
    assert CONTRACT["source_authorities"][0]["source"]==repair["after_source"]
    assert CONTRACT["source_authorities"][0]["audit"]==repair["unchanged_audit"]
    assert MANIFEST["evidence_prefix"]==CONTRACT["publication"]["evidence_prefix"]
    assert MANIFEST["schema"]==CONTRACT["publication"]["manifest_schema"]
    publisher=local_bytes(CONTRACT["publication"]["publisher"],"current R2 publisher",FILES).decode("utf-8")
    assert 'PREFIX="'+MANIFEST["evidence_prefix"]+'"' in publisher
    assert 'require(manifest["schema"]=="'+MANIFEST["schema"]+'"' in publisher
    assert 'require(manifest["evidence_prefix"]==PREFIX,"Exact new evidence prefix")' in publisher
    data=authority(MANIFEST["independent_DATA"],"genuine c356 proof-only control delta")
    assert data["schema"]=="R94_C356_NEXT12_PROOF_R2_GENUINE_DELTA_DATA_V1"
    assert data["genuine_independent_DATA"] is True and data["incremental_DELTA"] is True
    assert data["all_checks_pass"] is True and data["blocking_findings"]==[] and data["subject_corrections"]==[]
    assert data["scope"]==CONTRACT["scope"]
    same_tuple(data["reviewed_wrapper"],FILES[str(HERE.relative_to(ROOT)/"run_gate.py")])
    assert data["reviewed_contract"]==CONTRACT_PIN
    assert data["reviewed_recovery_binding"]==MANIFEST["recovery_binding"]
    assert data["reviewed_previous_manifest"]==CONTRACT["previous_native12_manifest"]
    assert data["reviewed_source"]==repair["after_source"]
    assert data["reviewed_source_authority"]==CONTRACT["source_authorities"][0]["pin"]
    assert data["reviewed_proposal"]==MANIFEST["proof_repair_preparation"]
    assert data["reviewed_constructor"]==MANIFEST["proof_repair_constructor"]
    save("c356-current-binding.json",{"status":"passed","scope":CONTRACT["scope"],
      "complete_c351_binding_literal_and_invoked":True,"historical12_context_restored_by_finally":True,
      "other11_targets_and_all12_audits_literal":True,"original159_binding_literal":True,
      "source_repair":repair["after_source"],"independent_source_review":CONTRACT["source_authorities"][0]["pin"],
      "publisher_schema_and_prefix_equal":True,"accepted_source_rebuilds":0,"accepted_object_replays":0,
      "historical_restore_invoked":False,"historical_verify_invoked":False,"original_endpoint_calls":0,"p196":"UNRESOLVED"})

def preflight():
    assert os.environ["GITHUB_REF_NAME"]==MANIFEST["finite_branch"]
    assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=ROOT,text=True).strip()==os.environ["GITHUB_SHA"]
    for pin in MANIFEST["files"]:local_bytes(pin,"complete current file "+pin["path"],FILES)
    registry=json.loads((HERE/"target-registry.json").read_bytes())
    assert registry["verification_scope"]=="TARGET_ONLY" and registry["active_registry_modified"] is False
    assert registry["modules"]==registry["roots"]==TARGETS
    assert registry["endpoints"]==[n for row in MANIFEST["targets"] for n in row["endpoints"]]
    assert registry["endpoint_modules"]=={n:row["module"] for row in MANIFEST["targets"] for n in row["endpoints"]}
    assert registry["full_explicit_inputs"]==135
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
      "source_commit":os.environ["GITHUB_SHA"],"fresh_modules":12,"endpoints":18,"full_explicit_inputs":135,
      "restore_only_originals":159,"historical_originals":153,"new_originals":6,"additional_historical_originals":3,
      "definition_new_theorem_credit":0,"canonical_active_tree_changed":False})

def validate_previous_intake():
    saved=local_json(BINDING["historical134"]["intake"],"original previous134 intake",FILES)
    assert saved==archive_json(BINDING["historical134"]["intake_member"],"archived previous134 intake")
    assert saved["status"]=="EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE"
    assert saved["accepted_dependency_rebuilds"]==saved["accepted_dependency_replays"]==0
    assert saved["accepted_original_sources_recompiled"] is False and saved["accepted_original_objects_replayed"] is False
    assert saved["replay_ledger_written"] is False
    assert set(saved["module_bindings"])==set(saved["selected_modules"])==set(OLD_BINDING["selected_original_order"])
    assert len(saved["module_bindings"])==134
    assert saved["single_recovered_archive"]==OLD_BINDING["archive"]
    assert saved["historical124_intake"]==OLD_BINDING["historical124"]["intake"]
    assert saved["new_original_count"]==10
    assert saved["new_original_modules"]==[r["module"] for r in OLD_BINDING["new_originals"]]
    previous_members={r["module"]:r for r in OLD_BINDING["module_members"]}
    imports={r["module"]:r["imports"] for r in CONTRACT["graph"]["nodes"]}
    provider=local_json(BINDING["authorities"]["provider"]["pin"],"actual139 original provider",FILES)
    normalized=set(BINDING["runtime_schema_qualification"]["normalized_runtime_records"])
    assert len(normalized)==11 and BINDING["runtime_schema_qualification"]["unchanged_runtime_records"]==123
    assert BINDING["runtime_schema_qualification"]["actual_runtime_binding"]==BINDING["historical134"]["intake"]
    literal_count=0
    for module,row in saved["module_bindings"].items():
        original=provider["original_records"][module]
        if module in normalized:
            assert original["acceptance_kind"] in {"C321_ORIGINAL_STRICT_CLOCK_TARGET","C324_ORIGINAL_STRICT_TARGET"}
            assert row["acceptance_kind"]=="RAW_OFFICIAL_CHECKER_RECEIPTS"
            receipt=row["original_raw_receipt"]
            assert receipt["complete_original_provider_record"]==original
            assert row["original_schema_binding"]==receipt
            assert receipt["acceptance"]==original["original_acceptance_pin"]
            assert receipt["status"]=="passed" and receipt["new_native_acceptance"] is False
            assert receipt["source_recompiled"] is False and receipt["object_replayed"] is False
        else:
            assert original==row
            literal_count+=1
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
    assert literal_count==123
    for key in ("preflight","postcheck"):
        doc=local_json(BINDING["historical134"][key],"previous134 "+key,FILES)
        assert doc==archive_json(BINDING["historical134"][key+"_member"],"archived previous134 "+key)
        assert doc["status"]=="passed"
    return saved

def validate_new_originals(saved):
    provider=local_json(BINDING["authorities"]["provider"]["pin"],"actual139 original provider",FILES)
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
    for target,row in zip(OLD_MANIFEST["targets"][:5],BINDING["new_originals"]):
        module=target["module"]
        assert row["module"]==module and module not in saved["module_bindings"]
        assert row["source"]==target["source"] and row["audit"]==target["audit"]
        assert row["endpoints"]==target["endpoints"] and row["full_explicit_inputs"]==target["full_explicit_inputs"]
        transport=BINDING["new_original_transport"][module]
        acceptance=local_json(row["acceptance"],"original acceptance "+module,FILES)
        assert acceptance==archive_json(transport["acceptance_member"],"archived acceptance "+module)
        assert acceptance["status"]=="passed" and acceptance["verification_scope"]=="TARGET_ONLY"
        assert acceptance["source_commit"]=="6febb9cd96e8fae44cd203a85b60f175fae1e296"
        assert str(acceptance["run_id"])=="52524210622" and str(acceptance["attempt"])=="1"
        assert acceptance["module"]==module and acceptance["source"]==target["source"]
        assert acceptance["imported_audit_source"]==target["audit"] and acceptance["endpoints"]==target["endpoints"]
        assert acceptance["same_object_preserved"] is True
        assert acceptance["target_lake_trace"] is None and acceptance["canonical_accepted_module_key"] is None
        assert acceptance["accepted_dependency_rebuilds"]==acceptance["accepted_dependency_replays"]==0
        assert acceptance["original_dependency_intake_sha256"]==BINDING["historical134"]["intake"]["sha256"]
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
        assert original["acceptance_kind"]=="C329_ORIGINAL_STRICT_TARGET"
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
    assert len(new_bindings)==5
    return new_bindings

def validate_incremental_originals(previous_bindings):
    projection=local_json(BINDING["incremental_provider"]["pin"],"exact original144 projection",FILES)
    assert projection["new_originals"]==BINDING["incremental_originals"]
    assert projection["new_original_records"]==BINDING["incremental_original_records"]
    runtime_bindings=projection["original_runtime_bindings"]
    archived=archive_json(runtime_bindings["selected-dependency-intake.json"]["member"],"archived literal142 intake")
    assert archived["status"]=="EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE"
    assert archived["module_bindings"]==previous_bindings and len(previous_bindings)==142
    assert archived["selected_original_count"]==142
    assert archived["accepted_dependency_rebuilds"]==archived["accepted_dependency_replays"]==0
    assert archived["accepted_original_sources_recompiled"] is False and archived["accepted_original_objects_replayed"] is False
    for name in ("preflight.json","import-postcheck.json"):
        assert archive_json(runtime_bindings[name]["member"],"archived previous142 "+name)["status"]=="passed"
    original_runtime=archive_json(runtime_bindings["runtime-identity.json"]["member"],"original official runtime identity")
    assert original_runtime["files"]=={
      "bin/lean":MANIFEST["runtime"]["compiler_sha256"],
      "lib/lean/libleanshared.so":MANIFEST["runtime"]["libleanshared_sha256"]}
    assert original_runtime["version"]=="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"
    original_download=archive_json(runtime_bindings["runtime-download.json"]["member"],"original official runtime archive")
    assert original_download["archive_bytes"]==343842845
    assert original_download["archive_sha256"]=="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"
    checker=archive_json(runtime_bindings["official-checker-identity.json"]["member"],"original official checker identity")
    assert checker["source_commit"]==CHECKER_COMMIT and checker["toolchain"]==TOOLCHAIN
    new_bindings={}
    for target,row in zip(BASE26_MANIFEST["targets"][:2],BINDING["incremental_originals"]):
        module=target["module"]
        assert row["module"]==module and module not in previous_bindings
        assert row["source"]==target["source"] and row["audit"]==target["audit"]
        assert row["endpoints"]==target["endpoints"] and row["full_explicit_inputs"]==target["full_explicit_inputs"]
        assert row["interfaces"]==target["interfaces"]
        original=BINDING["incremental_original_records"][module]
        transport=projection["new_original_transport"][module]
        acceptance=local_json(original["original_acceptance_pin"],"original acceptance "+module,FILES)
        assert acceptance==archive_json(transport["acceptance_member"],"archived acceptance "+module)
        assert acceptance["status"]=="passed" and acceptance["verification_scope"]=="TARGET_ONLY"
        assert acceptance["source_commit"]=="cb0c730597983ebf9b668e64324cbd51a11796a3"
        assert str(acceptance["run_id"])=="52543338202" and str(acceptance["attempt"])=="1"
        assert acceptance["module"]==module and acceptance["source"]==target["source"]
        assert acceptance["imported_audit_source"]==target["audit"] and acceptance["endpoints"]==target["endpoints"]
        assert acceptance["same_object_preserved"] is True
        assert acceptance["target_lake_trace"] is None and acceptance["canonical_accepted_module_key"] is None
        assert acceptance["accepted_dependency_rebuilds"]==acceptance["accepted_dependency_replays"]==0
        assert acceptance["original_dependency_intake_sha256"]==runtime_bindings["selected-dependency-intake.json"]["pin"]["sha256"]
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
        assert original["complete_root_admitted_record"]==row
        assert original["acceptance_kind"]=="C332_ORIGINAL_STRICT_TARGET"
        assert original["original_raw_receipt"]==acceptance
        assert original["direct_imports"]==target["imports"]
        assert original["source_recompiled"] is False and original["object_replayed"] is False
        assert original["original_trace"] is None
        same_tuple(original["source"],row["source"]);same_tuple(original["object"],row["object"])
        receipt={"status":"passed","module":module,"acceptance_kind":"RAW_OFFICIAL_CHECKER_RECEIPTS",
          "acceptance":original["original_acceptance_pin"],"provider":BINDING["incremental_provider"]["pin"],
          "source":row["source"],"object":row["object"],"imported_audit_source":row["audit"],
          "full_theorem_endpoints":len(row["endpoints"]),"full_explicit_inputs":row["full_explicit_inputs"],
          "genuine_original_intake":BINDING["incremental_authorities"]["independent_intake"],
          "source_recompiled":False,"object_replayed":False,"new_native_acceptance":False,
          "trace_restored":False,"complete_original_provider_record":original}
        new_bindings[module]={"source":row["source"],"object":row["object"],"original_trace":None,
          "direct_imports":target["imports"],"original_report_id":None,"original_accepted_key":None,
          "acceptance_kind":"RAW_OFFICIAL_CHECKER_RECEIPTS","original_raw_receipt":receipt,
          "original_compiled_cache_provenance":None,"original_schema_binding":receipt,
          "source_recompiled":False,"object_replayed":False}
    assert len(new_bindings)==2
    return new_bindings

def validate_recovered_originals(previous_bindings):
    projection=local_json(BINDING["recovered_provider"]["pin"],"exact original147 projection",FILES)
    peer=local_json(BINDING["recovered_authorities"]["independent_intake"]["pin"],"original3 independent intake",FILES)
    records={r["module"]:r for r in peer["original_raw_receipt_records"]}
    assert len(records)==3 and set(records)=={r["module"] for r in BINDING["recovered_originals"]}
    runtime_bindings=BINDING["recovered_runtime_bindings"]
    archived=archive_json(runtime_bindings["selected-dependency-intake.json"]["member"],"archived literal144 intake")
    assert archived["status"]=="EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE"
    assert archived["module_bindings"]==previous_bindings and len(previous_bindings)==144
    assert archived["selected_original_count"]==144
    assert archived["accepted_dependency_rebuilds"]==archived["accepted_dependency_replays"]==0
    assert archived["accepted_original_sources_recompiled"] is False and archived["accepted_original_objects_replayed"] is False
    for name in ("preflight.json","import-postcheck.json"):
        assert archive_json(runtime_bindings[name]["member"],"archived previous144 "+name)["status"]=="passed"
    original_runtime=archive_json(runtime_bindings["runtime-identity.json"]["member"],"original official runtime identity")
    assert original_runtime["files"]=={
      "bin/lean":MANIFEST["runtime"]["compiler_sha256"],
      "lib/lean/libleanshared.so":MANIFEST["runtime"]["libleanshared_sha256"]}
    assert original_runtime["version"]=="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"
    original_download=archive_json(runtime_bindings["runtime-download.json"]["member"],"original official runtime archive")
    assert original_download["archive_bytes"]==343842845
    assert original_download["archive_sha256"]=="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"
    checker=archive_json(runtime_bindings["official-checker-identity.json"]["member"],"original official checker identity")
    assert checker["source_commit"]==CHECKER_COMMIT and checker["toolchain"]==TOOLCHAIN
    new_bindings={}
    for target,row in zip(BASE24_MANIFEST["targets"][:3],BINDING["recovered_originals"]):
        module=target["module"];original=records[module]
        assert module not in previous_bindings and row==original["root_admitted_record"]
        assert original["source"]==target["source"] and original["audit"]==target["audit"]
        assert original["endpoints"]==target["endpoints"] and original["full_explicit_inputs"]==target["full_explicit_inputs"]
        assert original["interfaces"]==target["interfaces"] and original["direct_imports"]==target["imports"]
        transport=BINDING["recovered_transport"][module]
        acceptance=local_json(original["acceptance_pin"],"original acceptance "+module,FILES)
        assert acceptance==archive_json(transport["acceptance_member"],"archived acceptance "+module)
        assert acceptance==original["original_raw_receipt"]
        assert acceptance["status"]=="passed" and acceptance["verification_scope"]=="TARGET_ONLY"
        assert acceptance["source_commit"]=="c15f261da7977322114821defa530b7782dcd206"
        assert str(acceptance["run_id"])=="52551565985" and str(acceptance["attempt"])=="1"
        assert acceptance["module"]==module and acceptance["source"]==target["source"]
        assert acceptance["imported_audit_source"]==target["audit"] and acceptance["endpoints"]==target["endpoints"]
        assert acceptance["same_object_preserved"] is True
        assert acceptance["target_lake_trace"] is None and acceptance["canonical_accepted_module_key"] is None
        assert acceptance["accepted_dependency_rebuilds"]==acceptance["accepted_dependency_replays"]==0
        assert acceptance["original_dependency_intake_sha256"]==runtime_bindings["selected-dependency-intake.json"]["pin"]["sha256"]
        same_tuple(acceptance["object"],row["object"])
        source=archive_bytes(transport["source_member"],"original source "+module)
        audit=archive_bytes(transport["audit_member"],"original full imported audit "+module)
        identity(source,target["source"],"original source identity "+module)
        identity(audit,target["audit"],"original audit identity "+module)
        assert source.decode("utf-8")==original["complete_source"] and audit.decode("utf-8")==original["complete_audit"]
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
        receipt={"status":"passed","module":module,"acceptance_kind":"RAW_OFFICIAL_CHECKER_RECEIPTS",
          "acceptance":original["acceptance_pin"],"provider":BINDING["recovered_provider"]["pin"],
          "source":row["source"],"object":row["object"],"imported_audit_source":row["audit_source"],
          "full_theorem_endpoints":len(target["endpoints"]),"full_explicit_inputs":target["full_explicit_inputs"],
          "genuine_original_intake":BINDING["recovered_authorities"]["independent_intake"],
          "source_recompiled":False,"object_replayed":False,"new_native_acceptance":False,
          "trace_restored":False,"complete_original_intake_record":original}
        new_bindings[module]={"source":row["source"],"object":row["object"],"original_trace":None,
          "direct_imports":target["imports"],"original_report_id":None,"original_accepted_key":None,
          "acceptance_kind":"RAW_OFFICIAL_CHECKER_RECEIPTS","original_raw_receipt":receipt,
          "original_compiled_cache_provenance":None,"original_schema_binding":receipt,
          "source_recompiled":False,"object_replayed":False}
    assert len(new_bindings)==3
    return new_bindings

def validate_appended_originals(previous_bindings):
    runtime_bindings=BINDING["appended_runtime_bindings"]
    archived=archive_json(runtime_bindings["selected-dependency-intake.json"]["member"],"archived literal147 intake")
    assert archived["status"]=="EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE"
    assert archived["module_bindings"]==previous_bindings and len(previous_bindings)==147
    assert archived["selected_original_count"]==147
    assert archived["accepted_dependency_rebuilds"]==archived["accepted_dependency_replays"]==0
    assert archived["accepted_original_sources_recompiled"] is False and archived["accepted_original_objects_replayed"] is False
    for name in ("preflight.json","import-postcheck.json"):
        assert archive_json(runtime_bindings[name]["member"],"archived previous147 "+name)["status"]=="passed"
    original_runtime=archive_json(runtime_bindings["runtime-identity.json"]["member"],"original official runtime identity")
    assert original_runtime["files"]=={
      "bin/lean":MANIFEST["runtime"]["compiler_sha256"],
      "lib/lean/libleanshared.so":MANIFEST["runtime"]["libleanshared_sha256"]}
    assert original_runtime["version"]=="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"
    original_download=archive_json(runtime_bindings["runtime-download.json"]["member"],"original official runtime archive")
    assert original_download["archive_bytes"]==343842845
    assert original_download["archive_sha256"]=="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"
    checker=archive_json(runtime_bindings["official-checker-identity.json"]["member"],"original official checker identity")
    assert checker["source_commit"]==CHECKER_COMMIT and checker["toolchain"]==TOOLCHAIN
    assert BINDING["appended_run"]=={
      "source_commit":"f2538130c9be7b0d4142badc184aba6e78402286","run_id":52567126962,"attempt":1}
    new_bindings={}
    for target,row in zip(BASE21_MANIFEST["targets"][:2],BINDING["appended_originals"]):
        module=target["module"]
        assert row["module"]==module and module not in previous_bindings
        assert row["target"]==target
        transport=BINDING["appended_transport"][module]
        acceptance=local_json(row["acceptance_pin"],"original acceptance "+module,FILES)
        assert acceptance==archive_json(transport["acceptance_member"],"archived acceptance "+module)
        assert acceptance==row["original_acceptance"]
        assert acceptance["status"]=="passed" and acceptance["verification_scope"]=="TARGET_ONLY"
        assert acceptance["source_commit"]==BINDING["appended_run"]["source_commit"]
        assert str(acceptance["run_id"])==str(BINDING["appended_run"]["run_id"]) and str(acceptance["attempt"])=="1"
        assert acceptance["module"]==module and acceptance["source"]==target["source"]
        assert acceptance["imported_audit_source"]==target["audit"] and acceptance["endpoints"]==target["endpoints"]
        assert acceptance["same_object_preserved"] is True
        assert acceptance["target_lake_trace"] is None and acceptance["canonical_accepted_module_key"] is None
        assert acceptance["accepted_dependency_rebuilds"]==acceptance["accepted_dependency_replays"]==0
        assert acceptance["original_dependency_intake_sha256"]==runtime_bindings["selected-dependency-intake.json"]["pin"]["sha256"]
        same_tuple(acceptance["object"],row["object"])
        source=archive_bytes(transport["source_member"],"original source "+module)
        audit=archive_bytes(transport["audit_member"],"original full imported audit "+module)
        identity(source,target["source"],"original source identity "+module)
        identity(audit,target["audit"],"original audit identity "+module)
        assert source==local_bytes(target["source"],"mounted accepted source "+module,FILES)
        assert audit==local_bytes(target["audit"],"mounted accepted full audit "+module,FILES)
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
        receipt={"status":"passed","module":module,"acceptance_kind":"RAW_OFFICIAL_CHECKER_RECEIPTS",
          "acceptance":row["acceptance_pin"],"provider":BINDING["appended_provider"]["pin"],
          "source":row["source"],"object":row["object"],"imported_audit_source":row["audit"],
          "full_theorem_endpoints":len(target["endpoints"]),"full_explicit_inputs":target["full_explicit_inputs"],
          "genuine_original_intake":BINDING["appended_authorities"]["independent_intake"],
          "source_recompiled":False,"object_replayed":False,"new_native_acceptance":False,
          "trace_restored":False,"complete_original_intake_record":row["original_intake_record"]}
        new_bindings[module]={"source":row["source"],"object":row["object"],"original_trace":None,
          "direct_imports":target["imports"],"original_report_id":None,"original_accepted_key":None,
          "acceptance_kind":"RAW_OFFICIAL_CHECKER_RECEIPTS","original_raw_receipt":receipt,
          "original_compiled_cache_provenance":None,"original_schema_binding":receipt,
          "source_recompiled":False,"object_replayed":False}
    assert len(new_bindings)==2
    return new_bindings

def validate_latest_originals(previous_bindings):
    runtime_bindings=BINDING["latest_runtime_bindings"]
    archived=archive_json(runtime_bindings["selected-dependency-intake.json"]["member"],"archived literal149 intake")
    assert archived["status"]=="EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE"
    assert archived["module_bindings"]==previous_bindings and len(previous_bindings)==149
    assert archived["selected_original_count"]==149
    assert archived["accepted_dependency_rebuilds"]==archived["accepted_dependency_replays"]==0
    assert archived["accepted_original_sources_recompiled"] is False and archived["accepted_original_objects_replayed"] is False
    for name in ("preflight.json","import-postcheck.json"):
        assert archive_json(runtime_bindings[name]["member"],"archived previous149 "+name)["status"]=="passed"
    original_runtime=archive_json(runtime_bindings["runtime-identity.json"]["member"],"original official runtime identity")
    assert original_runtime["files"]=={
      "bin/lean":MANIFEST["runtime"]["compiler_sha256"],
      "lib/lean/libleanshared.so":MANIFEST["runtime"]["libleanshared_sha256"]}
    assert original_runtime["version"]=="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"
    original_download=archive_json(runtime_bindings["runtime-download.json"]["member"],"original official runtime archive")
    assert original_download["archive_bytes"]==343842845
    assert original_download["archive_sha256"]=="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"
    checker=archive_json(runtime_bindings["official-checker-identity.json"]["member"],"original official checker identity")
    assert checker["source_commit"]==CHECKER_COMMIT and checker["toolchain"]==TOOLCHAIN
    assert BINDING["latest_run"]=={
      "source_commit":"269019e5bd4dc78694927d9b292f08a34fee78c5","run_id":52576108819,"attempt":1}
    new_bindings={}
    for target,row in zip(BASE19_MANIFEST["targets"][:1],BINDING["latest_originals"]):
        module=target["module"]
        assert row["module"]==module and module not in previous_bindings
        assert row["target"]==target
        transport=BINDING["latest_transport"][module]
        acceptance=local_json(row["acceptance_pin"],"original acceptance "+module,FILES)
        assert acceptance==archive_json(transport["acceptance_member"],"archived acceptance "+module)
        assert acceptance==row["original_acceptance"]
        assert acceptance["status"]=="passed" and acceptance["verification_scope"]=="TARGET_ONLY"
        assert acceptance["source_commit"]==BINDING["latest_run"]["source_commit"]
        assert str(acceptance["run_id"])==str(BINDING["latest_run"]["run_id"]) and str(acceptance["attempt"])=="1"
        assert acceptance["module"]==module and acceptance["source"]==target["source"]
        assert acceptance["imported_audit_source"]==target["audit"] and acceptance["endpoints"]==target["endpoints"]
        assert acceptance["same_object_preserved"] is True
        assert acceptance["target_lake_trace"] is None and acceptance["canonical_accepted_module_key"] is None
        assert acceptance["accepted_dependency_rebuilds"]==acceptance["accepted_dependency_replays"]==0
        assert acceptance["original_dependency_intake_sha256"]==runtime_bindings["selected-dependency-intake.json"]["pin"]["sha256"]
        same_tuple(acceptance["object"],row["object"])
        source=archive_bytes(transport["source_member"],"original source "+module)
        audit=archive_bytes(transport["audit_member"],"original full imported audit "+module)
        identity(source,target["source"],"original source identity "+module)
        identity(audit,target["audit"],"original audit identity "+module)
        assert source==local_bytes(target["source"],"mounted accepted source "+module,FILES)
        assert audit==local_bytes(target["audit"],"mounted accepted full audit "+module,FILES)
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
        receipt={"status":"passed","module":module,"acceptance_kind":"RAW_OFFICIAL_CHECKER_RECEIPTS",
          "acceptance":row["acceptance_pin"],"provider":BINDING["latest_provider"]["pin"],
          "source":row["source"],"object":row["object"],"imported_audit_source":row["audit"],
          "full_theorem_endpoints":len(target["endpoints"]),"full_explicit_inputs":target["full_explicit_inputs"],
          "genuine_original_intake":BINDING["latest_authorities"]["independent_intake"],
          "source_recompiled":False,"object_replayed":False,"new_native_acceptance":False,
          "trace_restored":False,"complete_original_intake_record":row["original_intake_record"]}
        new_bindings[module]={"source":row["source"],"object":row["object"],"original_trace":None,
          "direct_imports":target["imports"],"original_report_id":None,"original_accepted_key":None,
          "acceptance_kind":"RAW_OFFICIAL_CHECKER_RECEIPTS","original_raw_receipt":receipt,
          "original_compiled_cache_provenance":None,"original_schema_binding":receipt,
          "source_recompiled":False,"object_replayed":False}
    assert len(new_bindings)==1
    return new_bindings


def validate_recent_originals(previous_bindings):
    runtime_bindings=BINDING["recent_runtime_bindings"]
    archived=archive_json(runtime_bindings["selected-dependency-intake.json"]["member"],"archived literal150 intake")
    assert archived["status"]=="EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE"
    assert archived["module_bindings"]==previous_bindings and len(previous_bindings)==150
    assert archived["selected_original_count"]==150
    assert archived["accepted_dependency_rebuilds"]==archived["accepted_dependency_replays"]==0
    assert archived["accepted_original_sources_recompiled"] is False and archived["accepted_original_objects_replayed"] is False
    for name in ("preflight.json","import-postcheck.json"):
        assert archive_json(runtime_bindings[name]["member"],"archived previous150 "+name)["status"]=="passed"
    original_runtime=archive_json(runtime_bindings["runtime-identity.json"]["member"],"original official runtime identity")
    assert original_runtime["files"]=={
      "bin/lean":MANIFEST["runtime"]["compiler_sha256"],
      "lib/lean/libleanshared.so":MANIFEST["runtime"]["libleanshared_sha256"]}
    assert original_runtime["version"]=="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"
    original_download=archive_json(runtime_bindings["runtime-download.json"]["member"],"original official runtime archive")
    assert original_download["archive_bytes"]==343842845
    assert original_download["archive_sha256"]=="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"
    checker=archive_json(runtime_bindings["official-checker-identity.json"]["member"],"original official checker identity")
    assert checker["source_commit"]==CHECKER_COMMIT and checker["toolchain"]==TOOLCHAIN
    assert BINDING["recent_run"]=={
      "source_commit":"08c3281fbe593243ef5ea139f87e2caaa6834dd4","run_id":52584921033,"attempt":1}
    new_bindings={}
    for target,row in zip(BASE18_MANIFEST["targets"][:3],BINDING["recent_originals"]):
        module=target["module"]
        assert row["module"]==module and module not in previous_bindings
        assert row["target"]==target
        transport=BINDING["recent_transport"][module]
        acceptance=local_json(row["acceptance_pin"],"original acceptance "+module,FILES)
        assert acceptance==archive_json(transport["acceptance_member"],"archived acceptance "+module)
        assert acceptance==row["original_acceptance"]
        assert acceptance["status"]=="passed" and acceptance["verification_scope"]=="TARGET_ONLY"
        assert acceptance["source_commit"]==BINDING["recent_run"]["source_commit"]
        assert str(acceptance["run_id"])==str(BINDING["recent_run"]["run_id"]) and str(acceptance["attempt"])=="1"
        assert acceptance["module"]==module and acceptance["source"]==target["source"]
        assert acceptance["imported_audit_source"]==target["audit"] and acceptance["endpoints"]==target["endpoints"]
        assert acceptance["same_object_preserved"] is True
        assert acceptance["target_lake_trace"] is None and acceptance["canonical_accepted_module_key"] is None
        assert acceptance["accepted_dependency_rebuilds"]==acceptance["accepted_dependency_replays"]==0
        assert acceptance["original_dependency_intake_sha256"]==runtime_bindings["selected-dependency-intake.json"]["pin"]["sha256"]
        same_tuple(acceptance["object"],row["object"])
        source=archive_bytes(transport["source_member"],"original source "+module)
        audit=archive_bytes(transport["audit_member"],"original full imported audit "+module)
        identity(source,target["source"],"original source identity "+module)
        identity(audit,target["audit"],"original audit identity "+module)
        assert source==local_bytes(target["source"],"mounted accepted source "+module,FILES)
        assert audit==local_bytes(target["audit"],"mounted accepted full audit "+module,FILES)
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
        receipt={"status":"passed","module":module,"acceptance_kind":"RAW_OFFICIAL_CHECKER_RECEIPTS",
          "acceptance":row["acceptance_pin"],"provider":BINDING["recent_provider"]["pin"],
          "source":row["source"],"object":row["object"],"imported_audit_source":row["audit"],
          "full_theorem_endpoints":len(target["endpoints"]),"full_explicit_inputs":target["full_explicit_inputs"],
          "genuine_original_intake":BINDING["recent_authorities"]["independent_intake"],
          "source_recompiled":False,"object_replayed":False,"new_native_acceptance":False,
          "trace_restored":False,"complete_original_intake_record":row["original_intake_record"]}
        new_bindings[module]={"source":row["source"],"object":row["object"],"original_trace":None,
          "direct_imports":target["imports"],"original_report_id":None,"original_accepted_key":None,
          "acceptance_kind":"RAW_OFFICIAL_CHECKER_RECEIPTS","original_raw_receipt":receipt,
          "original_compiled_cache_provenance":None,"original_schema_binding":receipt,
          "source_recompiled":False,"object_replayed":False}
    assert len(new_bindings)==3
    return new_bindings


def validate_transported_original153():
    spec=BINDING["current159_runtime_bindings"]["selected-dependency-intake.json"]
    archived_bytes=archive_bytes(spec["member"],"transported original153 intake")
    assert archived_bytes==local_bytes(spec["pin"],"ordinary original153 intake",FILES)
    saved=json.loads(archived_bytes)
    assert saved["status"]=="EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE"
    assert saved["selected_original_count"]==153
    assert saved["accepted_dependency_rebuilds"]==saved["accepted_dependency_replays"]==0
    assert saved["accepted_original_sources_recompiled"] is False and saved["accepted_original_objects_replayed"] is False
    assert saved["replay_ledger_written"] is False
    assert saved["current153_projection"]==BASE153_BINDING["recent_provider"]["pin"]
    assert saved["selected_transport_archives"]==BASE153_BINDING["archives"]
    assert saved["requested_roots"]==BASE153_BINDING["requested_roots"]
    bindings=saved["module_bindings"]
    assert set(bindings)==set(saved["selected_modules"])==set(BASE153_BINDING["selected_original_order"])
    members={r["module"]:r for r in BASE153_BINDING["module_members"]}
    kinds={}
    for module,row in bindings.items():
        assert row["source_recompiled"] is False and row["object_replayed"] is False
        assert row["acceptance_kind"] in BINDING["prior153_acceptance_kind_counts"]
        kinds[row["acceptance_kind"]]=kinds.get(row["acceptance_kind"],0)+1
        same_tuple(row["source"],members[module]["source"]);same_tuple(row["object"],members[module]["object"])
        if row["original_trace"] is None:assert members[module].get("trace") is None
        else:same_tuple(row["original_trace"],members[module]["trace"])
        assert row["direct_imports"]==next(r["imports"] for r in BASE15_CONTRACT["graph"]["nodes"] if r["module"]==module)
    assert kinds==BINDING["prior153_acceptance_kind_counts"]
    return saved

def validate_current159_originals(previous_bindings):
    runtime_bindings=BINDING["current159_runtime_bindings"]
    archived=archive_json(runtime_bindings["selected-dependency-intake.json"]["member"],"archived literal153 intake")
    assert archived["status"]=="EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE"
    assert archived["module_bindings"]==previous_bindings and len(previous_bindings)==153
    assert archived["selected_original_count"]==153
    assert archived["accepted_dependency_rebuilds"]==archived["accepted_dependency_replays"]==0
    assert archived["accepted_original_sources_recompiled"] is False and archived["accepted_original_objects_replayed"] is False
    for name in ("preflight.json","import-postcheck.json"):
        assert archive_json(runtime_bindings[name]["member"],"archived previous153 "+name)["status"]=="passed"
    original_runtime=archive_json(runtime_bindings["runtime-identity.json"]["member"],"original official runtime identity")
    assert original_runtime["files"]=={
      "bin/lean":MANIFEST["runtime"]["compiler_sha256"],
      "lib/lean/libleanshared.so":MANIFEST["runtime"]["libleanshared_sha256"]}
    assert original_runtime["version"]=="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"
    original_download=archive_json(runtime_bindings["runtime-download.json"]["member"],"original official runtime archive")
    assert original_download["archive_bytes"]==343842845
    assert original_download["archive_sha256"]=="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"
    checker=archive_json(runtime_bindings["official-checker-identity.json"]["member"],"original official checker identity")
    assert checker["source_commit"]==CHECKER_COMMIT and checker["toolchain"]==TOOLCHAIN
    assert BINDING["current159_run"]=={
      "source_commit":"840520b297748ad9ab2bb24cfe5e687689c7faf6","run_id":52602181237,"attempt":1}
    new_bindings={}
    for target,row in zip(BASE15_MANIFEST["targets"][:6],BINDING["current159_originals"]):
        module=target["module"]
        assert row["module"]==module and module not in previous_bindings
        assert row["target"]==target
        transport=BINDING["current159_transport"][module]
        acceptance=local_json(row["acceptance_pin"],"original acceptance "+module,FILES)
        assert acceptance==archive_json(transport["acceptance_member"],"archived acceptance "+module)
        assert acceptance==row["original_acceptance"]
        assert acceptance["status"]=="passed" and acceptance["verification_scope"]=="TARGET_ONLY"
        assert acceptance["source_commit"]==BINDING["current159_run"]["source_commit"]
        assert str(acceptance["run_id"])==str(BINDING["current159_run"]["run_id"]) and str(acceptance["attempt"])=="1"
        assert acceptance["module"]==module and acceptance["source"]==target["source"]
        assert acceptance["imported_audit_source"]==target["audit"] and acceptance["endpoints"]==target["endpoints"]
        assert acceptance["same_object_preserved"] is True
        assert acceptance["target_lake_trace"] is None and acceptance["canonical_accepted_module_key"] is None
        assert acceptance["accepted_dependency_rebuilds"]==acceptance["accepted_dependency_replays"]==0
        assert acceptance["original_dependency_intake_sha256"]==runtime_bindings["selected-dependency-intake.json"]["pin"]["sha256"]
        same_tuple(acceptance["object"],row["object"])
        source=archive_bytes(transport["source_member"],"original source "+module)
        audit=archive_bytes(transport["audit_member"],"original full imported audit "+module)
        identity(source,target["source"],"original source identity "+module)
        identity(audit,target["audit"],"original audit identity "+module)
        assert source==local_bytes(target["source"],"mounted accepted source "+module,FILES)
        assert audit==local_bytes(target["audit"],"mounted accepted full audit "+module,FILES)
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
        receipt={"status":"passed","module":module,"acceptance_kind":"RAW_OFFICIAL_CHECKER_RECEIPTS",
          "acceptance":row["acceptance_pin"],"provider":BINDING["current159_provider"]["pin"],
          "source":row["source"],"object":row["object"],"imported_audit_source":row["audit"],
          "full_theorem_endpoints":len(target["endpoints"]),"full_explicit_inputs":target["full_explicit_inputs"],
          "genuine_original_intake":BINDING["current159_authorities"]["independent_intake"],
          "source_recompiled":False,"object_replayed":False,"new_native_acceptance":False,
          "trace_restored":False,"complete_original_intake_record":row["original_intake_record"]}
        new_bindings[module]={"source":row["source"],"object":row["object"],"original_trace":None,
          "direct_imports":target["imports"],"original_report_id":None,"original_accepted_key":None,
          "acceptance_kind":"RAW_OFFICIAL_CHECKER_RECEIPTS","original_raw_receipt":receipt,
          "original_compiled_cache_provenance":None,"original_schema_binding":receipt,
          "source_recompiled":False,"object_replayed":False}
    assert len(new_bindings)==6
    return new_bindings


def restore():
    assert not WORK.exists(),"Fresh original materialization only"
    assert len(BINDING["archives"])==1
    for descriptor in BINDING["archives"]:
        archive=OLD.archive_index(descriptor["id"])
        assert archive["row"]==descriptor
    saved=validate_transported_original153()
    new_bindings=validate_current159_originals(saved["module_bindings"])
    bindings=dict(saved["module_bindings"]);assert not set(bindings)&set(new_bindings)
    bindings.update(new_bindings)
    members={r["module"]:r for r in BINDING["module_members"]}
    assert set(bindings)==set(members)==set(BINDING["selected_original_order"]) and len(bindings)==159
    parser=source_parser();payloads={};external=set()
    for module in BINDING["selected_original_order"]:
        row=bindings[module];member=members[module];parts=[]
        for index,kind in enumerate(("source","object")):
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
    assert reached==set(bindings),"Exact reachable159 originals only"
    original_bytes=local_bytes(BINDING["current159_runtime_bindings"]["selected-dependency-intake.json"]["pin"],"literal transported original153 intake",FILES)
    dest=OUT/"original-transport-history"/"historical153-selected-dependency-intake.json"
    dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(original_bytes)
    for module,row in saved["module_bindings"].items():assert bindings[module]==row
    save("selected-dependency-intake.json",{"status":"EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE",
      "requested_roots":BINDING["requested_roots"],"selected_modules":sorted(bindings),
      "module_bindings":bindings,"toolchain_imports":sorted(external),
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"replay_ledger_written":False,
      "selected_transport_archives":BINDING["archives"],"historical153_intake":BINDING["current159_runtime_bindings"]["selected-dependency-intake.json"]["pin"],
      "current159_projection":BINDING["current159_provider"]["pin"],
      "new_original_modules":list(new_bindings),"new_original_count":6,"selected_original_count":159,
      "historical153_bindings_literal":True,"single_archive_transport":True,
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
      "replay_ledger_written":False,"single_archive_transport":True,"selected_original_count":159})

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
      "fresh_target_compilations":12,"fresh_target_official_replays":12,"explicit_imported_type_audits":18,
      "fresh_target_imported_audit_processes":12,"explicit_imported_type_examples":18,
      "theorem_endpoints":18,"relocated_definition_endpoints":0,"relocated_definition_new_theorem_credit":0,
      "full_explicit_audit_arguments":135,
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
        c356_binding()
        with current_context():
            {"preflight":preflight,"restore":restore,"official_checker":official_checker,
             "verify":verify,"collect":collect}[args.stage]()
    except Exception as exc:
        save(args.stage+"-failure.json",{"status":"blocked" if str(exc).startswith("LAUNCH_BLOCKED:") else "failed",
          "stage":args.stage,"exception":type(exc).__name__,"message":str(exc),"verification_scope":"TARGET_ONLY"})
        raise
