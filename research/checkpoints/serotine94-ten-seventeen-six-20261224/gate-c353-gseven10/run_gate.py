#!/usr/bin/env python3
"""Separate GSeven10 gate; restore exactly92 accepted originals without accepted-proof reexecution."""
import argparse, contextlib, hashlib, importlib.util, json, os, pathlib, re, shutil, subprocess
ROOT=pathlib.Path(os.environ["GITHUB_WORKSPACE"]).resolve()
HERE=pathlib.Path(__file__).resolve().parent
OUT=pathlib.Path(os.environ["RUNNER_TEMP"])/"r94-evidence"
OUT.mkdir(parents=True,exist_ok=True)
PREVIOUS_PINS=json.loads("{\"runner\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c337-remaining19/run_gate.py\",\"blob\":\"7924d9c4d201a5b6f5fc18439f2c23b3e37fbd51\",\"bytes\":89558,\"sha256\":\"e914068ea3882c1d41191f6703b575a19aafa952c3efc647c1d0ff73e6e92b32\"},\"manifest\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c337-remaining19/gate_manifest.json\",\"blob\":\"0e495c04006a038bd617f9a2c3b93dbc808eeaf5\",\"bytes\":369219,\"sha256\":\"3351ed08b6f89cea56bce8b8a67b06e794413de0acf53efbb7dfa97d68361e6f\"},\"READY\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c337-remaining19/dependency-carriers.json\",\"blob\":\"c03ccb35d4bdc1a4fca35439e55e511b52319437\",\"bytes\":1052364,\"sha256\":\"ab164cea07fce2b17eb904e280511e48f29fa55fa18be83487f0093860efd4fe\"},\"registry\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c337-remaining19/target-registry.json\",\"blob\":\"f8bb6ad607897cb9f636430f7192de1110db755b\",\"bytes\":10527,\"sha256\":\"0551355f9d060cd4aedc83522fe308203e95b5e79b213339a99dfc310b529567\"},\"persist\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c337-remaining19/persist.py\",\"blob\":\"a339e242bc5f8db81e1670dec1d45157f0cd4785\",\"bytes\":10782,\"sha256\":\"accdbf9792ebd9f4f46dd9d3fa413366a102fc793b6f38b4cc5175464aac10fe\"},\"workflow\":{\"path\":\".github/workflows/serotine94-c337-remaining19.yml\",\"blob\":\"b165eb3b21750464072b4586f8e1bf7de3a31c5b\",\"bytes\":14959,\"sha256\":\"8bb0fb29993833b282b6f37a8fb297deb2f143a034ccab2a873cca72fe662c95\"}}")
EXPECTED_SCOPE=json.loads("{\"target_modules\":10,\"theorem_endpoints\":20,\"full_explicit_inputs\":169,\"selected_restore_only_originals\":92,\"historical_selected_provider_originals\":150,\"project_nodes\":102,\"project_edges\":174,\"toolchain_edges\":3,\"archives\":1,\"parts\":5,\"archive_bytes\":19913443,\"source_object_members\":184,\"retained_traces\":1}")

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
    local_bytes(_pin,"literal previous19 "+_name)
_prior_manifest_sha=os.environ.get("P196_EXPECTED_MANIFEST_SHA256")
try:
    os.environ["P196_EXPECTED_MANIFEST_SHA256"]=PREVIOUS_PINS["manifest"]["sha256"]
    _spec=importlib.util.spec_from_file_location("r94_c342_literal_previous19",ROOT/relative(PREVIOUS_PINS["runner"]["path"]))
    assert _spec is not None and _spec.loader is not None
    PREVIOUS=importlib.util.module_from_spec(_spec)
    _spec.loader.exec_module(PREVIOUS)
finally:
    if _prior_manifest_sha is None:os.environ.pop("P196_EXPECTED_MANIFEST_SHA256",None)
    else:os.environ["P196_EXPECTED_MANIFEST_SHA256"]=_prior_manifest_sha
OLD=PREVIOUS.OLD
OLD_MANIFEST=PREVIOUS.MANIFEST
assert OLD_MANIFEST==local_json(PREVIOUS_PINS["manifest"],"literal previous19 manifest")
_MANIFEST_RAW=(HERE/"gate_manifest.json").read_bytes()
assert hashlib.sha256(_MANIFEST_RAW).hexdigest()==os.environ["P196_EXPECTED_MANIFEST_SHA256"]
MANIFEST=json.loads(_MANIFEST_RAW)
FILES={r["path"]:r for r in MANIFEST["files"]}
assert len(FILES)==len(MANIFEST["files"])
CONTRACT_PIN=MANIFEST["contract"]
CONTRACT=local_json(CONTRACT_PIN,"complete GSeven10 contract",FILES)
BINDING=local_json(MANIFEST["recovery_binding"],"exact selected92 binding",FILES)
assert json.loads((HERE/"dependency-carriers.json").read_bytes())==BINDING
SELECTION=local_json(MANIFEST["source_selection"],"complete GSeven10 selection",FILES)
CONTEXT=local_json(CONTRACT["source_context"],"complete102 source context",FILES)
TARGETS=[r["module"] for r in MANIFEST["targets"]]
WORK=OUT/"target-work";SOURCES=WORK/"sources";OBJECTS=WORK/"objects";AUDITS=WORK/"audits"
TOOLCHAIN=OLD.TOOLCHAIN;CHECKER_COMMIT=OLD.CHECKER_COMMIT
for _name in ("module_path","match","sha","save","check_dependencies","run","runtime","official_checker",
              "proof_environment","audit_axioms","active_tree_unchanged","source_parser"):
    globals()[_name]=getattr(OLD,_name)
HISTORICAL_PINS={**PREVIOUS.HISTORICAL_PINS,**{"previous19_"+k:v for k,v in PREVIOUS_PINS.items()}}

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

def gseven_binding():
    assert MANIFEST["schema"]==CONTRACT["actual_schema"]=="P196_C353_GSEVEN10_ORIGINAL92_ACTUAL_V1"
    assert CONTRACT["schema"]=="P196_C353_GSEVEN10_ORIGINAL92_CONTRACT_V1"
    assert MANIFEST["verification_scope"]=="TARGET_ONLY"
    assert MANIFEST["canonical_active_integration"]=="BLOCKED_SEPARATE_GATE_REQUIRED"
    assert MANIFEST["external_activation_gate"]=="GENUINE_ACTUAL_FINAL_REQUIRED_NO_SELF_REFERENTIAL_RECEIPT"
    assert MANIFEST["evidence_prefix"]==CONTRACT["evidence_prefix"]
    assert MANIFEST["targets"]==CONTRACT["targets"]==SELECTION["targets"]
    assert MANIFEST["execution"]==CONTRACT["execution"]
    assert MANIFEST["source_selection"]==CONTRACT["source_selection"]
    assert MANIFEST["recovery_binding"]==CONTRACT["restoration_binding"]
    assert CONTRACT["source_context"]==BINDING["complete_source_context"]
    assert MANIFEST["scope"]==BINDING["scope"]==SELECTION["scope"]==CONTRACT["scope"]==EXPECTED_SCOPE
    assert len(TARGETS)==10 and len(set(TARGETS))==10
    assert sum(len(r["endpoints"]) for r in MANIFEST["targets"])==20
    assert sum(r["full_explicit_inputs"] for r in MANIFEST["targets"])==169
    assert CONTRACT["previous_controls"]==PREVIOUS_PINS
    assert MANIFEST["runtime"]==OLD_MANIFEST["runtime"] and MANIFEST["policy"]==OLD_MANIFEST["policy"]
    assert MANIFEST["source_parser"]==OLD_MANIFEST["source_parser"]
    assert MANIFEST["base_commit"]==OLD_MANIFEST["base_commit"] and MANIFEST["finite_branch"]==OLD_MANIFEST["finite_branch"]
    old_gate=local_json(CONTRACT["historical_gseven11_controls"]["manifest"],"literal executed GSeven11 manifest",FILES)
    assert MANIFEST["files"][:len(old_gate["files"])]==old_gate["files"]
    assert old_gate["files"][:len(OLD_MANIFEST["files"])]==OLD_MANIFEST["files"]
    prior=authority(BINDING["prior_control_DATA"],"existing GSeven11 whole DATA")
    assert prior["genuine_independent_DATA"] is True and prior["whole_DATA"] is True
    historical_bytes=local_bytes(BINDING["historical91_provider"],"whole literal prior91 provider",FILES)
    historical=json.loads(historical_bytes)
    old_binding=local_json(BINDING["historical91_binding"],"whole literal old91 binding",FILES)
    old90_bytes=local_bytes(old_binding["historical90_binding"],"whole literal old90 binding",FILES)
    old90=json.loads(old90_bytes)
    assert historical["historical90_complete_raw"].encode("utf-8")==old90_bytes
    assert historical["module_members"]==old_binding["module_members"]
    assert historical["selected_original_order"]==old_binding["selected_original_order"]
    assert authority(old_binding["selected_provider"],"literal original91 provider")==historical
    authority(old_binding["selected_provider_review"],"existing original91 provider authority")
    for label,spec in old_binding["new_original1_authorities"].items():
        authority(spec,"existing SevenOlder original1 "+label)
    current=authority(MANIFEST["selected_original_provider"],"selected original92 projection")
    current_peer=authority(MANIFEST["selected_original_provider_review"],"genuine original92 intake and provider review")
    assert current_peer["genuine_independent_intake"] is True and current_peer["genuine_independent_provider_review"] is True
    assert current_peer["all_checks_pass"] is True and current_peer["blocking_findings"]==[]
    assert MANIFEST["selected_original_provider"]==BINDING["selected_provider"]
    assert MANIFEST["selected_original_provider_review"]==BINDING["selected_provider_review"]
    assert MANIFEST["selected_provider_original_count"]==92
    assert current["historical91_complete_raw"].encode("utf-8")==historical_bytes
    assert current["historical91_module_members"]==historical["module_members"]
    assert current["historical91_binding"]==BINDING["historical91_provider"]
    assert current["historical_selected_provider"]==historical["historical_selected_provider"]
    assert current["historical_selected_provider_review"]==historical["historical_selected_provider_review"]
    assert BINDING["selected_original_order"]==CONTRACT["selected_original_order"]==current["selected_original_order"]
    assert BINDING["module_members"]==current["module_members"]
    assert BINDING["archives"]==current["archives"] and BINDING["raw_intakes"]==current["raw_intakes"]==[]
    assert len(BINDING["selected_original_order"])==len(BINDING["module_members"])==92
    assert len(set(BINDING["selected_original_order"]))==92
    assert [r["module"] for r in BINDING["module_members"]]==BINDING["selected_original_order"]
    assert BINDING["selected_original_order"][:-1]==historical["selected_original_order"]
    assert len(BINDING["archives"])==1 and len(BINDING["archives"][0]["parts"])==5
    assert BINDING["archives"][0]["bytes"]==19913443
    fixed=authority(old90["selected_provider"],"literal complete150 historical provider")
    authority(old90["selected_provider_review"],"existing complete150 provider authority")
    fixed_members={r["module"]:r for r in fixed["module_members"]}
    assert len(old90["module_members"])==90
    for row in old90["module_members"]:assert row==fixed_members[row["module"]]
    for old,row in zip(historical["module_members"],BINDING["module_members"][:-1]):
        expected={**old}
        for kind in ("source","object","trace"):
            if old[kind] is not None:expected[kind]={**old[kind],"archive_id":BINDING["archives"][0]["id"]}
        assert row==expected
    accepted=current["new_original1"]
    assert accepted["module"]==BINDING["selected_original_order"][-1]
    assert accepted["historical_target_descriptor"]==old_gate["targets"][0]
    assert accepted["module"] not in TARGETS
    assert set(TARGETS).isdisjoint(set(BINDING["selected_original_order"]))
    assert set(BINDING["requested_roots"])=={dep for row in MANIFEST["targets"] for dep in row["imports"] if dep in set(BINDING["selected_original_order"])}
    root_original=authority(BINDING["new_original1_authorities"]["root_intake"],"saved CZeroFourth Root intake")
    independent=authority(BINDING["new_original1_authorities"]["independent_intake"],"genuine CZeroFourth independent intake")
    assert root_original["record"]==accepted
    assert independent["accepted_modules"]==[accepted]
    for key in ("provider","independent_intake","root_intake"):
        authority(old90["historical139_authorities"][key],"existing139 "+key)
    assert {r["module"] for r in SELECTION["source_review_authorities"]}==set(TARGETS)
    for spec in SELECTION["source_review_authorities"]:
        authority(spec,"selected source authority "+spec["module"])
        if "prior_source_review" in spec:authority(spec["prior_source_review"],"unchanged parent whole source authority")
    authority(MANIFEST["final_source_context_review"],"existing corrected ActualOlder source/context authority")
    data=authority(MANIFEST["independent_DATA"],"genuine current residual10 control DATA")
    assert data["genuine_independent_DATA"] is True and data["whole_DATA"] is True and data["all_checks_pass"] is True
    assert data["blocking_findings"]==[]
    assert CONTEXT["pending_topological_order"]==TARGETS
    assert len(CONTEXT["nodes"])==102 and len(CONTEXT["project_edges"])==174
    assert len(CONTEXT["external_import_edges"])==3 and len(CONTEXT["accepted_original_records"])==92
    nodes={r["module"]:r for r in CONTEXT["nodes"]}
    assert set(nodes)==set(TARGETS)|set(BINDING["selected_original_order"])
    assert len(nodes)==len(CONTEXT["nodes"])
    top={m:i for i,m in enumerate(CONTEXT["topological_order"])}
    assert set(top)==set(nodes) and len(top)==len(nodes)
    for edge in CONTEXT["project_edges"]:
        assert top[edge["to"]]<top[edge["from"]]
        assert edge["to"] in nodes[edge["from"]]["direct_imports"]
    assert sorted((r["from"],r["to"]) for r in CONTEXT["project_edges"])==sorted((n["module"],dep) for n in nodes.values() for dep in n["direct_imports"] if dep.startswith("P196."))
    for row in MANIFEST["targets"]:
        node=nodes[row["module"]]
        assert row["imports"]==node["direct_imports"]
        same_tuple(row["source"],node["source"])
        same_tuple(row["audit"],node["pending_audit"].get("source") or node["pending_audit"]["pin"])
        assert row["full_explicit_inputs"]==sum(x["full_explicit_input_count"] for x in row["interfaces"])
        assert row["endpoints"]==[x["public_endpoint"] for x in row["interfaces"]]
        assert all(x["ordered_application"].strip() for x in row["interfaces"])
    publisher=local_bytes(MANIFEST["publisher_source"],"current publisher",FILES).decode("utf-8")
    assert 'PREFIX='+json.dumps(MANIFEST["evidence_prefix"]) in publisher
    assert 'manifest["schema"]=="'+MANIFEST["schema"]+'"' in publisher

def preflight():
    assert os.environ["GITHUB_REF_NAME"]==MANIFEST["finite_branch"]
    assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=ROOT,text=True).strip()==os.environ["GITHUB_SHA"]
    for pin in MANIFEST["files"]:local_bytes(pin,"complete current file "+pin["path"],FILES)
    registry=json.loads((HERE/"target-registry.json").read_bytes())
    assert registry["verification_scope"]=="TARGET_ONLY" and registry["active_registry_modified"] is False
    assert registry["modules"]==registry["roots"]==TARGETS
    assert registry["endpoints"]==[n for row in MANIFEST["targets"] for n in row["endpoints"]]
    assert registry["endpoint_modules"]=={n:row["module"] for row in MANIFEST["targets"] for n in row["endpoints"]}
    assert registry["full_explicit_inputs"]==EXPECTED_SCOPE["full_explicit_inputs"]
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
      "source_commit":os.environ["GITHUB_SHA"],"fresh_modules":EXPECTED_SCOPE["target_modules"],"endpoints":EXPECTED_SCOPE["theorem_endpoints"],"full_explicit_inputs":EXPECTED_SCOPE["full_explicit_inputs"],
      "restore_only_originals":92,"historical_provider_originals":150,"new_originals":1,"selected_archives":1,
      "definition_new_theorem_credit":0,"canonical_active_tree_changed":False})

def validate_original_subset():
    archive=BINDING["archives"][0]
    descriptor=local_json(archive["parts_manifest"],"current five-part archive descriptor",FILES)
    assert descriptor["schema"]=="p196-exact-file-chunks-v1"
    assert descriptor["bytes"]==archive["bytes"] and descriptor["sha256"]==archive["sha256"]
    assert len(descriptor["parts"])==len(archive["parts"])==5
    offset=0
    for i,(declared,pin) in enumerate(zip(descriptor["parts"],archive["parts"])):
        assert declared["index"]==pin["index"]==i and declared["offset"]==pin["offset"]==offset
        assert declared["path"]==pin["path"] and declared["blob_sha"]==pin["blob"]
        same_tuple(declared,pin);local_bytes(pin,"selected archive part",FILES);offset+=pin["bytes"]
    assert offset==archive["bytes"]
    material=OLD.archive_index(archive["id"])
    assert material["row"]==archive
    index_bytes=local_bytes(archive["member_index"],"complete current archive member index",FILES)
    member_index=json.loads(index_bytes)
    assert archive_bytes({**archive["member_index"],"archive_id":archive["id"],"member":"SHA256SUMS.json"},"archived member index")==index_bytes
    historical=local_json(BINDING["historical91_binding"],"whole old91 binding",FILES)
    historical_provider=local_json(BINDING["historical91_provider"],"whole old91 provider",FILES)
    old90=local_json(historical["historical90_binding"],"whole original90 binding",FILES)
    provider=authority(BINDING["selected_provider"],"original92 projection")
    transport=BINDING["original91_transport"]
    saved_bytes=local_bytes(transport["intake"],"complete actual old91 intake",FILES)
    assert archive_bytes(transport["intake_member"],"archived old91 intake")==saved_bytes
    saved=json.loads(saved_bytes)
    pre=local_json(transport["preflight"],"actual old91 preflight",FILES)
    post=local_json(transport["postcheck"],"actual old91 postcheck",FILES)
    assert archive_json(transport["preflight_member"],"archived old91 preflight")==pre
    assert archive_json(transport["postcheck_member"],"archived old91 postcheck")==post
    assert saved["status"]=="EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE"
    assert saved["accepted_dependency_rebuilds"]==saved["accepted_dependency_replays"]==0
    assert saved["accepted_original_sources_recompiled"] is False and saved["accepted_original_objects_replayed"] is False
    assert saved["replay_ledger_written"] is False
    assert len(saved["module_bindings"])==len(saved["selected_modules"])==91
    assert set(saved["module_bindings"])==set(saved["selected_modules"])==set(historical["selected_original_order"])
    assert saved["module_members"]==historical["module_members"]==historical_provider["module_members"]
    assert saved["full_selected_provider"]==historical["selected_provider"]["pin"]
    assert saved["full_selected_provider_review"]==historical["selected_provider_review"]["pin"]
    assert saved["full_selected_provider_original_count"]==saved["selected_original_count"]==91
    assert saved["historical90_binding"]==historical["historical90_binding"]
    assert saved["historical90_intake"]==historical["original90_transport"]["intake"]
    assert saved["new_original1_authorities"]==historical["new_original1_authorities"]
    assert saved["new_original_modules"]==[historical_provider["new_original1"]["module"]]
    assert saved["new_original_count"]==1
    assert pre["status"]==post["status"]=="passed" and pre["restore_only_originals"]==91
    assert pre["source_commit"]==archive["original_source_commit"]
    assert pre["canonical_active_tree_changed"] is False and post["canonical_active_tree_changed"] is False
    assert set(post["selected_modules"])==set(saved["selected_modules"])
    provider139=authority(old90["historical139_authorities"]["provider"],"literal admitted139 historical provider")
    old90_names=set(old90["selected_original_order"])
    selected={}
    for row in BINDING["module_members"][:-1]:
        module=row["module"];original=saved["module_bindings"][module]
        if module in old90_names:
            assert original==provider139["original_records"][module]
        else:
            prior=historical_provider["new_original1"]
            assert module==prior["module"] and original["acceptance_kind"]=="RAW_OFFICIAL_CHECKER_RECEIPTS"
            assert original["original_raw_receipt"]["complete_original_intake_record"]==prior
            assert original["original_schema_binding"]==original["original_raw_receipt"]
            assert original["source"]==prior["source"] and original["object"]==prior["object"]
            assert original["direct_imports"]==prior["direct_imports"]
            assert original["original_raw_receipt"]["genuine_original_intake"]==historical["new_original1_authorities"]["independent_intake"]
        assert original["source_recompiled"] is False and original["object_replayed"] is False
        for kind in ("source","object","trace"):
            member=row[kind]
            if member is not None:
                assert member["archive_id"]==archive["id"]
                same_tuple(member_index[member["member"]],member)
                same_tuple(member,original["original_trace" if kind=="trace" else kind])
            elif kind=="trace":assert original["original_trace"] is None
        selected[module]=original
    record=provider["new_original1"];module=record["module"];row=BINDING["module_members"][-1]
    assert module==row["module"] and module not in selected
    raw=record["original_raw_receipt"]
    accepted_bytes=local_bytes(record["acceptance_pin"],"new original acceptance",FILES)
    assert archive_bytes({**record["acceptance_pin"],"archive_id":archive["id"],"member":record["members"]["acceptance"]},"archived new acceptance")==accepted_bytes
    assert json.loads(accepted_bytes)==raw
    assert raw["status"]=="passed" and raw["verification_scope"]=="TARGET_ONLY"
    assert raw["source_commit"]==archive["original_source_commit"]
    assert str(raw["run_id"])==str(archive["original_run_id"]) and str(raw["attempt"])==str(archive["original_attempt"])
    assert raw["module"]==module and raw["same_object_preserved"] is True
    assert raw["source"]==record["source"] and raw["imported_audit_source"]==record["audit"]
    assert raw["object"]==record["object"] and raw["audit_object"]==record["audit_object"]
    assert raw["endpoints"]==record["endpoints"] and len(raw["endpoints"])==3 and record["full_explicit_inputs"]==34
    assert raw["original_dependency_intake_sha256"]==transport["intake"]["sha256"]
    assert raw["accepted_dependency_rebuilds"]==raw["accepted_dependency_replays"]==0
    assert raw["target_lake_trace"] is None and raw["canonical_accepted_module_key"] is None
    assert raw["canonical_active_integration"]=="BLOCKED_SEPARATE_GATE_REQUIRED"
    assert set(raw["observed_axioms"])==set(raw["endpoints"])
    assert all(set(v)<={"propext","Classical.choice","Quot.sound"} for v in raw["observed_axioms"].values())
    for label,kind in (("source","source"),("object","object"),("audit_source","audit"),("audit_object","audit_object")):
        member=record["members"][label];pin=record[kind]
        same_tuple(member_index[member],pin)
        if label in ("source","audit_source"):
            data=archive_bytes({**pin,"archive_id":archive["id"],"member":member},"new original "+label)
            assert data==record["complete_source" if label=="source" else "complete_audit"].encode("utf-8")
        elif label=="audit_object":
            archive_bytes({**pin,"archive_id":archive["id"],"member":member},"new original audit object")
    same_tuple(row["source"],record["source"]);same_tuple(row["object"],record["object"])
    assert row["source"]["member"]==record["members"]["source"] and row["object"]["member"]==record["members"]["object"] and row["trace"] is None
    for stage in ("compile","replay","audit_stage"):
        item=record["actual_stage_records"][stage];receipt=item["record"]
        for key in ("record_pin","log_pin"):
            pin=item[key];member=pin["path"].rsplit("/",1)[-1]
            data=local_bytes(pin,"new original "+stage+" "+key,FILES)
            assert archive_bytes({**pin,"archive_id":archive["id"],"member":member},"archived original stage")==data
            same_tuple(member_index[member],pin)
            same_tuple(raw["actual_stage_receipts"][member],pin)
            if key=="record_pin":assert json.loads(data)==receipt
        assert receipt["status"]=="passed" and receipt["returncode"]==0
        assert receipt["address_space_bytes"]==8589934592 and receipt["stack_bytes"]==67108864
        assert receipt["wall_seconds_limit"]==1200 and len(receipt["cpu_affinity"])==1
        assert receipt["log_bytes"]==item["log_pin"]["bytes"] and receipt["log_sha256"]==item["log_pin"]["sha256"]
        if stage=="replay":
            assert receipt["command"][-1]==module and receipt["log_bytes"]==0
        else:
            assert all(flag in receipt["command"] for flag in ("-j1","-s65536","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false"))
            if stage=="compile":assert receipt["log_bytes"]==0
    assert raw["official_checker"]["source_commit"]==CHECKER_COMMIT and raw["official_checker"]["toolchain"]==TOOLCHAIN
    log_item=record["actual_stage_records"]["audit_stage"]
    assert audit_axioms(local_bytes(log_item["log_pin"],"original full audit log",FILES).decode("utf-8"),record["endpoints"])==raw["observed_axioms"]
    receipt={"status":"passed","module":module,"acceptance_kind":"RAW_OFFICIAL_CHECKER_RECEIPTS",
      "acceptance":record["acceptance_pin"],"provider":BINDING["selected_provider"]["pin"],
      "source":record["source"],"object":record["object"],"imported_audit_source":record["audit"],
      "full_theorem_endpoints":3,"full_explicit_inputs":34,
      "genuine_original_intake":BINDING["new_original1_authorities"]["independent_intake"],
      "source_recompiled":False,"object_replayed":False,"new_native_acceptance":False,
      "trace_restored":False,"complete_original_intake_record":record}
    selected[module]={"source":record["source"],"object":record["object"],"original_trace":None,
      "direct_imports":record["direct_imports"],"original_report_id":None,"original_accepted_key":None,
      "acceptance_kind":"RAW_OFFICIAL_CHECKER_RECEIPTS","original_raw_receipt":receipt,
      "original_compiled_cache_provenance":None,"original_schema_binding":receipt,
      "source_recompiled":False,"object_replayed":False}
    assert len(selected)==92
    return saved_bytes,selected

def restore():
    assert not WORK.exists(),"Fresh original materialization only"
    saved_bytes,bindings=validate_original_subset()
    members={r["module"]:r for r in BINDING["module_members"]}
    parser=source_parser();payloads={};external=set()
    for module in BINDING["selected_original_order"]:
        row=bindings[module];member=members[module];parts=[]
        for kind in ("source","object"):
            data=archive_bytes(member[kind],module+" exact original "+kind)
            identity(data,row[kind],module+" retained historical "+kind);parts.append(data)
        imports=parser.imports(parts[0].decode("utf-8"))
        assert imports==row["direct_imports"],module
        for dep in imports:
            if dep.startswith("P196."):assert dep in bindings and dep not in TARGETS,module+" unbound original import"
            else:
                assert dep.split(".")[0] in {"Init","Lean","Std"};external.add(dep)
        trace=None
        if row["original_trace"] is not None:
            trace=archive_bytes(member["trace"],module+" retained original trace")
            assert hashlib.sha256(TOOLCHAIN.encode()+parts[1]+trace).hexdigest()==row["original_accepted_key"]
        else:assert member["trace"] is None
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
    assert reached==set(bindings) and len(reached)==92,"Exact minimal92 originals only"
    dest=OUT/"original-transport-history"/"historical91-selected-dependency-intake.json"
    dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(saved_bytes)
    current_provider_bytes=local_bytes(MANIFEST["selected_original_provider"]["pin"],"complete selected accepted provider",FILES)
    provider_dest=OUT/"original-transport-history"/"complete-selected-provider.json"
    provider_dest.write_bytes(current_provider_bytes)
    save("selected-dependency-intake.json",{"status":"EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE",
      "requested_roots":BINDING["requested_roots"],"selected_modules":sorted(bindings),"module_bindings":bindings,
      "toolchain_imports":sorted(external),"accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,
      "replay_ledger_written":False,"selected_transport_archives":BINDING["archives"],"module_members":BINDING["module_members"],
      "historical91_intake":BINDING["original91_transport"]["intake"],"historical91_binding":BINDING["historical91_binding"],"historical91_provider":BINDING["historical91_provider"],
      "full_selected_provider":MANIFEST["selected_original_provider"]["pin"],
      "full_selected_provider_review":MANIFEST["selected_original_provider_review"]["pin"],
      "full_selected_provider_original_count":MANIFEST["selected_provider_original_count"],
      "selected_original_count":92,"selected_archive_count":1,"selected_archive_parts":5,
      "new_original_modules":[BINDING["selected_original_order"][-1]],"new_original_count":1,
      "new_original1_authorities":BINDING["new_original1_authorities"],
      "accepted_original_sources_recompiled":False,"accepted_original_objects_replayed":False})
    for module,(source,obj,trace) in payloads.items():
        paths=[(module_path(SOURCES,module,".lean"),source),(module_path(OBJECTS,module,".olean"),obj)]
        if trace is not None:paths.append((module_path(OUT/"original-trace-evidence",module,".trace"),trace))
        for path,data in paths:
            assert not path.exists(),str(path)
            path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(data)
    for row in MANIFEST["targets"]:
        dest=module_path(SOURCES,row["module"],".lean");assert not dest.exists()
        dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(local_bytes(row["source"],row["module"]+" pending source",FILES))
    check_dependencies()
    save("import-intake.json",{"status":"passed","verification_scope":"TARGET_ONLY","selected_modules":sorted(bindings),
      "selected_bindings_sha256":sha((OUT/"selected-dependency-intake.json").read_bytes()),
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"lake_companions_created":False,
      "replay_ledger_written":False,"selected_original_count":92,"single_archive_transport":True})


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
    assert [r["module"] for r in accepted]==TARGETS and sum(len(r["endpoints"]) for r in accepted)==EXPECTED_SCOPE["theorem_endpoints"]
    save("acceptance.json",{"status":"passed","verification_scope":"TARGET_ONLY","source_commit":os.environ["GITHUB_SHA"],
      "base":MANIFEST["base_commit"],"targets":TARGETS,"modules":accepted,"endpoint_count":EXPECTED_SCOPE["theorem_endpoints"],
      "fresh_target_compilations":EXPECTED_SCOPE["target_modules"],"fresh_target_official_replays":EXPECTED_SCOPE["target_modules"],"explicit_imported_type_audits":EXPECTED_SCOPE["theorem_endpoints"],
      "fresh_target_imported_audit_processes":EXPECTED_SCOPE["target_modules"],"explicit_imported_type_examples":EXPECTED_SCOPE["theorem_endpoints"],
      "theorem_endpoints":EXPECTED_SCOPE["theorem_endpoints"],"relocated_definition_endpoints":0,"relocated_definition_new_theorem_credit":0,
      "full_explicit_audit_arguments":EXPECTED_SCOPE["full_explicit_inputs"],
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
        gseven_binding()
        with current_context():
            {"preflight":preflight,"restore":restore,"official_checker":official_checker,
             "verify":verify,"collect":collect}[args.stage]()
    except Exception as exc:
        save(args.stage+"-failure.json",{"status":"blocked" if str(exc).startswith("LAUNCH_BLOCKED:") else "failed",
          "stage":args.stage,"exception":type(exc).__name__,"message":str(exc),"verification_scope":"TARGET_ONLY"})
        raise
