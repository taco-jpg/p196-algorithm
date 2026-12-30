#!/usr/bin/env python3
"""Local actual148189 remainder; restore123 accepted originals and verify three pending targets."""
import argparse, contextlib, hashlib, importlib.util, importlib.machinery, json, os, pathlib, re, shutil, subprocess
ROOT=pathlib.Path(os.environ["GITHUB_WORKSPACE"]).resolve()
HERE=pathlib.Path(__file__).resolve().parent
OUT=pathlib.Path(os.environ["RUNNER_TEMP"])/"r94-evidence"
OUT.mkdir(parents=True,exist_ok=True)
PREVIOUS_PINS=json.loads("{\"runner\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c337-remaining19/run_gate.py\",\"blob\":\"7924d9c4d201a5b6f5fc18439f2c23b3e37fbd51\",\"bytes\":89558,\"sha256\":\"e914068ea3882c1d41191f6703b575a19aafa952c3efc647c1d0ff73e6e92b32\"},\"manifest\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c337-remaining19/gate_manifest.json\",\"blob\":\"0e495c04006a038bd617f9a2c3b93dbc808eeaf5\",\"bytes\":369219,\"sha256\":\"3351ed08b6f89cea56bce8b8a67b06e794413de0acf53efbb7dfa97d68361e6f\"},\"READY\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c337-remaining19/dependency-carriers.json\",\"blob\":\"c03ccb35d4bdc1a4fca35439e55e511b52319437\",\"bytes\":1052364,\"sha256\":\"ab164cea07fce2b17eb904e280511e48f29fa55fa18be83487f0093860efd4fe\"},\"registry\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c337-remaining19/target-registry.json\",\"blob\":\"f8bb6ad607897cb9f636430f7192de1110db755b\",\"bytes\":10527,\"sha256\":\"0551355f9d060cd4aedc83522fe308203e95b5e79b213339a99dfc310b529567\"},\"persist\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c337-remaining19/persist.py\",\"blob\":\"a339e242bc5f8db81e1670dec1d45157f0cd4785\",\"bytes\":10782,\"sha256\":\"accdbf9792ebd9f4f46dd9d3fa413366a102fc793b6f38b4cc5175464aac10fe\"},\"workflow\":{\"path\":\".github/workflows/serotine94-c337-remaining19.yml\",\"blob\":\"b165eb3b21750464072b4586f8e1bf7de3a31c5b\",\"bytes\":14959,\"sha256\":\"8bb0fb29993833b282b6f37a8fb297deb2f143a034ccab2a873cca72fe662c95\"}}")
EXPECTED_SCOPE=json.loads("{\"target_modules\":3,\"theorem_endpoints\":10,\"full_explicit_inputs\":57,\"selected_restore_only_originals\":123,\"historical_selected_provider_originals\":159,\"project_nodes\":126,\"project_edges\":194,\"toolchain_edges\":3,\"archives\":1,\"parts\":9,\"archive_bytes\":33628123,\"source_object_members\":246,\"retained_traces\":0,\"legacy_encoded_objects\":0,\"legacy_wire_parts\":0,\"legacy_wire_bytes\":0,\"historical_CP152_originals\":25}")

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
CONTRACT=local_json(CONTRACT_PIN,"complete local148189 contract",FILES)
BINDING=local_json(MANIFEST["recovery_binding"],"exact selected123 single-archive binding",FILES)
assert json.loads((HERE/"dependency-carriers.json").read_bytes())==BINDING
SELECTION=local_json(MANIFEST["source_selection"],"complete local148189 selection",FILES)
CONTEXT=local_json(CONTRACT["source_context"],"complete126 source context",FILES)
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

def local148189_binding():
    assert MANIFEST["schema"]==CONTRACT["actual_schema"]=="P196_C364_LOCAL148189_ORIGINAL123_ACTUAL_V1"
    assert CONTRACT["schema"]=="P196_C364_LOCAL148189_ORIGINAL123_CONTRACT_V1"
    assert MANIFEST["verification_scope"]=="TARGET_ONLY"
    assert MANIFEST["canonical_active_integration"]=="BLOCKED_SEPARATE_GATE_REQUIRED"
    assert MANIFEST["external_activation_gate"]=="GENUINE_ACTUAL_FINAL_REQUIRED_NO_SELF_REFERENTIAL_RECEIPT"
    assert MANIFEST["targets"]==CONTRACT["targets"]==SELECTION["targets"]
    assert MANIFEST["execution"]==CONTRACT["execution"]
    assert MANIFEST["scope"]==CONTRACT["scope"]==BINDING["scope"]==SELECTION["scope"]==EXPECTED_SCOPE
    assert MANIFEST["source_selection"]==CONTRACT["source_selection"]
    assert MANIFEST["recovery_binding"]==CONTRACT["restoration_binding"]
    assert CONTRACT["source_context"]==BINDING["complete_source_context"]==SELECTION["frozen_context"]
    assert len(TARGETS)==3 and len(set(TARGETS))==3
    assert sum(len(r["endpoints"]) for r in MANIFEST["targets"])==10
    assert sum(r["full_explicit_inputs"] for r in MANIFEST["targets"])==57
    historical=local_json(CONTRACT["previous_actual_manifest"],"literal previous local4 manifest",FILES)
    historical_contract=local_json(CONTRACT["previous_contract"],"literal previous local4 contract",FILES)
    historical_selection=local_json(CONTRACT["previous_selection"],"literal previous local4 selection",FILES)
    assert historical["targets"]==historical_contract["targets"]==historical_selection["targets"]
    for key in ("base_commit","finite_branch","runtime","policy","source_parser"):
        assert MANIFEST[key]==historical[key]==OLD_MANIFEST[key],"literal protected runtime "+key
    assert MANIFEST["files"][:len(historical["files"])]==historical["files"]
    prior_data=authority(CONTRACT["previous_whole_DATA"],"genuine previous local4 DATA")
    assert prior_data["reviewed_contract"]==historical["contract"]
    assert prior_data["reviewed_recovery_binding"]==historical["recovery_binding"]
    assert prior_data["reviewed_restoration_projection"]==BINDING["prior122_projection"]
    projection=local_json(BINDING["restoration_projection"],"complete current original123 projection",FILES)
    assert BINDING["schema"]=="P196_C364_LOCAL148189_ORIGINAL123_BINDING_V1"
    assert projection["schema"]=="R94_C364_LOCAL148189_ORIGINAL123_SINGLE_ARCHIVE_RESTORATION_PROJECTION_V1"
    assert projection["selected_original_count"]==123 and len(projection["module_members"])==123
    assert projection["selected_original_order"]==BINDING["selected_original_order"]
    assert projection["archives"]==projection["selected_archives"] and BINDING["raw_intakes"]==[]
    expected_archives=json.loads(json.dumps(projection["archives"]))
    for selected_archive in expected_archives:
        for part in selected_archive["parts"]:
            if "blob_sha" in part:
                assert "blob" not in part or part["blob"]==part["blob_sha"]
                part["blob"]=part["blob_sha"]
    assert expected_archives==BINDING["archives"]
    assert projection["scope"]==BINDING["projection_scope"]
    assert [r["module"] for r in projection["module_members"]]==BINDING["selected_original_order"]
    prior_raw=local_bytes(BINDING["prior122_projection"],"literal old original122 projection",FILES)
    prior=json.loads(prior_raw)
    inverse=local_json(BINDING["prior122_inverse"],"whole122 provider inverse",FILES)
    assert inverse["previous_provider"]==BINDING["prior122_projection"]
    assert inverse["selected_provider"]==BINDING["restoration_projection"]
    reconstructed=json.loads(json.dumps(projection))
    reconstructed["selected_original_order"]=projection["selected_original_order"][:122]
    reconstructed["selected_original_rows"]=projection["selected_original_rows"][:122]
    reconstructed["selected_archives"]=projection["historical122_archives"]
    reconstructed["archives"]=projection["historical122_archives"]
    reconstructed["module_members"]=projection["historical122_module_members"]
    for key,value in inverse["small_field_preimages"].items():reconstructed[key]=value
    for key in inverse["added_top_level_fields"]:del reconstructed[key]
    assert (json.dumps(reconstructed,ensure_ascii=False,indent=2)+"\n").encode("utf-8")==prior_raw
    assert projection["selected_original_rows"][:122]==prior["selected_original_rows"]
    assert projection["selected_original_order"][:122]==prior["selected_original_order"]
    provider_review=authority(MANIFEST["original123_provider_review"],"genuine current original123 provider review")
    assert provider_review["genuine_independent_provider_review"] is True and provider_review["all_checks_pass"] is True
    assert provider_review["blocking_findings"]==[] and provider_review["subject_corrections"]==[]
    assert provider_review["reviewed_provider"]==BINDING["restoration_projection"]
    assert len(projection["appended_12910_records"])==1
    original=projection["appended_12910_records"][0]
    assert original==local_json(BINDING["accepted_12910_root_record"],"complete accepted12910 original record",FILES)
    assert original["historical_target_descriptor"]==historical["targets"][2]
    assert original["source"]["pin"]==historical["targets"][2]["source"] and original["audit"]["pin"]==historical["targets"][2]["audit"]
    assert original["module"] not in TARGETS and original["module"]==BINDING["selected_original_order"][-1]
    assert BINDING["requested_roots"]==projection["requested_roots"]+[original["module"]]
    assert len(set(BINDING["requested_roots"]))==len(BINDING["requested_roots"])
    assert set(TARGETS).isdisjoint(BINDING["selected_original_order"])
    for name,spec in projection["appended_12910_authorities"].items():
        if name!="genuine_independent_provider_review":authority(spec,"completed original12910 authority "+name)
    assert len(BINDING["archives"])==1
    archive=BINDING["archives"][0]
    assert archive["format"]=="tar.gz" and archive["member_root"]==""
    assert len(archive["parts"])==9 and archive["bytes"]==33628123
    assert archive["sha256"]=="6e72e422a20429b5d3704de68959982094c8d1d79e938d197500a8a7b7c533ec"
    for i,p in enumerate(archive["parts"]):
        assert p["index"]==i and p["offset"]==sum(x["bytes"] for x in archive["parts"][:i])
        same_tuple(FILES[p["path"]],p)
    assert sum(p["bytes"] for p in archive["parts"])==archive["bytes"]
    graph=SELECTION["graph"]
    assert len(graph["nodes"])==126 and len(graph["project_edges"])==194 and len(graph["external_import_edges"])==3
    assert graph["project_edges"]==CONTEXT["graph"]["project_edges"]
    assert graph["external_import_edges"]==CONTEXT["graph"]["external_import_edges"]
    nodes={r["module"]:r for r in graph["nodes"]}
    assert set(nodes)==set(TARGETS)|set(BINDING["selected_original_order"])
    positions={m:i for i,m in enumerate(graph["topological_order"])}
    assert len(positions)==126
    for edge in graph["project_edges"]:
        assert positions[edge["to"]]<positions[edge["from"]]
        assert edge["to"] in nodes[edge["from"]]["imports"]
    assert [m for m in graph["topological_order"] if m in TARGETS]==TARGETS
    assert [m for m in graph["topological_order"] if m not in TARGETS]==BINDING["selected_original_order"]
    assert SELECTION["accepted_topological_order"]==BINDING["selected_original_order"]
    assert SELECTION["pending_topological_order"]==SELECTION["requested_roots"]==TARGETS
    restored=json.loads(json.dumps(MANIFEST["targets"]))
    restored[0]["source"]=historical["targets"][0]["source"]
    restored.insert(2,historical["targets"][2])
    assert restored==historical["targets"]
    for row in MANIFEST["targets"]:
        assert row["imports"]==nodes[row["module"]]["imports"]
        assert row["endpoints"]==[r["public_endpoint"] for r in row["interfaces"]]
        assert row["full_explicit_inputs"]==sum(r["full_explicit_input_count"] for r in row["interfaces"])
        assert all(r["ordered_application"].strip() for r in row["interfaces"])
    assert [s["module"] for s in CONTRACT["source_authorities"]]==TARGETS
    for row,spec in zip(MANIFEST["targets"],CONTRACT["source_authorities"]):
        assert spec["source"]==row["source"] and spec["audit"]==row["audit"]
        authority(spec,"genuine source authority "+row["module"])
        if "prior_whole_source_authority" in spec:authority(spec["prior_whole_source_authority"],"unchanged source predecessor authority")
    scheduler=authority(CONTRACT["scheduler_authority"],"genuine future scheduler source review")
    assert scheduler["all_checks_pass"] is True and scheduler["source_findings"]==CONTRACT["scheduler_source_assessments"]
    assert scheduler["input_pins"]["verify"]==CONTRACT["scheduler_verify"]
    data=authority(MANIFEST["independent_DATA"],"genuine local3 control DATA")
    assert data["genuine_independent_DATA"] is True and data["whole_DATA"] is True
    assert data["all_checks_pass"] is True and data["blocking_findings"]==[] and data["subject_corrections"]==[]
    assert data["scope"]==EXPECTED_SCOPE
    assert data["reviewed_contract"]==CONTRACT_PIN and data["reviewed_recovery_binding"]==MANIFEST["recovery_binding"]
    assert data["reviewed_restoration_projection"]==BINDING["restoration_projection"]
    assert MANIFEST["new_original_restoration"]["module"]==original["module"]
    assert MANIFEST["new_original_restoration"]["already_accepted"] is True
    assert MANIFEST["new_original_restoration"]["selected_for_compilation"] is False
    assert MANIFEST["new_original_restoration"]["original_record"]==BINDING["accepted_12910_root_record"]
    assert MANIFEST["evidence_prefix"]==CONTRACT["evidence_prefix"]
    publisher=local_bytes(MANIFEST["publisher_source"],"current publisher",FILES).decode("utf-8")
    assert 'PREFIX='+json.dumps(MANIFEST["evidence_prefix"]) in publisher
    assert 'manifest["schema"]=="'+MANIFEST["schema"]+'"' in publisher
    save("c364-local3-current-binding.json",{"status":"passed","scope":EXPECTED_SCOPE,
      "restoration_projection":BINDING["restoration_projection"],"provider_review":MANIFEST["original123_provider_review"]["pin"],
      "previous_DATA":CONTRACT["previous_whole_DATA"]["pin"],"scheduler_source_review":CONTRACT["scheduler_authority"]["pin"],
      "old122_records_literal":True,"accepted_12910_restored_only":True,
      "CP152_decoder_invocations":0,"historical_file_map_still_hashed":True})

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
      "restore_only_originals":123,"historical_provider_originals":159,"new_originals":1,"selected_archives":1,
      "existing_CP152_encoded_originals":0,"historical_CP152_originals":25,
      "definition_new_theorem_credit":0,"canonical_active_tree_changed":False})

def validate_original_subset():
    projection=local_json(BINDING["restoration_projection"],"complete original123 projection",FILES)
    authority(MANIFEST["original123_provider_review"],"genuine current original123 provider authority")
    archive_id=BINDING["archives"][0]["id"]
    def runtime_json(name):
        spec=projection["current123_runtime_bindings"][name]
        archived={**spec["pin"],"archive_id":archive_id,"member":spec["member"]}
        raw=archive_bytes(archived,"original local4 "+name)
        assert raw==local_bytes(spec["pin"],"ordinary original local4 "+name,FILES)
        return json.loads(raw),raw
    saved,saved_bytes=runtime_json("selected-dependency-intake.json")
    assert saved["status"]=="EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE"
    assert saved["selected_original_count"]==122 and len(saved["module_bindings"])==122
    assert saved["accepted_dependency_rebuilds"]==saved["accepted_dependency_replays"]==0
    assert saved["accepted_original_sources_recompiled"] is False and saved["accepted_original_objects_replayed"] is False
    assert saved["replay_ledger_written"] is False
    assert projection["current123_runtime_bindings"]["selected-dependency-intake.json"]["pin"]==BINDING["prior122_native_intake"]
    assert saved_bytes==local_bytes(BINDING["prior122_native_intake"],"whole previous original122 native intake",FILES)
    assert set(saved["module_bindings"])==set(BINDING["selected_original_order"][:-1])
    assert saved["selected_modules"]==sorted(BINDING["selected_original_order"][:-1])
    assert saved["restoration_projection"]==BINDING["prior122_projection"]
    post,post_raw=runtime_json("import-postcheck.json")
    assert post["status"]=="passed" and post["canonical_active_tree_changed"] is False
    assert post["selected_modules"]==saved["selected_modules"]
    intake,_=runtime_json("import-intake.json")
    assert intake["status"]=="passed" and intake["selected_original_count"]==122
    assert intake["selected_modules"]==saved["selected_modules"] and intake["selected_bindings_sha256"]==sha(saved_bytes)
    assert intake["accepted_dependency_rebuilds"]==intake["accepted_dependency_replays"]==0
    checker,_=runtime_json("official-checker-identity.json")
    assert checker["source_commit"]==CHECKER_COMMIT and checker["toolchain"]==TOOLCHAIN
    assert checker["executable_sha256"]=="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
    tool,_=runtime_json("runtime-identity.json")
    assert tool["files"]["bin/lean"]=="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
    download,_=runtime_json("runtime-download.json")
    assert download=={"archive_bytes":343842845,"archive_sha256":"6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"}
    bindings={m:saved["module_bindings"][m] for m in BINDING["selected_original_order"][:-1]}
    prior=local_json(BINDING["prior122_projection"],"literal prior122 provider",FILES)
    original_rows={r["module"]:r for r in prior["selected_original_rows"]}
    assert set(original_rows)==set(bindings)
    for module,row in bindings.items():
        assert row["source_recompiled"] is False and row["object_replayed"] is False
        assert row["original_trace"] is None
        assert row["direct_imports"]==original_rows[module]["direct_imports"]
        same_tuple(row["source"],original_rows[module]["source"])
        same_tuple(row["object"],original_rows[module]["object"])
    record=projection["appended_12910_records"][0]
    root=local_json(BINDING["accepted_12910_root_record"],"complete accepted12910 original record",FILES)
    assert record==root
    assert root["schema"]=="R94_C364_12910_NATIVE_ORIGINAL_RECORD_V1" and root["status"]=="ORIGINAL_NATIVE_ACCEPTED"
    assert root["original_endpoint"]=="CLOSED_AFTER_SINGLE_FULL_ACQUISITION"
    assert root["original_run_id"]==52640790880 and root["original_job_id"]==162901785652 and root["original_attempt"]==1
    assert root["source_commit"]=="6f6f8d49ca84036872dd0c0b550ca3758badaa56"
    assert root["global_integrity_confirmed"] is True and root["whole_batch_accepted"] is False
    module=root["module"];target=root["historical_target_descriptor"];name=target["name"]
    assert module not in bindings and module not in TARGETS
    acceptance,acceptance_raw=runtime_json("acceptance-"+name+".json")
    assert acceptance_raw==root["acceptance"]["raw"].encode("utf-8")
    identity(acceptance_raw,root["acceptance"]["pin"],"original12910 acceptance")
    assert acceptance["status"]=="passed" and acceptance["verification_scope"]=="TARGET_ONLY"
    assert acceptance["source_commit"]==root["source_commit"]
    assert str(acceptance["run_id"])==str(root["original_run_id"]) and str(acceptance["attempt"])==str(root["original_attempt"])
    assert acceptance["module"]==module and acceptance["same_object_preserved"] is True
    assert acceptance["source"]==root["source"]["pin"]==target["source"]
    assert acceptance["imported_audit_source"]==root["audit"]["pin"]==target["audit"]
    assert acceptance["endpoints"]==root["endpoints"]==target["endpoints"]
    assert len(root["endpoints"])==1 and root["full_explicit_inputs"]==target["full_explicit_inputs"]==6
    assert acceptance["official_checker"]==checker==root["official_checker"]
    assert acceptance["original_dependency_intake_sha256"]==sha(saved_bytes)
    assert root["original_dependency_intake"]==BINDING["prior122_native_intake"]
    assert acceptance["accepted_dependency_rebuilds"]==acceptance["accepted_dependency_replays"]==0
    ledger,ledger_raw=runtime_json("dependency-scheduler.json")
    assert ledger_raw==root["final_scheduler"]["raw"].encode("utf-8")
    identity(ledger_raw,root["final_scheduler"]["pin"],"final original12910 scheduler")
    assert ledger["global_integrity_confirmed"] is True and "global_failure" not in ledger
    assert ledger["source_commit"]==root["source_commit"]
    assert str(ledger["run_id"])==str(root["original_run_id"]) and str(ledger["attempt"])==str(root["original_attempt"])
    assert ledger["partial_objects_are_eligible"] is False and ledger["batch_success_requires_all_requested_targets"] is True
    assert module in ledger["accepted_modules"]
    states=[row for row in ledger["target_states"] if row["module"]==module]
    assert len(states)==1
    state=states[0]
    assert state["status"]=="ACCEPTED" and state["all_three_strict_stages_passed"] is True
    assert state["acceptance_file"]=="acceptance-"+name+".json"
    identity(acceptance_raw,state["acceptance_identity"],"ledger original12910 acceptance")
    assert post_raw==root["unchanged_original_postcheck"]["raw"].encode("utf-8")
    identity(post_raw,root["unchanged_original_postcheck"]["pin"],"final original12910 dependency postcheck")
    expected={stage+"-"+name+suffix for stage in ("compile","official-replay","imported-type-audit") for suffix in (".json",".log")}
    assert set(root["stages"])==set(acceptance["actual_stage_receipts"])==expected
    for stage_name,stage_record in root["stages"].items():
        spec=projection["current123_runtime_bindings"][stage_name]
        assert spec["pin"]==stage_record["pin"] and spec["member"]==stage_name
        raw=archive_bytes({**spec["pin"],"archive_id":archive_id,"member":spec["member"]},"exact original12910 stage "+stage_name)
        assert raw==local_bytes(spec["pin"],"ordinary original12910 stage "+stage_name,FILES)
        assert raw==stage_record["raw"].encode("utf-8")
        same_tuple(spec["pin"],acceptance["actual_stage_receipts"][stage_name])
        if stage_name.endswith(".json"):
            stage=json.loads(raw)
            assert stage["status"]=="passed" and stage["returncode"]==0
            assert stage["address_space_bytes"]==8589934592 and stage["stack_bytes"]==67108864
            assert stage["wall_seconds_limit"]==1200 and len(stage["cpu_affinity"])==1
            log_pin=root["stages"][stage_name[:-5]+".log"]["pin"]
            assert stage["log_bytes"]==log_pin["bytes"] and stage["log_sha256"]==log_pin["sha256"]
    observed=acceptance["observed_axioms"]
    assert observed==root["observed_axioms"] and set(observed)==set(root["endpoints"])
    assert all(set(v)<={"propext","Classical.choice","Quot.sound"} for v in observed.values())
    audit_raw=archive_bytes({**root["audit"]["pin"],"archive_id":archive_id,"member":root["audit_member"]},"original full6 audit source")
    assert audit_raw==local_bytes(root["audit"]["pin"],"ordinary full6 original audit",FILES)
    assert audit_raw==root["audit"]["raw"].encode("utf-8")
    archive_bytes({**root["audit_object"],"archive_id":archive_id,"member":root["audit_object"]["archive_member"]},"original imported audit object")
    same_tuple(root["object"],acceptance["object"])
    same_tuple(root["audit_object"],acceptance["audit_object"])
    bindings[module]={"acceptance_kind":"C364_12910_ORIGINAL_STRICT_TARGET",
      "direct_imports":target["imports"],"source":root["source"]["pin"],"object":root["object"],
      "source_recompiled":False,"object_replayed":False,"original_trace":None,
      "original_accepted_key":None,"original_compiled_cache_provenance":None,
      "original_raw_receipt":acceptance,"original_report_id":root["acceptance"]["pin"]["blob"],
      "original_schema_binding":{"module":module,"complete_original_record":BINDING["accepted_12910_root_record"],
        "source_commit":root["source_commit"],"run_id":root["original_run_id"],"attempt":root["original_attempt"],
        "full_type_audit_endpoints":1,"full_explicit_inputs":6,"final_global_integrity_confirmed":True,
        "final_scheduler":root["final_scheduler"]["pin"],"original_dependency_postcheck":root["unchanged_original_postcheck"]["pin"],
        "whole_batch_accepted":False,"new_current_native_acceptance_claimed":False,"canonical_adoption_claimed":False}}
    assert len(bindings)==123 and list(bindings)==BINDING["selected_original_order"]
    assert set(bindings).isdisjoint(TARGETS)
    return saved_bytes,bindings

def restore():
    assert not WORK.exists(),"Fresh isolated original restoration only"
    saved_bytes,bindings=validate_original_subset()
    projection=local_json(BINDING["restoration_projection"],"original123 projection",FILES)
    rows={r["module"]:r for r in projection["module_members"]}
    assert len(rows)==123
    parser=source_parser();payloads={};external=set()
    for module in BINDING["selected_original_order"]:
        row=rows[module];original=bindings[module];parts=[]
        for kind in ("source","object"):
            data=archive_bytes(row[kind],module+" exact original "+kind)
            identity(data,row[kind],module+" selected "+kind)
            identity(data,original[kind],module+" historical original "+kind)
            parts.append(data)
        imports=parser.imports(parts[0].decode("utf-8"))
        assert imports==original["direct_imports"],module
        for dep in imports:
            if dep.startswith("P196."):assert dep in bindings and dep not in TARGETS,module+" unbound original import"
            else:
                assert dep.split(".")[0] in {"Init","Lean","Std"};external.add(dep)
        assert original["original_trace"] is None and row["trace"] is None
        payloads[module]=(parts[0],parts[1])
    reached=set();active=set()
    def visit(module):
        if module in reached:return
        assert module not in active,"Original import cycle"
        active.add(module)
        for dep in bindings[module]["direct_imports"]:
            if dep.startswith("P196."):visit(dep)
        active.remove(module);reached.add(module)
    for module in BINDING["requested_roots"]:visit(module)
    assert reached==set(bindings) and len(reached)==123,"Exact local123 originals only"
    history=OUT/"original-transport-history";history.mkdir(parents=True,exist_ok=True)
    (history/"historical122-selected-dependency-intake.json").write_bytes(saved_bytes)
    (history/"original123-single-archive-projection.json").write_bytes(local_bytes(BINDING["restoration_projection"],"whole original123 projection",FILES))
    (history/"historical122-single-archive-projection.json").write_bytes(local_bytes(BINDING["prior122_projection"],"whole historical original122 projection",FILES))
    save("selected-dependency-intake.json",{"status":"EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE",
      "requested_roots":BINDING["requested_roots"],"selected_modules":sorted(bindings),"module_bindings":bindings,
      "toolchain_imports":sorted(external),"selected_original_count":123,"historical_original122":122,"new_original_12910":1,
      "selected_transport_archives":BINDING["archives"],"selected_legacy_wire_pins":[],
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"replay_ledger_written":False,
      "restoration_projection":BINDING["restoration_projection"],"provider123_review":MANIFEST["original123_provider_review"]["pin"],
      "original_12910_record":BINDING["accepted_12910_root_record"],"historical122_intake":BINDING["prior122_native_intake"],
      "historical122_bindings_literal":True,"legacy_decoded_original_objects":0,"current_gzip_zlib_wire_payloads":0,
      "accepted_original_sources_recompiled":False,"accepted_original_objects_replayed":False,
      "CP162_target_routine_executed":False,"new_object_encodings":0})
    for module,(source,obj) in payloads.items():
        for path,data in [(module_path(SOURCES,module,".lean"),source),(module_path(OBJECTS,module,".olean"),obj)]:
            assert not path.exists(),str(path)
            path.parent.mkdir(parents=True,exist_ok=True)
            with path.open("xb") as stream:stream.write(data)
            path.chmod(0o444)
    for row in MANIFEST["targets"]:
        dest=module_path(SOURCES,row["module"],".lean");assert not dest.exists()
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(local_bytes(row["source"],row["module"]+" pending source",FILES))
    check_dependencies()
    save("import-intake.json",{"status":"passed","verification_scope":"TARGET_ONLY","selected_modules":sorted(bindings),
      "selected_bindings_sha256":sha((OUT/"selected-dependency-intake.json").read_bytes()),
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"lake_companions_created":False,
      "replay_ledger_written":False,"selected_original_count":123,"single_archive_originals":123,
      "legacy_existing_encoded_objects":0,"historical122_module_bindings_literal":True})

def verify():
    sysroot=runtime();active_tree_unchanged();environment=proof_environment()
    executable=ROOT/"lean/.lake/lean4checker/.lake/build/bin/lean4checker"
    identity=json.loads((OUT/"official-checker-identity.json").read_text())
    assert identity["source_commit"]==CHECKER_COMMIT and identity["toolchain"]==TOOLCHAIN
    assert sha(executable.read_bytes())==identity["executable_sha256"]
    lean=str(sysroot/"bin/lean")
    accepted=[]
    import traceback
    original_intake=check_dependencies()
    original_modules=set(original_intake["selected_modules"])
    target_rows={row["module"]:row for row in MANIFEST["targets"]}
    target_positions={module:index for index,module in enumerate(TARGETS)}
    assert len(target_rows)==len(TARGETS)==len(set(TARGETS))
    assert list(target_rows)==TARGETS and original_modules.isdisjoint(target_rows)
    pending_imports={}
    for row in MANIFEST["targets"]:
        module=row["module"]
        pending_imports[module]=[dep for dep in row["imports"] if dep in target_rows]
        assert all(target_positions[dep]<target_positions[module] for dep in pending_imports[module])
        assert all(not dep.startswith("P196.") or dep in original_modules or dep in target_rows for dep in row["imports"])
    assert not (OUT/"dependency-scheduler.json").exists(),"One fresh scheduler invocation per attempt"
    assert not (OUT/"acceptance.json").exists()
    for row in MANIFEST["targets"]:
        assert not (OUT/("acceptance-"+row["name"]+".json")).exists(),"No inherited target acceptance"
        assert not module_path(OBJECTS,row["module"],".olean").exists(),"No inherited pending object"
    completed={};states={};attempt_order=[]
    ledger={"schema":"R94_FUTURE_DEPENDENCY_AWARE_VERIFY_LEDGER_V1","status":"RUNNING",
      "verification_scope":"TARGET_ONLY","source_commit":os.environ["GITHUB_SHA"],
      "run_id":os.environ["GITHUB_RUN_ID"],"attempt":os.environ["GITHUB_RUN_ATTEMPT"],
      "requested_targets":TARGETS,"declared_pending_imports":pending_imports,
      "selected_restored_originals":sorted(original_modules),"target_states":[],
      "attempt_order":[],"accepted_modules":[],"failed_modules":[],"skipped_modules":[],
      "eligibility":"Every declared pending import requires complete same-attempt acceptance from the unchanged target block.",
      "partial_objects_are_eligible":False,"batch_success_requires_all_requested_targets":True,
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,
      "canonical_active_integration":"BLOCKED_SEPARATE_GATE_REQUIRED"}

    def checkpoint(status):
        ledger["status"]=status
        ledger["target_states"]=[states[module] for module in TARGETS if module in states]
        ledger["attempt_order"]=list(attempt_order)
        ledger["accepted_modules"]=[module for module in TARGETS if states.get(module,{}).get("status")=="ACCEPTED"]
        ledger["completed_strict_blocks"]=[module for module in TARGETS if module in completed]
        ledger["global_integrity_confirmed"]="global_failure" not in ledger
        ledger["failed_modules"]=[module for module in TARGETS if states.get(module,{}).get("status")=="FAILED"]
        ledger["skipped_modules"]=[module for module in TARGETS if states.get(module,{}).get("status")=="SKIPPED_PENDING_DEPENDENCY"]
        ledger["unrun_modules"]=[module for module in TARGETS if states.get(module,{}).get("status")=="UNRUN_GLOBAL_INTEGRITY"]
        ledger["accepted_endpoint_count"]=sum(len(target_rows[module]["endpoints"]) for module in ledger["accepted_modules"])
        ledger["accepted_full_explicit_inputs"]=sum(target_rows[module]["full_explicit_inputs"] for module in ledger["accepted_modules"])
        save("dependency-scheduler.json",ledger)

    def exact_file_pin(path):
        assert path.is_file() and not path.is_symlink(),str(path)
        data=path.read_bytes()
        return {"bytes":len(data),"sha256":sha(data)}

    def ensure_completed(module):
        assert module in completed,"A bare or partial object cannot satisfy a pending import"
        expected=completed[module];row=target_rows[module]
        receipt_path=OUT/("acceptance-"+row["name"]+".json")
        assert receipt_path.is_file() and not receipt_path.is_symlink()
        assert json.loads(receipt_path.read_text())==expected
        assert expected["status"]=="passed" and expected["module"]==module
        assert expected["source_commit"]==os.environ["GITHUB_SHA"]
        assert expected["run_id"]==os.environ["GITHUB_RUN_ID"] and expected["attempt"]==os.environ["GITHUB_RUN_ATTEMPT"]
        assert expected["same_object_preserved"] is True
        assert expected["source"]==row["source"] and expected["imported_audit_source"]==row["audit"]
        assert expected["endpoints"]==row["endpoints"] and expected["official_checker"]==identity
        assert expected["accepted_dependency_rebuilds"]==expected["accepted_dependency_replays"]==0
        source_path=module_path(SOURCES,module,".lean")
        assert source_path.is_file() and not source_path.is_symlink()
        match(source_path.read_bytes(),expected["source"],module+" completed source")
        object_path=module_path(OBJECTS,module,".olean")
        assert object_path.is_file() and not object_path.is_symlink()
        match(object_path.read_bytes(),expected["object"],module+" completed same object")
        audit_source=AUDITS/("Audit_"+row["name"]+".lean")
        audit_object=AUDITS/("Audit_"+row["name"]+".olean")
        assert audit_source.is_file() and not audit_source.is_symlink()
        assert audit_object.is_file() and not audit_object.is_symlink()
        match(audit_source.read_bytes(),row["audit"],module+" completed full audit")
        match(audit_object.read_bytes(),expected["audit_object"],module+" completed audit object")
        expected_files={stage+row["name"]+suffix for stage in ("compile-","official-replay-","imported-type-audit-") for suffix in (".json",".log")}
        assert set(expected["actual_stage_receipts"])==expected_files
        for filename,pin in expected["actual_stage_receipts"].items():
            path=OUT/filename;assert path.is_file() and not path.is_symlink()
            match(path.read_bytes(),pin,module+" completed original stage "+filename)
            if filename.endswith(".json"):
                stage=json.loads(path.read_text())
                assert stage["status"]=="passed" and stage["returncode"]==0
                assert stage.get("timeout",False) is False and "launch_error" not in stage
        assert sha(executable.read_bytes())==identity["executable_sha256"]
        return exact_file_pin(receipt_path)

    def preserve_partial_outputs(row):
        module=row["module"];name=row["name"]
        assert relative(name).name==name
        assert module not in original_modules and module not in completed
        destination=OUT/"failed-target-artifacts"/name
        destination.mkdir(parents=True,exist_ok=True)
        candidates=[("target"+suffix,module_path(OBJECTS,module,suffix)) for suffix in (".olean",".ilean",".trace")]
        candidates.extend(("audit"+suffix,AUDITS/("Audit_"+name+suffix)) for suffix in (".olean",".ilean",".trace"))
        candidates.append(("incomplete-acceptance.json",OUT/("acceptance-"+name+".json")))
        moved=[]
        for label,path in candidates:
            if not path.exists() and not path.is_symlink():continue
            assert path.is_file() or path.is_symlink(),"Unexpected non-file target artifact"
            dest=destination/label
            assert not dest.exists() and not dest.is_symlink(),"Failure artifacts are append-only"
            row_pin={"original_path":str(path.relative_to(OUT)),"quarantined_path":str(dest.relative_to(OUT)),
              "eligible_for_import":False,"is_symlink":path.is_symlink()}
            if path.is_file() and not path.is_symlink():row_pin.update(exact_file_pin(path))
            path.rename(dest)
            assert not path.exists() and not path.is_symlink()
            moved.append(row_pin)
        assert not module_path(OBJECTS,module,".olean").exists()
        assert not (OUT/("acceptance-"+name+".json")).exists()
        return moved

    def global_guard(phase):
        try:
            active_tree_unchanged();check_dependencies()
            receipts={module:ensure_completed(module) for module in completed}
            return receipts
        except Exception as exc:
            ledger["global_failure"]={"phase":phase,"exception":type(exc).__name__,
              "message":str(exc),"traceback":traceback.format_exc()}
            for module in TARGETS:
                if module not in states:
                    states[module]={"module":module,"status":"UNRUN_GLOBAL_INTEGRITY",
                      "proof_stage_invocations":0,"reason":"Global source/object/evidence integrity failed."}
            checkpoint("BLOCKED_GLOBAL_INTEGRITY")
            raise

    checkpoint("RUNNING")
    for row in MANIFEST["targets"]:
        module=row["module"];name=row["name"]
        missing=[dep for dep in pending_imports[module] if dep not in completed]
        if missing:
            states[module]={"module":module,"name":name,"status":"SKIPPED_PENDING_DEPENDENCY",
              "missing_complete_acceptance":missing,
              "dependency_states":{dep:states[dep]["status"] for dep in missing},
              "proof_stage_invocations":0,"object_presence_used_for_eligibility":False}
            save("skip-"+name+".json",states[module]);checkpoint("RUNNING")
            continue
        global_guard("before eligible target "+module)
        attempt_order.append(module)
        states[module]={"module":module,"name":name,"status":"ATTEMPTING",
          "eligible_pending_imports":list(pending_imports[module])}
        checkpoint("RUNNING")
        try:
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
        except Exception as exc:
            failure={"module":module,"name":name,"status":"FAILED",
              "exception":type(exc).__name__,"message":str(exc),"traceback":traceback.format_exc(),
              "eligible_pending_imports":list(pending_imports[module]),
              "complete_acceptance_available_for_import":False,"stage_artifacts":{},
              "quarantine_status":"PENDING"}
            for stage in ("compile-","official-replay-","imported-type-audit-"):
                for suffix in (".json",".log"):
                    path=OUT/(stage+name+suffix)
                    if path.is_file() and not path.is_symlink():
                        failure["stage_artifacts"][path.name]=exact_file_pin(path)
            states[module]=failure
            save("failure-"+name+".json",failure);checkpoint("RUNNING")
            failure["quarantined_outputs"]=preserve_partial_outputs(row)
            failure["quarantine_status"]="COMPLETE"
            save("failure-"+name+".json",failure);checkpoint("RUNNING")
            print(json.dumps({"target_failure":failure}),flush=True)
            global_guard("after failed target "+module)
            continue
        assert accepted and accepted[-1]["module"]==module
        completed[module]=accepted[-1]
        receipt_pin=global_guard("after completed target "+module)[module]
        states[module]={"module":module,"name":name,"status":"ACCEPTED",
          "eligible_pending_imports":list(pending_imports[module]),
          "acceptance_file":"acceptance-"+name+".json","acceptance_identity":receipt_pin,
          "all_three_strict_stages_passed":True}
        checkpoint("RUNNING")
    global_guard("final completed-target integrity")
    if len(completed)!=len(TARGETS):
        checkpoint("FAILED_WITH_PARTIAL_ACCEPTANCE")
        save("batch-incomplete.json",{"status":"failed","requested_targets":TARGETS,
          "accepted_modules":ledger["accepted_modules"],"failed_modules":ledger["failed_modules"],
          "skipped_modules":ledger["skipped_modules"],"scheduler_ledger":"dependency-scheduler.json",
          "individual_complete_acceptances_preserved":True,"partial_objects_eligible":False})
        raise AssertionError("Incomplete target batch; complete individual acceptances and exact failure/skip evidence preserved")
    checkpoint("ALL_TARGETS_ACCEPTED_FINAL_BATCH_RECEIPT_PENDING")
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
    checkpoint("PASSED_ALL_TARGETS")

def collect():
    controls=[HERE/"run_gate.py",HERE/"persist.py",HERE/"gate_manifest.json",HERE/"target-registry.json"]
    controls.extend(ROOT/relative(p["path"]) for p in HISTORICAL_PINS.values())
    controls.extend(ROOT/relative(p["path"]) for p in (CONTRACT_PIN,MANIFEST["recovery_binding"]))
    controls.extend(ROOT/relative(BINDING[key]["path"]) for key in ("restoration_projection","prior121_projection","prior121_inverse","prior122_projection","prior122_inverse","accepted_12910_root_record","prior122_native_intake"))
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
        local148189_binding()
        with current_context():
            {"preflight":preflight,"restore":restore,"official_checker":official_checker,
             "verify":verify,"collect":collect}[args.stage]()
    except Exception as exc:
        save(args.stage+"-failure.json",{"status":"blocked" if str(exc).startswith("LAUNCH_BLOCKED:") else "failed",
          "stage":args.stage,"exception":type(exc).__name__,"message":str(exc),"verification_scope":"TARGET_ONLY"})
        raise
