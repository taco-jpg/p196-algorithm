#!/usr/bin/env python3
"""Separate GSeven7 gate; restore exactly95 accepted originals; preserve strict per-target verification."""
import argparse, contextlib, hashlib, importlib.util, json, os, pathlib, re, shutil, subprocess
ROOT=pathlib.Path(os.environ["GITHUB_WORKSPACE"]).resolve()
HERE=pathlib.Path(__file__).resolve().parent
OUT=pathlib.Path(os.environ["RUNNER_TEMP"])/"r94-evidence"
OUT.mkdir(parents=True,exist_ok=True)
PREVIOUS_PINS=json.loads("{\"runner\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c337-remaining19/run_gate.py\",\"blob\":\"7924d9c4d201a5b6f5fc18439f2c23b3e37fbd51\",\"bytes\":89558,\"sha256\":\"e914068ea3882c1d41191f6703b575a19aafa952c3efc647c1d0ff73e6e92b32\"},\"manifest\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c337-remaining19/gate_manifest.json\",\"blob\":\"0e495c04006a038bd617f9a2c3b93dbc808eeaf5\",\"bytes\":369219,\"sha256\":\"3351ed08b6f89cea56bce8b8a67b06e794413de0acf53efbb7dfa97d68361e6f\"},\"READY\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c337-remaining19/dependency-carriers.json\",\"blob\":\"c03ccb35d4bdc1a4fca35439e55e511b52319437\",\"bytes\":1052364,\"sha256\":\"ab164cea07fce2b17eb904e280511e48f29fa55fa18be83487f0093860efd4fe\"},\"registry\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c337-remaining19/target-registry.json\",\"blob\":\"f8bb6ad607897cb9f636430f7192de1110db755b\",\"bytes\":10527,\"sha256\":\"0551355f9d060cd4aedc83522fe308203e95b5e79b213339a99dfc310b529567\"},\"persist\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c337-remaining19/persist.py\",\"blob\":\"a339e242bc5f8db81e1670dec1d45157f0cd4785\",\"bytes\":10782,\"sha256\":\"accdbf9792ebd9f4f46dd9d3fa413366a102fc793b6f38b4cc5175464aac10fe\"},\"workflow\":{\"path\":\".github/workflows/serotine94-c337-remaining19.yml\",\"blob\":\"b165eb3b21750464072b4586f8e1bf7de3a31c5b\",\"bytes\":14959,\"sha256\":\"8bb0fb29993833b282b6f37a8fb297deb2f143a034ccab2a873cca72fe662c95\"}}")
EXPECTED_SCOPE=json.loads("{\"target_modules\":7,\"theorem_endpoints\":14,\"full_explicit_inputs\":115,\"selected_restore_only_originals\":95,\"historical_selected_provider_originals\":150,\"project_nodes\":102,\"project_edges\":174,\"toolchain_edges\":3,\"archives\":1,\"parts\":6,\"archive_bytes\":21524111,\"source_object_members\":190,\"retained_traces\":1}")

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
CONTRACT=local_json(CONTRACT_PIN,"complete GSeven7 contract",FILES)
BINDING=local_json(MANIFEST["recovery_binding"],"exact selected95 binding",FILES)
assert json.loads((HERE/"dependency-carriers.json").read_bytes())==BINDING
SELECTION=local_json(MANIFEST["source_selection"],"complete GSeven7 selection",FILES)
CONTEXT=local_json(CONTRACT["source_context"],"complete102 source context",FILES)
TARGETS=[r["module"] for r in MANIFEST["targets"]]
WORK=OUT/"target-work";SOURCES=WORK/"sources";OBJECTS=WORK/"objects";AUDITS=WORK/"audits"
TOOLCHAIN=OLD.TOOLCHAIN;CHECKER_COMMIT=OLD.CHECKER_COMMIT
for _name in ("module_path","match","sha","save","check_dependencies","run","runtime","official_checker",
              "proof_environment","audit_axioms","active_tree_unchanged","source_parser"):
    globals()[_name]=getattr(OLD,_name)
HISTORICAL_PINS={**PREVIOUS.HISTORICAL_PINS,**{"previous19_"+k:v for k,v in PREVIOUS_PINS.items()}}
HISTORICAL_PINS.update({"gseven10_"+k:v for k,v in CONTRACT["historical_gseven10_controls"].items()})
HISTORICAL_PINS.update({"gseven9_"+k:v for k,v in CONTRACT["historical_gseven9_controls"].items()})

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

def g9_whole_parent(selected, descriptor, label):
    value=json.loads(json.dumps(selected,ensure_ascii=False))
    for edit in reversed(descriptor["edits"]):
        current=value
        for key in edit["path"][:-1]:current=current[key]
        key=edit["path"][-1]
        if edit["kind"]=="append":
            row=current[key]
            assert isinstance(row,list) and len(row)==edit["before_length"]+len(edit["values"]),label
            assert row[edit["before_length"]:]==edit["values"],label
            del row[edit["before_length"]:]
        else:
            present=(isinstance(current,list) and isinstance(key,int) and 0<=key<len(current)) or (isinstance(current,dict) and key in current)
            assert present==edit["after_exists"],label
            if edit["after_exists"]:assert current[key]==edit["after"],label
            if edit["before_exists"]:current[key]=edit["before"]
            else:del current[key]
    raw=(json.dumps(value,ensure_ascii=False,indent=2)+"\n").encode("utf-8")
    identity(raw,descriptor["before"],label+" whole parent inverse")
    assert raw==local_bytes(descriptor["before"],label+" exact saved parent",FILES)
    return value

def g9_binding():
    global MANIFEST,FILES,CONTRACT_PIN,CONTRACT,BINDING,SELECTION,CONTEXT,TARGETS,EXPECTED_SCOPE
    saved=(MANIFEST,FILES,CONTRACT_PIN,CONTRACT,BINDING,SELECTION,CONTEXT,TARGETS,EXPECTED_SCOPE)
    historical_pin=CONTRACT["historical_gseven10_controls"]["manifest"]
    historical_manifest=local_json(historical_pin,"exact historical G10 manifest",FILES)
    assert MANIFEST["files"][:len(historical_manifest["files"])]==historical_manifest["files"]
    historical_contract=local_json(historical_manifest["contract"],"exact historical G10 contract",FILES)
    historical_binding=local_json(historical_manifest["recovery_binding"],"exact historical G10 binding",FILES)
    historical_selection=local_json(historical_manifest["source_selection"],"exact historical G10 selection",FILES)
    historical_context=local_json(historical_contract["source_context"],"exact historical G10 context",FILES)
    try:
        MANIFEST=historical_manifest
        FILES={row["path"]:row for row in MANIFEST["files"]}
        assert len(FILES)==len(MANIFEST["files"])
        CONTRACT_PIN=MANIFEST["contract"];CONTRACT=historical_contract
        BINDING=historical_binding;SELECTION=historical_selection;CONTEXT=historical_context
        TARGETS=[row["module"] for row in MANIFEST["targets"]];EXPECTED_SCOPE=CONTRACT["scope"]
        gseven_binding()
    finally:
        (MANIFEST,FILES,CONTRACT_PIN,CONTRACT,BINDING,SELECTION,CONTEXT,TARGETS,EXPECTED_SCOPE)=saved
    assert MANIFEST["schema"]==CONTRACT["actual_schema"]=="P196_C357_GSEVEN9_ORIGINAL93_ACTUAL_V1"
    assert CONTRACT["schema"]=="P196_C357_GSEVEN9_ORIGINAL93_CONTRACT_V1"
    assert MANIFEST["verification_scope"]=="TARGET_ONLY"
    assert MANIFEST["canonical_active_integration"]=="BLOCKED_SEPARATE_GATE_REQUIRED"
    assert MANIFEST["external_activation_gate"]=="GENUINE_ACTUAL_FINAL_REQUIRED_NO_SELF_REFERENTIAL_RECEIPT"
    assert MANIFEST["evidence_prefix"]==CONTRACT["evidence_prefix"]
    assert MANIFEST["targets"]==CONTRACT["targets"]==SELECTION["targets"]
    assert MANIFEST["execution"]==CONTRACT["execution"]
    assert MANIFEST["source_selection"]==CONTRACT["source_selection"]
    assert MANIFEST["recovery_binding"]==CONTRACT["restoration_binding"]
    assert CONTRACT["source_context"]==BINDING["complete_source_context"]
    assert MANIFEST["scope"]==CONTRACT["scope"]==BINDING["scope"]==SELECTION["scope"]==EXPECTED_SCOPE
    assert len(TARGETS)==len(set(TARGETS))==9
    assert sum(len(row["endpoints"]) for row in MANIFEST["targets"])==17
    assert sum(row["full_explicit_inputs"] for row in MANIFEST["targets"])==133
    for key in ("runtime","policy","source_parser","base_commit","finite_branch"):
        assert MANIFEST[key]==historical_manifest[key]
    assert CONTRACT["previous_controls"]==PREVIOUS_PINS
    previous_DATA=authority(BINDING["prior_control_DATA"],"historical G10 genuine whole DATA")
    assert previous_DATA["genuine_independent_DATA"] is True and previous_DATA["whole_DATA"] is True
    prior_bytes=local_bytes(BINDING["historical92_provider"],"exact historical92 provider",FILES)
    prior=json.loads(prior_bytes)
    assert prior==authority(historical_manifest["selected_original_provider"],"historical92 provider authority")
    authority(historical_manifest["selected_original_provider_review"],"historical92 independent authority")
    provider=authority(MANIFEST["selected_original_provider"],"selected93 provider")
    peer=authority(MANIFEST["selected_original_provider_review"],"original93 genuine independent intake/provider")
    assert peer["genuine_independent_intake"] is True and peer["genuine_independent_provider_review"] is True
    assert peer["all_checks_pass"] is True and peer["blocking_findings"]==[] and peer["subject_corrections"]==[]
    assert MANIFEST["selected_original_provider"]==BINDING["selected_provider"]
    assert MANIFEST["selected_original_provider_review"]==BINDING["selected_provider_review"]
    assert MANIFEST["selected_provider_original_count"]==93
    assert provider["historical92_projection"]==BINDING["historical92_provider"]
    assert provider["historical92_module_members"]==prior["module_members"]
    assert provider["selected_original_order"][:-1]==prior["selected_original_order"]
    assert provider["module_members"]==BINDING["module_members"]
    assert provider["selected_original_order"]==BINDING["selected_original_order"]==CONTRACT["selected_original_order"]
    assert provider["archives"]==BINDING["archives"]
    assert BINDING["raw_intakes"]==[] and BINDING["provider_raw_intakes"]==provider["raw_intakes"]
    assert BINDING["raw_intake_normalization"]=="Archive restoration uses no external RAW payload groups; the complete provider raw-intake evidence is retained separately."
    assert len(BINDING["module_members"])==len(set(BINDING["selected_original_order"]))==93
    assert [r["module"] for r in BINDING["module_members"]]==BINDING["selected_original_order"]
    assert len(BINDING["archives"])==1 and len(BINDING["archives"][0]["parts"])==5
    assert BINDING["archives"][0]["bytes"]==20420090
    for old,row in zip(prior["module_members"],BINDING["module_members"][:-1]):
        expected={**old}
        for kind in ("source","object","trace"):
            if old[kind] is not None:expected[kind]={**old[kind],"archive_id":BINDING["archives"][0]["id"]}
        assert row==expected
    record=provider["new_original1"]
    assert record["module"]==BINDING["selected_original_order"][-1] and record["module"] not in TARGETS
    assert record["historical_target_descriptor"]==historical_manifest["targets"][0]
    assert [item["module"] for item in peer["newly_accepted"]]==[record["module"]]
    for key in ("source","audit","object","audit_object","endpoints","full_explicit_inputs"):
        assert peer["newly_accepted"][0][key]==record[key]
    assert peer["subjects"]["provider93"]==BINDING["selected_provider"]["pin"]
    assert peer["subjects"]["new_original_record"]==BINDING["new_original1_record"]
    assert record==local_json(BINDING["new_original1_record"],"complete original COneFourth record",FILES)
    root_intake=authority(BINDING["new_original1_authorities"]["root_intake"],"saved original COneFourth Root intake")
    authority(BINDING["new_original1_authorities"]["independent_intake"],"original COneFourth independent intake")
    assert root_intake["accepted_modules"]==[record]
    assert set(TARGETS).isdisjoint(BINDING["selected_original_order"])
    assert set(BINDING["requested_roots"])=={d for row in MANIFEST["targets"] for d in row["imports"] if d in set(BINDING["selected_original_order"])}
    assert BINDING["requested_roots"]==CONTRACT["requested_original_roots"]
    expected_targets=json.loads(json.dumps(historical_manifest["targets"][1:]))
    expected_targets[0]["source"]=CONTRACT["current_pending_source_repair"]["after"]
    assert MANIFEST["targets"]==expected_targets
    assert SELECTION["current_pending_source_repair"]==CONTRACT["current_pending_source_repair"]
    assert {r["module"] for r in SELECTION["source_review_authorities"]}==set(TARGETS)
    for spec in SELECTION["source_review_authorities"]:
        authority(spec,"selected G9 source authority "+spec["module"])
        if "prior_source_review" in spec:authority(spec["prior_source_review"],"retained source authority "+spec["module"])
    assert SELECTION["source_review_authorities"]==CONTRACT["source_review_authorities"]
    repair=authority(SELECTION["source_review_authorities"][0],"selected COneIncoming PI96 repair")
    assert repair["genuine_independent_source_delta_review"] is True and repair["genuine_independent_API_review"] is True
    assert repair["all_checks_pass"] is True and repair["blocking_findings"]==[] and repair["subject_corrections"]==[]
    for key in ("blob","bytes","sha256"):
        assert repair["subjects"]["selected_source"][key]==MANIFEST["targets"][0]["source"][key]
        assert repair["subjects"]["audit"][key]==MANIFEST["targets"][0]["audit"][key]
    inverse=local_json(BINDING["selection_context_inverse"],"whole G10-to-G9 metadata inverse",FILES)
    assert inverse["context"]["after"]==CONTRACT["source_context"]
    assert inverse["selection"]["after"]==MANIFEST["source_selection"]
    assert g9_whole_parent(CONTEXT,inverse["context"],"G9 complete context")==historical_context
    assert g9_whole_parent(SELECTION,inverse["selection"],"G9 selection")==historical_selection
    assert CONTEXT["pending_topological_order"]==TARGETS
    assert len(CONTEXT["nodes"])==102 and len(CONTEXT["project_edges"])==174
    assert len(CONTEXT["external_import_edges"])==3 and len(CONTEXT["accepted_original_records"])==93
    assert CONTEXT["accepted_original_records"][:-1]==historical_context["accepted_original_records"]
    nodes={n["module"]:n for n in CONTEXT["nodes"]}
    assert len(nodes)==102 and set(nodes)==set(TARGETS)|set(BINDING["selected_original_order"])
    top={m:i for i,m in enumerate(CONTEXT["topological_order"])}
    assert len(top)==102 and set(top)==set(nodes)
    for edge in CONTEXT["project_edges"]:
        assert top[edge["to"]]<top[edge["from"]] and edge["to"] in nodes[edge["from"]]["direct_imports"]
    assert sorted((e["from"],e["to"]) for e in CONTEXT["project_edges"])==sorted((n["module"],d) for n in nodes.values() for d in n["direct_imports"] if d.startswith("P196."))
    for row in MANIFEST["targets"]:
        node=nodes[row["module"]]
        assert node["direct_imports"]==row["imports"]
        same_tuple(row["source"],node["source"]);same_tuple(row["audit"],node["pending_audit"].get("source") or node["pending_audit"]["pin"])
        identity(node["complete_source"].encode("utf-8"),row["source"],"complete pending source")
        assert row["full_explicit_inputs"]==sum(i["full_explicit_input_count"] for i in row["interfaces"])
        assert row["endpoints"]==[i["public_endpoint"] for i in row["interfaces"]]
        assert all(i["ordered_application"].strip() for i in row["interfaces"])
    assert nodes[record["module"]]["original"]==record and nodes[record["module"]]["pending_audit"] is None
    authority(MANIFEST["final_source_context_review"],"existing ActualOlder source/context authority")
    scheduler=authority(BINDING["scheduler_review"],"genuine future scheduler source review")
    assert scheduler["all_checks_pass"] is True and scheduler["status"]=="INDEPENDENT_SOURCE_CONTROL_REVIEW_PASS_NOT_NATIVE"
    scheduler_contract=local_json(BINDING["scheduler_contract"],"exact future scheduler contract",FILES)
    assert scheduler_contract["eligibility"]["object_existence_is_insufficient"] is True
    assert scheduler_contract["target_block"]["for_header_plus_body_bytes"]==3310
    assert CONTRACT["scheduler"]["handoff"]==BINDING["scheduler_handoff"]
    assert CONTRACT["scheduler"]["contract"]==BINDING["scheduler_contract"]
    assert CONTRACT["scheduler"]["independent_review"]==BINDING["scheduler_review"]
    data=authority(MANIFEST["independent_DATA"],"genuine current G9 whole control DATA")
    assert data["genuine_independent_DATA"] is True and data["whole_DATA"] is True and data["all_checks_pass"] is True
    assert data["blocking_findings"]==[] and data["scope"]==EXPECTED_SCOPE
    assert data["reviewed_wrapper"]==CONTRACT["control_inputs"]["wrapper"]
    assert data["reviewed_contract"]==MANIFEST["contract"] and data["reviewed_recovery_binding"]==MANIFEST["recovery_binding"]
    publisher=local_bytes(MANIFEST["publisher_source"],"current G9 publisher",FILES).decode("utf-8")
    assert 'PREFIX='+json.dumps(MANIFEST["evidence_prefix"]) in publisher
    assert 'manifest["schema"]=="'+MANIFEST["schema"]+'"' in publisher

def g7_inverse(selected, descriptor, label):
    value=json.loads(json.dumps(selected,ensure_ascii=False))
    for edit in reversed(descriptor["edits"]):
        current=value
        for key in edit["path"][:-1]:current=current[key]
        key=edit["path"][-1]
        if edit["kind"]=="append":
            assert current[key][edit["before_length"]:]==edit["values"],label
            del current[key][edit["before_length"]:]
        elif edit["kind"]=="add":
            assert current[key]==edit["after"],label
            del current[key]
        else:
            assert edit["kind"]=="replace" and current[key]==edit["after"],label
            current[key]=edit["before"]
    raw=(json.dumps(value,ensure_ascii=False,indent=2)+"\n").encode("utf-8")
    identity(raw,descriptor["before"],label+" exact whole inverse")
    assert raw==local_bytes(descriptor["before"],label+" saved whole parent",FILES)
    return value

def g7_binding():
    global MANIFEST,FILES,CONTRACT_PIN,CONTRACT,BINDING,SELECTION,CONTEXT,TARGETS,EXPECTED_SCOPE
    saved=(MANIFEST,FILES,CONTRACT_PIN,CONTRACT,BINDING,SELECTION,CONTEXT,TARGETS,EXPECTED_SCOPE)
    historical_pin=CONTRACT["historical_gseven9_controls"]["manifest"]
    historical_manifest=local_json(historical_pin,"exact historical G9 manifest",FILES)
    assert MANIFEST["files"][:len(historical_manifest["files"])]==historical_manifest["files"]
    historical_contract=local_json(historical_manifest["contract"],"literal historical G9 contract",FILES)
    historical_binding=local_json(historical_manifest["recovery_binding"],"literal historical G9 binding",FILES)
    historical_selection=local_json(historical_manifest["source_selection"],"literal historical G9 selection",FILES)
    historical_context=local_json(historical_contract["source_context"],"literal historical G9 context",FILES)
    try:
        MANIFEST=historical_manifest;FILES={row["path"]:row for row in MANIFEST["files"]}
        assert len(FILES)==len(MANIFEST["files"])
        CONTRACT_PIN=MANIFEST["contract"];CONTRACT=historical_contract;BINDING=historical_binding
        SELECTION=historical_selection;CONTEXT=historical_context
        TARGETS=[row["module"] for row in MANIFEST["targets"]];EXPECTED_SCOPE=CONTRACT["scope"]
        g9_binding()
    finally:
        (MANIFEST,FILES,CONTRACT_PIN,CONTRACT,BINDING,SELECTION,CONTEXT,TARGETS,EXPECTED_SCOPE)=saved
    assert MANIFEST["schema"]==CONTRACT["actual_schema"]=="P196_C367_GSEVEN7_ORIGINAL95_ACTUAL_V1"
    assert CONTRACT["schema"]=="P196_C367_GSEVEN7_ORIGINAL95_CONTRACT_V1"
    assert MANIFEST["verification_scope"]=="TARGET_ONLY"
    assert MANIFEST["canonical_active_integration"]=="BLOCKED_SEPARATE_GATE_REQUIRED"
    assert MANIFEST["external_activation_gate"]=="GENUINE_ACTUAL_FINAL_REQUIRED_NO_SELF_REFERENTIAL_RECEIPT"
    assert MANIFEST["evidence_prefix"]==CONTRACT["evidence_prefix"]
    assert MANIFEST["targets"]==CONTRACT["targets"]==SELECTION["targets"]
    assert MANIFEST["execution"]==CONTRACT["execution"]
    assert MANIFEST["source_selection"]==CONTRACT["source_selection"]
    assert MANIFEST["recovery_binding"]==CONTRACT["restoration_binding"]
    assert CONTRACT["source_context"]==BINDING["complete_source_context"]==SELECTION["current_source_context"]
    assert MANIFEST["scope"]==CONTRACT["scope"]==BINDING["scope"]==SELECTION["scope"]==EXPECTED_SCOPE
    assert len(TARGETS)==len(set(TARGETS))==7
    assert sum(len(t["endpoints"]) for t in MANIFEST["targets"])==14
    assert sum(t["full_explicit_inputs"] for t in MANIFEST["targets"])==115
    for key in ("runtime","policy","source_parser","base_commit","finite_branch"):
        assert MANIFEST[key]==historical_manifest[key]
    assert CONTRACT["historical_gseven9_controls"]==BINDING["historical_gseven9_controls"]
    prior_DATA=authority(BINDING["prior_control_DATA"],"historical G9 genuine whole composition DATA")
    assert prior_DATA["genuine_independent_DATA"] is True and prior_DATA["whole_DATA"] is True and prior_DATA["all_checks_pass"] is True
    provider=authority(BINDING["selected_provider"],"exact current original95 provider")
    assert MANIFEST["selected_original_provider"]==BINDING["selected_provider"]
    peer=authority(MANIFEST["selected_original_provider_review"],"current95 genuine independent provider authority")
    assert MANIFEST["selected_original_provider_review"]==BINDING["selected_provider_review"]
    assert peer["genuine_independent_provider_review"] is True and peer["all_checks_pass"] is True
    assert peer["blocking_findings"]==[] and peer["subject_corrections"]==[]
    assert peer["reviewed_provider"]==BINDING["selected_provider"]["pin"]
    assert MANIFEST["selected_provider_original_count"]==95
    old_bytes=provider["historical93_projection"]["raw"].encode("utf-8")
    identity(old_bytes,provider["historical93_projection"]["pin"],"entire preserved original93 provider")
    assert old_bytes==local_bytes(historical_manifest["selected_original_provider"]["pin"],"literal old93 provider",FILES)
    old=json.loads(old_bytes)
    assert provider["historical93_module_members"]==old["module_members"]
    assert provider["historical93_archives"]==old["archives"]
    assert provider["module_members"]==BINDING["module_members"]
    assert provider["selected_original_order"]==BINDING["selected_original_order"]==CONTRACT["selected_original_order"]
    assert provider["archives"]==BINDING["archives"]
    assert BINDING["raw_intakes"]==[] and BINDING["provider_raw_intakes"]==provider["raw_intakes"]
    assert len(BINDING["module_members"])==len(set(BINDING["selected_original_order"]))==95
    assert [r["module"] for r in BINDING["module_members"]]==BINDING["selected_original_order"]
    assert BINDING["selected_original_order"][:93]==old["selected_original_order"]
    assert len(BINDING["archives"])==1 and len(BINDING["archives"][0]["parts"])==6
    assert BINDING["archives"][0]["bytes"]==21524111
    for previous,current in zip(old["module_members"],BINDING["module_members"][:93]):
        expected=json.loads(json.dumps(previous,ensure_ascii=False))
        for kind in ("source","object","trace"):
            if expected[kind] is not None:expected[kind]["archive_id"]=BINDING["archives"][0]["id"]
        assert current==expected
    native=authority(BINDING["new_original2_authorities"]["independent_intake"],"genuine completed G9 native2 intake")
    root=authority(BINDING["new_original2_authorities"]["root_native"],"complete original Root native2 record")
    assert native["genuine_independent_intake"] is True and native["genuine_independent_native_intake"] is True
    assert native["all_checks_pass"] is True and native["blocking_findings"]==[] and native["subject_corrections"]==[]
    assert native["global_integrity_confirmed"] is True and native["whole_batch_accepted"] is False
    assert root["all_checks_pass"] is True and root["global_integrity_confirmed"] is True and root["whole_batch_accepted"] is False
    records=[]
    for i,item in enumerate(provider["new_original2_records"]):
        raw=local_bytes(item["pin"],"whole new original record",FILES)
        assert raw==item["raw"].encode("utf-8")
        record=json.loads(raw);records.append(record)
        assert item["pin"]==BINDING["new_original2_records"][i]==native["newly_accepted"][i]["complete_original_record"]
        target=historical_manifest["targets"][[0,5][i]]
        assert record["historical_target_descriptor"]==target
        assert record["source"]["pin"]==target["source"] and record["audit"]["pin"]==target["audit"]
        assert native["newly_accepted"][i]["source"]==target["source"]
        assert native["newly_accepted"][i]["audit"]==target["audit"]
        assert native["newly_accepted"][i]["endpoints"]==target["endpoints"]
        assert native["newly_accepted"][i]["full_explicit_inputs"]==target["full_explicit_inputs"]
    accepted=[r["module"] for r in records]
    assert len(records)==2 and accepted==BINDING["selected_original_order"][-2:]==native["accepted_modules"]==root["accepted_modules"]
    assert set(TARGETS).isdisjoint(BINDING["selected_original_order"])
    expected_targets=[json.loads(json.dumps(historical_manifest["targets"][i])) for i in (1,2,3,4,6,7,8)]
    for repair in CONTRACT["current_pending_source_repairs"]:
        row=next(t for t in expected_targets if t["module"]==repair["module"])
        assert row["source"]==repair["before"] and row["audit"]==repair["audit"]
        row["source"]=repair["after"]
    assert expected_targets==MANIFEST["targets"]
    assert CONTRACT["current_pending_source_repairs"]==SELECTION["current_pending_source_repairs"]
    assert {r["module"] for r in SELECTION["source_review_authorities"]}==set(TARGETS)
    assert SELECTION["source_review_authorities"]==CONTRACT["source_review_authorities"]
    for spec in SELECTION["source_review_authorities"]:
        authority(spec,"selected G7 source authority "+spec["module"])
        if "prior_source_review" in spec:authority(spec["prior_source_review"],"retained source authority "+spec["module"])
    assert set(BINDING["requested_roots"])=={d for t in MANIFEST["targets"] for d in t["imports"] if d in set(BINDING["selected_original_order"])}
    assert BINDING["requested_roots"]==CONTRACT["requested_original_roots"]==SELECTION["current_requested_original_roots"]
    inverse=local_json(BINDING["selection_context_inverse"],"whole G9 to G7 context inverse",FILES)
    assert inverse["context"]["after"]==CONTRACT["source_context"]
    assert inverse["selection"]["after"]==MANIFEST["source_selection"]
    assert g7_inverse(CONTEXT,inverse["context"],"complete G7 context")==historical_context
    assert g7_inverse(SELECTION,inverse["selection"],"complete G7 selection")==historical_selection
    assert CONTEXT["pending_topological_order"]==TARGETS
    assert CONTEXT["topological_order"]==BINDING["selected_original_order"]+TARGETS
    assert len(CONTEXT["nodes"])==102 and len(CONTEXT["project_edges"])==174 and len(CONTEXT["external_import_edges"])==3
    assert len(CONTEXT["accepted_original_records"])==95
    assert CONTEXT["accepted_original_records"][:93]==historical_context["accepted_original_records"]
    nodes={n["module"]:n for n in CONTEXT["nodes"]}
    assert len(nodes)==102 and set(nodes)==set(TARGETS)|set(BINDING["selected_original_order"])
    top={m:i for i,m in enumerate(CONTEXT["topological_order"])}
    assert len(top)==102 and set(top)==set(nodes)
    for edge in CONTEXT["project_edges"]:
        assert top[edge["to"]]<top[edge["from"]] and edge["to"] in nodes[edge["from"]]["direct_imports"]
    assert sorted((e["from"],e["to"]) for e in CONTEXT["project_edges"])==sorted((n["module"],d) for n in nodes.values() for d in n["direct_imports"] if d.startswith("P196."))
    for row in MANIFEST["targets"]:
        node=nodes[row["module"]]
        assert node["direct_imports"]==row["imports"]
        same_tuple(node["source"],row["source"]);same_tuple(node["pending_audit"].get("source") or node["pending_audit"]["pin"],row["audit"])
        identity(node["complete_source"].encode("utf-8"),row["source"],"whole selected source")
        identity(node["pending_audit"]["complete_source"].encode("utf-8"),row["audit"],"whole selected audit")
        assert row["full_explicit_inputs"]==sum(i["full_explicit_input_count"] for i in row["interfaces"])
        assert row["endpoints"]==[i["public_endpoint"] for i in row["interfaces"]]
        assert all(i["ordered_application"].strip() for i in row["interfaces"])
    for record in records:
        assert nodes[record["module"]]["original"]==record and nodes[record["module"]]["pending_audit"] is None
    authority(MANIFEST["final_source_context_review"],"retained original ActualOlder source/context peer")
    scheduler=authority(BINDING["scheduler_review"],"genuine Root75 scheduler source authority")
    assert scheduler["all_checks_pass"] is True and scheduler["status"]=="INDEPENDENT_SOURCE_CONTROL_REVIEW_PASS_NOT_NATIVE"
    sc=local_json(BINDING["scheduler_contract"],"whole scheduler contract",FILES)
    assert sc["eligibility"]["object_existence_is_insufficient"] is True
    assert sc["target_block"]["for_header_plus_body_bytes"]==3310
    assert CONTRACT["scheduler"]["contract"]==BINDING["scheduler_contract"]
    assert CONTRACT["scheduler"]["independent_review"]==BINDING["scheduler_review"]
    data=authority(MANIFEST["independent_DATA"],"genuine current G7 whole control DATA")
    assert data["genuine_independent_DATA"] is True and data["whole_DATA"] is True and data["all_checks_pass"] is True
    assert data["blocking_findings"]==[] and data["subject_corrections"]==[] and data["scope"]==EXPECTED_SCOPE
    assert data["reviewed_wrapper"]==CONTRACT["control_inputs"]["wrapper"]
    assert data["reviewed_contract"]==MANIFEST["contract"] and data["reviewed_recovery_binding"]==MANIFEST["recovery_binding"]
    assert data["reviewed_restoration_projection"]==BINDING["selected_provider"]["pin"]
    assert data["reviewed_provider_review"]==BINDING["selected_provider_review"]["pin"]
    publisher=local_bytes(MANIFEST["publisher_source"],"selected G7 publisher",FILES).decode("utf-8")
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
      "restore_only_originals":95,"historical_provider_originals":150,"new_originals":2,"selected_archives":1,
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

def validate_original93_subset():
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
    historical=local_json(BINDING["historical92_binding"],"whole old92 binding",FILES)
    historical_provider=local_json(BINDING["historical92_provider"],"whole old92 provider",FILES)
    provider=authority(BINDING["selected_provider"],"original93 projection")
    transport=BINDING["original92_transport"]
    saved_bytes=local_bytes(transport["intake"],"complete actual old92 intake",FILES)
    assert archive_bytes(transport["intake_member"],"archived old92 intake")==saved_bytes
    saved=json.loads(saved_bytes)
    pre=local_json(transport["preflight"],"actual old92 preflight",FILES)
    post=local_json(transport["postcheck"],"actual old92 postcheck",FILES)
    assert archive_json(transport["preflight_member"],"archived old92 preflight")==pre
    assert archive_json(transport["postcheck_member"],"archived old92 postcheck")==post
    import_bytes=local_bytes(transport["import_intake"],"original import-intake",FILES)
    assert archive_bytes(transport["import_intake_member"],"archived original import-intake")==import_bytes
    import_record=json.loads(import_bytes)
    assert provider["raw_intakes"]["import"]["pin"]==transport["import_intake"]
    assert provider["raw_intakes"]["import"]["raw"].encode("utf-8")==import_bytes
    assert import_record["status"]=="passed" and import_record["selected_bindings_sha256"]==transport["intake"]["sha256"]
    assert import_record["selected_original_count"]==92 and set(import_record["selected_modules"])==set(saved["selected_modules"])
    assert import_record["accepted_dependency_rebuilds"]==import_record["accepted_dependency_replays"]==0
    assert provider["raw_intakes"]["postcheck"]["pin"]==transport["postcheck"]
    assert provider["raw_intakes"]["postcheck"]["raw"].encode("utf-8")==local_bytes(transport["postcheck"],"complete original postcheck",FILES)
    assert saved["status"]=="EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE"
    assert saved["accepted_dependency_rebuilds"]==saved["accepted_dependency_replays"]==0
    assert saved["accepted_original_sources_recompiled"] is False and saved["accepted_original_objects_replayed"] is False
    assert saved["replay_ledger_written"] is False
    assert len(saved["module_bindings"])==len(saved["selected_modules"])==92
    assert set(saved["module_bindings"])==set(saved["selected_modules"])==set(historical["selected_original_order"])
    assert saved["module_members"]==historical["module_members"]==historical_provider["module_members"]
    assert saved["full_selected_provider"]==historical["selected_provider"]["pin"]
    assert saved["full_selected_provider_review"]==historical["selected_provider_review"]["pin"]
    assert saved["full_selected_provider_original_count"]==saved["selected_original_count"]==92
    assert saved["historical91_binding"]==historical["historical91_binding"]
    assert saved["historical91_provider"]==historical["historical91_provider"]
    assert saved["historical91_intake"]==historical["original91_transport"]["intake"]
    assert saved["new_original1_authorities"]==historical["new_original1_authorities"]
    assert saved["new_original_modules"]==[historical_provider["new_original1"]["module"]]
    assert saved["new_original_count"]==1
    assert pre["status"]==post["status"]=="passed" and pre["restore_only_originals"]==92
    assert pre["source_commit"]==archive["original_source_commit"]
    assert pre["canonical_active_tree_changed"] is False and post["canonical_active_tree_changed"] is False
    assert set(post["selected_modules"])==set(saved["selected_modules"])
    selected={}
    for row in BINDING["module_members"][:-1]:
        module=row["module"];original=saved["module_bindings"][module]
        assert original["source_recompiled"] is False and original["object_replayed"] is False
        for kind in ("source","object","trace"):
            member=row[kind]
            if member is not None:
                assert member["archive_id"]==archive["id"]
                same_tuple(member_index[member["member"]],member)
                same_tuple(member,original["original_trace" if kind=="trace" else kind])
            elif kind=="trace":assert original["original_trace"] is None
        selected[module]=original
    assert selected==saved["module_bindings"]
    record=provider["new_original1"];module=record["module"];row=BINDING["module_members"][-1]
    assert module==row["module"] and module not in selected
    accepted_bytes=local_bytes(record["acceptance_pin"],"new COneFourth original acceptance",FILES)
    assert archive_bytes({**record["acceptance_pin"],"archive_id":archive["id"],"member":record["members"]["acceptance"]},"archived new acceptance")==accepted_bytes
    assert isinstance(record["original_raw_receipt"],str)
    assert record["original_raw_receipt"].encode("utf-8")==accepted_bytes
    raw=json.loads(accepted_bytes)
    assert raw["status"]=="passed" and raw["verification_scope"]=="TARGET_ONLY"
    assert raw["source_commit"]==archive["original_source_commit"]
    assert str(raw["run_id"])==str(archive["original_run_id"]) and str(raw["attempt"])==str(archive["original_attempt"])
    assert raw["module"]==module and raw["same_object_preserved"] is True
    assert raw["source"]==record["source"] and raw["imported_audit_source"]==record["audit"]
    assert raw["object"]==record["object"] and raw["audit_object"]==record["audit_object"]
    assert raw["endpoints"]==record["endpoints"] and len(raw["endpoints"])==3 and record["full_explicit_inputs"]==36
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
    expected_stage_names=set()
    for stage in ("compile","replay","audit"):
        item=record["actual_stage_records"][stage];receipt=item["value"]
        evidence=BINDING["original1_stage_evidence"][stage]
        assert evidence["record_pin"]==item["pin"]
        record_bytes=local_bytes(item["pin"],"new original "+stage+" record",FILES)
        assert record_bytes==item["raw"].encode("utf-8") and json.loads(record_bytes)==receipt
        for key in ("record_pin","log_pin"):
            pin=evidence[key];member=pin["path"].rsplit("/",1)[-1]
            expected_stage_names.add(member)
            data=local_bytes(pin,"new original "+stage+" "+key,FILES)
            assert archive_bytes({**pin,"archive_id":archive["id"],"member":member},"archived original stage")==data
            same_tuple(member_index[member],pin);same_tuple(raw["actual_stage_receipts"][member],pin)
            if key=="record_pin":assert data==record_bytes
        assert receipt["status"]=="passed" and receipt["returncode"]==0
        assert receipt["address_space_bytes"]==8589934592 and receipt["stack_bytes"]==67108864
        assert receipt["wall_seconds_limit"]==1200 and len(receipt["cpu_affinity"])==1
        assert receipt["log_bytes"]==evidence["log_pin"]["bytes"] and receipt["log_sha256"]==evidence["log_pin"]["sha256"]
        assert "target-work/objects" in receipt["lean_path"]
        if stage=="replay":
            assert receipt["command"][-1]==module and receipt["log_bytes"]==0
        else:
            assert all(flag in receipt["command"] for flag in ("-j1","-s65536","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false"))
            if stage=="compile":assert receipt["log_bytes"]==0
    assert expected_stage_names==set(raw["actual_stage_receipts"]) and len(expected_stage_names)==6
    assert raw["official_checker"]["source_commit"]==CHECKER_COMMIT and raw["official_checker"]["toolchain"]==TOOLCHAIN
    log_pin=BINDING["original1_stage_evidence"]["audit"]["log_pin"]
    assert audit_axioms(local_bytes(log_pin,"original full audit log",FILES).decode("utf-8"),record["endpoints"])==raw["observed_axioms"]
    receipt={"status":"passed","module":module,"acceptance_kind":"RAW_OFFICIAL_CHECKER_RECEIPTS",
      "acceptance":record["acceptance_pin"],"provider":BINDING["selected_provider"]["pin"],
      "source":record["source"],"object":record["object"],"imported_audit_source":record["audit"],
      "full_theorem_endpoints":3,"full_explicit_inputs":36,
      "genuine_original_intake":BINDING["new_original1_authorities"]["independent_intake"],
      "source_recompiled":False,"object_replayed":False,"new_native_acceptance":False,
      "trace_restored":False,"complete_original_intake_record":record}
    selected[module]={"source":record["source"],"object":record["object"],"original_trace":None,
      "direct_imports":record["direct_imports"],"original_report_id":None,"original_accepted_key":None,
      "acceptance_kind":"RAW_OFFICIAL_CHECKER_RECEIPTS","original_raw_receipt":receipt,
      "original_compiled_cache_provenance":None,"original_schema_binding":receipt,
      "source_recompiled":False,"object_replayed":False}
    assert len(selected)==93
    assert {m:row for m,row in selected.items() if m!=module}==saved["module_bindings"]
    return saved_bytes,selected

def validate_original95_subset():
    archive=BINDING["archives"][0]
    descriptor=local_json(archive["parts_manifest"],"current six-part original95 archive descriptor",FILES)
    assert descriptor["schema"]=="p196-exact-file-chunks-v1"
    assert descriptor["bytes"]==archive["bytes"] and descriptor["sha256"]==archive["sha256"]
    assert len(descriptor["parts"])==len(archive["parts"])==6
    offset=0
    for i,(declared,pin) in enumerate(zip(descriptor["parts"],archive["parts"])):
        assert declared["index"]==pin["index"]==i and declared["offset"]==pin["offset"]==offset
        assert declared["path"]==pin["path"] and declared["blob_sha"]==pin["blob"]
        same_tuple(declared,pin);local_bytes(pin,"current original95 archive part",FILES);offset+=pin["bytes"]
    assert offset==archive["bytes"]==21524111
    material=OLD.archive_index(archive["id"])
    assert material["row"]==archive
    index_bytes=local_bytes(archive["member_index"],"complete current original95 member index",FILES)
    member_index=json.loads(index_bytes)
    assert archive_bytes({**archive["member_index"],"archive_id":archive["id"],"member":"SHA256SUMS.json"},"archived exact member index")==index_bytes
    provider=authority(BINDING["selected_provider"],"selected original95 projection")
    historical=local_json(BINDING["historical_gseven9_controls"]["binding"],"complete historical93 binding",FILES)
    historical_provider=json.loads(provider["historical93_projection"]["raw"])
    assert historical_provider==local_json(provider["historical93_projection"]["pin"],"complete historical93 provider",FILES)
    runtime=BINDING["original93_transport"]
    assert runtime==provider["original_runtime_bindings"]
    documents={}
    for name,entry in runtime.items():
        data=local_bytes(entry["pin"],"original G9 runtime "+name,FILES)
        if entry["post_archive_record"]:
            assert name=="persistence-carrier.json" and entry["archive_member"] is None
        else:
            member=entry["archive_member"]
            assert isinstance(member,str) and member
            same_tuple(member_index[member],entry["pin"])
            assert archive_bytes({**entry["pin"],"archive_id":archive["id"],"member":member},"archived G9 runtime "+name)==data
        documents[name]=data
    saved_bytes=documents["selected-dependency-intake.json"];saved=json.loads(saved_bytes)
    pre=json.loads(documents["preflight.json"]);post=json.loads(documents["import-postcheck.json"])
    original_import=json.loads(documents["import-intake.json"]);ledger=json.loads(documents["dependency-scheduler.json"])
    for key,name in (("import","import-intake.json"),("postcheck","import-postcheck.json")):
        assert provider["raw_intakes"][key]["pin"]==runtime[name]["pin"]
        assert provider["raw_intakes"][key]["raw"].encode("utf-8")==documents[name]
    assert saved["status"]=="EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE"
    assert saved["accepted_dependency_rebuilds"]==saved["accepted_dependency_replays"]==0
    assert saved["accepted_original_sources_recompiled"] is False and saved["accepted_original_objects_replayed"] is False
    assert saved["replay_ledger_written"] is False
    assert len(saved["module_bindings"])==len(saved["selected_modules"])==93
    assert set(saved["module_bindings"])==set(saved["selected_modules"])==set(historical["selected_original_order"])
    assert saved["module_members"]==historical["module_members"]==historical_provider["module_members"]
    assert saved["selected_transport_archives"]==historical["archives"]
    assert saved["full_selected_provider"]==historical["selected_provider"]["pin"]
    assert saved["full_selected_provider_review"]==historical["selected_provider_review"]["pin"]
    assert saved["full_selected_provider_original_count"]==saved["selected_original_count"]==93
    assert saved["historical92_binding"]==historical["historical92_binding"]
    assert saved["historical92_provider"]==historical["historical92_provider"]
    assert saved["historical92_intake"]==historical["original92_transport"]["intake"]
    assert saved["new_original1_authorities"]==historical["new_original1_authorities"]
    assert saved["new_original_modules"]==[historical_provider["new_original1"]["module"]] and saved["new_original_count"]==1
    assert original_import["status"]==pre["status"]==post["status"]=="passed"
    assert original_import["selected_bindings_sha256"]==runtime["selected-dependency-intake.json"]["pin"]["sha256"]
    assert original_import["selected_original_count"]==pre["restore_only_originals"]==93
    assert original_import["accepted_dependency_rebuilds"]==original_import["accepted_dependency_replays"]==0
    assert set(original_import["selected_modules"])==set(post["selected_modules"])==set(saved["selected_modules"])
    assert pre["source_commit"]==ledger["source_commit"]==archive["original_source_commit"]
    assert pre["canonical_active_tree_changed"] is False and post["canonical_active_tree_changed"] is False
    assert str(ledger["run_id"])==str(archive["original_run_id"]) and str(ledger["attempt"])==str(archive["original_attempt"])
    assert ledger["global_integrity_confirmed"] is True and not ledger.get("global_failure")
    assert ledger["partial_objects_are_eligible"] is False
    assert ledger["accepted_dependency_rebuilds"]==ledger["accepted_dependency_replays"]==0
    assert set(ledger["selected_restored_originals"])==set(saved["selected_modules"])
    assert ledger["accepted_modules"]==BINDING["selected_original_order"][-2:]
    assert ledger["accepted_endpoint_count"]==3 and ledger["accepted_full_explicit_inputs"]==18
    selected={}
    for row in BINDING["module_members"][:93]:
        module=row["module"];original=saved["module_bindings"][module]
        assert original["source_recompiled"] is False and original["object_replayed"] is False
        for kind in ("source","object","trace"):
            member=row[kind]
            if member is not None:
                assert member["archive_id"]==archive["id"]
                same_tuple(member_index[member["member"]],member)
                same_tuple(member,original["original_trace" if kind=="trace" else kind])
            elif kind=="trace":assert original["original_trace"] is None
        selected[module]=original
    assert selected==saved["module_bindings"]
    states={row["module"]:row for row in ledger["target_states"]}
    assert len(states)==len(ledger["target_states"])==9
    for i,entry in enumerate(provider["new_original2_records"]):
        record_bytes=local_bytes(entry["pin"],"complete new original native record",FILES)
        assert record_bytes==entry["raw"].encode("utf-8")
        record=json.loads(record_bytes);module=record["module"];row=BINDING["module_members"][93+i]
        assert module==row["module"] and module not in selected
        assert record["status"]=="ORIGINAL_NATIVE_ACCEPTED"
        assert record["source_commit"]==archive["original_source_commit"]
        assert str(record["original_run_id"])==str(archive["original_run_id"])
        assert str(record["original_attempt"])==str(archive["original_attempt"])
        assert record["original_job_id"]==archive["original_job_id"]
        assert record["original_evidence_commit"]==archive["original_evidence_commit"]
        assert record["global_integrity_confirmed"] is True and record["whole_batch_accepted"] is False
        assert record["accepted_dependency_rebuilds"]==record["accepted_dependency_replays"]==0
        assert record["original_dependency_intake"]==runtime["selected-dependency-intake.json"]["pin"]
        assert record["final_scheduler"]["pin"]==runtime["dependency-scheduler.json"]["pin"]
        assert record["final_scheduler"]["raw"].encode("utf-8")==documents["dependency-scheduler.json"]
        assert record["unchanged_original_postcheck"]["pin"]==runtime["import-postcheck.json"]["pin"]
        assert record["unchanged_original_postcheck"]["raw"].encode("utf-8")==documents["import-postcheck.json"]
        accepted_bytes=local_bytes(record["acceptance"]["pin"],"original native target acceptance",FILES)
        assert accepted_bytes==record["acceptance"]["raw"].encode("utf-8")
        accepted=json.loads(accepted_bytes);member=record["acceptance"]["pin"]["path"].rsplit("/",1)[-1]
        same_tuple(member_index[member],record["acceptance"]["pin"])
        assert archive_bytes({**record["acceptance"]["pin"],"archive_id":archive["id"],"member":member},"archived original acceptance")==accepted_bytes
        state=states[module]
        assert state["status"]=="ACCEPTED" and state["all_three_strict_stages_passed"] is True
        assert state["acceptance_file"]==member
        same_tuple(state["acceptance_identity"],record["acceptance"]["pin"])
        assert accepted["status"]=="passed" and accepted["verification_scope"]=="TARGET_ONLY"
        assert accepted["source_commit"]==archive["original_source_commit"]
        assert str(accepted["run_id"])==str(archive["original_run_id"]) and str(accepted["attempt"])==str(archive["original_attempt"])
        assert accepted["module"]==module and accepted["same_object_preserved"] is True
        assert accepted["source"]==record["source"]["pin"] and accepted["imported_audit_source"]==record["audit"]["pin"]
        same_tuple(accepted["object"],record["object"]);same_tuple(accepted["audit_object"],record["audit_object"])
        assert accepted["endpoints"]==record["endpoints"]==record["historical_target_descriptor"]["endpoints"]
        assert record["interfaces"]==record["historical_target_descriptor"]["interfaces"]
        assert record["full_explicit_inputs"]==record["historical_target_descriptor"]["full_explicit_inputs"]
        assert record["full_explicit_inputs"]==sum(x["full_explicit_input_count"] for x in record["interfaces"])
        assert accepted["original_dependency_intake_sha256"]==runtime["selected-dependency-intake.json"]["pin"]["sha256"]
        assert accepted["accepted_dependency_rebuilds"]==accepted["accepted_dependency_replays"]==0
        assert accepted["target_lake_trace"] is None and accepted["canonical_accepted_module_key"] is None
        assert accepted["canonical_active_integration"]=="BLOCKED_SEPARATE_GATE_REQUIRED"
        assert accepted["observed_axioms"]==record["observed_axioms"]
        assert set(accepted["observed_axioms"])==set(record["endpoints"])
        assert all(set(v)<={"propext","Classical.choice","Quot.sound"} for v in accepted["observed_axioms"].values())
        for kind,pin,member_pin in (
          ("source",record["source"]["pin"],record["source_member"]),
          ("object",record["object"],record["object"]),
          ("audit",record["audit"]["pin"],record["audit_member"]),
          ("audit_object",record["audit_object"],record["audit_object"])):
            member=member_pin["member"];same_tuple(member_index[member],pin)
            same_tuple(member_pin,pin)
            if kind in ("source","audit","audit_object"):
                data=archive_bytes({**pin,"archive_id":archive["id"],"member":member},"new original "+kind)
                if kind in ("source","audit"):
                    assert data==record[kind]["raw"].encode("utf-8")
                    assert data==local_bytes(pin,"complete original "+kind,FILES)
        same_tuple(row["source"],record["source"]["pin"]);same_tuple(row["object"],record["object"])
        assert row["source"]["member"]==record["source_member"]["member"]
        assert row["object"]["member"]==record["object"]["member"] and row["trace"] is None
        expected_stage_names=set()
        for stage in ("compile","official-replay","imported-type-audit"):
            item=record["stages"][stage]
            receipt_bytes=local_bytes(item["receipt"]["pin"],"original "+stage+" receipt",FILES)
            assert receipt_bytes==item["receipt"]["raw"].encode("utf-8")
            receipt=json.loads(receipt_bytes)
            for key in ("receipt","log"):
                box=item[key];pin=box["pin"];member=pin["path"].rsplit("/",1)[-1]
                data=local_bytes(pin,"original "+stage+" "+key,FILES)
                assert data==box["raw"].encode("utf-8")
                assert archive_bytes({**pin,"archive_id":archive["id"],"member":member},"archived original stage")==data
                same_tuple(member_index[member],pin);same_tuple(accepted["actual_stage_receipts"][member],pin)
                expected_stage_names.add(member)
            assert receipt["status"]=="passed" and receipt["returncode"]==0
            assert receipt["address_space_bytes"]==8589934592 and receipt["stack_bytes"]==67108864
            assert receipt["wall_seconds_limit"]==1200 and len(receipt["cpu_affinity"])==1
            assert receipt["log_bytes"]==item["log"]["pin"]["bytes"] and receipt["log_sha256"]==item["log"]["pin"]["sha256"]
            assert "target-work/objects" in receipt["lean_path"]
            if stage=="official-replay":
                assert receipt["command"][-1]==module and receipt["log_bytes"]==0
            else:
                assert all(flag in receipt["command"] for flag in ("-j1","-s65536","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false"))
                if stage=="compile":assert receipt["log_bytes"]==0
        assert expected_stage_names==set(accepted["actual_stage_receipts"]) and len(expected_stage_names)==6
        assert accepted["official_checker"]==record["official_checker"]
        assert accepted["official_checker"]["source_commit"]==CHECKER_COMMIT and accepted["official_checker"]["toolchain"]==TOOLCHAIN
        audit_log=record["stages"]["imported-type-audit"]["log"]
        assert audit_axioms(audit_log["raw"],record["endpoints"])==accepted["observed_axioms"]
        receipt={"status":"passed","module":module,"acceptance_kind":"RAW_OFFICIAL_CHECKER_RECEIPTS",
          "acceptance":record["acceptance"]["pin"],"provider":BINDING["selected_provider"]["pin"],
          "source":record["source"]["pin"],"object":accepted["object"],"imported_audit_source":record["audit"]["pin"],
          "full_theorem_endpoints":len(record["endpoints"]),"full_explicit_inputs":record["full_explicit_inputs"],
          "genuine_original_intake":BINDING["new_original2_authorities"]["independent_intake"],
          "source_recompiled":False,"object_replayed":False,"new_native_acceptance":False,
          "trace_restored":False,"complete_original_intake_record":record}
        selected[module]={"source":record["source"]["pin"],"object":accepted["object"],"original_trace":None,
          "direct_imports":record["historical_target_descriptor"]["imports"],"original_report_id":None,"original_accepted_key":None,
          "acceptance_kind":"RAW_OFFICIAL_CHECKER_RECEIPTS","original_raw_receipt":receipt,
          "original_compiled_cache_provenance":None,"original_schema_binding":receipt,
          "source_recompiled":False,"object_replayed":False}
    assert len(selected)==95
    assert {m:row for m,row in selected.items() if m in saved["module_bindings"]}==saved["module_bindings"]
    return saved_bytes,selected

def restore():
    assert not WORK.exists(),"Fresh original materialization only"
    saved_bytes,bindings=validate_original95_subset()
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
    assert reached==set(bindings) and len(reached)==95,"Exact minimal95 originals only"
    dest=OUT/"original-transport-history"/"historical93-selected-dependency-intake.json"
    dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(saved_bytes)
    current_provider_bytes=local_bytes(MANIFEST["selected_original_provider"]["pin"],"complete selected accepted provider",FILES)
    provider_dest=OUT/"original-transport-history"/"complete-selected-provider.json"
    provider_dest.write_bytes(current_provider_bytes)
    save("selected-dependency-intake.json",{"status":"EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE",
      "requested_roots":BINDING["requested_roots"],"selected_modules":sorted(bindings),"module_bindings":bindings,
      "toolchain_imports":sorted(external),"accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,
      "replay_ledger_written":False,"selected_transport_archives":BINDING["archives"],"module_members":BINDING["module_members"],
      "historical93_intake":BINDING["original93_transport"]["selected-dependency-intake.json"]["pin"],"historical93_binding":BINDING["historical_gseven9_controls"]["binding"],"historical93_provider":BINDING["historical93_provider"],
      "full_selected_provider":MANIFEST["selected_original_provider"]["pin"],
      "full_selected_provider_review":MANIFEST["selected_original_provider_review"]["pin"],
      "full_selected_provider_original_count":MANIFEST["selected_provider_original_count"],
      "selected_original_count":95,"selected_archive_count":1,"selected_archive_parts":6,
      "new_original_modules":BINDING["selected_original_order"][-2:],"new_original_count":2,
      "new_original2_authorities":BINDING["new_original2_authorities"],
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
      "replay_ledger_written":False,"selected_original_count":95,"single_archive_transport":True})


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
        g7_binding()
        with current_context():
            {"preflight":preflight,"restore":restore,"official_checker":official_checker,
             "verify":verify,"collect":collect}[args.stage]()
    except Exception as exc:
        save(args.stage+"-failure.json",{"status":"blocked" if str(exc).startswith("LAUNCH_BLOCKED:") else "failed",
          "stage":args.stage,"exception":type(exc).__name__,"message":str(exc),"verification_scope":"TARGET_ONLY"})
        raise
