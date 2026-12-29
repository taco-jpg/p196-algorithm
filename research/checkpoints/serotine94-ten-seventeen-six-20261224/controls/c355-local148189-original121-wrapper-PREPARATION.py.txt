#!/usr/bin/env python3
"""Local actual148189 gate; restore exactly121 accepted originals and verify five pending targets."""
import argparse, contextlib, hashlib, importlib.util, importlib.machinery, json, os, pathlib, re, shutil, subprocess
ROOT=pathlib.Path(os.environ["GITHUB_WORKSPACE"]).resolve()
HERE=pathlib.Path(__file__).resolve().parent
OUT=pathlib.Path(os.environ["RUNNER_TEMP"])/"r94-evidence"
OUT.mkdir(parents=True,exist_ok=True)
PREVIOUS_PINS=json.loads("{\"runner\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c337-remaining19/run_gate.py\",\"blob\":\"7924d9c4d201a5b6f5fc18439f2c23b3e37fbd51\",\"bytes\":89558,\"sha256\":\"e914068ea3882c1d41191f6703b575a19aafa952c3efc647c1d0ff73e6e92b32\"},\"manifest\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c337-remaining19/gate_manifest.json\",\"blob\":\"0e495c04006a038bd617f9a2c3b93dbc808eeaf5\",\"bytes\":369219,\"sha256\":\"3351ed08b6f89cea56bce8b8a67b06e794413de0acf53efbb7dfa97d68361e6f\"},\"READY\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c337-remaining19/dependency-carriers.json\",\"blob\":\"c03ccb35d4bdc1a4fca35439e55e511b52319437\",\"bytes\":1052364,\"sha256\":\"ab164cea07fce2b17eb904e280511e48f29fa55fa18be83487f0093860efd4fe\"},\"registry\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c337-remaining19/target-registry.json\",\"blob\":\"f8bb6ad607897cb9f636430f7192de1110db755b\",\"bytes\":10527,\"sha256\":\"0551355f9d060cd4aedc83522fe308203e95b5e79b213339a99dfc310b529567\"},\"persist\":{\"path\":\"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c337-remaining19/persist.py\",\"blob\":\"a339e242bc5f8db81e1670dec1d45157f0cd4785\",\"bytes\":10782,\"sha256\":\"accdbf9792ebd9f4f46dd9d3fa413366a102fc793b6f38b4cc5175464aac10fe\"},\"workflow\":{\"path\":\".github/workflows/serotine94-c337-remaining19.yml\",\"blob\":\"b165eb3b21750464072b4586f8e1bf7de3a31c5b\",\"bytes\":14959,\"sha256\":\"8bb0fb29993833b282b6f37a8fb297deb2f143a034ccab2a873cca72fe662c95\"}}")
EXPECTED_SCOPE=json.loads("{\"target_modules\":5,\"theorem_endpoints\":14,\"full_explicit_inputs\":85,\"selected_restore_only_originals\":121,\"historical_selected_provider_originals\":159,\"project_nodes\":126,\"project_edges\":194,\"toolchain_edges\":3,\"archives\":1,\"parts\":11,\"archive_bytes\":43184070,\"source_object_members\":242,\"retained_traces\":0,\"legacy_encoded_objects\":25,\"legacy_wire_parts\":25,\"legacy_wire_bytes\":16903355}")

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
BINDING=local_json(MANIFEST["recovery_binding"],"exact selected121 mixed binding",FILES)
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
    assert MANIFEST["schema"]==CONTRACT["actual_schema"]=="P196_C355_LOCAL148189_ORIGINAL121_ACTUAL_V1"
    assert CONTRACT["schema"]=="P196_C355_LOCAL148189_ORIGINAL121_CONTRACT_V1"
    assert MANIFEST["verification_scope"]=="TARGET_ONLY"
    assert MANIFEST["canonical_active_integration"]=="BLOCKED_SEPARATE_GATE_REQUIRED"
    assert MANIFEST["external_activation_gate"]=="GENUINE_ACTUAL_FINAL_REQUIRED_NO_SELF_REFERENTIAL_RECEIPT"
    assert MANIFEST["targets"]==CONTRACT["targets"]==SELECTION["targets"]
    assert MANIFEST["execution"]==CONTRACT["execution"]
    assert MANIFEST["scope"]==CONTRACT["scope"]==BINDING["scope"]==SELECTION["scope"]==EXPECTED_SCOPE
    assert MANIFEST["source_selection"]==CONTRACT["source_selection"]
    assert MANIFEST["recovery_binding"]==CONTRACT["restoration_binding"]
    assert CONTRACT["source_context"]==BINDING["complete_source_context"]==SELECTION["frozen_context"]
    assert len(TARGETS)==5 and len(set(TARGETS))==5
    assert sum(len(r["endpoints"]) for r in MANIFEST["targets"])==14
    assert sum(r["full_explicit_inputs"] for r in MANIFEST["targets"])==85
    for key in ("base_commit","finite_branch","runtime","policy","source_parser"):
        assert MANIFEST[key]==OLD_MANIFEST[key],"literal protected runtime "+key
    historical=local_json(CONTRACT["historical_runtime_manifest"],"literal historical runtime manifest",FILES)
    assert MANIFEST["files"][:len(historical["files"])]==historical["files"]
    assert BINDING["schema"]=="P196_C355_LOCAL148189_ORIGINAL121_BINDING_V1"
    projection=local_json(BINDING["restoration_projection"],"complete original121 mixed projection",FILES)
    assert projection["schema"]=="R94_C355_LOCAL148189_ORIGINAL121_MIXED_TRANSPORT_PROJECTION_V1"
    assert projection["selected_original_order"]==BINDING["selected_original_order"]
    assert projection["requested_roots"]==BINDING["requested_roots"]
    assert projection["selected_archives"]==BINDING["archives"] and BINDING["raw_intakes"]==[]
    assert projection["scope"]==BINDING["projection_scope"]
    assert projection["scope"]["selected_originals"]==121
    assert projection["scope"]["current159_subset"]==96 and projection["scope"]["legacy_CP152"]==25
    provider=authority(projection["original159_provider"],"literal whole original159 provider")
    peer=authority(projection["original159_provider_review"],"genuine original159 provider review")
    assert provider["selected_original_count"]==159 and len(provider["module_members"])==159
    assert peer["genuine_independent_provider_review"] is True and peer["all_checks_pass"] is True
    assert peer["blocking_findings"]==[] and peer["subject_corrections"]==[]
    assert BINDING["selected_original159_provider"]==projection["original159_provider"]
    assert BINDING["selected_original159_provider_review"]==projection["original159_provider_review"]
    current={r["module"]:r for r in provider["module_members"]}
    assert len(projection["selected96_module_members"])==96
    for row in projection["selected96_module_members"]:assert row==current[row["module"]]
    assert len(projection["selected25_legacy_descriptors"])==25
    legacy=local_json(projection["CP152_descriptor"],"literal CP152 accepted closure descriptor",FILES)
    assert legacy["new_originals"]==projection["selected25_legacy_descriptors"]
    assert legacy["common_original159"]==95 and legacy["common_source_object_pin_conflicts"]==[]
    assert len(projection["selected_original_rows"])==len(set(BINDING["selected_original_order"]))==121
    assert [r["module"] for r in projection["selected_original_rows"]]==BINDING["selected_original_order"]
    assert set(TARGETS).isdisjoint(set(BINDING["selected_original_order"]))
    assert len(BINDING["archives"])==1 and BINDING["archives"]==provider["archives"]
    archive=BINDING["archives"][0]
    assert archive["format"]=="tar.gz" and archive["member_root"]==""
    assert len(archive["parts"])==11 and archive["bytes"]==43184070
    assert archive["sha256"]=="f34da4d4e3db65aa1b66b2c6f6ba7d44252ffb50bbb7379386391a84d8f195eb"
    for i,p in enumerate(archive["parts"]):
        assert p["index"]==i and p["offset"]==sum(x["bytes"] for x in archive["parts"][:i])
        same_tuple(FILES[p["path"]],p)
    mount_plan=local_json(BINDING["legacy_mount_plan"],"exact existing CP152 blob mounts",FILES)
    assert mount_plan["projection"]==BINDING["restoration_projection"]
    assert mount_plan["counts"]=={"sources":25,"encoded_object_transports":25,"ordinary_authorities":4,"total":54}
    assert len(mount_plan["rows"])==54 and len({r["pin"]["path"] for r in mount_plan["rows"]})==54
    for row in mount_plan["rows"]:
        local_bytes(row["pin"],"mounted exact legacy "+row["role"],FILES)
        assert row["bytes_unchanged"] is True and row["historical_path_claimed"] is False
    graph=CONTEXT["graph"]
    assert len(graph["nodes"])==126 and len(graph["project_edges"])==194 and len(graph["external_import_edges"])==3
    nodes={r["module"]:r for r in graph["nodes"]}
    assert set(nodes)==set(TARGETS)|set(BINDING["selected_original_order"])
    positions={m:i for i,m in enumerate(graph["topological_order"])}
    assert len(positions)==126
    for edge in graph["project_edges"]:
        assert positions[edge["to"]]<positions[edge["from"]]
        assert edge["to"] in nodes[edge["from"]]["imports"]
    assert [m for m in graph["topological_order"] if m in TARGETS]==TARGETS
    assert [m for m in graph["topological_order"] if m not in TARGETS]==BINDING["selected_original_order"]
    for row in MANIFEST["targets"]:
        assert row["imports"]==nodes[row["module"]]["imports"]
        assert row["endpoints"]==[r["public_endpoint"] for r in row["interfaces"]]
        assert row["full_explicit_inputs"]==sum(r["full_explicit_input_count"] for r in row["interfaces"])
        assert all(r["ordered_application"].strip() for r in row["interfaces"])
    assert {s["module"] for s in CONTRACT["source_authorities"]}==set(TARGETS)
    for row,spec in zip(MANIFEST["targets"],CONTRACT["source_authorities"]):
        assert spec["module"]==row["module"] and spec["source"]==row["source"] and spec["audit"]==row["audit"]
        authority(spec,"genuine complete source authority "+row["module"])
    data=authority(MANIFEST["independent_DATA"],"genuine local148189 whole control DATA")
    assert data["genuine_independent_DATA"] is True and data["whole_DATA"] is True
    assert data["all_checks_pass"] is True and data["blocking_findings"]==[] and data["subject_corrections"]==[]
    assert data["scope"]==EXPECTED_SCOPE
    assert data["reviewed_contract"]==CONTRACT_PIN and data["reviewed_recovery_binding"]==MANIFEST["recovery_binding"]
    assert data["reviewed_restoration_projection"]==BINDING["restoration_projection"]
    exclusive=MANIFEST["shared_target_launch"]
    assert exclusive["owner"]=="root" and exclusive["selected_here"] is True
    assert exclusive["module"]==TARGETS[0] and exclusive["source"]==MANIFEST["targets"][0]["source"]
    assert exclusive["already_accepted"] is False and exclusive["competing_active_native_target"] is False
    assert exclusive["selection"]==MANIFEST["source_selection"]
    assert MANIFEST["evidence_prefix"]==CONTRACT["evidence_prefix"]
    publisher=local_bytes(MANIFEST["publisher_source"],"current publisher",FILES).decode("utf-8")
    assert 'PREFIX='+json.dumps(MANIFEST["evidence_prefix"]) in publisher
    assert 'manifest["schema"]=="'+MANIFEST["schema"]+'"' in publisher
    local_bytes(BINDING["legacy_decoder"],"selected literal accepted transport helpers",FILES)
    save("c355-current-binding.json",{"status":"passed","scope":EXPECTED_SCOPE,
      "shared_target_launch":exclusive,"selected_current159_subset":96,"selected_CP152_originals":25,
      "accepted_source_compilations":0,"accepted_object_replays":0,
      "publisher_schema_and_prefix_equal":True,"canonical_active_integration":"BLOCKED_SEPARATE_GATE_REQUIRED"})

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
      "restore_only_originals":121,"historical_provider_originals":159,"new_originals":0,"selected_archives":1,
      "existing_CP152_encoded_originals":25,
      "definition_new_theorem_credit":0,"canonical_active_tree_changed":False})

def validate_original_subset():
    projection=local_json(BINDING["restoration_projection"],"complete original121 mixed projection",FILES)
    provider=authority(projection["original159_provider"],"literal original159 provider")
    authority(projection["original159_provider_review"],"genuine original159 provider authority")
    spec=provider["original_runtime_bindings"]["selected-dependency-intake.json"]
    archived={**spec["pin"],"archive_id":BINDING["archives"][0]["id"],"member":spec["member"]}
    saved_bytes=archive_bytes(archived,"exact saved original153 intake")
    assert saved_bytes==local_bytes(spec["pin"],"ordinary saved original153 intake",FILES)
    assert spec["pin"]==projection["complete_original153_intake"]
    saved=json.loads(saved_bytes)
    assert saved["status"]=="EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE"
    assert saved["selected_original_count"]==153
    assert saved["accepted_dependency_rebuilds"]==saved["accepted_dependency_replays"]==0
    assert saved["accepted_original_sources_recompiled"] is False and saved["accepted_original_objects_replayed"] is False
    assert saved["replay_ledger_written"] is False
    members={r["module"]:r for r in provider["module_members"]}
    mount_plan=local_json(BINDING["legacy_mount_plan"],"legacy exact mount plan",FILES)
    mounts={r["pin"]["blob"]:r["pin"] for r in mount_plan["rows"]}
    def mounted_json(pin,label):
        mounted=mounts[pin["blob"]];same_tuple(pin,mounted)
        return local_json(mounted,label,FILES)
    materialization=mounted_json(projection["CP152_materialization"],"literal CP162 materialization receipt")
    gate=mounted_json(projection["CP152_existing_gate"],"literal CP152 original same-object gate")
    strict=mounted_json(projection["CP152_existing_strict_receipt"],"literal CP152 boundary strict receipt")
    parent=local_json(projection["CP152_parent_manifest"],"literal CP152 parent manifest",FILES)
    legacy=local_json(projection["CP152_descriptor"],"literal CP152 accepted descriptor",FILES)
    assert materialization["status"]=="PASSED"
    assert materialization["provider_compilations"]==materialization["provider_replays"]==0
    assert materialization["configuration"]==legacy["configuration"]
    materialized={r["module"]:r for r in materialization["rows"]}
    parent_rows={r["module"]:r for r in parent["parent_objects"]["complete_readonly_dependency_objects"]}
    assert gate["status"]=="PASSED" and gate["input_objects_unchanged"] is True
    assert gate["strict_compilation_repeated"]==0
    assert gate["compiler"]["sha256"]=="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
    assert gate["checker"]["commit"]==CHECKER_COMMIT
    gate_rows={r["module"]:r for r in gate["targets"]}
    assert strict["status"]=="STRICT_PASS_ONLY" and strict["exit_code"]==0 and strict["wall_timeout"] is False
    bindings={};legacy_count=0;current_count=0;kinds={}
    for row in projection["selected_original_rows"]:
        module=row["module"]
        if row["transport_kind"]=="CURRENT159_ARCHIVE_SUBSET":
            current_count+=1;original=saved["module_bindings"][module]
            assert original["source_recompiled"] is False and original["object_replayed"] is False
            assert original["original_trace"] is None and row["trace"] is None
            assert original["direct_imports"]==row["direct_imports"]
            assert members[module]==row["member_row"]
            for kind in ("source","object"):
                same_tuple(original[kind],row[kind]);same_tuple(members[module][kind],row[kind])
            canonical=(json.dumps(original,ensure_ascii=False,indent=2)+"\n").encode("utf-8")
            assert hashlib.sha256(canonical).hexdigest()==row["original_record_digest"]
            kinds[original["acceptance_kind"]]=kinds.get(original["acceptance_kind"],0)+1
            bindings[module]=original
        else:
            assert row["transport_kind"]=="CP152_EXISTING_ENCODED_ORIGINAL"
            legacy_count+=1;descriptor=row["complete_descriptor"]
            assert descriptor==next(r for r in legacy["new_originals"] if r["module"]==module)
            recorded=materialized[module]
            assert recorded==row["prior_materialization_record"]
            assert recorded["imports"]==row["direct_imports"]
            for kind in ("source","object"):
                same_tuple(recorded[kind],row[kind]);same_tuple(descriptor[kind],row[kind])
            if module==legacy["target"]["module"]:
                original=gate_rows[module]
                assert original==row["original_target_record"] and original["status"]=="PASSED"
                assert original["same_object_after_replay_and_audit"] is True
                same_tuple(original["source_pin"],row["source"]);same_tuple(original["object_pin"],row["object"])
                same_tuple(strict["source"],row["source"]);same_tuple(strict["object"],row["object"])
                raw_receipt=original;report=projection["CP152_existing_gate"]
            else:
                readonly=parent_rows[module]
                assert readonly==row["original_parent_record"]
                same_tuple(readonly["identity"],row["object"])
                raw_receipt={"scope":"EXISTING_ACCEPTED_IMPORT_TRANSPORT_RECORD",
                  "complete_materialization_pin":projection["CP152_materialization"],
                  "literal_materialization_record":recorded,"literal_readonly_parent_record":readonly,
                  "complete_parent_manifest_pin":projection["CP152_parent_manifest"],
                  "individual_current_proof_execution":False}
                report=projection["CP152_materialization"]
            bindings[module]={"acceptance_kind":"CP152_EXISTING_ACCEPTED_OBJECT_RESTORE_ONLY",
              "direct_imports":row["direct_imports"],"source":row["source"],"object":row["object"],
              "source_recompiled":False,"object_replayed":False,"original_trace":None,
              "original_accepted_key":None,"original_compiled_cache_provenance":None,
              "original_raw_receipt":raw_receipt,"original_report_id":report["blob"],
              "original_schema_binding":{"module":module,"existing_descriptor":descriptor,
                "materialization_report":projection["CP152_materialization"],
                "new_individual_acceptance_claimed":False,"canonical_adoption_claimed":False}}
    assert current_count==96 and legacy_count==25 and len(bindings)==121
    assert list(bindings)==BINDING["selected_original_order"]
    assert kinds==projection["original96_acceptance_kind_counts"]
    assert set(bindings).isdisjoint(set(TARGETS))
    return saved_bytes,bindings

def restore():
    assert not WORK.exists(),"Fresh isolated original restoration only"
    saved_bytes,bindings=validate_original_subset()
    projection=local_json(BINDING["restoration_projection"],"original121 projection",FILES)
    rows={r["module"]:r for r in projection["selected_original_rows"]}
    mounts=local_json(BINDING["legacy_mount_plan"],"legacy exact mount plan",FILES)
    helper_path=ROOT/relative(BINDING["legacy_decoder"]["path"])
    local_bytes(BINDING["legacy_decoder"],"selected accepted-transport decoder",FILES)
    spec=importlib.util.spec_from_file_location("r94_c355_CP162_transport_only",helper_path,
      loader=importlib.machinery.SourceFileLoader("r94_c355_CP162_transport_only",str(helper_path)))
    assert spec is not None and spec.loader is not None
    decoder=importlib.util.module_from_spec(spec);spec.loader.exec_module(decoder)
    cache=pathlib.Path(os.environ["RUNNER_TEMP"])/"r94-c355-existing-CP152-wire"
    assert not cache.exists(),"Fresh existing-wire cache required"
    decoder.configure(cache)
    for row in mounts["rows"]:
        if row["role"] not in ("EXACT_EXISTING_ACCEPTED_SOURCE","EXACT_EXISTING_ENCODED_OBJECT_TRANSPORT"):continue
        pin=row["pin"];data=local_bytes(pin,"preexisting exact CP152 wire/source",FILES)
        destination=cache/pin["blob"]
        assert not destination.exists()
        with destination.open("xb") as stream:stream.write(data)
        destination.chmod(0o444)
    parser=source_parser();payloads={};external=set();legacy_decodes=0;gzip_checked=0
    for module in BINDING["selected_original_order"]:
        row=rows[module];original=bindings[module];parts=[]
        for kind in ("source","object"):
            if row["transport_kind"]=="CURRENT159_ARCHIVE_SUBSET":
                data=archive_bytes(row[kind],module+" exact original "+kind)
            else:
                descriptor=row["complete_descriptor"]
                locator=descriptor["locators"][kind]
                if kind=="object":
                    assert locator["kind"] in ("existing_gzip_base64_literal_parts","existing_native_zlib_json_packet")
                    legacy_decodes+=1
                    if locator["kind"]=="existing_gzip_base64_literal_parts" and locator["compressed_identity"] is not None:gzip_checked+=1
                else:assert locator["kind"]=="public_git_utf8_source_blob"
                data=decoder.restore(locator,descriptor[kind])
            identity(data,row[kind],module+" selected "+kind)
            identity(data,original[kind],module+" historical original "+kind)
            parts.append(data)
        imports=parser.imports(parts[0].decode("utf-8"))
        assert imports==row["direct_imports"]==original["direct_imports"],module
        for dep in imports:
            if dep.startswith("P196."):assert dep in bindings and dep not in TARGETS,module+" unbound original import"
            else:
                assert dep.split(".")[0] in {"Init","Lean","Std"};external.add(dep)
        assert original["original_trace"] is None and row["trace"] is None
        payloads[module]=(parts[0],parts[1])
    assert legacy_decodes==25 and gzip_checked==11
    reached=set();active=set()
    def visit(module):
        if module in reached:return
        assert module not in active,"Original import cycle"
        active.add(module)
        for dep in bindings[module]["direct_imports"]:
            if dep.startswith("P196."):visit(dep)
        active.remove(module);reached.add(module)
    for module in BINDING["requested_roots"]:visit(module)
    assert reached==set(bindings) and len(reached)==121,"Exact minimal121 originals only"
    history=OUT/"original-transport-history";history.mkdir(parents=True,exist_ok=True)
    (history/"historical153-selected-dependency-intake.json").write_bytes(saved_bytes)
    (history/"original121-mixed-projection.json").write_bytes(local_bytes(BINDING["restoration_projection"],"whole original121 projection",FILES))
    save("selected-dependency-intake.json",{"status":"EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE",
      "requested_roots":BINDING["requested_roots"],"selected_modules":sorted(bindings),"module_bindings":bindings,
      "toolchain_imports":sorted(external),"selected_original_count":121,"current159_subset":96,"CP152_originals":25,
      "selected_transport_archives":BINDING["archives"],"selected_legacy_wire_pins":projection["legacy_wire_pins"],
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"replay_ledger_written":False,
      "restoration_projection":BINDING["restoration_projection"],"provider159":projection["original159_provider"]["pin"],
      "provider159_review":projection["original159_provider_review"]["pin"],
      "legacy_descriptor":projection["CP152_descriptor"],"legacy_materialization":projection["CP152_materialization"],
      "legacy_decoded_original_objects":25,"gzip_declared_compressed_identities_checked":11,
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
      "replay_ledger_written":False,"selected_original_count":121,"current_archive_subset":96,
      "legacy_existing_encoded_objects":25,"legacy_get_blob_inputs_seeded_from_exact_mounted_bytes":True})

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
    controls.extend(ROOT/relative(BINDING[key]["path"]) for key in ("restoration_projection","legacy_mount_plan","legacy_decoder"))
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
