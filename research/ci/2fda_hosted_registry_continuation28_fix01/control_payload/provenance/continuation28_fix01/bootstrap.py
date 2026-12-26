#!/usr/bin/env python3
"""Restore exact accepted bytes and invoke one fresh hosted group once."""
from pathlib import Path, PurePosixPath
import hashlib, importlib.util, json, os, shutil, stat, subprocess, sys, time, traceback
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parent
BRANCH="research/2fda-hosted-registry-continuation28-fix01"
GROUPS={"five_five":(7,22)}
CS="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
KS="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
KC="e11f65c651edd58d68ba260015d2bfde5102cd7f"
US="3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
CONTROLLER="01624c50ec4239f39ee254cff272a6a7c435f8a29357b07d667858a1ba6187d4"
REGISTRY="723e407239881025b31aa49ea81a168fe691e8c36cab07179d86acccd5b5ccb6"
MIN_INITIAL_FREE=4*1024**3

def sha(path):
    h=hashlib.sha256()
    with Path(path).open("rb") as f:
        for b in iter(lambda:f.read(1048576),b""):h.update(b)
    return h.hexdigest()
def safe(value):
    p=PurePosixPath(value)
    assert value and not p.is_absolute() and ".." not in p.parts and "\\" not in value
    assert p.as_posix()==value
    return p
def atomic(path,value):
    path=Path(path);temp=path.with_name(path.name+".tmp")
    temp.write_text(json.dumps(value,indent=2)+"\n");temp.replace(path)
def query(command,cwd):
    return subprocess.check_output(command,cwd=cwd,text=True).strip()
def import_pinned(name,path,wanted):
    assert sha(path)==wanted
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    return module

def main():
    if not __debug__:
        raise RuntimeError("Assertions must remain enabled")
    assert len(sys.argv)==2 and sys.argv[1] in GROUPS
    group=sys.argv[1]
    assert os.environ["GITHUB_REF_NAME"]==BRANCH and os.environ["GITHUB_RUN_ATTEMPT"]=="1"
    assert os.environ["GITHUB_REPOSITORY"]=="taco-jpg/p196-algorithm"
    repo=Path(os.environ["GITHUB_WORKSPACE"]).resolve()
    assert ROOT==repo/"research/ci/2fda_hosted_registry_continuation28_fix01"
    pins_path=ROOT/"hosted_pins.json"
    assert sha(pins_path)==os.environ["HOSTED_PINS_SHA256"]
    pins=json.loads(pins_path.read_bytes())
    assert pins["schema"]=="p196.hosted-registry-continuation28-fix01.wrapper-pins.v1"
    assert pins["branch"]==BRANCH and pins["accepted_pairs"]==373
    assert pins["groups"]=={k:list(v) for k,v in GROUPS.items()}
    assert pins["new_targets"]==7 and pins["endpoint_symbols"]==22
    assert pins["controller_sha256"]==CONTROLLER and pins["utility_sha256"]==US
    assert pins["registry_sha256"]==REGISTRY
    assert sha(__file__)==pins["bootstrap_sha256"]
    assert sha(ROOT/"hydrate_accepted299.py")==pins["hydrator_sha256"]
    assert sha(ROOT/"collect.py")==pins["collector_sha256"]
    assert os.environ["PINS_SHA256"]==pins["plans"][group]["sha256"]
    report_prefix=safe(pins["report_prefix"])
    assert report_prefix.parts[:2]==("reports","research")
    report_relative=(report_prefix/(os.environ["GITHUB_RUN_ID"]+"_"+os.environ["GITHUB_RUN_ATTEMPT"])/group).as_posix()
    assert os.environ["REPORT_RELATIVE_PATH"]==report_relative
    host=Path(os.environ["RUNNER_TEMP"]).resolve()/"p196-hosted-registry-continuation28-fix01"
    assert not host.is_relative_to(Path("/dev/shm"))
    assert not host.exists() and not host.is_symlink()
    assert shutil.disk_usage(host.parent).free>=MIN_INITIAL_FREE
    host.mkdir();(host/"outputs").mkdir()
    receipt=host/("bootstrap-result-"+group+".json")
    record={"schema":"p196.hosted-registry-continuation28-fix01.actual-bootstrap.v1",
            "status":"preparing","group":group,"source_commit":os.environ["GITHUB_SHA"],
            "run_id":os.environ["GITHUB_RUN_ID"],"run_attempt":os.environ["GITHUB_RUN_ATTEMPT"],
            "branch":BRANCH,"accepted_pairs":373,"gate_invoked":False,
            "old_native_controller_invoked":False,"accepted_proofs_rebuilt":False,
            "original_native03_outputs_recreated":False,"original_outcomes_changed":False,
            "bootstrap_sha256":sha(__file__),"hosted_pins_sha256":sha(pins_path),
            "initial_free_bytes":shutil.disk_usage(host).free,
            "minimum_initial_free_bytes":MIN_INITIAL_FREE,"actions":[]}
    atomic(receipt,record)
    try:
        controls=host/"controls";controls.mkdir()
        payload_root=ROOT/"control_payload"
        actual={p.relative_to(payload_root).as_posix() for p in payload_root.rglob("*") if p.is_file()}
        assert actual==set(pins["controls"])
        for relative,binding in pins["controls"].items():
            rel=safe(relative);original=payload_root/rel
            assert original.is_file() and not original.is_symlink()
            data=original.read_bytes()
            assert len(data)==binding["bytes"] and hashlib.sha256(data).hexdigest()==binding["sha256"]
            target=controls/rel;target.parent.mkdir(parents=True,exist_ok=True)
            assert not target.exists() and not target.is_symlink()
            with target.open("xb") as f:f.write(data)
            target.chmod(0o444)
            assert target.stat().st_nlink==1 and stat.S_IMODE(target.stat().st_mode)==0o444
            assert sha(target)==binding["sha256"]
        assert sha(controls/"strict_registry_gate.py")==CONTROLLER
        assert sha(controls/"utility.py")==US
        assert sha(controls/"ACCEPTED_PAIR_REGISTRY.json")==REGISTRY
        names=set()
        for key,count in GROUPS.items():
            pp=controls/"plans"/(key+".json")
            assert sha(pp)==pins["plans"][key]["sha256"]
            p=json.loads(pp.read_bytes())
            assert p["group"]==key and len(p["modules"])==373
            assert len(p["target_order"])==len(p["targets"])==count[0]
            assert sum(len(t["endpoints"]) for t in p["targets"].values())==count[1]
            assert not names.intersection(p["targets"]);names.update(p["targets"])
        assert len(names)==7
        plan_path=controls/"plans"/(group+".json");plan=json.loads(plan_path.read_bytes())
        hydrator=import_pinned("accepted299_data_hydrator",ROOT/"hydrate_accepted299.py",
                              pins["hydrator_sha256"])
        assert sha(controls/"accepted299_registry.json")=="675da3ec9111bdb5af73d5cc6c6c396f31959adc30e71e6c898afd74838fe537"
        result=hydrator.hydrate(controls/"accepted299_bundle_manifest.json",
                                controls/"accepted299_registry.json",
                                host/"accepted_inputs",host/"hydration-receipt.json")
        assert result["accepted_pairs"]==299 and len(result["members"])==598
        assert result["proof_invocations"]==result["accepted_proof_rebuilds"]==0
        assert result["transport_policy"]=="SAME_ENDPOINT_IDENTITY_CLASSIFIED_RATE_LIMIT_ONLY"
        assert result["transport_retry_elapsed_budget_seconds"]==300 and result["transport_maximum_retries"]==3
        assert type(result["transport_retries_started"]) is int and 0<=result["transport_retries_started"]<=3
        assert type(result["transport_diagnostics"]) is list and len(result["transport_diagnostics"])<=4
        record.update(accepted299_transport_policy=result["transport_policy"],
                      accepted299_transport_retries_started=result["transport_retries_started"],
                      accepted299_transport_diagnostics=result["transport_diagnostics"])
        atomic(receipt,record)
        assert sha(controls/"accepted310_registry.json")=="4b215713567ff6a453aa9fee89ceba4fc0b4a62d14ca6f01305433a441bf4dbe"
        delta_hydrator=import_pinned("accepted_delta11_data_hydrator",controls/"hydrate_delta11.py",
                                     pins["delta_hydrator_sha256"])
        delta_result=delta_hydrator.hydrate(controls/"accepted_delta11_manifest.json",
            controls/"accepted299_registry.json",controls/"accepted310_registry.json",
            host/"accepted_inputs",host/"delta11-hydration-receipt.json")
        assert delta_result["accepted_pairs"]==310 and delta_result["added_pairs"]==11
        assert delta_result["members"]==620 and len(delta_result["member_bindings"])==620
        assert delta_result["raw_member_bytes"]==179972811
        assert delta_result["proof_invocations"]==delta_result["accepted_proof_rebuilds"]==0
        assert sha(controls/"accepted312_registry.json")=="f1b6c7050a6fa05065826fa33c1fc193fb448b5fe2a5966ac86102204deadf47"
        delta2_hydrator=import_pinned("accepted_delta2_data_hydrator",controls/"hydrate_delta2.py",
                                      pins["second_delta_hydrator_sha256"])
        delta2_result=delta2_hydrator.hydrate(controls/"accepted_delta2_manifest.json",
            controls/"accepted310_registry.json",controls/"accepted312_registry.json",
            host/"accepted_inputs",host/"delta2-hydration-receipt.json")
        assert delta2_result["accepted_pairs"]==312 and delta2_result["added_pairs"]==2
        assert delta2_result["members"]==624 and len(delta2_result["member_bindings"])==624
        assert delta2_result["raw_member_bytes"]==182685678
        assert delta2_result["proof_invocations"]==delta2_result["accepted_proof_rebuilds"]==0
        delta4_hydrator=import_pinned("accepted_delta4_312_316_data_hydrator",controls/"hydrate_delta4_312_316.py",
                                      pins["third_delta_hydrator_sha256"])
        delta4_result=delta4_hydrator.hydrate(controls/"accepted_delta4_312_316_manifest.json",
            controls/"accepted312_registry.json",controls/"accepted316_registry.json",
            host/"accepted_inputs",host/"delta4_312_316-hydration-receipt.json")
        assert delta4_result["accepted_pairs"]==316 and delta4_result["added_pairs"]==4
        assert delta4_result["members"]==632 and len(delta4_result["member_bindings"])==632
        assert delta4_result["raw_member_bytes"]==185770666
        assert delta4_result["proof_invocations"]==delta4_result["accepted_proof_rebuilds"]==0
        delta2_316_318_hydrator=import_pinned("accepted_delta2_316_318_data_hydrator",
            controls/"hydrate_delta2_316_318.py",pins["fourth_delta_hydrator_sha256"])
        delta2_316_318_result=delta2_316_318_hydrator.hydrate(
            controls/"accepted_delta2_316_318_manifest.json",
            controls/"accepted316_registry.json",controls/"accepted318_registry.json",
            host/"accepted_inputs",host/"delta2_316_318-hydration-receipt.json")
        assert delta2_316_318_result["accepted_pairs"]==318 and delta2_316_318_result["added_pairs"]==2
        assert delta2_316_318_result["members"]==636 and len(delta2_316_318_result["member_bindings"])==636
        assert delta2_316_318_result["raw_member_bytes"]==188112450
        assert delta2_316_318_result["proof_invocations"]==delta2_316_318_result["accepted_proof_rebuilds"]==0
        assert sha(controls/"accepted322_registry.json")=="16e27e8c3aeb58249a76dc497eaf77dd5f468e3713a596c5eb739b022d5453ea"
        delta4_318_322_hydrator=import_pinned("accepted_delta4_318_322_data_hydrator",
            controls/"hydrate_delta4_318_322.py",pins["fifth_delta_hydrator_sha256"])
        delta4_318_322_result=delta4_318_322_hydrator.hydrate(
            controls/"accepted_delta4_318_322_manifest.json",
            controls/"accepted318_registry.json",controls/"accepted322_registry.json",
            host/"accepted_inputs",host/"delta4_318_322-hydration-receipt.json")
        assert delta4_318_322_result["accepted_pairs"]==322 and delta4_318_322_result["added_pairs"]==4
        assert delta4_318_322_result["members"]==644 and len(delta4_318_322_result["member_bindings"])==644
        assert delta4_318_322_result["raw_member_bytes"]==194115707
        assert delta4_318_322_result["proof_invocations"]==delta4_318_322_result["accepted_proof_rebuilds"]==0
        assert sha(controls/"accepted327_registry.json")=="ac04f5b1ba01902eb7bc1a4aeae58df2c8c1a078f306c0a9963163590588a61b"
        delta5_322_327_hydrator=import_pinned("accepted_delta5_322_327_data_hydrator",
            controls/"hydrate_delta5_322_327.py",pins["sixth_delta_hydrator_sha256"])
        delta5_322_327_result=delta5_322_327_hydrator.hydrate(
            controls/"accepted_delta5_322_327_manifest.json",
            controls/"accepted322_registry.json",controls/"accepted327_registry.json",
            host/"accepted_inputs",host/"delta5_322_327-hydration-receipt.json")
        assert delta5_322_327_result["accepted_pairs"]==327 and delta5_322_327_result["added_pairs"]==5
        assert delta5_322_327_result["members"]==654 and len(delta5_322_327_result["member_bindings"])==654
        assert delta5_322_327_result["raw_member_bytes"]==199603109
        assert delta5_322_327_result["base_raw_member_bytes"]==194115707
        assert delta5_322_327_result["added_raw_member_bytes"]==5487402
        assert delta5_322_327_result["proof_invocations"]==delta5_322_327_result["accepted_proof_rebuilds"]==0
        assert sha(controls/"accepted331_registry.json")=="4a07d23bb2da5725e812d29f6bf1c04e2f7dd8a1241c8ad322cd22010345cdaf"
        delta4_327_331_hydrator=import_pinned("accepted_delta4_327_331_data_hydrator",
            controls/"hydrate_delta4_327_331.py",pins["seventh_delta_hydrator_sha256"])
        delta4_327_331_result=delta4_327_331_hydrator.hydrate(
            controls/"accepted_delta4_327_331_manifest.json",
            controls/"accepted327_registry.json",controls/"accepted331_registry.json",
            host/"accepted_inputs",host/"delta4_327_331-hydration-receipt.json")
        assert delta4_327_331_result["accepted_pairs"]==331 and delta4_327_331_result["added_pairs"]==4
        assert delta4_327_331_result["members"]==662 and len(delta4_327_331_result["member_bindings"])==662
        assert delta4_327_331_result["raw_member_bytes"]==205087727
        assert delta4_327_331_result["base_raw_member_bytes"]==199603109
        assert delta4_327_331_result["added_raw_member_bytes"]==5484618
        assert delta4_327_331_result["proof_invocations"]==delta4_327_331_result["accepted_proof_rebuilds"]==0
        assert sha(controls/"accepted334_registry.json")=="0a2c320af8694b2b48c63ff6b84f54f0e373ee23e4e8d4d9aea39b77b1c7fda1"
        delta3_331_334_hydrator=import_pinned("accepted_delta3_331_334_data_hydrator",
            controls/"hydrate_delta3_331_334.py",pins["eighth_delta_hydrator_sha256"])
        delta3_331_334_result=delta3_331_334_hydrator.hydrate(
            controls/"accepted_delta3_331_334_manifest.json",
            controls/"accepted331_registry.json",controls/"accepted334_registry.json",
            host/"accepted_inputs",host/"delta3_331_334-hydration-receipt.json")
        assert delta3_331_334_result["accepted_pairs"]==334 and delta3_331_334_result["added_pairs"]==3
        assert delta3_331_334_result["members"]==668 and len(delta3_331_334_result["member_bindings"])==668
        assert delta3_331_334_result["raw_member_bytes"]==213341135
        assert delta3_331_334_result["base_raw_member_bytes"]==205087727
        assert delta3_331_334_result["added_raw_member_bytes"]==8253408
        assert delta3_331_334_result["manifest_sha256"]==sha(controls/"accepted_delta3_331_334_manifest.json")
        assert delta3_331_334_result["old_registry_sha256"]=="4a07d23bb2da5725e812d29f6bf1c04e2f7dd8a1241c8ad322cd22010345cdaf"
        assert delta3_331_334_result["new_registry_sha256"]=="0a2c320af8694b2b48c63ff6b84f54f0e373ee23e4e8d4d9aea39b77b1c7fda1"
        assert delta3_331_334_result["proof_invocations"]==delta3_331_334_result["accepted_proof_rebuilds"]==0
        assert sha(controls/"accepted335_registry.json")=="3dd0f92c3e7e5ff72c85c0d003066b602f9163a76c552af46ce13f7f66feb046"
        delta1_334_335_hydrator=import_pinned("accepted_delta1_334_335_data_hydrator",
            controls/"hydrate_delta1_334_335.py",pins["ninth_delta_hydrator_sha256"])
        delta1_334_335_result=delta1_334_335_hydrator.hydrate(
            controls/"accepted_delta1_334_335_manifest.json",
            controls/"accepted334_registry.json",controls/"accepted335_registry.json",
            host/"accepted_inputs",host/"delta1_334_335-hydration-receipt.json")
        assert delta1_334_335_result["accepted_pairs"]==335 and delta1_334_335_result["added_pairs"]==1
        assert delta1_334_335_result["members"]==670 and len(delta1_334_335_result["member_bindings"])==670
        assert delta1_334_335_result["raw_member_bytes"]==213937357
        assert delta1_334_335_result["base_raw_member_bytes"]==213341135
        assert delta1_334_335_result["added_raw_member_bytes"]==596222
        assert delta1_334_335_result["manifest_sha256"]==sha(controls/"accepted_delta1_334_335_manifest.json")
        assert delta1_334_335_result["old_registry_sha256"]=="0a2c320af8694b2b48c63ff6b84f54f0e373ee23e4e8d4d9aea39b77b1c7fda1"
        assert delta1_334_335_result["new_registry_sha256"]=="3dd0f92c3e7e5ff72c85c0d003066b602f9163a76c552af46ce13f7f66feb046"
        assert delta1_334_335_result["proof_invocations"]==delta1_334_335_result["accepted_proof_rebuilds"]==0
        assert sha(controls/"accepted339_registry.json")=="687b402d61e238748bae55beae84e7c127967494714972cf5b30f64642d0c6f5"
        delta4_335_339_hydrator=import_pinned("accepted_delta4_335_339_data_hydrator",
            controls/"hydrate_delta4_335_339.py",pins["tenth_delta_hydrator_sha256"])
        delta4_335_339_result=delta4_335_339_hydrator.hydrate(
            controls/"accepted_delta4_335_339_manifest.json",
            controls/"accepted335_registry.json",controls/"accepted339_registry.json",
            host/"accepted_inputs",host/"delta4_335_339-hydration-receipt.json")
        assert delta4_335_339_result["accepted_pairs"]==339 and delta4_335_339_result["added_pairs"]==4
        assert delta4_335_339_result["members"]==678 and len(delta4_335_339_result["member_bindings"])==678
        assert delta4_335_339_result["raw_member_bytes"]==222236331
        assert delta4_335_339_result["base_raw_member_bytes"]==213937357
        assert delta4_335_339_result["added_raw_member_bytes"]==8298974
        assert delta4_335_339_result["manifest_sha256"]==sha(controls/"accepted_delta4_335_339_manifest.json")
        assert delta4_335_339_result["old_registry_sha256"]=="3dd0f92c3e7e5ff72c85c0d003066b602f9163a76c552af46ce13f7f66feb046"
        assert delta4_335_339_result["new_registry_sha256"]=="687b402d61e238748bae55beae84e7c127967494714972cf5b30f64642d0c6f5"
        assert delta4_335_339_result["proof_invocations"]==delta4_335_339_result["accepted_proof_rebuilds"]==0
        assert sha(controls/"accepted343_registry.json")=="99079d286f8fc98123dbd590d7637e86658b5686675caf39845bd552c5da0e48"
        delta4_339_343_hydrator=import_pinned("accepted_delta4_339_343_data_hydrator",
            controls/"hydrate_delta4_339_343.py",pins["eleventh_delta_hydrator_sha256"])
        delta4_339_343_result=delta4_339_343_hydrator.hydrate(
            controls/"accepted_delta4_339_343_manifest.json",
            controls/"accepted339_registry.json",controls/"accepted343_registry.json",
            host/"accepted_inputs",host/"delta4_339_343-hydration-receipt.json")
        assert delta4_339_343_result["accepted_pairs"]==343 and delta4_339_343_result["added_pairs"]==4
        assert delta4_339_343_result["members"]==686 and len(delta4_339_343_result["member_bindings"])==686
        assert delta4_339_343_result["raw_member_bytes"]==230131008
        assert delta4_339_343_result["base_raw_member_bytes"]==222236331
        assert delta4_339_343_result["added_raw_member_bytes"]==7894677
        assert delta4_339_343_result["manifest_sha256"]==sha(controls/"accepted_delta4_339_343_manifest.json")
        assert delta4_339_343_result["old_registry_sha256"]=="687b402d61e238748bae55beae84e7c127967494714972cf5b30f64642d0c6f5"
        assert delta4_339_343_result["new_registry_sha256"]=="99079d286f8fc98123dbd590d7637e86658b5686675caf39845bd552c5da0e48"
        assert delta4_339_343_result["proof_invocations"]==delta4_339_343_result["accepted_proof_rebuilds"]==0
        assert sha(controls/"accepted345_registry.json")=="76dc73a63b8f4c3cd4924648f7307c62ebc4048899a59b5db26f95df314eaea9"
        delta2_343_345_hydrator=import_pinned("accepted_delta2_343_345_data_hydrator",
            controls/"hydrate_delta2_343_345.py",pins["twelfth_delta_hydrator_sha256"])
        delta2_343_345_result=delta2_343_345_hydrator.hydrate(
            controls/"accepted_delta2_343_345_manifest.json",
            controls/"accepted343_registry.json",controls/"accepted345_registry.json",
            host/"accepted_inputs",host/"delta2_343_345-hydration-receipt.json")
        assert delta2_343_345_result["accepted_pairs"]==345 and delta2_343_345_result["added_pairs"]==2
        assert delta2_343_345_result["members"]==690 and len(delta2_343_345_result["member_bindings"])==690
        assert delta2_343_345_result["raw_member_bytes"]==231498533
        assert delta2_343_345_result["base_raw_member_bytes"]==230131008
        assert delta2_343_345_result["added_raw_member_bytes"]==1367525
        assert delta2_343_345_result["manifest_sha256"]==sha(controls/"accepted_delta2_343_345_manifest.json")
        assert delta2_343_345_result["old_registry_sha256"]=="99079d286f8fc98123dbd590d7637e86658b5686675caf39845bd552c5da0e48"
        assert delta2_343_345_result["new_registry_sha256"]=="76dc73a63b8f4c3cd4924648f7307c62ebc4048899a59b5db26f95df314eaea9"
        assert delta2_343_345_result["proof_invocations"]==delta2_343_345_result["accepted_proof_rebuilds"]==0
        assert sha(controls/"accepted357_registry.json")=="ac91c0555aafb6ef0924de4d15316685f3d83de02a140c39871d30faf91e82b9"
        delta12_345_357_hydrator=import_pinned("accepted_delta12_345_357_data_hydrator",
            controls/"hydrate_delta12_345_357.py",pins["thirteenth_delta_hydrator_sha256"])
        delta12_345_357_result=delta12_345_357_hydrator.hydrate(
            controls/"accepted_delta12_345_357_manifest.json",
            controls/"accepted345_registry.json",controls/"accepted357_registry.json",
            host/"accepted_inputs",host/"delta12_345_357-hydration-receipt.json")
        assert delta12_345_357_result["accepted_pairs"]==357 and delta12_345_357_result["added_pairs"]==12
        assert delta12_345_357_result["members"]==714 and len(delta12_345_357_result["member_bindings"])==714
        assert delta12_345_357_result["raw_member_bytes"]==247258796
        assert delta12_345_357_result["base_raw_member_bytes"]==231498533
        assert delta12_345_357_result["added_raw_member_bytes"]==15760263
        assert delta12_345_357_result["manifest_sha256"]==sha(controls/"accepted_delta12_345_357_manifest.json")
        assert delta12_345_357_result["old_registry_sha256"]=="76dc73a63b8f4c3cd4924648f7307c62ebc4048899a59b5db26f95df314eaea9"
        assert delta12_345_357_result["new_registry_sha256"]=="ac91c0555aafb6ef0924de4d15316685f3d83de02a140c39871d30faf91e82b9"
        assert delta12_345_357_result["proof_invocations"]==delta12_345_357_result["accepted_proof_rebuilds"]==0
        assert sha(controls/"accepted360_registry.json")=="34ed56cfe1812ee33bdd42a575b730ad085295a724db571bc5806d6888197d58"
        delta3_357_360_hydrator=import_pinned("accepted_delta3_357_360_data_hydrator",
            controls/"hydrate_delta3_357_360.py",pins["fourteenth_delta_hydrator_sha256"])
        delta3_357_360_result=delta3_357_360_hydrator.hydrate(
            controls/"accepted_delta3_357_360_manifest.json",
            controls/"accepted357_registry.json",controls/"accepted360_registry.json",
            host/"accepted_inputs",host/"delta3_357_360-hydration-receipt.json")
        assert delta3_357_360_result["accepted_pairs"]==360 and delta3_357_360_result["added_pairs"]==3
        assert delta3_357_360_result["members"]==720 and len(delta3_357_360_result["member_bindings"])==720
        assert delta3_357_360_result["raw_member_bytes"]==249570148
        assert delta3_357_360_result["base_raw_member_bytes"]==247258796
        assert delta3_357_360_result["added_raw_member_bytes"]==2311352
        assert delta3_357_360_result["manifest_sha256"]==sha(controls/"accepted_delta3_357_360_manifest.json")
        assert delta3_357_360_result["old_registry_sha256"]=="ac91c0555aafb6ef0924de4d15316685f3d83de02a140c39871d30faf91e82b9"
        assert delta3_357_360_result["new_registry_sha256"]=="34ed56cfe1812ee33bdd42a575b730ad085295a724db571bc5806d6888197d58"
        assert delta3_357_360_result["proof_invocations"]==delta3_357_360_result["accepted_proof_rebuilds"]==0
        assert sha(controls/"accepted361_registry.json")=="269f7538110215c80094f0a7e0f0e92b9d20d1e8c66b80d0e2c18c37cc7ddb70"
        delta1_360_361_hydrator=import_pinned("accepted_delta1_360_361_data_hydrator",
            controls/"hydrate_delta1_360_361.py",pins["fifteenth_delta_hydrator_sha256"])
        delta1_360_361_result=delta1_360_361_hydrator.hydrate(
            controls/"accepted_delta1_360_361_manifest.json",
            controls/"accepted360_registry.json",controls/"accepted361_registry.json",
            host/"accepted_inputs",host/"delta1_360_361-hydration-receipt.json")
        assert delta1_360_361_result["accepted_pairs"]==361 and delta1_360_361_result["added_pairs"]==1
        assert delta1_360_361_result["members"]==722 and len(delta1_360_361_result["member_bindings"])==722
        assert delta1_360_361_result["raw_member_bytes"]==250835372
        assert delta1_360_361_result["base_raw_member_bytes"]==249570148
        assert delta1_360_361_result["added_raw_member_bytes"]==1265224
        assert delta1_360_361_result["manifest_sha256"]==sha(controls/"accepted_delta1_360_361_manifest.json")
        assert delta1_360_361_result["old_registry_sha256"]=="34ed56cfe1812ee33bdd42a575b730ad085295a724db571bc5806d6888197d58"
        assert delta1_360_361_result["new_registry_sha256"]=="269f7538110215c80094f0a7e0f0e92b9d20d1e8c66b80d0e2c18c37cc7ddb70"
        assert delta1_360_361_result["proof_invocations"]==delta1_360_361_result["accepted_proof_rebuilds"]==0
        assert sha(controls/"accepted364_registry.json")=="2ff438aebec5601dbe67a609cff18fa17208cea236a6227faba91eee24e75033"
        delta3_361_364_hydrator=import_pinned("accepted_delta3_361_364_data_hydrator",
            controls/"hydrate_delta3_361_364.py",pins["sixteenth_delta_hydrator_sha256"])
        delta3_361_364_result=delta3_361_364_hydrator.hydrate(
            controls/"accepted_delta3_361_364_manifest.json",
            controls/"accepted361_registry.json",controls/"accepted364_registry.json",
            host/"accepted_inputs",host/"delta3_361_364-hydration-receipt.json")
        assert delta3_361_364_result["accepted_pairs"]==364 and delta3_361_364_result["added_pairs"]==3
        assert delta3_361_364_result["members"]==728 and len(delta3_361_364_result["member_bindings"])==728
        assert delta3_361_364_result["raw_member_bytes"]==252892234
        assert delta3_361_364_result["base_raw_member_bytes"]==250835372
        assert delta3_361_364_result["added_raw_member_bytes"]==2056862
        assert delta3_361_364_result["manifest_sha256"]==sha(controls/"accepted_delta3_361_364_manifest.json")
        assert delta3_361_364_result["old_registry_sha256"]=="269f7538110215c80094f0a7e0f0e92b9d20d1e8c66b80d0e2c18c37cc7ddb70"
        assert delta3_361_364_result["new_registry_sha256"]=="2ff438aebec5601dbe67a609cff18fa17208cea236a6227faba91eee24e75033"
        assert delta3_361_364_result["proof_invocations"]==delta3_361_364_result["accepted_proof_rebuilds"]==0
        assert sha(controls/"accepted369_registry.json")=="0d683e0d0f7d25f30d304e3a65dca8c06cfac9ba67ebe8c2569c0429c2eaf4df"
        delta5_364_369_hydrator=import_pinned("accepted_delta5_364_369_data_hydrator",
            controls/"hydrate_delta5_364_369.py",pins["seventeenth_delta_hydrator_sha256"])
        delta5_364_369_result=delta5_364_369_hydrator.hydrate(
            controls/"accepted_delta5_364_369_manifest.json",
            controls/"accepted364_registry.json",controls/"accepted369_registry.json",
            host/"accepted_inputs",host/"delta5_364_369-hydration-receipt.json")
        assert delta5_364_369_result["accepted_pairs"]==369 and delta5_364_369_result["added_pairs"]==5
        assert delta5_364_369_result["members"]==738 and len(delta5_364_369_result["member_bindings"])==738
        assert delta5_364_369_result["raw_member_bytes"]==257212397
        assert delta5_364_369_result["base_raw_member_bytes"]==252892234
        assert delta5_364_369_result["added_raw_member_bytes"]==4320163
        assert delta5_364_369_result["manifest_sha256"]==sha(controls/"accepted_delta5_364_369_manifest.json")
        assert delta5_364_369_result["old_registry_sha256"]=="2ff438aebec5601dbe67a609cff18fa17208cea236a6227faba91eee24e75033"
        assert delta5_364_369_result["new_registry_sha256"]=="0d683e0d0f7d25f30d304e3a65dca8c06cfac9ba67ebe8c2569c0429c2eaf4df"
        assert delta5_364_369_result["proof_invocations"]==delta5_364_369_result["accepted_proof_rebuilds"]==0
        delta3_369_372_hydrator=import_pinned("accepted_delta3_369_372_data_hydrator",
            controls/"hydrate_delta3_369_372.py",pins["eighteenth_delta_hydrator_sha256"])
        delta3_369_372_result=delta3_369_372_hydrator.hydrate(
            controls/"accepted_delta3_369_372_manifest.json",
            controls/"accepted369_registry.json",controls/"accepted372_registry.json",
            host/"accepted_inputs",host/"delta3_369_372-hydration-receipt.json")
        assert delta3_369_372_result["accepted_pairs"]==372 and delta3_369_372_result["added_pairs"]==3
        assert delta3_369_372_result["members"]==744 and len(delta3_369_372_result["member_bindings"])==744
        assert delta3_369_372_result["raw_member_bytes"]==261640078
        assert delta3_369_372_result["base_raw_member_bytes"]==257212397
        assert delta3_369_372_result["added_raw_member_bytes"]==4427681
        assert delta3_369_372_result["manifest_sha256"]==sha(controls/"accepted_delta3_369_372_manifest.json")
        assert delta3_369_372_result["old_registry_sha256"]=="0d683e0d0f7d25f30d304e3a65dca8c06cfac9ba67ebe8c2569c0429c2eaf4df"
        assert delta3_369_372_result["new_registry_sha256"]=="ac85e45e4d685675edf2c47642eab8d10f056fb50d83a2922c5c9e1b08fd53ec"
        assert delta3_369_372_result["proof_invocations"]==delta3_369_372_result["accepted_proof_rebuilds"]==0
        delta1_372_373_hydrator=import_pinned("accepted_delta1_372_373_data_hydrator",
            controls/"hydrate_delta1_372_373.py",pins["nineteenth_delta_hydrator_sha256"])
        delta1_372_373_result=delta1_372_373_hydrator.hydrate(
            controls/"accepted_delta1_372_373_manifest.json",
            controls/"accepted372_registry.json",controls/"ACCEPTED_PAIR_REGISTRY.json",
            host/"accepted_inputs",host/"delta1_372_373-hydration-receipt.json")
        assert delta1_372_373_result["accepted_pairs"]==373 and delta1_372_373_result["added_pairs"]==1
        assert delta1_372_373_result["members"]==746 and len(delta1_372_373_result["member_bindings"])==746
        assert delta1_372_373_result["raw_member_bytes"]==262850592
        assert delta1_372_373_result["base_raw_member_bytes"]==261640078
        assert delta1_372_373_result["added_raw_member_bytes"]==1210514
        assert delta1_372_373_result["manifest_sha256"]==sha(controls/"accepted_delta1_372_373_manifest.json")
        assert delta1_372_373_result["old_registry_sha256"]=="ac85e45e4d685675edf2c47642eab8d10f056fb50d83a2922c5c9e1b08fd53ec"
        assert delta1_372_373_result["new_registry_sha256"]==REGISTRY
        assert delta1_372_373_result["proof_invocations"]==delta1_372_373_result["accepted_proof_rebuilds"]==0
        record.update(status="accepted_inputs_restored",
                      hydration_receipt_sha256=sha(host/"hydration-receipt.json"),
                      delta11_hydration_receipt_sha256=sha(host/"delta11-hydration-receipt.json"),
                      delta2_hydration_receipt_sha256=sha(host/"delta2-hydration-receipt.json"),
                      delta4_312_316_hydration_receipt_sha256=sha(host/"delta4_312_316-hydration-receipt.json"),
                      delta2_316_318_hydration_receipt_sha256=sha(host/"delta2_316_318-hydration-receipt.json"),
                      delta4_318_322_hydration_receipt_sha256=sha(host/"delta4_318_322-hydration-receipt.json"),
                      delta5_322_327_hydration_receipt_sha256=sha(host/"delta5_322_327-hydration-receipt.json"),
                      delta5_322_327_manifest_sha256=sha(controls/"accepted_delta5_322_327_manifest.json"),
                      delta4_327_331_hydration_receipt_sha256=sha(host/"delta4_327_331-hydration-receipt.json"),
                      delta4_327_331_manifest_sha256=sha(controls/"accepted_delta4_327_331_manifest.json"),
                      delta3_331_334_hydration_receipt_sha256=sha(host/"delta3_331_334-hydration-receipt.json"),
                      delta3_331_334_manifest_sha256=sha(controls/"accepted_delta3_331_334_manifest.json"),
                      delta3_331_334_bundle_sha256=delta3_331_334_result["bundle_sha256"],
                      delta1_334_335_hydration_receipt_sha256=sha(host/"delta1_334_335-hydration-receipt.json"),
                      delta1_334_335_manifest_sha256=sha(controls/"accepted_delta1_334_335_manifest.json"),
                      delta1_334_335_bundle_sha256=delta1_334_335_result["bundle_sha256"],
                      delta4_335_339_hydration_receipt_sha256=sha(host/"delta4_335_339-hydration-receipt.json"),
                      delta4_335_339_manifest_sha256=sha(controls/"accepted_delta4_335_339_manifest.json"),
                      delta4_335_339_bundle_sha256=delta4_335_339_result["bundle_sha256"],
                      delta4_339_343_hydration_receipt_sha256=sha(host/"delta4_339_343-hydration-receipt.json"),
                      delta4_339_343_manifest_sha256=sha(controls/"accepted_delta4_339_343_manifest.json"),
                      delta4_339_343_bundle_sha256=delta4_339_343_result["bundle_sha256"],
                      delta2_343_345_hydration_receipt_sha256=sha(host/"delta2_343_345-hydration-receipt.json"),
                      delta2_343_345_manifest_sha256=sha(controls/"accepted_delta2_343_345_manifest.json"),
                      delta2_343_345_bundle_sha256=delta2_343_345_result["bundle_sha256"],
                      delta12_345_357_hydration_receipt_sha256=sha(host/"delta12_345_357-hydration-receipt.json"),
                      delta12_345_357_manifest_sha256=sha(controls/"accepted_delta12_345_357_manifest.json"),
                      delta12_345_357_bundle_sha256=delta12_345_357_result["bundle_sha256"],
                      delta3_357_360_hydration_receipt_sha256=sha(host/"delta3_357_360-hydration-receipt.json"),
                      delta3_357_360_manifest_sha256=sha(controls/"accepted_delta3_357_360_manifest.json"),
                      delta3_357_360_bundle_sha256=delta3_357_360_result["bundle_sha256"],
                      delta1_360_361_hydration_receipt_sha256=sha(host/"delta1_360_361-hydration-receipt.json"),
                      delta1_360_361_manifest_sha256=sha(controls/"accepted_delta1_360_361_manifest.json"),
                      delta1_360_361_bundle_sha256=delta1_360_361_result["bundle_sha256"],
                      delta3_361_364_hydration_receipt_sha256=sha(host/"delta3_361_364-hydration-receipt.json"),
                      delta3_361_364_manifest_sha256=sha(controls/"accepted_delta3_361_364_manifest.json"),
                      delta3_361_364_bundle_sha256=delta3_361_364_result["bundle_sha256"],
                      delta5_364_369_hydration_receipt_sha256=sha(host/"delta5_364_369-hydration-receipt.json"),
                      delta5_364_369_manifest_sha256=sha(controls/"accepted_delta5_364_369_manifest.json"),
                      delta5_364_369_bundle_sha256=delta5_364_369_result["bundle_sha256"],
                      delta3_369_372_hydration_receipt_sha256=sha(host/"delta3_369_372-hydration-receipt.json"),
                      delta3_369_372_manifest_sha256=sha(controls/"accepted_delta3_369_372_manifest.json"),
                      delta3_369_372_bundle_sha256=delta3_369_372_result["bundle_sha256"],
                      delta1_372_373_hydration_receipt_sha256=sha(host/"delta1_372_373-hydration-receipt.json"),
                      delta1_372_373_manifest_sha256=sha(controls/"accepted_delta1_372_373_manifest.json"),
                      delta1_372_373_bundle_sha256=delta1_372_373_result["bundle_sha256"],
                      accepted_bundle_sha256=result["bundle_sha256"],
                      delta2_bundle_sha256=delta2_result["bundle_sha256"],
                      delta4_312_316_bundle_sha256=delta4_result["bundle_sha256"],
                      delta2_316_318_bundle_sha256=delta2_316_318_result["bundle_sha256"],
                      delta4_318_322_bundle_sha256=delta4_318_322_result["bundle_sha256"],
                      base_accepted_pairs=299,separate_added_pairs=74,restored_accepted_pairs=373,
                      original_recovery01_reinvoked=False,
                      original_continuation03_reinvoked=False,
                      original_continuation10_reinvoked=False,
                      original_continuation11_reinvoked=False)
        atomic(receipt,record)
        utility=import_pinned("continuation28_fix01_unchanged_strict_utility",controls/"utility.py",US)
        cpu=min(os.sched_getaffinity(0));os.sched_setaffinity(0,{cpu})
        env=dict(os.environ,LEAN_NUM_THREADS="1")
        compiler=Path(query(["elan","which","lean"],repo/"lean"));assert sha(compiler)==CS
        checker_root=repo/"lean/.lake/lean4checker"
        if not (checker_root/".git").exists():
            assert not checker_root.exists()
            checker_root.parent.mkdir(parents=True,exist_ok=True)
            action=utility.run("fetch-official-checker",
                ["git","clone","--depth","1","--branch","v4.19.0",
                 "https://github.com/leanprover/lean4checker",str(checker_root)],host,env,repo)
            record["actions"].append(action);atomic(receipt,record)
            assert action["status"]=="passed"
        assert query(["git","rev-parse","HEAD"],checker_root)==KC
        assert query(["git","remote","get-url","origin"],checker_root).removesuffix(".git")==(
            "https://github.com/leanprover/lean4checker")
        subprocess.run(["git","diff","--exit-code","HEAD","--"],cwd=checker_root,check=True)
        checker=checker_root/".lake/build/bin/lean4checker"
        if not checker.exists():
            action=utility.run("build-official-checker-only",
                               ["lake","build","lean4checker"],host,env,checker_root)
            record["actions"].append(action);atomic(receipt,record)
            assert action["status"]=="passed"
        assert sha(checker)==KS
        runtime=host/"runtime";runtime.mkdir()
        (runtime/"lean-4.19.0-linux").symlink_to(compiler.parent.parent,target_is_directory=True)
        (runtime/"lean4checker").symlink_to(checker_root,target_is_directory=True)
        assert sha(host/safe(plan["compiler_path"]))==CS
        assert sha(host/safe(plan["checker_path"]))==KS
        gate_output=host/safe(plan["output_path"])
        assert gate_output.parent==host/"outputs" and not gate_output.exists()
        assert shutil.disk_usage(host).free>=4*262850592+64*1024**2
        env.update(PINS_SHA256=pins["plans"][group]["sha256"],LEAN_NUM_THREADS="1")
        intent=host/("gate-invocation-intent-"+group+".json")
        with intent.open("x") as f:
            json.dump({"group":group,"controller_sha256":CONTROLLER,
                       "plan_sha256":env["PINS_SHA256"],"output_path":str(gate_output),
                       "source_commit":os.environ["GITHUB_SHA"],"fresh_invocation":True},f,indent=2)
            f.write("\n")
        command=[sys.executable,str(controls/"strict_registry_gate.py"),group]
        record.update(status="fresh_group_running",gate_invoked=True,
                      invocation_count=1,source_plan_sha256=env["PINS_SHA256"],
                      controller_sha256=CONTROLLER,compiler_sha256=CS,checker_sha256=KS,
                      checker_commit=KC,command=command,output_path=str(gate_output),
                      cpu_affinity=list(os.sched_getaffinity(0)))
        atomic(receipt,record)
        start=time.monotonic();log_path=host/("driver-"+group+".log")
        with log_path.open("x") as log:
            process=subprocess.run(command,cwd=repo,env=env,stdout=log,stderr=subprocess.STDOUT)
        driver={"schema":"p196.hosted-registry-continuation28-fix01.original-process-result.v1",
                "group":group,"returncode":process.returncode,
                "wall_seconds":time.monotonic()-start,"command":command,
                "source_commit":os.environ["GITHUB_SHA"],"controller_sha256":CONTROLLER,
                "source_plan_sha256":env["PINS_SHA256"],"log_sha256":sha(log_path),
                "gate_invocation_count":1,"old_native_attempt_reinvoked":False}
        master=gate_output/"strict-object-verification.json"
        if master.is_file():driver["original_master_sha256"]=sha(master)
        atomic(host/("driver-result-"+group+".json"),driver)
        record.update(status="fresh_group_process_collected",returncode=process.returncode,
                      driver_result_sha256=sha(host/("driver-result-"+group+".json")))
        atomic(receipt,record)
        assert process.returncode==0,"The fresh group did not pass; preserve its original evidence."
        assert master.is_file() and json.loads(master.read_bytes())["status"]=="passed"
        assert sha(__file__)==pins["bootstrap_sha256"] and sha(pins_path)==os.environ["HOSTED_PINS_SHA256"]
        assert sha(controls/"strict_registry_gate.py")==CONTROLLER and sha(controls/"utility.py")==US
        record.update(status="fresh_group_passed_no_root_acceptance",root_acceptance_claimed=False)
    except BaseException as error:
        record.update(status="failed",error=repr(error),traceback=traceback.format_exc())
        raise
    finally:atomic(receipt,record)

if __name__=="__main__":
    main()
