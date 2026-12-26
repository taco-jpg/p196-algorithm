"""Data-only addition of one original C27 Root-admitted pair above exact372."""
import base64, hashlib, json, os, re, stat, urllib.request, zlib
from pathlib import Path, PurePosixPath

REPOSITORY="taco-jpg/p196-algorithm"
CHECKPOINT_REGISTRY_BLOB="e3d6bcd238cb417b5b304589345004786ff14894"
MANIFEST_SHA="f6802bb2f983085f86d48d6afb9a35d99104f38d45def3f9984b415e15213dca"
ACCEPTED299_TRANSPORT_PINS={"baseline":{"blob":"33a9a609e0a707d7508f2505ffc7d74285e14ed3","sha256":"35d4686ac52983eee24115533f23ce8018ca31bd969fb51ae509003f7ab931cb","bytes":6611},"successor":{"blob":"e76b9a751db9e03c9b3827826b6d12f2fe62c556","sha256":"5e1fc6960d5813914fc7dab029eb752b75a07a6aab4effddd3d6ece2722ba37b","bytes":14389}}
OLD_REGISTRY_SHA="ac85e45e4d685675edf2c47642eab8d10f056fb50d83a2922c5c9e1b08fd53ec"
NEW_REGISTRY_SHA="723e407239881025b31aa49ea81a168fe691e8c36cab07179d86acccd5b5ccb6"
BUNDLE_SHA="bf39e1e7b5efa239d49cbdff8f8c466cdae1846e996f790e88ef10ede7950645"
BUNDLE_BYTES=545036
BASE_RAW_BYTES=261640078
ADDED_RAW_BYTES=1210514
TOTAL_RAW_BYTES=262850592
EVIDENCE_RAW_BYTES=1210514
ROOT_ADMISSION_PINS=[{"id":"c27_phase21","pin":{"blob":"97825b72f74ffc86d475fcec93efb32d84f06eef","sha256":"1d3cd5af4bc87510bcfee0f164a61431347cb6ddaffafac41d8f26d1edb7ab60","bytes":7644}}]
BASE_LAYER_PINS={"manifest":{"blob":"c07290759e8a881121461224db2dc8f7f12e0ca3","sha256":"1b0aadeab586f3853069813c0f0892e1c3e9072d0db7cb5006ddf87e6fee0ae5","bytes":101116},"helper":{"blob":"1fb96774163a1780308518adf65ba5fce46b62f1","sha256":"76ff838e20a8117d6893d9d17f228e29127e3abfd0cc5cd730ed29e01188203b","bytes":32833},"historical_review":{"blob":"388e67fda05244af3926940bc582b67061d0aa7e","sha256":"e00bdac257eee071091f320ee4cd5d24b6f699941dbe09dcbce586c9aff4bc8a","bytes":8299},"contract_amendment":{"blob":"e9ed29c11e77d3c4c0de33eca174efbf2c94e269","sha256":"ecd186bd2b308ed9c5270e26235c75a31656c3bfc2212ff1a1b7f435b49f54f7","bytes":8229},"current_complete_review":{"blob":"a38328d843a6496d1dd832a2dfc3d9cc2fe89aed","sha256":"d2b4d16f0abe81eba269b2d2d371bf1dac38dd0bba16527a0cae3588a1872aee","bytes":7705,"mode":292}}
BASE_IMPLEMENTATION_PINS=[{"path":"hydrate_accepted299.py","location":"application_root","pin":{"blob":"e76b9a751db9e03c9b3827826b6d12f2fe62c556","sha256":"5e1fc6960d5813914fc7dab029eb752b75a07a6aab4effddd3d6ece2722ba37b","bytes":14389}},{"path":"hydrate_delta1_334_335.py","location":"control_payload","pin":{"blob":"28c8bc1e025e0d1075c943d4714fdd609f849421","sha256":"d94cbb0412a04430c1a235de7a41336f310dfc9eb0da7e21edeefcb081a54e06","bytes":22478}},{"path":"hydrate_delta11.py","location":"control_payload","pin":{"blob":"72b74bf3eb08efef0dd837109ce83491cb85f29b","sha256":"38c6e81ccf1924c10dfb38ffdce516d1ac8c1a5be7576390ce4926a07848aa1f","bytes":14607}},{"path":"hydrate_delta2_316_318.py","location":"control_payload","pin":{"blob":"42181c6501085b36dbeff0925283e3e5e2fe3a47","sha256":"ca71da760d025fd2a29c2baf05b26eb95c7583a4069921aeecf5a92196011356","bytes":37856}},{"path":"hydrate_delta2_343_345.py","location":"control_payload","pin":{"blob":"3507e67bab48221d21ad6e63407c9d7447fe3ad1","sha256":"e634307d46664d529b4e91d2e80d45554965fe32df35caf68fd76f93260f127e","bytes":25486}},{"path":"hydrate_delta2.py","location":"control_payload","pin":{"blob":"0451325886220284dc0f4259d0cb16d4660ab72e","sha256":"9e26bb740bc7dec62491f7bee0a74baf34f5db86569e120580f5318118d1fea3","bytes":21674}},{"path":"hydrate_delta3_331_334.py","location":"control_payload","pin":{"blob":"1dedc35b79eb8b5447048035a6bf4bc3e5827b84","sha256":"e70160f449028a9b0dddf1f60817cd80672ffc5bd9040666614c3c16a124dcd6","bytes":21998}},{"path":"hydrate_delta4_312_316.py","location":"control_payload","pin":{"blob":"3d913f20a80fb12b188c35f9d9fdd2a65cbc350b","sha256":"dd8a01d2473b9c925ae41535f7e34f438e9a9dfa59aa7c6cf4e6e4ef996c9f03","bytes":24284}},{"path":"hydrate_delta4_318_322.py","location":"control_payload","pin":{"blob":"8767ea30f1da60345efae77ee551fd7780212a8b","sha256":"4c31263c9628bc7b3b38abf7b3459c677dc935a14a4766ad2a51173009fdb758","bytes":32508}},{"path":"hydrate_delta4_327_331.py","location":"control_payload","pin":{"blob":"9c86151d67cf7eaab20f8cf1a740ff67d6b769a3","sha256":"e611028483ede0288ba1f1655a1b48e0bbccffc36c7dc63fc3ac8b917c37c043","bytes":21129}},{"path":"hydrate_delta4_335_339.py","location":"control_payload","pin":{"blob":"a0052c4796561dbd67bd40659cfd3bba942375f3","sha256":"ba16a2cdb7a1ae2c1c0aafdf8979119da6d6f8e1da9200745e5f749adee22c75","bytes":22862}},{"path":"hydrate_delta4_339_343.py","location":"control_payload","pin":{"blob":"595db1dec3c0f189b9a38519c0519412886c2d8f","sha256":"1e58554578ebf87d942dcb5236163f4e8549cfe87d2285e1c69776cb904f6848","bytes":24728}},{"path":"hydrate_delta5_322_327.py","location":"control_payload","pin":{"blob":"e8a6b5b7367f127a983c7b05430f06b8f455500d","sha256":"ec9f0d3228b3b8a908f1c1d76d04633d1e862880fd136cf38ab32ccc44e9edc5","bytes":20033}},{"path":"hydrate_delta12_345_357.py","location":"control_payload","pin":{"blob":"22bfc001509c9ff99c2de032ef812e5d740f1980","sha256":"eae791fa81caba7017b9cf7f078e0dad0930b3ba7d67accb20075f697d209c1b","bytes":27392}},{"path":"hydrate_delta3_357_360.py","location":"control_payload","pin":{"blob":"2d14ca062a2f7960f61e37f500c089cda04da435","sha256":"3bf6666d78769de3f99dabae1f89ed381a9e3c70c3ab63ce1609359de2710a39","bytes":26167}},{"path":"hydrate_delta1_360_361.py","location":"control_payload","pin":{"blob":"b5f188232e7ad7b157da5ce14eea3891510b86e6","sha256":"47fccefefec8161971ef91455b6b6f042ee0b66523d42f72ac8f9b065d46e85d","bytes":26524}},{"path":"hydrate_delta3_361_364.py","location":"control_payload","pin":{"blob":"fce7d802d0507ff6b857e4ea0b1a2f76b0c60bec","sha256":"0233de31fed283c7c0bc69b82a57470b3a994a0003ad8d86bba8f01950cb6d90","bytes":26902}},{"path":"hydrate_delta5_364_369.py","location":"control_payload","pin":{"blob":"cc2c85206672748d6fe701ca4f1e2a936717efc2","sha256":"95675195568e8f74c83d22b5bb66d627e131cce1dd8ea2676869dc78a2adcdba","bytes":31490}},{"path":"hydrate_delta3_369_372.py","location":"control_payload","pin":{"blob":"1fb96774163a1780308518adf65ba5fce46b62f1","sha256":"76ff838e20a8117d6893d9d17f228e29127e3abfd0cc5cd730ed29e01188203b","bytes":32833}}]
ADMISSION_ID="c27_phase21"
ADDED_MODULE="P196.NeutralNineCap.EightBulkPhaseTwentyOneFivePredecessors"

def digest(body):
    return hashlib.sha256(body).hexdigest()

def git_blob(body):
    return hashlib.sha1(b"blob "+str(len(body)).encode()+b"\0"+body).hexdigest()

def safe(name):
    p=PurePosixPath(name)
    assert name and not p.is_absolute() and ".." not in p.parts and "\\" not in name
    assert p.as_posix()==name
    return p

def read_control(path,wanted):
    path=Path(path)
    assert not path.is_symlink() and stat.S_ISREG(path.stat().st_mode)
    body=path.read_bytes()
    assert digest(body)==wanted
    return body

def fetch_blob(pin):
    assert re.fullmatch(r"[0-9a-f]{40}",pin["blob"])
    assert 0<pin["bytes"]<=2*1024**2
    url="https://api.github.com/repos/"+REPOSITORY+"/git/blobs/"+pin["blob"]
    headers={"Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28",
             "User-Agent":"p196-exact-accepted372-to-frozen373-data-hydration"}
    token=os.environ.get("GH_TOKEN")
    if token:
        headers["Authorization"]="Bearer "+token
    request=urllib.request.Request(url,headers=headers)
    limit=2*pin["bytes"]+65536
    with urllib.request.urlopen(request,timeout=60) as response:
        assert response.status==200
        wire=response.read(limit+1)
    assert len(wire)<=limit
    value=json.loads(wire)
    assert value["sha"]==pin["blob"] and value["size"]==pin["bytes"]
    assert value["encoding"]=="base64"
    body=base64.b64decode("".join(value["content"].split()),validate=True)
    assert len(body)==pin["bytes"] and digest(body)==pin["sha256"]
    assert git_blob(body)==pin["blob"]
    return body

def bounded_decode(record):
    assert record["encoding"]=="zlib-base64"
    assert 0<=record["bytes"]<=EVIDENCE_RAW_BYTES
    encoded=base64.b64decode(record["data"],validate=True)
    stream=zlib.decompressobj()
    body=stream.decompress(encoded,record["bytes"]+1)
    assert stream.eof and not stream.unconsumed_tail and not stream.unused_data
    assert len(body)==record["bytes"] and digest(body)==record["sha256"]
    return body

def registry_members(registry,count):
    assert registry["count"]==len(registry["pairs"])==count
    modules={};expected={}
    for binding in registry["pairs"]:
        name=binding["module"]
        assert re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+",name) and name not in modules
        modules[name]=binding
        for kind,prefix,extension in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+extension
            wanted=binding[kind+"_sha256"]
            assert re.fullmatch(r"[0-9a-f]{64}",wanted) and rel not in expected
            safe(rel)
            expected[rel]=(name,kind,wanted)
    return modules,expected

def inventory(root,expected):
    assert root.is_dir() and not root.is_symlink()
    assert root==root.resolve(strict=True)
    observed=set()
    for path in root.rglob("*"):
        st=path.lstat()
        assert not stat.S_ISLNK(st.st_mode)
        if stat.S_ISDIR(st.st_mode):
            continue
        assert stat.S_ISREG(st.st_mode)
        observed.add(path.relative_to(root).as_posix())
    assert observed==set(expected)
    bindings=[];identities={};total=0
    for rel,(module,kind,wanted) in sorted(expected.items()):
        path=root/safe(rel)
        st=path.lstat()
        assert stat.S_ISREG(st.st_mode) and stat.S_IMODE(st.st_mode)==0o444
        assert st.st_nlink==1
        body=path.read_bytes()
        assert len(body)==st.st_size and digest(body)==wanted
        identities[rel]=(st.st_dev,st.st_ino,st.st_size,stat.S_IMODE(st.st_mode),st.st_nlink)
        total+=len(body)
        bindings.append({"path":rel,"module":module,"kind":kind,"sha256":wanted,
                         "bytes":len(body),"mode":0o444})
    return bindings,identities,total

def control_snapshot(path,wanted):
    path=Path(path)
    before=path.lstat()
    identity=lambda s:(s.st_dev,s.st_ino,s.st_size,stat.S_IMODE(s.st_mode),
                       s.st_nlink,s.st_mtime_ns,s.st_ctime_ns)
    assert stat.S_ISREG(before.st_mode) and not path.is_symlink()
    body=read_control(path,wanted)
    after=path.lstat()
    assert identity(before)==identity(after)
    return body,identity(after)

def verify_root_admissions(admissions,manifest,old_registry,new_registry):
    assert len(admissions)==len(ROOT_ADMISSION_PINS)==1
    specs=manifest["admission_specs"]
    assert len(specs)==1
    admission,spec=admissions[0],specs[0]
    assert spec["id"]==ADMISSION_ID=="c27_phase21"
    assert spec["pin"]==ROOT_ADMISSION_PINS[0]["pin"]
    assert sorted(admission)==spec["root_admission_keys"]
    assert admission["schema"]==spec["schema"]=="p196.c27.phase21-five.original-root-admission.v1"
    assert admission["status"]==spec["status"]=="ROOT_ACCEPTED_ORIGINAL_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AXIOM_AUDIT_PAIR"
    assert set(spec["required_fields"])==set(admission)-{"pair"}
    for key,wanted in spec["required_fields"].items():
        assert admission[key]==wanted
    assert admission["root_binding_checks"]==spec["root_binding_checks"]==57
    assert admission["root_original_raw_records_decoded"]==spec["root_original_raw_records_decoded"]==20
    assert admission["independent_original_checks"]==spec["independent_original_checks"]==6080
    assert admission["all_passed"] is True
    assert admission["new_cap_pairs"]==spec["added_pairs"]==1
    assert admission["new_printed_endpoints"]==spec["added_endpoint_symbols"]==1
    assert spec["added_files"]==2 and spec["added_raw_member_bytes"]==ADDED_RAW_BYTES
    assert admission["original_source"]=="7d3b6e5a10f60454c78c88067476ecdc033b36aa"
    assert admission["original_run"]==51892979802 and admission["original_attempt"]==1
    assert admission["original_group"]=="late_predecessors"
    assert admission["original_report_commits"]==[
        "3d08037374faa86ed76a335199038e39ce4b724c",
        "4a89d3091552572eee8e815197c2441a83c2a097"]
    assert admission["original_fixed_inputs"]=={
        "pairs":372,"files":744,"raw_bytes":BASE_RAW_BYTES}
    assert spec["original_fixed_pairs"]==372 and spec["original_fixed_files"]==744
    assert admission["original_outcomes_preserved"]==manifest["original_terminal_outcomes"]=={
        "complete":1,"failed":2,"blocked":6,"completed_endpoint_count":1}
    assert admission["failed_modules"]==manifest["failed_original_modules"]
    assert admission["failed_or_blocked_results_admitted"] is False
    assert admission["old_accepted_binary_reread_or_rebuilt"] is False
    assert admission["old_original_runs_reinvoked"] is False
    assert admission["actual196_resolved"] is False
    assert new_registry["schema"]=="p196.continuation28-frozen373.registry.v1"
    assert new_registry["count"]==373
    assert new_registry["pairs"][:372]==old_registry["pairs"]
    assert new_registry["base372_records_and_order_preserved"] is True
    # The actual registry carries mode292 in both authority pins.
    assert new_registry["base_registry"]==dict(manifest["base"]["registry"],mode=0o444)
    assert new_registry["root_added_pair_admission"]==dict(spec["pin"],mode=0o444)
    assert new_registry["historical_global373_registry_reused"] is False
    assert new_registry["global_registry_update"] is False
    assert new_registry["accepted_proof_rebuilds"]==0
    assert new_registry["actual196_resolved"] is False
    assert new_registry["other_global378_modules_excluded"]==manifest["other_global378_modules_excluded"]
    old_names={item["module"] for item in old_registry["pairs"]}
    assert not old_names.intersection(new_registry["other_global378_modules_excluded"])
    pairs=manifest["pairs"]
    assert len(pairs)==1
    pair,item,record=pairs[0],admission["pair"],new_registry["pairs"][372]
    name=item["module"]
    assert name==pair["module"]==record["module"]==ADDED_MODULE
    assert new_registry["added_original_pair"]==name and name not in old_names
    assert pair["complete_root_record"]==item and pair["registry_record"]==record
    assert pair["admission_id"]==ADMISSION_ID and pair["root_admission"]==spec["pin"]
    assert pair["group"]==admission["original_group"] and pair["index"]==0
    assert pair["original_source"]==admission["original_source"]
    assert pair["original_run_id"]==admission["original_run"]
    assert pair["original_attempt"]==admission["original_attempt"]==1
    assert pair["original_fixed_pairs"]==372 and pair["original_fixed_files"]==744
    assert record["provenance"]==[spec["source_registry_provenance"]]
    assert spec["source_registry_provenance"]=="original_continuation27_late_predecessors_strict_replay_audit"
    assert pair["imports"]==[
        "P196.NeutralNineCap.EightBulkWidth","P196.N228RootSuffixObstruction.Bridge"]
    assert set(pair["imports"])<=old_names
    authority={"module":name,"admission_id":ADMISSION_ID,"root_admission":spec["pin"],
               "group":pair["group"],"original_index":0,"original_input_pairs":372}
    total=0
    for kind,prefix,extension in (("source","sources/",".lean"),("object","lib/",".olean")):
        member,prepared=item[kind],pair[kind]
        rel=prefix+name.replace(".","/")+extension
        safe(rel)
        assert sorted(member)==["blob","bytes","sha256"]
        assert prepared["path"]==rel and prepared["original_path"]=="gate/payload/"+rel
        assert prepared["original_root_member"]==member and prepared["mode"]==0o444
        assert prepared["original_git_member"]==dict(member,path="gate/payload/"+rel,mode="100644")
        assert member["sha256"]==record[kind+"_sha256"]
        assert re.fullmatch(r"[0-9a-f]{40}",member["blob"])
        assert re.fullmatch(r"[0-9a-f]{64}",member["sha256"])
        assert type(member["bytes"]) is int and 0<member["bytes"]<=ADDED_RAW_BYTES
        for field in ("blob","sha256","bytes"):
            assert prepared[field]==member[field]
            authority[kind+"_"+field]=member[field]
        total+=member["bytes"]
    assert total==item["total_member_bytes"]==ADDED_RAW_BYTES
    assert pair["original_target"]==item["receipt"]
    assert pair["original_stages"]==item["stages"]
    stages=item["stages"]
    assert len(stages)==3
    assert [stage["role"] for stage in stages]==["build","replay","endpoint_audit"]
    assert [stage["name"] for stage in stages]==[
        "strict-build-0","official-same-object-replay-0","audit-imported-endpoints-0"]
    for stage in stages:
        assert type(stage["exit_code"]) is int and stage["exit_code"]==0
        assert stage["wall_timeout"] is False
        for member in (stage["receipt"],stage["log"]):
            assert sorted(member)==["blob","bytes","sha256"]
            assert re.fullmatch(r"[0-9a-f]{40}",member["blob"])
            assert re.fullmatch(r"[0-9a-f]{64}",member["sha256"])
            assert type(member["bytes"]) is int and 0<=member["bytes"]<=ADDED_RAW_BYTES
    assert item["strict_limits"]=={
        "cpu_seconds":1200,"wall_seconds":1210,"address_space_bytes":8589934592,
        "threads":1,"min_free_output_bytes":67108864}
    assert item["exact_official_same_object_replay"] is True
    assert item["exact_imported_endpoint_audit"] is True
    assert item["source_and_object_preserved"] is True
    assert pair["endpoints"]==item["endpoints"]==[
        "NeutralNineCap.EightBulkPhaseTwentyOneFivePredecessors.phase21_five_predecessors"]
    assert pair["axioms"]==item["axioms"]
    assert set(item["axioms"])==set(item["endpoints"])
    assert all(value==["propext","Classical.choice","Quot.sound"] for value in item["axioms"].values())
    assert admission["original_compact"]==manifest["original_groups"][0]["compact"]
    # Reuse the immutable original C27 admission. Its global377-to378 scope
    # proves the pair; it is not the frozen372-to373 restoration transition.
    return {name:authority}

def hydrate(manifest_path,old_registry_path,new_registry_path,destination,receipt_path):
    """Verify exact372, add two fresh files, then verify all746 original members."""
    if not __debug__:
        raise RuntimeError("Assertions must remain enabled")
    destination=Path(destination).absolute()
    receipt_path=Path(receipt_path).absolute()
    assert destination.is_dir() and not destination.is_symlink()
    assert destination==destination.resolve(strict=True)
    assert not receipt_path.exists() and not receipt_path.is_symlink()
    assert receipt_path.parent.is_dir()
    assert receipt_path.parent==receipt_path.parent.resolve(strict=True)
    assert destination not in receipt_path.parents and receipt_path!=destination
    controls=[]
    for path,wanted in ((manifest_path,MANIFEST_SHA),(old_registry_path,OLD_REGISTRY_SHA),
                        (new_registry_path,NEW_REGISTRY_SHA)):
        body,identity=control_snapshot(path,wanted)
        controls.append((Path(path),wanted,body,identity))
    mb,oldb,newb=[item[2] for item in controls]
    manifest=json.loads(mb)
    assert manifest["schema"]=="p196.accepted372-to-frozen373.exact-hydration-delta-manifest.v1"
    assert manifest["status"]=="ROOT_ADMITTED_DATA_PREPARED_HYDRATION_NOT_INVOKED"
    assert manifest["repository"]==REPOSITORY
    assert manifest["old_count"]==372 and manifest["new_count"]==373
    assert manifest["added_pairs"]==1 and manifest["member_count"]==2
    assert manifest["final_member_count"]==746 and manifest["admitted_endpoint_symbols"]==1
    assert manifest["raw_member_bytes"]==ADDED_RAW_BYTES
    assert manifest["base_raw_member_bytes"]==BASE_RAW_BYTES
    assert manifest["final_raw_member_bytes"]==TOTAL_RAW_BYTES
    assert manifest["old_pair_records_and_order_unchanged"] is True
    assert manifest["old372_module_map_records_and_order_unchanged"] is True
    assert manifest["base"]["existing_pairs"]==372
    assert manifest["base"]["existing_members"]==744
    assert manifest["base"]["raw_member_bytes"]==BASE_RAW_BYTES
    assert manifest["base"]["total_restoration_stages"]==19
    assert manifest["base"]["unchanged_restoration_stages"]==19
    assert manifest["base"]["accepted299_transport_revision"]==ACCEPTED299_TRANSPORT_PINS
    assert manifest["base"]["layer_manifest"]==BASE_LAYER_PINS["manifest"]
    assert manifest["base"]["layer_helper"]==BASE_LAYER_PINS["helper"]
    assert manifest["base"]["historical_layer_review"]==BASE_LAYER_PINS["historical_review"]
    assert manifest["base"]["contract_amendment"]==BASE_LAYER_PINS["contract_amendment"]
    assert manifest["base"]["current_complete_review"]==BASE_LAYER_PINS["current_complete_review"]
    assert manifest["base"]["unchanged_implementation_pins"]==BASE_IMPLEMENTATION_PINS
    assert len(BASE_IMPLEMENTATION_PINS)==19
    assert manifest["base"]["registry"]=={
        "blob":git_blob(oldb),"sha256":OLD_REGISTRY_SHA,"bytes":len(oldb)}
    assert manifest["new_registry"]=={
        "blob":CHECKPOINT_REGISTRY_BLOB,"sha256":NEW_REGISTRY_SHA,"bytes":len(newb)}
    assert git_blob(newb)==CHECKPOINT_REGISTRY_BLOB
    assert manifest["root_admissions"]==ROOT_ADMISSION_PINS
    assert manifest["accepted_proof_rebuilds"]==manifest["proof_invocations"]==0
    assert manifest["hydration_invoked"] is False
    assert manifest["failed_or_blocked_targets_included"] is False
    assert manifest["unaccepted_successor_repairs_included"] is False
    assert manifest["causal_inputs_unchanged"] is True
    assert manifest["actual196_inputs_unchanged"] is True
    assert manifest["frozen_C27_372_inputs_unchanged"] is True
    assert manifest["C27_only_one_root_admitted_original_pair_consumed"] is True
    assert manifest["original_C27_attempt_reinvoked"] is False
    assert manifest["all_old_hydration_helpers_and_bundles_unchanged"] is True
    assert manifest["all19_prior_hydration_helpers_unchanged"] is True
    assert manifest["historical_global373_registry_reused"] is False
    assert manifest["global_registry_update"] is False
    assert manifest["original_raw_authority_reused"] is True
    assert manifest["full_original_input_payload_audits_duplicated"] is False
    assert manifest["new_binary_decode_during_preparation"] is False
    assert manifest["new_original_binary_hash_during_preparation"] is False
    assert manifest["runtime_all746_byte_mode_inode_checks_required"] is True
    assert manifest["whole_standalone_blob_published"] is True
    assert manifest["all_parts_exact_remote_readback"] is True
    assert manifest["record_mode"]==0o444
    old_registry,new_registry=json.loads(oldb),json.loads(newb)
    old,old_expected=registry_members(old_registry,372)
    new,new_expected=registry_members(new_registry,373)
    assert new_registry["pairs"][:372]==old_registry["pairs"]
    assert all(new.get(name)==record for name,record in old.items())
    assert list(new)[:372]==list(old)
    added=set(new)-set(old)
    assert len(added)==1
    delta_expected={rel:record for rel,record in new_expected.items() if record[0] in added}
    assert len(delta_expected)==2 and set(old_expected).isdisjoint(delta_expected)
    _,old_identities,old_total=inventory(destination,old_expected)
    assert len(old_identities)==744 and old_total==BASE_RAW_BYTES
    assert len({identity[:2] for identity in old_identities.values()})==744
    for rel in delta_expected:
        path=destination/safe(rel)
        assert not path.exists() and not path.is_symlink()
    admissions=[json.loads(fetch_blob(item["pin"])) for item in ROOT_ADMISSION_PINS]
    admitted=verify_root_admissions(admissions,manifest,old_registry,new_registry)
    assert set(admitted)==added
    bundle=manifest["bundle"]
    assert bundle["sha256"]==BUNDLE_SHA and bundle["bytes"]==BUNDLE_BYTES
    parts=manifest["parts"]
    assert len(parts)==1 and [p["index"] for p in parts]==[0]
    assert sum(p["bytes"] for p in parts)==BUNDLE_BYTES
    raw=bytearray();fetched=[]
    for part in parts:
        assert part["offset"]==len(raw)
        raw.extend(fetch_blob(part))
        fetched.append({key:part[key] for key in ("index","blob","sha256","bytes")})
    assert len(raw)==BUNDLE_BYTES and digest(raw)==BUNDLE_SHA
    assert git_blob(raw)==bundle["blob"]
    packet=json.loads(raw)
    assert packet["schema"]=="p196.accepted372-to-frozen373.original-one-pair-portable.v1"
    assert packet["status"]=="ROOT_ADMITTED_ORIGINAL_BYTES_NO_PROOF_REEXECUTION"
    assert packet["repository"]==REPOSITORY
    assert packet["previous_registry"]==manifest["base"]["registry"]
    assert packet["successor_registry"]==manifest["new_registry"]
    assert packet["root_admissions"]==ROOT_ADMISSION_PINS
    assert packet["member_provenance"]==manifest["member_provenance"]
    assert packet["old_count"]==372 and packet["new_count"]==373
    assert packet["additional_pairs"]==1 and packet["member_count"]==2
    assert packet["raw_member_bytes"]==ADDED_RAW_BYTES
    assert packet["original_groups"]==manifest["original_groups"]
    assert packet["original_root_proof_audits_reused"] is True
    assert packet["full_original_input_payload_audits_duplicated"] is False
    assert packet["compressed_data_strings_preserved_exactly"] is True
    assert packet["encoding_label_normalized_from"]=="zlib+base64"
    assert packet["standalone_member_blob_publication_claimed"] is False
    assert packet["proof_invocations"]==0 and packet["original_bytes_changed"] is False
    assert packet["historical_global373_registry_reused"] is False
    assert packet["global_registry_update"] is False
    originals={(item["admission_id"],item["group"]):item for item in manifest["original_groups"]}
    assert len(originals)==len(manifest["original_groups"])==1
    files=packet["files"]
    assert len(files)==2 and set(files)==set(delta_expected)
    decoded={};added_total=0
    for rel,(name,kind,wanted) in sorted(delta_expected.items()):
        safe(rel)
        record=files[rel];authority=admitted[name]
        assert record["module"]==name and record["kind"]==kind
        assert record["sha256"]==wanted==authority[kind+"_sha256"]
        assert record["bytes"]==authority[kind+"_bytes"] and record["mode"]==0o444
        assert record["blob"]==authority[kind+"_blob"]
        assert record["admission_id"]==authority["admission_id"]
        assert record["root_admission"]==authority["root_admission"]
        assert record["group"]==authority["group"] and record["index"]==authority["original_index"]
        assert record["original_input_pairs"]==authority["original_input_pairs"]
        original=originals[(record["admission_id"],record["group"])]
        assert record["original_compact"]==original["compact"]
        assert record["original_input_pairs"]==original["original_input_pairs"]
        assert record["original_record_path"]=="gate/payload/"+rel
        body=bounded_decode(record)
        assert git_blob(body)==authority[kind+"_blob"]
        decoded[rel]=body
        added_total+=len(body)
    assert added_total==ADDED_RAW_BYTES
    # Recheck the exact old inventory and all controls after network/data reads.
    _,before_write_ids,before_write_total=inventory(destination,old_expected)
    assert before_write_ids==old_identities and before_write_total==BASE_RAW_BYTES
    for path,wanted,body,identity in controls:
        observed,observed_identity=control_snapshot(path,wanted)
        assert observed==body and observed_identity==identity
    # All immutable data is checked before any delta member is created.
    for rel,body in sorted(decoded.items()):
        relative=safe(rel)
        parent=destination
        for component in relative.parts[:-1]:
            parent=parent/component
            if not parent.exists() and not parent.is_symlink():
                parent.mkdir()
            assert stat.S_ISDIR(parent.lstat().st_mode) and not parent.is_symlink()
            assert parent==parent.resolve(strict=True)
        path=destination/relative
        assert not path.exists() and not path.is_symlink()
        fd=os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o444)
        with os.fdopen(fd,"wb") as output:
            st=os.fstat(output.fileno())
            assert stat.S_ISREG(st.st_mode) and st.st_nlink==1
            os.fchmod(output.fileno(),0o444)
            output.write(body)
        assert digest(path.read_bytes())==files[rel]["sha256"]
    members,final_identities,total=inventory(destination,new_expected)
    assert len(members)==len(final_identities)==746 and total==TOTAL_RAW_BYTES
    assert len({identity[:2] for identity in final_identities.values()})==746
    assert all(final_identities[rel]==identity for rel,identity in old_identities.items())
    for path,wanted,body,identity in controls:
        observed,observed_identity=control_snapshot(path,wanted)
        assert observed==body and observed_identity==identity
    result={"schema":"p196.accepted372-to-frozen373.hosted-data-hydration-result.v1",
            "status":"EXACT_ACCEPTED373_INPUT_BYTES_RESTORED",
            "checkpoint_registry_blob":CHECKPOINT_REGISTRY_BLOB,
            "manifest_sha256":MANIFEST_SHA,"bundle_sha256":BUNDLE_SHA,
            "old_registry_sha256":OLD_REGISTRY_SHA,"new_registry_sha256":NEW_REGISTRY_SHA,
            "root_admissions":ROOT_ADMISSION_PINS,"accepted_pairs":373,"added_pairs":1,
            "members":746,"member_bindings":members,"raw_member_bytes":total,
            "added_raw_member_bytes":added_total,"base_raw_member_bytes":old_total,
            "fetched_parts":fetched,"old372_bytes_modes_inodes_unchanged":True,
            "old372_pair_records_and_prefix_order_unchanged":True,
            "original_root_proof_audits_reused":True,
            "full_original_input_payload_audits_duplicated":False,
            "portable_raw_members_validated":2,"admitted_endpoint_symbols":1,
            "original_groups":manifest["original_groups"],
            "original_terminal_outcomes":manifest["original_terminal_outcomes"],
            "materialization":"2_fresh_readonly_files_added_to_exact372",
            "original_artifact_inodes_or_hardlinks_claimed":False,
            "standalone_bundle_blob_published":True,
            "proof_invocations":0,"accepted_proof_rebuilds":0,
            "original_acceptance_and_failure_statuses_changed":False,
            "original_root_receipts_reconstructed":False,"old_hydration_layers_rewritten":False,
            "failed_or_blocked_targets_included":False,"pending_repairs_included":False,
            "causal_inputs_changed":False,"actual196_inputs_changed":False,
            "frozen_C27_372_inputs_changed":False,
            "only_root_admitted_C27_original_pair_consumed":True,
            "historical_global373_registry_reused":False,"global_registry_update":False,
            "other_global378_modules_excluded":manifest["other_global378_modules_excluded"],
            "all19_prior_hydration_helpers_unchanged":True,
            "restoration_stage_count":20,"input_only_scope":True,
            "later_results_included":False}
    receipt_raw=(json.dumps(result,indent=2)+"\n").encode("utf-8")
    fd=os.open(receipt_path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o444)
    with os.fdopen(fd,"wb") as output:
        st=os.fstat(output.fileno())
        assert stat.S_ISREG(st.st_mode) and st.st_nlink==1
        os.fchmod(output.fileno(),0o444)
        output.write(receipt_raw)
    receipt_body,receipt_identity=control_snapshot(receipt_path,digest(receipt_raw))
    assert receipt_body==receipt_raw and receipt_identity[3:5]==(0o444,1)
    # Successful return requires the post-receipt inventory and controls to remain exact.
    check_members,check_identities,check_total=inventory(destination,new_expected)
    assert check_members==members and check_identities==final_identities and check_total==total
    for path,wanted,body,identity in controls:
        observed,observed_identity=control_snapshot(path,wanted)
        assert observed==body and observed_identity==identity
    return result
