#!/usr/bin/env python3
"""Prepare an exact254 context from accepted235 plus preserved native19; run no proofs."""
import argparse, base64, copy, hashlib, importlib.util, json, os, sys, zipfile, zlib
from pathlib import Path, PurePosixPath
HERE = Path(__file__).resolve().parent
HELPER_SHA = "e039b05a13438662a131a970459dbde8d1fb7ccade10645a81d668c8f64f09c4"
NATIVE_SHA = "ef0fa783d82fbc0f8c14528131b251913794ef7296ee4318e20fff2f81ebddf0"
NATIVE_BASE_SHA = "f2a628135df09649756aae6dca000d999f6c0e6e42ba2e2a2d490617ae82640d"
SCOPE_SHA = "0f300e51d890c933c930f9e1d24d2fde95638c7920fe9c9ca4b156c40982ac80"
REGISTRY_SHA = "4f1229d4d66dcc2c5b24947bf61496618c393bc3d13dbaab0a0a042051f7430d"
ARTIFACT_SHA = "7ac8dfd9874b62bcf77d2a5cf23866f928a3710162938e1ab7e7e0b8f6bf21da"
ARTIFACT_BYTES = 98142467
V2_SHA = "5d801b2204f5e3703ee12c77042ef8d141d5d50056f479c74c707665a18e6d6b"
V4_SHA = "b68b9d01de3bc1280734f1bb82e42f868e959f7f855f3fa879660175b942e526"
CANDIDATE_SHA = "13c14835e093a8e519796b7267365fd50f3874d9ec6d75cfa28cbdec68dad662"
MANIFEST_SHA = "f586c3dd0a99a00fe308ca525dac49b757c4ebd8d2ae51724dfba2bc49a2e298"
NATIVE_ROOT = "/workspace/scratch/ffba608bf883/"
PREFIX = "P196.UniformCapLeftTailDynamics."
EXPECTED_NATIVE = [PREFIX+"RootEightWidthEightCandidates"] + [PREFIX+"RootEightWidthEightBlock"+str(i).zfill(2) for i in range(19) if i != 17]
REPLAY_MODULE = PREFIX+"RootEightWidthEightBlock17"
NEW_MODULES = [PREFIX+"RootEightWidthEightRejections", PREFIX+"RootEightWidthNine"]

def load_helpers():
    p = HERE/"reuse235_runner.py"
    if hashlib.sha256(p.read_bytes()).hexdigest() != HELPER_SHA:
        raise ValueError("Frozen235 helper differs")
    spec=importlib.util.spec_from_file_location("p196_width8_reuse_helpers",p)
    m=importlib.util.module_from_spec(spec)
    old=sys.argv
    try:
        sys.argv=[str(p)]
        spec.loader.exec_module(m)
    finally:
        sys.argv=old
    return m

helpers=load_helpers()
original,previous=helpers.original,helpers.previous
sha,digest,require,pinned=helpers.sha,helpers.digest,helpers.require,helpers.pinned
put,atomic_json,timestamp=helpers.put,helpers.atomic_json,helpers.timestamp
exact_zip_bytes,load_python=helpers.exact_zip_bytes,helpers.load_python
validate_imports,check_sources,check_objects=helpers.validate_imports,helpers.check_sources,helpers.check_objects
parse_axioms,ALLOWED_AXIOMS=helpers.parse_axioms,helpers.ALLOWED_AXIOMS
BUILD_SHA,PARSER_SHA=helpers.BUILD_SHA,helpers.PARSER_SHA
LEAN_SHA,CHECKER_SHA,LIMITS=helpers.LEAN_SHA,helpers.CHECKER_SHA,helpers.LIMITS
CURRENT_PRIOR_FILES=helpers.CURRENT_PRIOR_FILES
load_prior_controls,relative_to_prior=helpers.load_prior_controls,helpers.relative_to_prior
pass_directory,accepted_rows=helpers.pass_directory,helpers.accepted_rows

def copy235(archive,work):
    for name,(_,wanted) in previous.PRIOR_FILES.items():
        put(work/"prior_restore_history"/name,
            exact_zip_bytes(archive,"prior/"+name,wanted))
    for name,(member,wanted) in CURRENT_PRIOR_FILES.items():
        put(work/"prior_run"/name,exact_zip_bytes(archive,member,wanted))
    old,base224,passed,gate = load_prior_controls(work)
    for row,record in passed:
        history = pass_directory(work,row["module"])
        receipt_member = "lean/"+relative_to_prior(record["builder_receipt"],old["root"])
        receipt_raw = exact_zip_bytes(archive,receipt_member,record["builder_receipt_sha256"])
        put(history/"receipt.json",receipt_raw)
        built = json.loads(receipt_raw)
        source_member = "lean/"+relative_to_prior(built["source_snapshot"],old["root"])
        put(history/"source.lean",exact_zip_bytes(archive,source_member,row["source_sha256"]))
        for step in built["steps"]:
            member = "lean/"+relative_to_prior(step["log"],old["root"])
            put(history/(step["name"]+".log"),exact_zip_bytes(archive,member,step["log_sha256"]))
        audit = record["imported_endpoint_audit"]
        source_member = relative_to_prior(audit["command"][-1],old["work"])
        expected_audit = ("import "+row["module"]+"\n"+
            "".join("#print axioms "+e+"\n" for e in row["endpoints"])).encode()
        put(history/"imported_audit.lean",exact_zip_bytes(archive,source_member,digest(expected_audit)))
        log_member = relative_to_prior(audit["log"],old["work"])
        put(history/"imported_audit.log",exact_zip_bytes(archive,log_member,audit["log_sha256"]))
    for record in gate["targets"]:
        if record["status"] != "FAILED_NOT_ACCEPTED":
            continue
        history = work/"prior_run"/"failed"/record["module"].replace(".","_")
        member = "lean/"+relative_to_prior(record["builder_receipt"],old["root"])
        raw = exact_zip_bytes(archive,member,record["builder_receipt_sha256"])
        put(history/"receipt.json",raw)
        built = json.loads(raw)
        put(history/"source.lean",exact_zip_bytes(archive,
            "lean/"+relative_to_prior(built["source_snapshot"],old["root"]),
            record["source_sha256"]))
        for step in built["steps"]:
            member = "lean/"+relative_to_prior(step["log"],old["root"])
            put(history/(step["name"]+".log"),exact_zip_bytes(archive,member,step["log_sha256"]))
    accepted = accepted_rows(work,base224,passed)
    return accepted

def safe_native_path(value):
    if value.startswith(NATIVE_ROOT):
        value=value[len(NATIVE_ROOT):]
    p=PurePosixPath(value)
    require(value and not p.is_absolute() and all(x not in ("",".","..") for x in p.parts)
            and chr(0) not in value and p.as_posix()==value,"Unsafe preserved native path")
    return value

def decode_native(path):
    data=json.loads(pinned(path,NATIVE_SHA))
    require(data["schema"]=="p196-native19-plus235-hosted-continuation-inputs/DRAFT"
            and data["proof_execution"] is False and len(data["files"])==171,"Native preservation schema differs")
    files={}
    total=0
    for item in data["files"]:
        name=safe_native_path(item["path"])
        size=item["bytes"]
        require(name not in files and isinstance(size,int) and 0<=size<=4*1024*1024
                and item["encoding"]=="gzip-base64","Native file metadata differs")
        compressed=base64.b64decode(item["data"],validate=True)
        require(len(compressed)<=4*1024*1024,"Oversized preserved member")
        dec=zlib.decompressobj(16+zlib.MAX_WBITS)
        raw=dec.decompress(compressed,size+1)
        require(dec.eof and not dec.unused_data and not dec.unconsumed_tail
                and len(raw)==size and digest(raw)==item["sha256"],"Native decompression/hash differs")
        files[name]=raw
        total+=size
        require(total<=16*1024*1024,"Native bundle unexpectedly large")
    return data,files

def derive_native(path,base_path,parser):
    data,files=decode_native(path)
    def get(name,wanted=None):
        name=safe_native_path(name)
        require(name in files,"Required original native file is absent")
        raw=files[name]
        require(wanted is None or digest(raw)==wanted,"Original native file pin differs")
        return raw
    def record(name,wanted=None):
        return json.loads(get(name,wanted))
    v2=record("native_root8_extension/width8_blocks_v2_gate/receipt.json",V2_SHA)
    v4=record("native_root8_extension/width8_blocks_v2_work/continuation_v4_gate/receipt.json",V4_SHA)
    candidate=record("native_root8_extension/candidate_proof/receipt.json",CANDIDATE_SHA)
    full_manifest=record("native_root8_extension/width8_blocks_v2_sources/manifest.json",MANIFEST_SHA)
    require(v2["status"]=="INCOMPLETE" and len(v2["targets"])==16
            and v4["status"]=="FAILED_INDIVIDUAL_RESULTS_PRESERVED"
            and v4["accepted_dependencies_reused"]==251
            and v4["accepted_dependency_compilations"]==v4["accepted_dependency_replays"]==v4["additional_queries"]==0
            and v4["block15_prior_replay_status"]=="UNKNOWN_AFTER_ENOSPC_ZERO_BYTE_TEMP_RECEIPT"
            and v4["block15_recompile"] is False,"Original native gate scope differs")
    require(digest(get("native_root8_extension/run_blocks_v2.py"))==v2["controller_sha256"]
            and digest(get("native_root8_extension/run_blocks_continuation_v4.py"))==v4["controller_sha256"],
            "Native controller source binding differs")
    native_base=json.loads(pinned(base_path,NATIVE_BASE_SHA))
    require(len(native_base)==235 and candidate["accepted_manifest_sha256"]==NATIVE_BASE_SHA
            and candidate["accepted_pairs"]==235 and candidate["status"]=="PASSED"
            and candidate["old_compilations"]==candidate["old_replays"]==0,
            "Original candidate context differs")
    expected_manifest={x["module"]:x for x in full_manifest["targets"]}
    require(len(expected_manifest)==21 and full_manifest["module_count"]==21
            and full_manifest["endpoint_count"]==24,"Original source manifest differs")
    native_pins=data["additional_accepted_pairs"]
    require([x["module"] for x in native_pins]==EXPECTED_NATIVE,"Native accepted19 sequence differs")
    contexts={candidate["module"]:("candidate",candidate)}
    for i,t in enumerate(v2["targets"][:15]):
        require(t["module"]==PREFIX+"RootEightWidthEightBlock"+str(i).zfill(2)
                and t["status"]=="PASSED","Original first15 blocks differ")
        contexts[t["module"]]=("v2",t)
    for t in v4["targets"]:
        if t["status"]=="PASSED":
            require(t["module"] in [PREFIX+"RootEightWidthEightBlock"+str(i) for i in [15,16,18]],"Unexpected final native acceptance")
            contexts[t["module"]]=("v4",t)
    require(set(contexts)==set(EXPECTED_NATIVE),"Native accepted coverage differs")
    rows=[]
    for item in native_pins:
        name=item["module"]
        kind,t=contexts[name]
        eps=[t["endpoint"]] if kind=="candidate" else t["endpoints"]
        source_sha=t["source_sha256"]; object_sha=t["object_sha256"]
        require(item["source_sha256"]==source_sha and item["object_sha256"]==object_sha
                and item["endpoints"]==eps,"Native pair/source endpoint mismatch")
        source=get(item["source_path"],source_sha)
        get(item["object_path"],object_sha)
        validate_imports(parser,source,item["imports"])
        if kind!="candidate":
            require(source_sha==expected_manifest[name]["source_sha256"]
                    and eps==expected_manifest[name]["endpoints"]
                    and item["imports"]==expected_manifest[name]["imports"],"Native block statement manifest differs")
        rp=t.get("builder_receipt") or t["reused_original_compile_receipt"]
        rh=t.get("builder_receipt_sha256") or t["reused_original_compile_receipt_sha256"]
        built=record(rp,rh)
        require(built["module"]==name and built["source_unchanged"] is True
                and built["source_sha256"]==source_sha and built["olean_sha256"]==object_sha
                and built["lean_sha256"]==LEAN_SHA and built["checker_sha256"]==CHECKER_SHA,
                "Native strict build identity differs")
        get(built["source_snapshot"],source_sha)
        for step in built["steps"]:
            get(step["log"],step["log_sha256"])
        require(built["steps"][0]["name"]=="compile" and built["steps"][0]["exit_code"]==0,"Native compile did not pass")
        compiled_axioms=parse_axioms(get(built["steps"][0]["log"]).decode("utf-8"))
        require(set(compiled_axioms)==set(eps)
                and all(set(a)<=ALLOWED_AXIOMS for a in compiled_axioms.values()),"Native compile audit differs")
        if name.endswith("Block15"):
            require(len(built["steps"])==1 and built["passed"] is False
                    and t["prior_replay_outcome"]=="UNKNOWN_NOT_ACCEPTANCE","Old block15 status was promoted")
            replay=t["official_kernel_replay"]
            require(replay["exit_code"]==0 and replay["error_class"] is None,"Explicit block15 replay did not pass")
            get(replay["log"],replay["log_sha256"])
        else:
            require(built["passed"] is True and built["axiom_audit_passed"] is True
                    and [x["name"] for x in built["steps"]]==["compile","official_kernel_replay"]
                    and all(x["exit_code"]==0 for x in built["steps"])
                    and built["axioms"]==compiled_axioms,"Native complete build/replay did not pass")
        audit=t["imported_audit"] if kind=="candidate" else t["imported_endpoint_audit"]
        declared=t["axioms"] if kind=="candidate" else t["imported_endpoint_axioms"]
        expected=("import "+name+"\n"+"".join("#print axioms "+e+"\n" for e in eps)).encode()
        require(get(audit["command"][-1])==expected,"Native imported audit source differs")
        observed=parse_axioms(get(audit["log"],audit["log_sha256"]).decode("utf-8"))
        require(audit["exit_code"]==0 and audit["error_class"] is None and observed==declared
                and item["axioms"]==declared and set(observed)==set(eps)
                and all(set(a)<=ALLOWED_AXIOMS for a in observed.values()),"Native imported audit did not pass")
        rows.append({"module":name,"source_sha256":source_sha,"object_sha256":object_sha,
            "source_relative":name.replace(".","/")+".lean","object_relative":name.replace(".","/")+".olean",
            "imports":item["imports"],"endpoints":eps,"native_source_path":item["source_path"],
            "native_object_path":item["object_path"],"acceptance_receipt_sha256":rh,
            "native_gate_receipt_sha256":CANDIDATE_SHA if kind=="candidate" else V2_SHA if kind=="v2" else V4_SHA,
            "recovery_action":"EXACT_NATIVE_ACCEPTED_PAIR_REUSED_NO_PROOF_EXECUTION"})
    failed=[x for x in v4["targets"] if x["status"]=="FAILED_NOT_ACCEPTED"]
    require(len(failed)==1 and failed[0]["module"]==REPLAY_MODULE and failed[0]==data["failed17"],"Failed17 selection differs")
    t=failed[0]; q=t["quarantined_object"]; built=record(t["builder_receipt"],t["builder_receipt_sha256"])
    require(q["accepted"] is False and built["passed"] is False and built["source_unchanged"] is True
            and built["module"]==REPLAY_MODULE and built["source_sha256"]==t["source_sha256"]
            and built["olean_sha256"]==q["sha256"] and built["lean_sha256"]==LEAN_SHA
            and built["checker_sha256"]==CHECKER_SHA
            and [s["name"] for s in built["steps"]]==["compile","official_kernel_replay"]
            and built["steps"][0]["exit_code"]==0 and built["steps"][1]["exit_code"]==-9,
            "Failed17 compile/replay status differs")
    get(built["source_snapshot"],t["source_sha256"]); get(q["path"],q["sha256"])
    for step in built["steps"]: get(step["log"],step["log_sha256"])
    failed_compile_axioms=parse_axioms(get(built["steps"][0]["log"]).decode("utf-8"))
    require(set(failed_compile_axioms)==set(expected_manifest[REPLAY_MODULE]["endpoints"])
            and all(set(a)<=ALLOWED_AXIOMS for a in failed_compile_axioms.values()),
            "Existing compiled17 audit/log differs")
    target_names=[REPLAY_MODULE]+NEW_MODULES
    targets=[]
    for name in target_names:
        source=expected_manifest[name]
        npath="native_root8_extension/width8_blocks_v2_work/lean/"+name.replace(".","/")+".lean"
        raw=get(npath,source["source_sha256"]); validate_imports(parser,raw,source["imports"],new=True)
        targets.append({"module":name,"source_sha256":source["source_sha256"],"imports":source["imports"],
            "endpoints":source["endpoints"],"native_source_path":npath,
            "target_source_path":name.replace(".","/")+".lean","action":"REPLAY_EXISTING_OBJECT_ONCE" if name==REPLAY_MODULE else "NEW_COMPILE_AND_REPLAY"})
    require(sum(len(t["endpoints"]) for t in targets)==6,"Expected six new endpoint audits")
    require([t["module"] for t in v4["targets"] if t["status"]=="BLOCKED_MISSING_ACCEPTED_IMPORTS"]==NEW_MODULES,
            "Original blocked compositions differ")
    return data,files,native_base,rows,targets,failed[0]

def core_map(rows):
    return {r["module"]:{k:r[k] for k in ["source_sha256","object_sha256","imports"]} for r in rows}

def joined_rows(base,native,native_base,data):
    require(len(base)==235 and core_map(base)==core_map(native_base)
            and core_map(base)==core_map(data["base235"]["pairs"]),
            "Original native235 differs from the accepted artifact closure")
    rows=base+native
    emitted=set()
    for row in rows:
        name=row["module"]
        require(original.MODULE_RE.fullmatch(name) and name not in emitted
                and row["source_relative"]==name.replace(".","/")+".lean"
                and row["object_relative"]==name.replace(".","/")+".olean","Invalid accepted254 row")
        require(all(not m.startswith("P196.") or m in emitted for m in row["imports"]),
                "Accepted254 dependency order is not closed")
        emitted.add(name)
    require(len(rows)==len(emitted)==254,"Expected exactly254 accepted pairs")
    return rows

def verify_target_order(accepted,targets):
    seen={r["module"] for r in accepted}
    endpoints=[]
    for row in targets:
        require(row["module"] not in seen and original.MODULE_RE.fullmatch(row["module"]),
                "New target was already accepted")
        require(all(not m.startswith("P196.") or m in seen for m in row["imports"]),
                "New target import order is not closed")
        endpoints+=row["endpoints"]
        seen.add(row["module"])
    require(len(targets)==3 and len(endpoints)==len(set(endpoints))==6,"New3/six audit mapping differs")


def verify_packet_scope(targets):
    scope=json.loads(pinned(HERE/"manifest.json",SCOPE_SHA))
    registry=json.loads(pinned(HERE/"registry.json",REGISTRY_SHA))
    expected=[{k:r[k] for k in ["module","source_sha256","imports","endpoints","action"]} for r in targets]
    require(scope["schema"]=="p196-exact254-width8-three-scope/v1"
            and scope["accepted_count"]==254 and scope["source_manifest_sha256"]==MANIFEST_SHA
            and scope["new_compilations"]==2 and scope["existing_failed_object_replays"]==1
            and scope["new_object_replays"]==2 and scope["new_endpoint_audits"]==6
            and scope["targets"]==expected,"Published three-target scope differs")
    require(registry=={"RootEightWidthEightContinuation":{
        "modules":[r["module"] for r in targets],
        "endpoints":[e for r in targets for e in r["endpoints"]]}},
        "Published six-endpoint registry differs")

def prepare(args):
    work=Path(args.work).resolve()
    archive_path=Path(args.prior_artifact).resolve()
    native_path=Path(args.native_inputs).resolve()
    native_base_path=Path(args.native_base235).resolve()
    for frozen in [HERE,archive_path,native_path,native_base_path]:
        require(work!=frozen and work not in frozen.parents and frozen not in work.parents,
                "Fresh work overlaps frozen inputs")
    require(archive_path.stat().st_size==ARTIFACT_BYTES and sha(archive_path)==ARTIFACT_SHA,
            "Original235 artifact bytes differ")
    work.mkdir(parents=True,exist_ok=False)
    atomic_json(work/"prepare_status.json",{"status":"INCOMPLETE","proof_execution":False})
    parser=load_python(HERE/"lean_source.py",PARSER_SHA,"p196_reuse254_parser")
    data,files,native_base,native,targets,failed17=derive_native(native_path,native_base_path,parser)
    verify_packet_scope(targets)
    root=work/"lean"; root.mkdir()
    with zipfile.ZipFile(archive_path) as archive:
        base=copy235(archive,work)
        accepted=joined_rows(base,native,native_base,data)
        verify_target_order(accepted,targets)
        for row in base:
            raw=exact_zip_bytes(archive,"lean/"+row["source_relative"],row["source_sha256"])
            validate_imports(parser,raw,row["imports"])
            put(root/row["source_relative"],raw)
            put(root/row["object_relative"],exact_zip_bytes(archive,"lean/"+row["object_relative"],row["object_sha256"]))
    for row in native:
        put(root/row["source_relative"],files[row["native_source_path"]])
        put(root/row["object_relative"],files[row["native_object_path"]])
    for row in targets:
        put(root/row["target_source_path"],files[row["native_source_path"]])
    for name,raw in files.items():
        put(work/"native_history"/safe_native_path(name),raw)
    pending=work/"pending_failed17"/"RootEightWidthEightBlock17.olean"
    put(pending,files[safe_native_path(failed17["quarantined_object"]["path"])])
    put(work/"evidence/native_inputs.json",pinned(native_path,NATIVE_SHA))
    put(work/"evidence/native_base235.json",pinned(native_base_path,NATIVE_BASE_SHA))
    put(work/"trusted_build.py",pinned(HERE/"build.py",BUILD_SHA))
    lean,checker=Path(args.lean).resolve(),Path(args.checker).resolve()
    require(sha(lean)==LEAN_SHA and sha(checker)==CHECKER_SHA,"Pinned tools differ")
    registry=[{"module":r["module"],"endpoint":e} for r in targets for e in r["endpoints"]]
    atomic_json(work/"evidence/registry.json",registry)
    intake={"schema":"p196-exact254-native-and-artifact-reuse/v1",
        "status":"EXACT254_REUSED_ZERO_ACCEPTED_PROOF_EXECUTION","created_utc":timestamp(),
        "artifact_id":17785722002,"artifact_sha256":ARTIFACT_SHA,"artifact_bytes":ARTIFACT_BYTES,
        "artifact_accepted_pairs":235,"native_accepted_pairs":19,"reused_pair_count":254,
        "native_bundle_sha256":NATIVE_SHA,"native_base_manifest_sha256":NATIVE_BASE_SHA,
        "native_v2_receipt_sha256":V2_SHA,"native_v4_receipt_sha256":V4_SHA,
        "candidate_receipt_sha256":CANDIDATE_SHA,
        "accepted_source_compilations":0,"accepted_object_replays":0,"additional_queries":0,
        "new_mathematical_credit":False,"pairs":core_map(accepted),
        "failed17_not_accepted":{"module":REPLAY_MODULE,"source_sha256":failed17["source_sha256"],
            "object_sha256":failed17["quarantined_object"]["sha256"],
            "original_receipt_sha256":failed17["builder_receipt_sha256"],
            "original_compile_exit_code":0,"original_official_replay_exit_code":-9},
        "old_block15_unknown_outcome_preserved_separately":True}
    atomic_json(work/"intake.json",intake)
    plan={"schema":"p196-exact254-replay17-new2-plan/v1","status":"PREPARED_NO_PROOF_EXECUTION",
        "created_utc":timestamp(),"work":str(work),"root":str(root),
        "intake_controller_sha256":sha(__file__),"helper_sha256":HELPER_SHA,
        "intake_receipt_sha256":sha(work/"intake.json"),"native_bundle_sha256":NATIVE_SHA,
        "native_base_manifest_sha256":NATIVE_BASE_SHA,"source_manifest_sha256":MANIFEST_SHA,
        "registry_sha256":sha(work/"evidence/registry.json"),"trusted_build_sha256":BUILD_SHA,
        "published_scope_sha256":SCOPE_SHA,"published_registry_sha256":REGISTRY_SHA,
        "accepted":accepted,"new_targets":targets,"failed17":failed17,"pending_object":str(pending),
        "accepted_source_compilations":0,"accepted_object_replays":0,"accepted_to_restore":[],
        "tools":{"lean":str(lean),"lean_sha256":LEAN_SHA,"checker":str(checker),"checker_sha256":CHECKER_SHA},
        "limits":LIMITS,"accepted_count":254,"new_compilations_requested":2,
        "existing_failed_object_replays_requested":1,"new_object_replays_requested":2,
        "new_imported_endpoint_audits_requested":6}
    atomic_json(work/"plan.json",plan)
    check_sources(root,plan)
    check_objects(root,{r["module"]:r["object_sha256"] for r in accepted})
    require(not any((root/(r["module"].replace(".","/")+".olean")).exists() for r in targets),
            "Unaccepted object entered the import root during preparation")
    atomic_json(work/"prepare_status.json",{"status":"PREPARED_NO_PROOF_EXECUTION",
        "plan_sha256":sha(work/"plan.json"),"intake_receipt_sha256":sha(work/"intake.json"),
        "exact_reused_pairs":254,"accepted_compilations":0,"accepted_replays":0,
        "failed17_pending_replay_only":True,"new_compilations":2,"new_audits":6})
    print((work/"prepare_status.json").read_text(),end="")

def read_plan(args):
    work=Path(args.work).resolve()
    plan=json.loads(pinned(work/"plan.json",args.plan_sha256))
    require(plan["schema"]=="p196-exact254-replay17-new2-plan/v1"
            and plan["work"]==str(work) and plan["root"]==str(work/"lean")
            and plan["intake_controller_sha256"]==sha(__file__) and plan["helper_sha256"]==HELPER_SHA
            and plan["native_bundle_sha256"]==NATIVE_SHA and plan["native_base_manifest_sha256"]==NATIVE_BASE_SHA
            and plan["source_manifest_sha256"]==MANIFEST_SHA and plan["trusted_build_sha256"]==BUILD_SHA
            and plan["accepted_source_compilations"]==plan["accepted_object_replays"]==0
            and plan["published_scope_sha256"]==SCOPE_SHA and plan["published_registry_sha256"]==REGISTRY_SHA
            and plan["accepted_to_restore"]==[] and plan["limits"]==LIMITS and plan["accepted_count"]==254
            and plan["new_compilations_requested"]==2 and plan["existing_failed_object_replays_requested"]==1
            and plan["new_object_replays_requested"]==2 and plan["new_imported_endpoint_audits_requested"]==6,
            "Frozen254 plan binding differs")
    parser=load_python(HERE/"lean_source.py",PARSER_SHA,"p196_reuse254_plan_parser")
    data,files,native_base,native,targets,failed17=derive_native(work/"evidence/native_inputs.json",work/"evidence/native_base235.json",parser)
    old,base224,passed,prior_gate=load_prior_controls(work)
    base=accepted_rows(work,base224,passed)
    accepted=joined_rows(base,native,native_base,data)
    verify_target_order(accepted,targets)
    verify_packet_scope(targets)
    require(plan["accepted"]==accepted and plan["new_targets"]==targets and plan["failed17"]==failed17,
            "Source/object/action classification changed")
    intake=json.loads(pinned(work/"intake.json",plan["intake_receipt_sha256"]))
    require(intake["status"]=="EXACT254_REUSED_ZERO_ACCEPTED_PROOF_EXECUTION"
            and intake["artifact_sha256"]==ARTIFACT_SHA and intake["artifact_bytes"]==ARTIFACT_BYTES
            and intake["artifact_accepted_pairs"]==235 and intake["native_accepted_pairs"]==19
            and intake["reused_pair_count"]==254 and intake["pairs"]==core_map(accepted)
            and intake["accepted_source_compilations"]==intake["accepted_object_replays"]==intake["additional_queries"]==0
            and intake["new_mathematical_credit"] is False and intake["native_bundle_sha256"]==NATIVE_SHA
            and intake["native_base_manifest_sha256"]==NATIVE_BASE_SHA,"Intake evidence changed")
    registry=json.loads(pinned(work/"evidence/registry.json",plan["registry_sha256"]))
    require(registry==[{"module":r["module"],"endpoint":e} for r in targets for e in r["endpoints"]],
            "Exact six endpoints changed")
    pending=work/"pending_failed17/RootEightWidthEightBlock17.olean"
    require(plan["pending_object"]==str(pending) and sha(pending)==failed17["quarantined_object"]["sha256"],
            "Existing compiled17 object changed")
    for name,raw in files.items():
        require((work/"native_history"/safe_native_path(name)).read_bytes()==raw,"Original native history changed")
    require(sha(plan["tools"]["lean"])==LEAN_SHA and sha(plan["tools"]["checker"])==CHECKER_SHA,"Tools changed")
    builder=load_python(work/"trusted_build.py",BUILD_SHA,"p196_width8_original_builder")
    builder.ROOT=work/"lean"; builder.LEAN=Path(plan["tools"]["lean"]); builder.CHECKER=Path(plan["tools"]["checker"])
    builder.ENV=dict(os.environ,LEAN_PATH=str(builder.ROOT),LEAN_SYSROOT=str(builder.LEAN.parent.parent),LEAN_NUM_THREADS="1")
    check_sources(builder.ROOT,plan)
    check_objects(builder.ROOT,{r["module"]:r["object_sha256"] for r in accepted})
    return work,plan,builder

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--work",required=True)
    p.add_argument("--prior-artifact",required=True)
    p.add_argument("--native-inputs",required=True)
    p.add_argument("--native-base235",required=True)
    p.add_argument("--lean",required=True)
    p.add_argument("--checker",required=True)
    prepare(p.parse_args())

if __name__=="__main__":
    main()
