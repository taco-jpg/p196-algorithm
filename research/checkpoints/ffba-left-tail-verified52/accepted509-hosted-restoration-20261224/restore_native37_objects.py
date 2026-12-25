#!/usr/bin/env python3
"""Explicit recompilation of three accepted native37 sources for byte restoration.
No official replay, new endpoint audit, acceptance increment, or gate retry.
"""
import argparse,datetime,hashlib,json,os,resource,stat,subprocess,time,zipfile
from pathlib import Path,PurePosixPath
HERE=Path(__file__).resolve().parent
CONTRACT_SHA="9102600eb5297b39db9423ebd8a0847aef979323b73091e111d27a90202548b0"
LEAN_SHA="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
RUNTIME_MANIFEST_SHA="5e815ff6e9cc0103b0e54cd251810aadae9780b7f70d43b2b2f9b0bbe40c96b0"
CHUNK=1024*1024

def require(value,message):
    if not value:
        raise ValueError(message)

def encoded(value):
    return (json.dumps(value,sort_keys=True,indent=2)+"\n").encode()

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def regular(path):
    p=Path(path)
    require(p.is_file() and not p.is_symlink(),"Expected regular file: "+str(p))
    return p

def sha(path):
    h=hashlib.sha256()
    with regular(path).open("rb") as stream:
        for raw in iter(lambda:stream.read(CHUNK),b""):
            h.update(raw)
    return h.hexdigest()

def pin(path,wanted,size=None):
    p=regular(path)
    require(size is None or p.stat().st_size==size,"Pinned size differs: "+str(p))
    require(sha(p)==wanted,"Pinned SHA differs: "+str(p))
    return p

def json_pin(path,wanted,size=None):
    return json.loads(pin(path,wanted,size).read_bytes())

def safe_name(name):
    require(isinstance(name,str) and name and "\\" not in name and "\0" not in name,
            "Invalid relative path")
    p=PurePosixPath(name)
    require(not p.is_absolute() and all(x not in ("",".","..") for x in p.parts)
            and p.as_posix()==name,"Unsafe relative path: "+name)
    return p

def no_symlink_ancestors(path):
    p=Path(path).absolute()
    for item in [p,*p.parents]:
        require(not item.is_symlink(),"Symlink in path ancestry: "+str(item))
    return p

def separate(a,b):
    require(a!=b and a not in b.parents and b not in a.parents,
            "Input/output paths overlap")

def put(path,raw):
    p=Path(path);p.parent.mkdir(parents=True,exist_ok=True)
    with p.open("xb") as stream:
        stream.write(raw)
    require(sha(p)==digest(raw),"Written bytes differ")
    return p

def atomic_json(path,value):
    p=Path(path);tmp=p.with_name(p.name+".partial")
    with tmp.open("xb") as stream:
        stream.write(encoded(value));stream.flush();os.fsync(stream.fileno())
    os.replace(tmp,p)

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))
    allowed = sorted(os.sched_getaffinity(0))
    slot = int(os.environ.get('P196_BUILD_CPU_SLOT', '8')) % len(allowed)
    os.sched_setaffinity(0, {allowed[slot]})

def runtime_check(root,manifest_path):
    manifest=json_pin(manifest_path,RUNTIME_MANIFEST_SHA,1087448)
    require(manifest["schema"]=="p196-pinned-runtime-file-manifest/v1"
            and manifest["toolchain"]=="leanprover/lean4:v4.19.0"
            and manifest["lean_sha256"]==LEAN_SHA
            and manifest["checker_sha256"]=="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
            "Runtime manifest identity differs")
    rows=manifest["files"]
    require(len(rows)==5116 and len({r["path"] for r in rows})==5116,
            "Runtime inventory differs")
    declared={r["path"]:r for r in rows};implicit={"checker","checker/.lake"}
    require(not implicit.intersection(declared),"Unexpected implicit runtime directory")
    seen=set();regular_bytes=0
    for base,dirs,files in os.walk(root,followlinks=False):
        for name in dirs+files:
            item=Path(base)/name;rel=item.relative_to(root).as_posix()
            require(rel in declared or rel in implicit,"Extra runtime entry: "+rel)
            seen.add(rel)
    require(seen==set(declared)|implicit,"Runtime member set differs")
    for r in rows:
        rel=r["path"];safe_name(rel);p=root/rel;mode=p.lstat().st_mode
        require(stat.S_IMODE(mode)==r["mode"],"Runtime mode differs: "+rel)
        if r["kind"]=="file":
            pin(p,r["sha256"],r["bytes"]);regular_bytes+=r["bytes"]
        elif r["kind"]=="directory":
            require(stat.S_ISDIR(mode) and not p.is_symlink(),"Runtime directory differs")
        elif r["kind"]=="symlink":
            require(stat.S_ISLNK(mode) and os.readlink(p)==r["archived_target"],
                    "Runtime link differs")
            target=p.resolve(strict=True)
            require(root in target.parents,"Runtime link escapes root")
        else:
            raise ValueError("Unsupported runtime entry")
    for rel in implicit:
        p=root/rel
        require(p.is_dir() and not p.is_symlink(),"Implicit runtime directory differs")
    require(regular_bytes==1829387837,"Runtime byte total differs")
    pin(root/"lean4/bin/lean",LEAN_SHA,8880)
    return {"manifest_sha256":RUNTIME_MANIFEST_SHA,"entries":5116,
            "implicit_directories":sorted(implicit),"regular_bytes":regular_bytes}

def restore_prior(archive_path,root,contract,members):
    pin(archive_path,contract["original36_archive"]["sha256"],
        contract["original36_archive"]["bytes"])
    total=0
    with zipfile.ZipFile(archive_path) as archive:
        infos=archive.infolist();names=[x.filename for x in infos]
        require(len(infos)==10886 and len(set(names))==len(names),"ZIP member inventory differs")
        by={i.filename:i for i in infos}
        for info in infos:
            safe_name(info.filename[:-1] if info.is_dir() else info.filename)
            require(not info.flag_bits&1 and not stat.S_ISLNK(info.external_attr>>16),
                    "Encrypted or linked ZIP member")
        for row in members:
            info=by.get(row["path"])
            require(info is not None and not info.is_dir()
                    and info.file_size==row["bytes"] and info.compress_size==row["compressed_bytes"]
                    and info.compress_type==row["compression"]
                    and format(info.CRC,"08x")==row["crc32"],
                    "Selected original member metadata differs")
            safe_name(row["relative"]);destination=root/row["relative"]
            destination.parent.mkdir(parents=True,exist_ok=True)
            observed=hashlib.sha256();count=0
            with archive.open(info,"r") as source,destination.open("xb") as out:
                for raw in iter(lambda:source.read(CHUNK),b""):
                    count+=len(raw)
                    require(count<=row["bytes"],"Selected member exceeds exact size")
                    out.write(raw);observed.update(raw)
            require(count==row["bytes"] and observed.hexdigest()==row["sha256"],
                    "Selected original bytes differ")
            destination.chmod(0o444);total+=count
    require(total==285454177,"Original506 payload byte total differs")
    return {"files":1012,"pairs":506,"bytes":total,"archive_reads":1}

def context_check(root,pairs,available):
    expected_sources=set();expected_objects=set()
    for row in pairs:
        rel=row["module"].replace(".","/")
        expected_sources.add(rel+".lean")
        pin(root/(rel+".lean"),row["source_sha256"])
        if row["module"] in available:
            expected_objects.add(rel+".olean")
            pin(root/(rel+".olean"),row["object_sha256"])
    actual_sources=set();actual_objects=set()
    for p in root.rglob("*"):
        require(not p.is_symlink(),"Symlink in recovered proof closure")
        if p.is_file():
            rel=p.relative_to(root).as_posix()
            if p.suffix==".lean":actual_sources.add(rel)
            elif p.suffix==".olean":actual_objects.add(rel)
            else:raise ValueError("Unexpected proof-closure file: "+rel)
    require(actual_sources==expected_sources and actual_objects==expected_objects,
            "Recovered source/object member set differs")

def compile_one(root,runtime,row,log,receipt):
    module=row["module"];source=root/(module.replace(".","/")+".lean")
    obj=source.with_suffix(".olean")
    require(not obj.exists() and not obj.is_symlink(),"No recovery restart or existing object")
    lean=pin(runtime/"lean4/bin/lean",LEAN_SHA,8880)
    env=dict(os.environ,LEAN_PATH=str(root),LEAN_SYSROOT=str(runtime/"lean4"),LEAN_NUM_THREADS="1")
    # Credentials are neither needed by Lean nor copied into logs.
    for key in list(env):
        if any(word in key.upper() for word in ("TOKEN","SECRET","PASSWORD","CREDENTIAL")):
            del env[key]
    command=[str(lean),"-j1","-o",str(obj),str(source)]
    rec={"module":module,"source_sha256":row["source_sha256"],
         "expected_object_sha256":row["object_sha256"],"command":command,
         "cwd":str(root),"started_utc":stamp(),"status":"COMPILING_FOR_BYTE_RESTORATION",
         "official_replays":0,"new_endpoint_audit_processes":0,"new_acceptance":0}
    receipt["targets"].append(rec)
    receipt["accepted_source_compilation_attempts"]+=1
    atomic_json(root.parent/"recovery_receipt.json",receipt)
    start=time.monotonic();error=None
    try:
        with log.open("x") as stream:
            process=subprocess.run(command,cwd=root,env=env,stdout=stream,
                stderr=subprocess.STDOUT,preexec_fn=limits,timeout=1200)
        code=process.returncode
        receipt["accepted_source_compilations"]+=1
    except subprocess.TimeoutExpired:
        receipt["accepted_source_compilations"]+=1
        code="WALL_TIMEOUT_1200"
    except OSError as exc:
        code="PROCESS_CREATION_ERROR";error=type(exc).__name__
    rec.update(exit_code=code,error_class=error,seconds=time.monotonic()-start,
               maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
               log="recovery_logs/"+log.name,log_sha256=sha(log) if log.is_file() else None,
               source_unchanged=sha(source)==row["source_sha256"],finished_utc=stamp())
    if obj.exists():
        require(not obj.is_symlink() and obj.is_file(),"Generated object is not regular")
        rec["object_bytes"]=obj.stat().st_size
        rec["observed_object_sha256"]=sha(obj)
    else:
        rec["observed_object_sha256"]=None
    rec["status"]="MATCHED_ORIGINAL_OBJECT" if (
        code==0 and rec["source_unchanged"] and
        rec["observed_object_sha256"]==row["object_sha256"]) else "RECOVERY_FAILED_STOP"
    atomic_json(root.parent/"recovery_receipt.json",receipt)
    require(rec["status"]=="MATCHED_ORIGINAL_OBJECT",
            "Original object not restored exactly; preserve diagnostics and stop")
    obj.chmod(0o444)

def run(args):
    contract=json_pin(HERE/"recovery_contract.json",CONTRACT_SHA)
    require(contract["schema"]=="p196-native37-three-object-restoration-contract/v1"
            and contract["accepted_source_compilations_authorized"]==3
            and contract["official_replays_authorized"]==0
            and contract["new_acceptances_authorized"]==0,
            "Recovery authorization scope differs")
    for rel,p in contract["input_files"].items():
        safe_name(rel);pin(HERE/rel,p["sha256"],p["bytes"])
    core=json_pin(HERE/"accepted509_core.json",contract["core509_sha256"])
    prior=json_pin(HERE/"accepted506_core.json",contract["core506_sha256"])
    pairs=core["pairs"];new=contract["original_new3"]
    require(len(pairs)==509 and len({r["module"] for r in pairs})==509
            and len(prior["pairs"])==506
            and pairs[:506]==prior["pairs"] and pairs[506:]==new,
            "Exact original509 ordered tuple map differs")
    report=json_pin(HERE/"original_acceptance.json",contract["acceptance_report_sha256"])
    require(report["status"]=="PASS" and report["check_count"]==4321
            and report["accepted_count"]==509 and report["new_passes"]==3
            and report["new_endpoint_audits"]==6
            and report["accepted509_core_sha256"]==contract["core509_sha256"],
            "Preserved actual native acceptance authority differs")
    members=json_pin(HERE/"original506_members.json",contract["member_map_sha256"])
    require(len(members)==1012 and len({r["path"] for r in members})==1012,
            "Original506 selector scope differs")
    expected={}
    for r in prior["pairs"]:
        for kind,ext in (("source",".lean"),("object",".olean")):
            rel=r["module"].replace(".","/")+ext
            expected["lean/"+rel]=(rel,r[kind+"_sha256"])
    require({r["path"]:(r["relative"],r["sha256"]) for r in members}==expected,
            "Original506 selector identities differ")
    work=no_symlink_ancestors(args.work)
    runtime=no_symlink_ancestors(args.runtime)
    archive=no_symlink_ancestors(args.archive)
    runtime_manifest=no_symlink_ancestors(args.runtime_manifest)
    require(str(work)==contract["original_work_path"]
            and str(runtime)==contract["original_runtime_path"],
            "Original compile paths must remain exact")
    for other in [HERE.resolve(),runtime,archive,runtime_manifest]:
        separate(work,other)
    require(not work.exists(),"Recovery output must be fresh")
    work.mkdir(parents=True)
    receipt={"schema":"p196-native37-original-object-restoration/v1","status":"INCOMPLETE",
        "started_utc":stamp(),"contract_sha256":CONTRACT_SHA,"helper_sha256":sha(__file__),
        "core509_sha256":contract["core509_sha256"],"acceptance_report_sha256":contract["acceptance_report_sha256"],
        "original_gate_sha256":core["original_gate_receipt_sha256"],
        "original_gate_body_available":False,"original_acceptance_revalidated_by_this_run":False,
        "accepted_source_compilations":0,"accepted_source_compilation_attempts":0,
        "official_replays":0,"new_acceptances":0,
        "new_endpoint_audit_processes":0,"prior506_compilations":0,
        "targets":[],"failure_policy":"STOP_ON_FIRST_ERROR_OR_HASH_MISMATCH_NO_RETRY"}
    atomic_json(work/"recovery_receipt.json",receipt)
    try:
        receipt["runtime"]=runtime_check(runtime,runtime_manifest)
        root=work/"lean";root.mkdir()
        receipt["prior506"]=restore_prior(archive,root,contract,members)
        for row in new:
            rel=row["module"].replace(".","/")+".lean"
            source=pin(HERE/"source_text"/rel,row["source_sha256"])
            put(root/rel,source.read_bytes()).chmod(0o444)
        available={r["module"] for r in prior["pairs"]}
        context_check(root,pairs,available)
        logs=work/"recovery_logs";logs.mkdir()
        for row in new:
            require(all(not d.startswith("P196.") or d in available for d in row["imports"]),
                    "Recovery import object unavailable")
            compile_one(root,runtime,row,logs/(row["module"]+".compile.log"),receipt)
            available.add(row["module"]);context_check(root,pairs,available)
        require(receipt["accepted_source_compilations"]==receipt["accepted_source_compilation_attempts"]==3,
                "Recovery compile count differs")
        files={}
        for row in pairs:
            rel=row["module"].replace(".","/")
            for kind,ext in (("source",".lean"),("object",".olean")):
                p=pin(root/(rel+ext),row[kind+"_sha256"])
                files["lean/"+rel+ext]={"sha256":row[kind+"_sha256"],"bytes":p.stat().st_size}
        manifest={"schema":"p196-recovered509-original-byte-payload/v1",
            "core509_sha256":contract["core509_sha256"],"contract_sha256":CONTRACT_SHA,
            "accepted_count":509,"files":files,"file_count":1018,
            "total_bytes":sum(r["bytes"] for r in files.values()),
            "kind":"RECOVERED_EXISTING_OBJECT_BYTES_NOT_NEW_ACCEPTANCE"}
        atomic_json(work/"restored_payload_manifest.json",manifest)
        receipt.update(status="RESTORED_EXACT_ORIGINAL_NATIVE37_OBJECTS",
            finished_utc=stamp(),restored_payload_manifest_sha256=sha(work/"restored_payload_manifest.json"),
            payload_files=1018,payload_bytes=manifest["total_bytes"],prior506_unchanged=True,
            historical_metadata_not_reprocessed=True)
    except BaseException as exc:
        receipt.update(status="RECOVERY_FAILED_STOP",error_class=type(exc).__name__,
            error=str(exc)[:1000],finished_utc=stamp())
        atomic_json(work/"recovery_receipt.json",receipt)
        raise
    atomic_json(work/"recovery_receipt.json",receipt)
    print(json.dumps(receipt,sort_keys=True),flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive",required=True,type=Path)
    parser.add_argument("--runtime",required=True,type=Path)
    parser.add_argument("--runtime-manifest",required=True,type=Path)
    parser.add_argument("--work",required=True,type=Path)
    run(parser.parse_args())

if __name__=="__main__":
    main()
