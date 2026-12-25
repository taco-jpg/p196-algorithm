#!/usr/bin/env python3
"""Preserve an incremental official PASS and authenticated import objects.
Adapted from the original 627 export helper; never build or replay anything.
"""
import hashlib,json,os,shutil,stat,subprocess,sys,traceback
from pathlib import Path
ROOT=Path(__file__).resolve().parent
REPO=Path(os.environ["GITHUB_WORKSPACE"]).resolve()
OUT=Path(sys.argv[1]).resolve()
CONFIG_PATH=Path(sys.argv[2]).resolve()
DEST=OUT/"accepted_objects"
sys.path.insert(0,str(REPO/"tools"))
import lean_source

def digest(path):
    h=hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda:stream.read(1<<20),b""): h.update(block)
    return h.hexdigest()

def git(*args):
    return subprocess.check_output(["git","-C",str(REPO),*args],text=True).strip()

def write_json(path,value):
    raw=(json.dumps(value,indent=2,sort_keys=True)+"\n").encode()
    with path.open("xb") as stream:
        stream.write(raw);stream.flush();os.fsync(stream.fileno())

def inside_repo(path):
    assert path.is_file() and not path.is_symlink(),str(path)
    assert path.resolve().is_relative_to(REPO.resolve()),str(path)

def replay_key(module,toolchain,root=REPO):
    base=root/"lean/.lake/build/lib/lean"/module.replace(".","/")
    h=hashlib.sha256(toolchain.encode())
    with Path(str(base)+".olean").open("rb") as stream:
        for block in iter(lambda:stream.read(1<<20),b""): h.update(block)
    trace=Path(str(base)+".trace")
    if trace.exists():
        with trace.open("rb") as stream:
            for block in iter(lambda:stream.read(1<<20),b""): h.update(block)
    return h.hexdigest()

def preserve():
    assert OUT.is_dir() and not DEST.exists()
    config=json.loads(CONFIG_PATH.read_bytes())
    assert config["ready"] is True
    profile_path=REPO/config["profile"]["path"]
    assert digest(profile_path)==config["profile"]["sha256"]
    profile=json.loads(profile_path.read_bytes())
    intake={"base":config["source_equivalent_base"],"base_input_pins":config["policy"],
        "source_modules":{row["path"]:row["sha256"] for row in profile["source_modules"].values()},
        "accepted_object_preserver_sha256":config["runtime"]["preserver"]["sha256"]}
    assert digest(Path(__file__))==intake["accepted_object_preserver_sha256"]
    acceptance_path=OUT/"acceptance_receipt.json"
    report_path=OUT/"round_0001/verification.json"
    source_path=OUT/"round_0001/source_receipt.json"
    build_path=OUT/"round_0001/verification_exit.json"
    acceptance=json.loads(acceptance_path.read_bytes())
    report=json.loads(report_path.read_bytes())
    source=json.loads(source_path.read_bytes())
    build=json.loads(build_path.read_bytes())
    head=git("rev-parse","HEAD");tree=git("rev-parse","HEAD^{tree}")
    assert acceptance["status"]=="ACTUAL_FIXED_SOURCE_CANONICAL_PASS_PUBLICATION_PENDING"
    assert source["commit"]==acceptance["commit"]==report["source_commit"]==build["source_commit"]==head
    assert source["tree"]==acceptance["tree"]==tree
    assert source["bootstrap"]==os.environ["GITHUB_SHA"]
    assert report["status"]=="passed" and report["errors"]==[]
    assert report["mode"]=="changed" and report["base"]==intake["base"]
    assert acceptance["verification_report_sha256"]==digest(report_path)
    assert acceptance["verification_report_bytes"]==report_path.stat().st_size
    assert build["exit_code"]==0 and build["operation"]=="official_verify"
    assert build["timed_out"] is False and build["termination_reason"] is None
    assert set(report["requested_build_modules"])=={p[5:-5].replace("/",".") for p in intake["source_modules"]}
    restore_path=OUT/"IMPORT_RESTORE.json"
    comparison_path=OUT/"IMPORT_COMPARE_AFTER.json"
    restored=json.loads(restore_path.read_bytes())
    comparison=json.loads(comparison_path.read_bytes())
    assert restored["status"]=="EXACT_AUTHENTIC_OLD_IMPORTS_RESTORED"
    assert restored["original_manifest_sha256"]==config["upstream"]["manifest"]["sha256"]
    assert comparison["status"]=="OLD_IMPORT_BYTES_MODES_AND_KEYS_UNCHANGED"
    assert comparison["after_official_verification"] is True
    for phase in ("rules","build","kernel_replay","axioms"):
        assert report["phases"][phase]["status"]=="passed"
    replay=report["phases"]["kernel_replay"]
    assert replay["incomplete_count"]==0
    accepted=replay["accepted_module_keys"]
    own={p[5:-5].replace("/","."):pin for p,pin in intake["source_modules"].items()}
    assert acceptance["own_source_modules"]==own and set(own)<=set(accepted)
    assert report["verification_script_sha256"]==intake["base_input_pins"]["tools/verify.py"]["sha256"]
    assert report["verification_support_sha256"]["lean_source.py"]==intake["base_input_pins"]["tools/lean_source.py"]["sha256"]
    for rel in ("tools/verify.py","tools/lean_source.py","lean/lean-toolchain","lean/lakefile.toml"):
        pin=intake["base_input_pins"][rel];path=REPO/rel
        assert digest(path)==pin["sha256"] and path.stat().st_size==pin["bytes"],rel
    toolchain=(REPO/"lean/lean-toolchain").read_text().strip()
    assert toolchain==report["toolchain"]=="leanprover/lean4:v4.19.0"
    subprocess.run(["git","-C",str(REPO),"diff","--exit-code"],check=True)
    subprocess.run(["git","-C",str(REPO),"diff","--cached","--exit-code"],check=True)

    closure,sources,imported,external=set(),{},{},set()
    pending=list(own)+restored["preserved_modules"]
    while pending:
        module=pending.pop()
        if module in closure: continue
        assert module=="P196" or module.startswith("P196.")
        assert all(part.isidentifier() for part in module.split("."))
        path=REPO/"lean"/(module.replace(".","/")+".lean")
        inside_repo(path)
        raw=path.read_bytes();value=hashlib.sha256(raw).hexdigest()
        assert report["source_modules_sha256"][module]==value,module
        if module in own: assert own[module]==value,module
        deps=lean_source.imports(raw.decode("utf-8"))
        sources[module]=path;imported[module]=deps;closure.add(module)
        for dep in deps:
            if dep=="P196" or dep.startswith("P196."): pending.append(dep)
            else: external.add(dep)
    ledger_path=REPO/"lean/.lake/kernel-replay-ok.json"
    inside_repo(ledger_path)
    ledger=json.loads(ledger_path.read_bytes())
    selected_paths={};module_rows=[]
    def select(path,role):
        inside_repo(path);rel=path.relative_to(REPO).as_posix()
        selected_paths.setdefault(rel,{"source":path,"roles":set()})["roles"].add(role)
        return rel
    allowed_lib=(".olean",".ilean",".trace",".hash",".olean.hash",".ilean.hash",
                 ".olean.trace",".ilean.trace")
    allowed_ir=(".c",".c.hash",".c.trace",".trace")
    for module in sorted(closure):
        src=select(sources[module],"P196 source")
        base=REPO/"lean/.lake/build/lib/lean"/module.replace(".","/")
        obj=Path(str(base)+".olean");inside_repo(obj)
        obj_rel=select(obj,"Lean import object");extra=[]
        for suffix in allowed_lib:
            path=Path(str(base)+suffix)
            if path.exists(): extra.append(select(path,"Lean build metadata or import object"))
        ir_base=REPO/"lean/.lake/build/ir"/module.replace(".","/")
        for suffix in allowed_ir:
            path=Path(str(ir_base)+suffix)
            if path.exists(): extra.append(select(path,"Generated C text or build trace"))
        key=replay_key(module,toolchain)
        if module in accepted:
            assert accepted[module]==key==ledger.get(module),module
            replay_scope="EXACT_SELECTED_REPORT_AND_ORIGINAL_LEDGER_MATCH"
        elif ledger.get(module)==key:
            replay_scope="EXACT_ORIGINAL_LEDGER_MATCH_NOT_SELECTED_IN_THIS_REPORT"
        else:
            replay_scope="IMPORT_DEPENDENCY_OBJECT_NO_SELECTED_REPLAY_CLAIM"
        module_rows.append({"module":module,"source":src,"olean":obj_rel,
            "imports":imported[module],"associated_files":sorted(set(extra)),
            "source_sha256":report["source_modules_sha256"][module],
            "official_replay_key":key,"replay_scope":replay_scope})
    select(ledger_path,"Unmodified original official replay ledger")
    for rel in ("tools/verify.py","tools/lean_source.py","lean/lean-toolchain","lean/lakefile.toml"):
        select(REPO/rel,"Exact verification or runtime source input")
    lake_manifest=REPO/"lean/lake-manifest.json"
    if lake_manifest.exists(): select(lake_manifest,"Existing Lake dependency lock")
    receipt_inputs={"receipts/acceptance_receipt.json":acceptance_path,
        "receipts/verification.json":report_path,"receipts/source_receipt.json":source_path,
        "receipts/verification_exit.json":build_path,
        "receipts/IMPORT_RESTORE.json":restore_path,
        "receipts/IMPORT_COMPARE_AFTER.json":comparison_path}
    planned_bytes=sum(v["source"].stat().st_size for v in selected_paths.values())
    planned_bytes+=sum(p.stat().st_size for p in receipt_inputs.values())
    assert shutil.disk_usage(OUT).free>=planned_bytes+(64<<20),"Insufficient artifact-copy headroom."
    DEST.mkdir(exist_ok=False);records=[]

    def copy_exact(path,rel,roles):
        assert not Path(rel).is_absolute() and ".." not in Path(rel).parts
        assert path.is_file() and not path.is_symlink()
        target=DEST/rel;target.parent.mkdir(parents=True,exist_ok=True)
        before=(path.stat().st_size,digest(path),stat.S_IMODE(path.stat().st_mode))
        h=hashlib.sha256();size=0
        with path.open("rb") as src,target.open("xb") as dst:
            for block in iter(lambda:src.read(1<<20),b""):
                dst.write(block);h.update(block);size+=len(block)
            dst.flush();os.fsync(dst.fileno())
        os.chmod(target,before[2])
        assert (size,h.hexdigest())==before[:2]
        assert target.stat().st_size==size and digest(target)==h.hexdigest()
        assert (path.stat().st_size,digest(path),stat.S_IMODE(path.stat().st_mode))==before
        records.append({"path":rel,"bytes":size,"sha256":h.hexdigest(),
                        "mode":before[2],"roles":sorted(roles)})
    for rel,item in sorted(selected_paths.items()):
        copy_exact(item["source"],rel,item["roles"])
    for rel,path in receipt_inputs.items():
        copy_exact(path,rel,{"Unmodified actual canonical acceptance receipt"})
    assert head==git("rev-parse","HEAD") and tree==git("rev-parse","HEAD^{tree}")
    recorded={r["path"]:r for r in records}
    for row in module_rows:
        assert recorded[row["source"]]["sha256"]==row["source_sha256"]
        assert replay_key(row["module"],toolchain)==row["official_replay_key"]
        assert replay_key(row["module"],toolchain,DEST)==row["official_replay_key"]
    assert recorded["receipts/verification.json"]["sha256"]==acceptance["verification_report_sha256"]
    for rel in ("tools/verify.py","tools/lean_source.py","lean/lean-toolchain","lean/lakefile.toml"):
        assert recorded[rel]["sha256"]==intake["base_input_pins"][rel]["sha256"]
    subprocess.run(["git","-C",str(REPO),"diff","--exit-code"],check=True)
    subprocess.run(["git","-C",str(REPO),"diff","--cached","--exit-code"],check=True)
    assert digest(ledger_path)==next(r["sha256"] for r in records
                                    if r["path"]=="lean/.lake/kernel-replay-ok.json")
    result={"schema_version":2,"status":"ACCEPTED_SOURCE_AND_IMPORT_OBJECTS_PRESERVED",
        "receipt_kind":"incremental_official_only",
        "parent_import_manifest_sha256":restored["original_manifest_sha256"],
        "original_import_modules_preserved":restored["preserved_modules"],
        "separate_full_build_performed":False,"official_verify_invocations":1,
        "source_commit":head,"source_tree":tree,"bootstrap":os.environ["GITHUB_SHA"],
        "base":intake["base"],"toolchain":toolchain,
        "acceptance_receipt_sha256":digest(acceptance_path),
        "verification_report_sha256":digest(report_path),
        "verification_source_tree_sha256":report["source_tree_sha256"],
        "helper_sha256":digest(Path(__file__)),"own_modules":sorted(own),
        "P196_import_closure":module_rows,
        "P196_import_closure_roots":sorted(set(own)|set(restored["preserved_modules"])),
        "external_toolchain_imports":sorted(external),
        "files":records,"file_count":len(records),"total_bytes":sum(r["bytes"] for r in records),
        "official_ledger_copied_unchanged":True,"ledger_entries_created_or_modified":False,
        "new_build":False,"new_kernel_replay":False,"new_axiom_audit":False,
        "new_native_query":False,"native_executables_or_uninventoried_cache_payloads_included":False,
        "dependency_replay_scope_is_recorded_per_module":True,
        "main_publication":False,"cap_witness":False,"P196_resolved":False}
    write_json(DEST/"FILE_MANIFEST.json",result)
    write_json(OUT/"accepted_objects_receipt.json",{
        "status":result["status"],"source_commit":head,"source_tree":tree,
        "manifest_path":"accepted_objects/FILE_MANIFEST.json",
        "manifest_sha256":digest(DEST/"FILE_MANIFEST.json"),
        "manifest_bytes":(DEST/"FILE_MANIFEST.json").stat().st_size,
        "module_count":len(module_rows),"selected_own_modules":len(own),
        "file_count":len(records),"total_bytes":result["total_bytes"],
        "new_build_or_replay":False,"P196_resolved":False})
    print("P196_ACCEPTED_OBJECTS "+json.dumps({"source_commit":head,"module_count":len(module_rows),
        "files":len(records),"bytes":result["total_bytes"],
        "manifest_sha256":digest(DEST/"FILE_MANIFEST.json")},sort_keys=True),flush=True)

try:
    preserve()
except BaseException as exc:
    failure=OUT/"accepted_objects_failure.json"
    if not failure.exists():
        write_json(failure,{"status":"ACTUAL_ACCEPTED_OBJECT_PRESERVATION_FAILED",
            "error_type":type(exc).__name__,"error":str(exc),"traceback":traceback.format_exc(),
            "original_canonical_status_remains_in_its_own_receipts":True,
            "partial_files_preserved":True,"new_build_or_replay":False})
    raise
