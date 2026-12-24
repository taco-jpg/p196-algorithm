#!/usr/bin/env python3
"""Frozen consumer10 retry: original accepted imports and two authenticated compiled-only targets."""
from pathlib import Path
import base64, hashlib, json, os, shutil, subprocess, sys, tarfile, urllib.request, time, re, io, resource, signal

ROOT=Path(__file__).resolve().parents[3]
PACKET=Path(__file__).resolve().parent
BASE=None
MODULES=[]
TARGETS=[]
SOURCES=[]
PROJECT="MixedNineConsumers"
REGISTRY=Path("lean/registry.d/MixedNineConsumers.json")
PROTECTED=("tools/verify.py","tools/lean_source.py","lean/registry.json","lean/lakefile.toml",
           "lean/lean-toolchain","lean/lake-manifest.json",".github/workflows/verify.yml")
TOOLCHAIN="leanprover/lean4:v4.19.0"
TEMP=Path(os.environ["RUNNER_TEMP"])
EVIDENCE=TEMP/"r95-consumers-evidence"
EVIDENCE.mkdir(exist_ok=True)
ORIGINAL="a082a2560803c28970e9e931f28af6fbc3590ba7"
IMPORT_KEYS={
 "P196.Foundations.LychrelDigitSums":"24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
 "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction":"f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9",
 "P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix":"ca4741a42e6b873391298588f88a3cf6fcbb4bc64081b2326509496b0daa4da3"}
F9="P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix"

ORIGINAL_PACKET=ROOT/"research/checkpoints/serotine95-outer11-mixed9-witness"
WITNESS="P196.Actual196NongrowthAdjacency.OuterElevenMixedNineWitness"
WITNESS_PROOF_SOURCE="76d3e26ec5aded5791cd79e953632c575a86409b"
ENDPOINTS=[]
SCOPE_CONFIG=PACKET/"scope.json"
LOCK=PACKET/"accepted-witness7-lock.json"

def sha(data): return hashlib.sha256(data).hexdigest()
def digest(path): return sha(Path(path).read_bytes())
def git(*args): return subprocess.check_output(["git","-C",str(ROOT),*args])
def record(name,value): (EVIDENCE/name).write_text(json.dumps(value,indent=2)+"\n")


def is_hex(value,length):
    return isinstance(value,str) and re.fullmatch("[0-9a-f]{"+str(length)+"}",value) is not None

def safe_rel(value):
    assert isinstance(value,str) and value and not Path(value).is_absolute()
    assert ".." not in Path(value).parts and "\\" not in value
    return value


LEAN=ROOT/"lean"
OUT=EVIDENCE
HERE=PACKET
ALLOWED={"propext","Classical.choice","Quot.sound"}
CHECKER_COMMIT="e11f65c651edd58d68ba260015d2bfde5102cd7f"
TEMPORAL="P196.Agent119EightFamilies.TemporalResidues"
TEMPORAL_ORIGINAL_SOURCE_SHA="f367322c5bf8726e2286eb86d0a573605ca3ee194f470fe41b50805c9999c675"
TEMPORAL_ORIGINAL_SOURCE_BLOB="4fb5a951d5ebac9f3d102a3ed1e0a7f67d4c4940"
TEMPORAL_SOURCE_SHA="10c4b96151c23d9366d692dc1a135cd362b5485c550e20f1af1d19681d06457a"
TEMPORAL_SOURCE_BLOB="c03469642f02e80b37bfe7986443e7949176ebf4"
TEMPORAL_ENDPOINT="Agent423.TemporalResidues.orbit_mod99_pow_of_dvd11"

# Retry uses only the immutable original run; no target is accepted by restoration.
RETRY_HEAD="c6efd9326e06fa8deb3a9142b9ded727c92b08fb"
RETRY_BASE="b1d7ef9d46b3aa74372bff21841c396086b638bd"
RETRY_ARCHIVE=PACKET/"failures/run-51678466009-1/actual-evidence.tar.gz"
RETRY_ARCHIVE_BLOB="6467eac5e5b75e570a1fa647ad5c7d852dc73e4d"
RETRY_ARCHIVE_BYTES=1582581
RETRY_ARCHIVE_SHA="daff9ff5ec7bb9806805582bcc65220501ec89814e7e68c7da230d587be469ac"
RETRY_MANIFEST_SHA="345e9303c9e5e6b0216f97ad4e64535dd8e554f63132aeadaf93f34fd8d7548e"
RETRY_TEMPORAL_RECEIPT_SHA="3920be965ad11809e87ac433c984e98dec3d3bfd7a3885fc90b565a43ef255d8"
RETRY_CHECKER_RECEIPT_SHA="115dc8e9c01a3ce07d90cf4e1453810f4c55dc3a7a08d771c1e97056d273faf5"
RETRY_CHECKER_EXE_SHA="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
RETRY_VERIFY_SHA="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
RETRY_CAPTURE_SHA="f2bb50c643370c0270a64984537dbf2fe80b84eec54aecf369aec53f56821c69"
RETRY_LEAN_SOURCE_SHA="95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
FRESH_MODULE="P196.Actual196NongrowthAdjacency.OuterElevenMixedNineEarlierWitness"
FRESH_SOURCE_ORIGIN="7c460c07a37a89999d6ed3edff13b7eab92ae913"
FRESH_SOURCE_SHA="75d7214dcf9c493e4facb7b0da86f37c592e54b52c566b89270e5a96346d5e3a"
COMPILED_ONLY=(
 "P196.Actual196NongrowthAdjacency.Actual196MixedNineOccurrence",
 "P196.Actual196NongrowthAdjacency.OuterElevenMixedNineHeadControls")

def save(name,value): record(name,value)
def native_limits():
    assert len(os.sched_getaffinity(0))==1
    assert os.environ.get("LEAN_NUM_THREADS")=="1"
    assert os.environ.get("KERNEL_REPLAY_JOBS")=="1"
    assert os.environ.get("KERNEL_REPLAY_BATCH_SIZE")=="1"
    assert 0<resource.getrlimit(resource.RLIMIT_AS)[0]<=8*1024**3
    assert 0<resource.getrlimit(resource.RLIMIT_CPU)[0]<=1200
def checker_identity():
    directory=LEAN/".lake/lean4checker"
    assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=directory,text=True).strip()==CHECKER_COMMIT
    assert subprocess.check_output(["git","status","--porcelain","--untracked-files=normal"],cwd=directory,text=True).strip()==""
    origin=subprocess.check_output(["git","remote","get-url","origin"],cwd=directory,text=True).strip().removesuffix(".git")
    assert origin=="https://github.com/leanprover/lean4checker"

def run(name,cmd,cwd=ROOT,timeout=1200):
    native_limits()
    rec={"command":cmd,"cwd":str(cwd),"started_at":time.time()}
    save(name+".started.json",rec)
    t=time.monotonic();timed=False;interrupted=False
    log=OUT/(name+".log")
    with log.open("wb") as output:
        p=subprocess.Popen(cmd,cwd=cwd,stdout=output,stderr=subprocess.STDOUT,start_new_session=True)
        def kill_group():
            try: os.killpg(p.pid,signal.SIGKILL)
            except ProcessLookupError: pass
        def interrupt(signum,frame):
            nonlocal interrupted
            interrupted=True;kill_group()
            raise RuntimeError(name+" interrupted by signal "+str(signum))
        previous={sig:signal.getsignal(sig) for sig in (signal.SIGTERM,signal.SIGINT)}
        for sig in previous: signal.signal(sig,interrupt)
        try:
            try: p.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                timed=True;kill_group();p.wait()
        except BaseException:
            kill_group();p.wait()
            raise
        finally:
            for sig,handler in previous.items(): signal.signal(sig,handler)
            output.flush()
            rec.update(returncode=p.returncode,timeout=timed,interrupted=interrupted,
              elapsed_seconds=time.monotonic()-t,log_sha256=digest(log),
              cumulative_child_maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
            save(name+".json",rec)
    raw=log.read_text(errors="replace")
    print(raw,flush=True);print(json.dumps({"stage":name,**rec}),flush=True)
    if p.returncode!=0 or timed: raise RuntimeError(name+" failed; original output preserved")
    return raw

def official_checker():
    d=LEAN/".lake/lean4checker"
    if not d.exists(): run("official-checker-clone",["git","clone","--depth","1","--branch","v4.19.0","https://github.com/leanprover/lean4checker",str(d)])
    checker_identity()
    actual=subprocess.check_output(["git","rev-parse","HEAD"],cwd=d,text=True).strip();assert actual==CHECKER_COMMIT
    run("official-checker-library",["lake","build","Lean4Checker"],cwd=d)
    run("official-checker-executable",["lake","build","lean4checker"],cwd=d)
    checker_identity()
    exe=d/".lake/build/bin/lean4checker";assert exe.exists()
    save("official-checker-identity.json",{"source_commit":actual,"executable_sha256":sha(exe.read_bytes()),"toolchain":(LEAN/"lean-toolchain").read_text().strip()})
    return exe


def load_lock():
    lock=json.loads(LOCK.read_text())
    assert lock["status"]=="ACCEPTED"
    assert lock["proof_source_commit"]==WITNESS_PROOF_SOURCE
    assert lock["completion_source_commit"]=="7a0dacb26bb937f2e0722bac4ffc95b978ec63cc"
    assert lock["archive_git_blob_sha"]=="eec46ba4fb7c00734b979e8724bd976ca8e9e261"
    assert lock["archive_bytes"]==1501253
    assert lock["archive_sha256"]=="f54d748a4b99797059c2e8b0125165e9353c7815a6af09cb2d9fbf438b592ad5"
    assert lock["archive_repo_path"]==str(PACKET.relative_to(ROOT))+"/original-witness7-accepted.tar.gz"
    for field in ("source_sha256","object_sha256","trace_sha256","actual_replay_key",
                  "canonical_report_sha256","imported_audit_sha256","ledger_sha256","original_archive_sha256"):
        assert is_hex(lock[field],64)
    assert len(lock["endpoints"])==7 and len(set(lock["endpoints"]))==7
    return lock

def bound_archive(raw,expected_count,expected_head):
    bodies={}
    with tarfile.open(fileobj=io.BytesIO(raw),mode="r:gz") as tar:
        for member in tar.getmembers():
            assert member.isfile()
            safe_rel(member.name)
            assert member.name not in bodies
            stream=tar.extractfile(member)
            assert stream is not None
            bodies[member.name]=stream.read()
    assert len(bodies)==expected_count
    manifest=json.loads(bodies["artifact-bindings.json"])
    assert manifest["head"]==expected_head
    assert set(bodies)==set(manifest["files"])|{"artifact-bindings.json"}
    for name,pin in manifest["files"].items():
        assert is_hex(pin,64) and sha(bodies[name])==pin,name
    return bodies,manifest

def restore_witness7(lock):
    path=ROOT/lock["archive_repo_path"]
    raw=path.read_bytes()
    assert len(raw)==lock["archive_bytes"] and sha(raw)==lock["archive_sha256"]
    assert git("rev-parse","HEAD:"+lock["archive_repo_path"]).decode().strip()==lock["archive_git_blob_sha"]
    complete,manifest=bound_archive(raw,62,lock["completion_source_commit"])
    original_bytes=complete["original-canonical-proof.tar.gz"]
    assert len(original_bytes)==lock["original_archive_bytes"]
    assert sha(original_bytes)==lock["original_archive_sha256"]
    original,original_manifest=bound_archive(original_bytes,51,WITNESS_PROOF_SOURCE)
    assert manifest["base"]==original_manifest["base"]=="9f857f942bf572248da68a100eac6f7e621c7f68"
    report_bytes=complete["r95-witness-verification.json"]
    assert report_bytes==original["r95-witness-verification.json"]
    assert sha(report_bytes)==lock["canonical_report_sha256"]
    report=json.loads(report_bytes)
    assert report["status"]=="passed" and report["source_commit"]==WITNESS_PROOF_SOURCE
    assert report["toolchain"]==TOOLCHAIN and report["mode"]=="changed"
    assert report["base"]==original_manifest["base"]
    assert report["requested_build_modules"]==[WITNESS]
    assert report["requested_audit_projects"]==["OuterElevenMixedNineWitness"]
    assert report["verification_script_sha256"]==digest(ROOT/"tools/verify.py")
    assert report["phases"]["build"]["status"]=="passed" and report["phases"]["build"]["returncode"]==0
    replay=report["phases"]["kernel_replay"]
    assert replay["status"]=="passed" and replay["module_count"]==1
    assert replay["requested_replay_count"]==1 and replay["accepted_unchanged_count"]==0
    assert replay["incomplete_count"]==0 and replay["errors"]==[]
    assert replay["accepted_module_keys"]=={WITNESS:lock["actual_replay_key"]}
    accepted=json.loads(complete["accepted-target.json"])
    assert accepted["status"]=="PASS" and accepted["source_commit"]==WITNESS_PROOF_SOURCE
    assert accepted["completion_audit_commit"]==lock["completion_source_commit"]
    assert accepted["new_target_compilations"]==0 and accepted["new_target_replays"]==0
    assert accepted["original_target_compilations"]==1 and accepted["original_target_replays"]==1
    assert accepted["explicit_imported_types"]==9 and accepted["ledger_synthesized"] is False
    assert accepted["canonical_report_sha256"]==lock["canonical_report_sha256"]
    assert accepted["original_archive_sha256"]==lock["original_archive_sha256"]
    assert set(accepted["bindings"])=={WITNESS}
    binding=accepted["bindings"][WITNESS]
    for field in ("source_sha256","object_sha256","trace_sha256","actual_replay_key"):
        assert binding[field]==lock[field]

    names=lock["endpoints"]
    axioms=report["endpoint_audits"]["OuterElevenMixedNineWitness"]
    assert axioms["requested"]==accepted["endpoints"]==names
    assert accepted["observed_axioms"]==axioms["observed_axioms"]
    assert set(accepted["observed_axioms"])==set(names)
    assert all(set(values)<=ALLOWED for values in accepted["observed_axioms"].values())
    source=str(Path("lean")/Path(*WITNESS.split(".")).with_suffix(".lean"))
    files={}
    for rel in [source,*companion_paths(WITNESS)]:
        data=complete[rel]
        assert data==original[rel], "original witness proof bytes changed: "+rel
        if rel==source:
            assert (ROOT/rel).read_bytes()==data==git("show",WITNESS_PROOF_SOURCE+":"+rel)
            assert sha(data)==lock["source_sha256"]==report["source_modules_sha256"][WITNESS]
        else:
            dest=ROOT/rel
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes(data)
        files[rel]={"bytes":len(data),"sha256":sha(data)}
    obj=ROOT/companion_paths(WITNESS)[0]
    trace=obj.with_suffix(".trace")
    assert digest(obj)==lock["object_sha256"] and digest(trace)==lock["trace_sha256"]
    assert sha(TOOLCHAIN.encode()+obj.read_bytes()+trace.read_bytes())==lock["actual_replay_key"]
    ledger_bytes=complete["original-replay-ledger.json"]
    assert ledger_bytes==original["original-replay-ledger.json"]
    assert sha(ledger_bytes)==lock["ledger_sha256"]
    assert json.loads(ledger_bytes)=={F9:IMPORT_KEYS[F9],WITNESS:lock["actual_replay_key"]}
    assert json.loads(original["imported-audit.json"])["returncode"]==1
    audit=json.loads(complete["imported-audit.json"])
    assert audit["returncode"]==0 and "-DwarningAsError=true" in audit["command"]
    assert audit["source_sha256"]==lock["imported_audit_sha256"]
    assert sha(complete["ImportedAudit.lean.txt"])==lock["imported_audit_sha256"]
    audit_path=str(ORIGINAL_PACKET.relative_to(ROOT))+"/sources/ImportedAudit.lean.txt"
    assert git("show",lock["completion_source_commit"]+":"+audit_path)==complete["ImportedAudit.lean.txt"]
    reused=json.loads(complete["reused-canonical-proof.json"])
    assert len(reused["files"])==32 and reused["ledger_synthesized"] is False
    for rel,pin in reused["files"].items():
        assert (ROOT/rel).stat().st_size==pin["bytes"] and digest(ROOT/rel)==pin["sha256"]
    out=EVIDENCE/"original-witness7"
    out.mkdir(parents=True,exist_ok=True)
    for name in ("artifact-bindings.json","accepted-target.json","reused-canonical-proof.json",
                 "r95-witness-verification.json","original-replay-ledger.json","imported-audit.json","ImportedAudit.lean.txt"):
        (out/name).write_bytes(complete[name])
    (out/"original-failed-imported-audit.json").write_bytes(original["imported-audit.json"])
    return files,lock,ledger_bytes

def companion_paths(module):
    result=[]
    for suffix in (".olean",".olean.hash",".ilean",".ilean.hash",".trace"):
        result.append(str(Path("lean/.lake/build/lib/lean")/Path(*module.split(".")).with_suffix(suffix)))
    for suffix in (".c",".c.hash"):
        result.append(str(Path("lean/.lake/build/ir")/Path(*module.split(".")).with_suffix(suffix)))
    return result




def original_retry_evidence():
    """Authenticate all 85 original members before using any old object or receipt."""
    raw=RETRY_ARCHIVE.read_bytes()
    assert len(raw)==RETRY_ARCHIVE_BYTES and sha(raw)==RETRY_ARCHIVE_SHA
    rel=str(RETRY_ARCHIVE.relative_to(ROOT))
    assert git("rev-parse","HEAD:"+rel).decode().strip()==RETRY_ARCHIVE_BLOB
    bodies,manifest=bound_archive(raw,85,RETRY_HEAD)
    assert sha(bodies["artifact-bindings.json"])==RETRY_MANIFEST_SHA
    assert manifest["base"]==RETRY_BASE and len(manifest["files"])==84
    assert set(MODULES)=={FRESH_MODULE,*COMPILED_ONLY}
    assert digest(ROOT/"tools/verify.py")==RETRY_VERIFY_SHA
    assert digest(ROOT/"tools/lean_source.py")==RETRY_LEAN_SOURCE_SHA
    assert digest(PACKET/"capture_consumers_verifier.py")==RETRY_CAPTURE_SHA
    assert bodies["capture_consumers_verifier.py"]==(PACKET/"capture_consumers_verifier.py").read_bytes()
    report=json.loads(bodies["r95-consumers-verification.json"])
    assert report["status"]=="failed" and report["source_commit"]==RETRY_HEAD
    assert report["base"]==RETRY_BASE and report["toolchain"]==TOOLCHAIN
    assert report["mode"]=="changed"
    assert set(report["requested_build_modules"])==set(MODULES)
    assert report["requested_audit_projects"]==[PROJECT]
    assert report["phases"]["rules"]["status"]=="passed"
    assert report["phases"]["build"]["status"]=="failed"
    assert report["phases"]["build"]["returncode"]==1
    assert "kernel_replay" not in report["phases"] and "axioms" not in report["phases"]
    assert "accepted-target.json" not in bodies
    assert report["verification_script_sha256"]==RETRY_VERIFY_SHA
    assert report["verification_support_sha256"]=={"lean_source.py":RETRY_LEAN_SOURCE_SHA}
    original_build=json.loads(bodies["raw-native-logs/native-002.json"])
    assert original_build["command"]==["lake","build",*sorted(MODULES)]
    assert original_build["returncode"]==1
    original_output=bodies["raw-native-logs/native-002.stdout.log"].decode()
    original_output=re.sub(r"\x1b\[[0-?]*[ -/]*[@-~]","",original_output)
    for module in COMPILED_ONLY:
        assert len(re.findall(r"\bBuilt\s+"+re.escape(module)+r"(?:\s|$)",original_output))==1
        source=str(Path("lean")/Path(*module.split(".")).with_suffix(".lean"))
        assert report["source_modules_sha256"][module]==sha(bodies[source])
    for module in [*IMPORT_KEYS,WITNESS,TEMPORAL]:
        assert not re.search(r"\b(?:Built|Building)\s+"+re.escape(module)+r"(?:\s|$)",original_output)
    assert all(rel not in bodies for rel in companion_paths(FRESH_MODULE) if not rel.endswith(".ilean"))
    assert companion_paths(FRESH_MODULE)[2] in bodies
    assert json.loads(bodies["actual-kernel-replay-ok.json"])=={
      F9:IMPORT_KEYS[F9],WITNESS:load_lock()["actual_replay_key"]}
    assert bodies["actual-kernel-replay-ok.json"]==bodies["restored-original-ledger.json"]
    for index,target in enumerate(TARGETS):
        assert (ROOT/target["audit_path"]).read_bytes()==bodies["ImportedAudit"+str(index)+".lean.txt"]
    fresh=next(target for target in TARGETS if target["module"]==FRESH_MODULE)
    assert fresh["source_origin"]==FRESH_SOURCE_ORIGIN and fresh["source_sha256"]==FRESH_SOURCE_SHA
    return raw,bodies,manifest


def expected_compiled_only_files(bodies):
    files={}
    for module in COMPILED_ONLY:
        target=next(target for target in TARGETS if target["module"]==module)
        source=str(Path("lean")/Path(*module.split(".")).with_suffix(".lean"))
        assert (ROOT/source).read_bytes()==bodies[source]
        assert sha(bodies[source])==target["source_sha256"]
        for rel in [source,*companion_paths(module)]:
            data=bodies[rel]
            files[rel]={"bytes":len(data),"sha256":sha(data)}
    assert len(files)==16
    return files


def prepare_retry_target_cache():
    """Discard only the pinned failed .ilean; never treat it as a proof object."""
    _,bodies,_=original_retry_evidence()
    failed=companion_paths(FRESH_MODULE)[2]
    removed={}
    for rel in companion_paths(FRESH_MODULE):
        path=ROOT/rel
        if path.exists() or path.is_symlink():
            assert rel==failed and path.is_file() and not path.is_symlink(), rel
            assert path.read_bytes()==bodies[rel], "unexpected failed-target cache bytes"
            dest=EVIDENCE/"discarded-failed-earlier"/rel
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes(path.read_bytes())
            removed[rel]={"bytes":path.stat().st_size,"sha256":digest(path)}
            path.unlink()
    for rel,pin in expected_compiled_only_files(bodies).items():
        path=ROOT/rel
        if path.exists():
            assert path.is_file() and not path.is_symlink()
            assert path.stat().st_size==pin["bytes"] and digest(path)==pin["sha256"], rel
    record("failed-earlier-cache-cleanup.json",{
      "source_commit":RETRY_HEAD,"archive_sha256":RETRY_ARCHIVE_SHA,
      "failed_ilean_sha256":sha(bodies[failed]),"removed":removed,
      "accepted_credit":0,"fresh_target_companions_absent":True})


def check_compiled_only_targets():
    """The sole readiness exception is these exact two original source/object sets."""
    _,bodies,_=original_retry_evidence()
    files=expected_compiled_only_files(bodies)
    receipt=json.loads((EVIDENCE/"restored-compiled-only-targets.json").read_text())
    assert receipt["status"]=="COMPILED_ONLY_NOT_ACCEPTED"
    assert receipt["head"]==git("rev-parse","HEAD").decode().strip()
    assert receipt["original_source_commit"]==RETRY_HEAD
    assert receipt["archive_sha256"]==RETRY_ARCHIVE_SHA
    assert receipt["manifest_sha256"]==RETRY_MANIFEST_SHA
    assert receipt["modules"]==list(COMPILED_ONLY)
    assert receipt["source_count"]==2 and receipt["companion_count"]==14
    assert receipt["accepted_credit"]==0 and receipt["target_replays_still_required"]==3
    assert receipt["files"]==files
    for rel,pin in files.items():
        path=ROOT/rel
        assert path.is_file() and not path.is_symlink(), rel
        assert path.stat().st_size==pin["bytes"] and digest(path)==pin["sha256"], rel
    saved=(EVIDENCE/"restored-original-ledger.json").read_bytes()
    assert saved==bodies["actual-kernel-replay-ok.json"]
    assert all(module not in json.loads(saved) for module in MODULES)
    return receipt


def check_reused_checker():
    checker_identity()
    identity=EVIDENCE/"official-checker-identity.json"
    assert digest(identity)==RETRY_CHECKER_RECEIPT_SHA
    assert json.loads(identity.read_text())=={
      "source_commit":CHECKER_COMMIT,"executable_sha256":RETRY_CHECKER_EXE_SHA,"toolchain":TOOLCHAIN}
    assert (LEAN/"lean-toolchain").read_text().strip()==TOOLCHAIN
    exe=LEAN/".lake/lean4checker/.lake/build/bin/lean4checker"
    assert exe.is_file() and digest(exe)==RETRY_CHECKER_EXE_SHA
    return exe


def check_restored_imports(include_temporal=True):
    old=json.loads((EVIDENCE/"accepted-imports.json").read_text())
    assert old["status"]=="PASS" and old["head"]==git("rev-parse","HEAD").decode().strip()
    assert old["lock_sha256"]==digest(LOCK)
    count=5 if include_temporal else 4
    assert old["source_count"]==count and old["companion_count"]==7*count
    assert len(old["files"])==8*count
    modules=[*IMPORT_KEYS,WITNESS]+([TEMPORAL] if include_temporal else [])
    expected=set()
    for module in modules:
        expected.add(str(Path("lean")/Path(*module.split(".")).with_suffix(".lean")))
        expected.update(companion_paths(module))
    assert set(old["files"])==expected
    for rel,entry in old["files"].items():
        assert (ROOT/rel).stat().st_size==entry["bytes"]
        assert digest(ROOT/rel)==entry["sha256"],"old import changed: "+rel
    assert digest(EVIDENCE/"restored-original-ledger.json")==old["ledger_original_sha256"]
    if include_temporal:
        receipt=json.loads((EVIDENCE/"temporal-dependency-acceptance.json").read_text())
        assert receipt["status"]=="freshly-verified-proof-repaired-existing-dependency"
        assert receipt["source_sha256"]==TEMPORAL_SOURCE_SHA and receipt["source_git_blob_sha"]==TEMPORAL_SOURCE_BLOB
        assert receipt["original_source_sha256"]==TEMPORAL_ORIGINAL_SOURCE_SHA
        assert receipt["original_source_git_blob_sha"]==TEMPORAL_ORIGINAL_SOURCE_BLOB
        assert receipt["declaration_types_changed"] is False
        assert receipt["new_mathematical_credit"]==0 and receipt["ledger_manually_changed"] is False
        assert old["temporal_acceptance_sha256"]==digest(EVIDENCE/"temporal-dependency-acceptance.json")
        assert old["accepted_keys"][TEMPORAL]==receipt["actual_replay_key"]
        assert digest(EVIDENCE/"temporal-dependency-acceptance.json")==RETRY_TEMPORAL_RECEIPT_SHA
        assert receipt["source_commit"]==RETRY_HEAD
    return old

def require_native_ready():
    preflight()
    native_limits()
    check_restored_imports()
    assert (ROOT/"lean/.lake/kernel-replay-ok.json").read_bytes()==(EVIDENCE/"restored-original-ledger.json").read_bytes()
    check_compiled_only_targets()
    check_reused_checker()
    assert all(not (ROOT/rel).exists() for rel in companion_paths(FRESH_MODULE))

def base():
    preflight()
    print(BASE)


def load_scope(require_frozen=True):
    global BASE,MODULES,SOURCES,TARGETS,ENDPOINTS
    scope=json.loads(SCOPE_CONFIG.read_text())
    TARGETS=scope["targets"]
    MODULES=[target["module"] for target in TARGETS]
    SOURCES=[Path("lean")/Path(*module.split(".")).with_suffix(".lean") for module in MODULES]
    ENDPOINTS=[name for target in TARGETS for name in target["endpoints"]]
    BASE=scope.get("base_commit")
    assert len(MODULES)==3 and len(set(MODULES))==3
    assert len(ENDPOINTS)==10 and len(set(ENDPOINTS))==10
    if require_frozen:
        assert scope["status"]=="FROZEN", "BLOCKED: final three-source/control review is pending"
        assert is_hex(BASE,40) and scope["base_ancestor"]=="411262013f7d3d9c9ae8134b63919050575d7fd0"
        for target in TARGETS:
            assert is_hex(target["source_origin"],40)
            assert is_hex(target["source_sha256"],64) and is_hex(target["audit_sha256"],64)
            safe_rel(target["source_path"]);safe_rel(target["audit_path"])
            assert isinstance(target["imports"],list) and target["imports"]
            assert all(name.startswith(target["module"]+".") for name in target["endpoints"])
    return scope

def preflight():
    scope=load_scope()
    lock=load_lock()
    assert "LEAN4CHECKER" not in os.environ
    needed={target["source_origin"] for target in TARGETS}|{WITNESS_PROOF_SOURCE,lock["completion_source_commit"]}
    for commit in sorted(needed):
        exists=subprocess.run(["git","-C",str(ROOT),"cat-file","-e",commit+"^{commit}"],
                              stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0
        if not exists:
            subprocess.run(["git","-C",str(ROOT),"fetch","--no-tags","--depth=1","origin",commit],check=True)
    assert git("merge-base","--is-ancestor",scope["base_ancestor"],BASE)==b""
    assert git("merge-base","--is-ancestor",BASE,"HEAD")==b""
    allowed_workflows={"research-serotine95-consumers.yml","research-serotine95-metadata.yml"}
    assert all(path.name in allowed_workflows for path in (ROOT/".github/workflows").glob("research-serotine95-*.yml")), "previous native workflows must be retired in BASE"
    for target,source in zip(TARGETS,SOURCES):
        body=(ROOT/source).read_bytes()
        assert body==(ROOT/target["source_path"]).read_bytes()
        assert sha(body)==target["source_sha256"]
        assert git("show",target["source_origin"]+":"+target["source_path"])==body
        audit=(ROOT/target["audit_path"]).read_bytes()
        assert sha(audit)==target["audit_sha256"]
        assert git("show",target["source_origin"]+":"+target["audit_path"])==audit
        assert len(re.findall(r"(?m)^example\b",audit.decode()))==len(target["endpoints"])
        imports=[line.strip()[7:] for line in body.decode().splitlines() if line.strip().startswith("import ")]
        assert imports==target["imports"]
        assert set(imports)<=set(IMPORT_KEYS)|{WITNESS,TEMPORAL}
    for path in PROTECTED:
        assert git("show",BASE+":"+path)==(ROOT/path).read_bytes(), "changed canonical control: "+path
    paths=git("diff","--name-only",BASE,"HEAD").decode().splitlines()
    assert sorted(path for path in paths if path.startswith("lean/") and path.endswith(".lean"))==sorted(map(str,SOURCES))
    allowed=set(map(str,SOURCES))|{str(REGISTRY),".github/workflows/research-serotine95-consumers.yml"}
    directories={str(Path(target["source_path"]).parent)+"/" for target in TARGETS}
    assert all(path in allowed or path.startswith(str(PACKET.relative_to(ROOT))+"/") or
               any(path.startswith(directory) for directory in directories) for path in paths)
    registry=json.loads((ROOT/REGISTRY).read_text())
    assert set(registry)=={PROJECT}
    target=registry[PROJECT]
    assert target["modules"]==MODULES and target["endpoints"]==ENDPOINTS
    assert target["endpoint_modules"]=={name:t["module"] for t in TARGETS for name in t["endpoints"]}
    temporal_source=ROOT/"lean/P196/Agent119EightFamilies/TemporalResidues.lean"
    assert digest(temporal_source)==TEMPORAL_SOURCE_SHA
    record("preflight.json",{"status":"PASS","head":git("rev-parse","HEAD").decode().strip(),
       "base":BASE,"scope_sha256":digest(SCOPE_CONFIG),"lock_sha256":digest(LOCK),
       "modules":MODULES,"endpoints":ENDPOINTS,"source_sha256":{t["module"]:t["source_sha256"] for t in TARGETS},
       "unchanged_controls":list(PROTECTED),"changed_paths":paths})


def strict_build_log(text,old_modules):
    clean=re.sub(r"\x1b\[[0-?]*[ -/]*[@-~]","",text)
    assert not re.search(r"(?im)\bwarning\s*:|declaration uses ['\"]sorry",clean), "strict build reported a warning"
    for module in old_modules:
        assert not re.search(r"\b(?:Built|Building)\s+"+re.escape(module)+r"(?:\s|$)",clean), "accepted dependency was rebuilt: "+module

def recover_temporal():
    """Restore the original passed Temporal proof; launch no new Temporal native stage."""
    preflight()
    original=check_restored_imports(include_temporal=False)
    native_limits()
    raw,bodies,manifest=original_retry_evidence()
    original_four=json.loads(bodies["accepted-original-four.json"])
    assert original_four["status"]=="PASS" and original_four["head"]==RETRY_HEAD
    for field in ("lock_sha256","original_source_commit","archive_sha256","accepted_keys",
                  "witness7","source_count","companion_count","ledger_original_sha256","files"):
        assert original[field]==original_four[field], "original-four identity changed: "+field
    (EVIDENCE/"accepted-original-four.json").write_bytes((EVIDENCE/"accepted-imports.json").read_bytes())
    ledger=ROOT/"lean/.lake/kernel-replay-ok.json"
    original_ledger=ledger.read_bytes()
    assert original_ledger==bodies["actual-kernel-replay-ok.json"]
    assert original_ledger==(EVIDENCE/"restored-original-ledger.json").read_bytes()
    receipt_bytes=bodies["temporal-dependency-acceptance.json"]
    assert sha(receipt_bytes)==RETRY_TEMPORAL_RECEIPT_SHA
    receipt=json.loads(receipt_bytes)
    assert receipt["status"]=="freshly-verified-proof-repaired-existing-dependency"
    assert receipt["source_commit"]==RETRY_HEAD and receipt["module"]==TEMPORAL
    assert receipt["source_sha256"]==TEMPORAL_SOURCE_SHA
    assert receipt["source_git_blob_sha"]==TEMPORAL_SOURCE_BLOB
    assert receipt["original_source_sha256"]==TEMPORAL_ORIGINAL_SOURCE_SHA
    assert receipt["original_source_git_blob_sha"]==TEMPORAL_ORIGINAL_SOURCE_BLOB
    assert receipt["declaration_types_changed"] is False
    assert receipt["new_mathematical_credit"]==0 and receipt["ledger_manually_changed"] is False
    assert receipt["ledger_original_sha256"]==sha(original_ledger)
    source=str(Path("lean")/Path(*TEMPORAL.split(".")).with_suffix(".lean"))
    assert (ROOT/source).read_bytes()==bodies[source] and sha(bodies[source])==TEMPORAL_SOURCE_SHA
    assert git("rev-parse","HEAD:"+source).decode().strip()==TEMPORAL_SOURCE_BLOB
    paths=[source,*companion_paths(TEMPORAL)]
    files={rel:{"bytes":len(bodies[rel]),"sha256":sha(bodies[rel])} for rel in paths}
    assert receipt["files"]==files
    obj=companion_paths(TEMPORAL)[0]
    trace=companion_paths(TEMPORAL)[4]
    assert sha(bodies[obj])==receipt["object_sha256"]
    assert sha(bodies[trace])==receipt["trace_sha256"]
    assert sha(TOOLCHAIN.encode()+bodies[obj]+bodies[trace])==receipt["actual_replay_key"]
    build_name="temporal-proof-repaired-source-build"
    replay_name="temporal-proof-repaired-object-official-replay"
    audit_name="temporal-imported-type-audit"
    historical_lean="/home/runner/work/p196-algorithm/p196-algorithm/lean"
    commands={
      build_name:["lake","build",TEMPORAL],
      replay_name:["lake","env",historical_lean+"/.lake/lean4checker/.lake/build/bin/lean4checker",TEMPORAL],
      audit_name:["lake","env","lean","-j1","-DwarningAsError=true",
        "/home/runner/work/_temp/r95-consumers-evidence/temporal-imported-type-audit.lean"]}
    for name,command in commands.items():
        stage=json.loads(bodies[name+".json"])
        started=json.loads(bodies[name+".started.json"])
        assert stage["command"]==command and stage["cwd"]==historical_lean
        assert stage["returncode"]==0 and stage["timeout"] is False and stage["interrupted"] is False
        assert 0<=stage["elapsed_seconds"]<=1200
        assert stage["log_sha256"]==sha(bodies[name+".log"])
        assert started=={key:stage[key] for key in ("command","cwd","started_at")}
    strict_build_log(bodies[build_name+".log"].decode(),[*IMPORT_KEYS,WITNESS])
    audit_bytes=bodies["temporal-imported-type-audit.lean"]
    assert audit_bytes==bodies["TemporalDependencyAudit.lean.txt"]==(PACKET/"TemporalDependencyAudit.lean.txt").read_bytes()
    audit_log=bodies[audit_name+".log"].decode()
    pairs=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",audit_log)
    observed={name:re.findall(r"[A-Za-z_][A-Za-z_0-9.]*",values) for name,values in pairs}
    observed.update({name:[] for name in re.findall(r"'([^']+)' does not depend on any axioms",audit_log)})
    assert observed==receipt["observed_axioms"] and set(observed)=={TEMPORAL_ENDPOINT}
    assert all(set(values)<=ALLOWED for values in observed.values())
    original_expanded=json.loads(bodies["accepted-imports.json"])
    assert original_expanded["head"]==RETRY_HEAD and original_expanded["status"]=="PASS"
    assert original_expanded["files"]=={**original_four["files"],**files}
    assert original_expanded["accepted_keys"]=={**original_four["accepted_keys"],TEMPORAL:receipt["actual_replay_key"]}
    assert original_expanded["temporal_acceptance_sha256"]==RETRY_TEMPORAL_RECEIPT_SHA
    for rel in companion_paths(TEMPORAL):
        dest=ROOT/rel
        dest.parent.mkdir(parents=True,exist_ok=True)
        assert not dest.is_symlink(), rel
        dest.write_bytes(bodies[rel])
    # Preserve every original byte in a nested archive; do not rewrite native receipts.
    (EVIDENCE/"original-consumer10-51678466009-1.tar.gz").write_bytes(raw)
    copied=["temporal-dependency-acceptance.json","official-checker-identity.json",
            "temporal-imported-type-audit.lean"]
    copied += [name+suffix for name in commands for suffix in (".json",".started.json",".log")]
    for name in copied:
        (EVIDENCE/name).write_bytes(bodies[name])
    check_reused_checker()
    partial_files=expected_compiled_only_files(bodies)
    for module in COMPILED_ONLY:
        for rel in companion_paths(module):
            dest=ROOT/rel
            dest.parent.mkdir(parents=True,exist_ok=True)
            assert not dest.is_symlink(), rel
            dest.write_bytes(bodies[rel])
    assert all(not (ROOT/rel).exists() for rel in companion_paths(FRESH_MODULE))
    record("restored-compiled-only-targets.json",{
      "status":"COMPILED_ONLY_NOT_ACCEPTED","head":git("rev-parse","HEAD").decode().strip(),
      "original_source_commit":RETRY_HEAD,"archive_sha256":RETRY_ARCHIVE_SHA,
      "manifest_sha256":RETRY_MANIFEST_SHA,"modules":list(COMPILED_ONLY),
      "source_count":2,"companion_count":14,"accepted_credit":0,
      "target_replays_still_required":3,"files":partial_files})
    original["files"].update(files)
    original["accepted_keys"][TEMPORAL]=receipt["actual_replay_key"]
    original.update(source_count=5,companion_count=35,temporal_dependency_credit=0,
      temporal_dependency_status="restored-original-native-accepted-dependency",
      original_four_native_processes_started=0,temporal_native_verification_performed=False,
      temporal_native_processes_started=0,temporal_original_native_stages=3,
      temporal_original_source_commit=RETRY_HEAD,
      temporal_acceptance_sha256=RETRY_TEMPORAL_RECEIPT_SHA,
      retry_archive_sha256=RETRY_ARCHIVE_SHA,retry_manifest_sha256=RETRY_MANIFEST_SHA)
    record("accepted-imports.json",original)
    assert ledger.read_bytes()==original_ledger
    check_restored_imports()
    check_compiled_only_targets()
    record("original-native-reuse.json",{
      "status":"ORIGINAL_TEMPORAL_ACCEPTANCE_RESTORED_TARGETS_STILL_UNACCEPTED",
      "source_commit":RETRY_HEAD,"archive_sha256":RETRY_ARCHIVE_SHA,
      "manifest_sha256":RETRY_MANIFEST_SHA,"temporal_receipt_sha256":RETRY_TEMPORAL_RECEIPT_SHA,
      "checker_receipt_sha256":RETRY_CHECKER_RECEIPT_SHA,
      "new_temporal_native_stages":0,"compiled_only_modules":list(COMPILED_ONLY),
      "fresh_target":FRESH_MODULE,"ledger_bytes_unchanged":True})

def obtain(url,name,size,pin):
    # The exact original archive is a pinned Git blob in this same checkout.
    # This changes transport only; every byte and member check remains below.
    path=ORIGINAL_PACKET/"original92-actual-evidence.tar.gz"
    if not path.is_file():
        raise RuntimeError("missing pinned original dependency archive")
    if path.stat().st_size!=size or digest(path)!=pin:
        raise RuntimeError("archive identity mismatch: "+name)
    return path

def restore():
    preflight()
    archive=obtain(
      "https://raw.githubusercontent.com/taco-jpg/p196-algorithm/37e939127d4b814595dfe62a9826050ade0133ec/research/checkpoints/serotine92-incoming-predecessor-prefix/evidence/run-51660194844-1/actual-evidence.tar.gz",
      "r95-original92.tar.gz",5577941,
      "2991615f49b52ae2e53d3c7f49d2319641d8d816d97f1756b75af25c734fc8c8")
    pins=json.loads((ORIGINAL_PACKET/"original92_SHA256SUMS.json").read_text())
    bodies={}
    with tarfile.open(archive,"r:gz") as tar:
        for name,pin in pins.items():
            member=tar.getmember(name)
            assert member.isfile()
            fp=tar.extractfile(member)
            assert fp is not None
            data=fp.read()
            assert len(data)==pin["bytes"] and sha(data)==pin["sha256"], name
            bodies[name]=data
    old=json.loads(bodies["verification.json"])
    accept=json.loads(bodies["acceptance.json"])
    dep=json.loads(bodies["dependency-acceptance.json"])
    assert old["status"]=="passed" and old["phases"]["kernel_replay"]["status"]=="passed"
    assert old["source_commit"]==ORIGINAL and old["toolchain"]==TOOLCHAIN
    assert accept["status"]=="passed" and accept["source_commit"]==ORIGINAL
    assert dep["status"]=="freshly-checked-regeneration" and dep["new_mathematical_credit"]==0
    assert dep["ledger_manually_changed"] is False
    assert old["phases"]["kernel_replay"]["accepted_module_keys"][F9]==IMPORT_KEYS[F9]==accept["target_key"]
    assert accept["foundation_key"]==IMPORT_KEYS["P196.Foundations.LychrelDigitSums"]
    assert accept["prefix_key"]==dep["prefix_key"]==IMPORT_KEYS["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]
    for values in [accept["axioms"],dep["observed_axioms"]]:
        assert all(set(v)<={"propext","Classical.choice","Quot.sound"} for v in values.values())
    files={}
    cache_paths=set()
    for module in IMPORT_KEYS:
        for suffix in [".olean",".olean.hash",".ilean",".ilean.hash",".trace"]:
            cache_paths.add(str(Path("lean/.lake/build/lib/lean")/Path(*module.split(".")).with_suffix(suffix)))
        for suffix in [".c",".c.hash"]:
            cache_paths.add(str(Path("lean/.lake/build/ir")/Path(*module.split(".")).with_suffix(suffix)))
    for rel in cache_paths:
        name="actual-files/"+rel
        data=bodies[name]
        target=ROOT/rel
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_bytes(data)
        files[rel]=pins[name]
    for module,key in IMPORT_KEYS.items():
        source=Path("lean")/Path(*module.split(".")).with_suffix(".lean")
        original_source="actual-files/"+str(source)
        assert (ROOT/source).read_bytes()==bodies[original_source]
        files[str(source)]=pins[original_source]
        obj=Path("lean/.lake/build/lib/lean")/Path(*module.split(".")).with_suffix(".olean")
        trace=obj.with_suffix(".trace")
        assert old["source_modules_sha256"][module]==digest(ROOT/source)
        assert sha(TOOLCHAIN.encode()+(ROOT/obj).read_bytes()+(ROOT/trace).read_bytes())==key
    for rel in ["tools/verify.py","tools/lean_source.py","lean/lean-toolchain"]:
        assert (ROOT/rel).read_bytes()==bodies["actual-files/"+rel]
    ledger_bytes=bodies["actual-kernel-replay-ok.json"]
    assert json.loads(ledger_bytes)=={F9:IMPORT_KEYS[F9]}
    witness_files,witness_info,ledger_bytes=restore_witness7(load_lock())
    assert not (set(files)&set(witness_files))
    files.update(witness_files)
    assert len(files)==32
    ledger=ROOT/"lean/.lake/kernel-replay-ok.json"
    ledger.parent.mkdir(parents=True,exist_ok=True)
    ledger.write_bytes(ledger_bytes)
    assert ledger.read_bytes()==ledger_bytes
    prepare_retry_target_cache()
    for module in MODULES:
        assert module not in json.loads(ledger_bytes)
    (EVIDENCE/"restored-original-ledger.json").write_bytes(ledger_bytes)
    olddir=EVIDENCE/"original92"
    olddir.mkdir(exist_ok=True)
    for name in ["verification.json","acceptance.json","dependency-acceptance.json","actual-kernel-replay-ok.json",
                 "prefix-object-recovery-official-replay.json","prefix-object-recovery-imported-audit.json",
                 "target-imported-type-audit.json","official-checker-identity.json"]:
        (olddir/name).write_bytes(bodies[name])
    record("accepted-imports.json",{"status":"PASS","head":git("rev-parse","HEAD").decode().strip(),
        "lock_sha256":digest(LOCK),"original_source_commit":ORIGINAL,
        "archive_sha256":digest(archive),"accepted_keys":{**IMPORT_KEYS,WITNESS:witness_info["actual_replay_key"]},
        "witness7":witness_info,"source_count":4,"companion_count":28,
        "native_processes_started":0,"ledger_generated":False,"ledger_original_sha256":sha(ledger_bytes),"files":files})
    print("R95_CONSUMERS_RESTORED_ORIGINAL_IMPORTS "+json.dumps({**IMPORT_KEYS,WITNESS:witness_info["actual_replay_key"]}))


def audit():
    preflight()
    native_limits()
    check_restored_imports()
    check_compiled_only_targets()
    check_reused_checker()
    for index,target in enumerate(TARGETS):
        source=ROOT/target["audit_path"]
        destination=TEMP/("R95ConsumersImportedAudit"+str(index)+".lean")
        destination.write_bytes(source.read_bytes())
        command=["lake","env","lean","-j1","-DwarningAsError=true",str(destination)]
        raw=run("imported-audit-"+str(index),command,cwd=LEAN)
        pairs=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",raw)
        observed={name:re.findall(r"[A-Za-z_][A-Za-z_0-9.]*",values) for name,values in pairs}
        observed.update({name:[] for name in re.findall(r"'([^']+)' does not depend on any axioms",raw)})
        assert set(observed)==set(target["endpoints"])
        assert all(set(values)<=ALLOWED for values in observed.values())
        record("imported-audit-binding-"+str(index)+".json",{
            "source_sha256":digest(source),"module":target["module"],
            "endpoints":target["endpoints"],"observed_axioms":observed,
            "receipt_sha256":digest(EVIDENCE/("imported-audit-"+str(index)+".json"))})
    check_restored_imports()
    check_compiled_only_targets()
    check_reused_checker()

def post():
    preflight()
    old=check_restored_imports()
    partial=check_compiled_only_targets()
    check_reused_checker()
    actual=json.loads((TEMP/"r95-consumers-verification.json").read_text())
    assert actual["status"]=="passed"
    assert actual["source_commit"]==git("rev-parse","HEAD").decode().strip()
    assert actual["mode"]=="changed" and actual["base"]==BASE
    assert sorted(actual["requested_build_modules"])==sorted(MODULES)
    assert actual["requested_audit_projects"]==[PROJECT]
    replay=actual["phases"]["kernel_replay"]
    assert replay["status"]=="passed" and replay["module_count"]==len(MODULES)
    assert replay["requested_replay_count"]==len(MODULES) and replay["accepted_unchanged_count"]==0
    assert replay["incomplete_count"]==0 and replay["errors"]==[]
    assert set(replay["accepted_module_keys"])==set(MODULES)
    assert actual["phases"]["build"]["status"]=="passed"
    assert actual["phases"]["build"]["selected_module_count"]==len(MODULES)
    assert actual["phases"]["build"]["returncode"]==0
    assert actual["phases"]["axioms"]["endpoint_entries_checked"]==len(ENDPOINTS)
    assert actual["verification_script_sha256"]==digest(ROOT/"tools/verify.py")
    previous=json.loads((EVIDENCE/"restored-original-ledger.json").read_text())
    final_ledger=json.loads((ROOT/"lean/.lake/kernel-replay-ok.json").read_text())
    assert set(final_ledger)==set(previous)|set(MODULES)
    assert all(final_ledger[key]==value for key,value in previous.items())
    target=json.loads((ROOT/REGISTRY).read_text())[PROJECT]
    names=target["endpoints"]
    ax=actual["endpoint_audits"][PROJECT]
    assert ax["requested"]==names and set(ax["observed_axioms"])==set(names)
    assert all(set(v)<={"propext","Classical.choice","Quot.sound"} for v in ax["observed_axioms"].values())
    bindings={}
    for module,source in zip(MODULES,SOURCES):
        assert actual["source_modules_sha256"][module]==digest(ROOT/source)
        obj=ROOT/"lean/.lake/build/lib/lean"/Path(*module.split(".")).with_suffix(".olean")
        trace=obj.with_suffix(".trace")
        key=sha(TOOLCHAIN.encode()+obj.read_bytes()+trace.read_bytes())
        assert actual["phases"]["kernel_replay"]["accepted_module_keys"][module]==key==final_ledger[module]
        bindings[module]={"source_sha256":digest(ROOT/source),"object_sha256":digest(obj),
                         "trace_sha256":digest(trace),"actual_replay_key":key}
    for index,target in enumerate(TARGETS):
        assert json.loads((EVIDENCE/("imported-audit-"+str(index)+".json")).read_text())["returncode"]==0
        audit_binding=json.loads((EVIDENCE/("imported-audit-binding-"+str(index)+".json")).read_text())
        assert audit_binding["source_sha256"]==target["audit_sha256"]
        assert audit_binding["observed_axioms"]=={name:ax["observed_axioms"][name] for name in target["endpoints"]}
    for module in old["accepted_keys"]:
        source=Path("lean")/Path(*module.split(".")).with_suffix(".lean")
        assert actual["source_modules_sha256"][module]==digest(ROOT/source)
    native_logs=TEMP/"r95-consumers-native-logs"
    build_records=[]
    for path in native_logs.glob("native-*.json"):
        value=json.loads(path.read_text())
        if value.get("command")==["lake","build",*sorted(MODULES)] and value.get("cwd")==str(LEAN):
            assert value.get("returncode")==0
            build_records.append(path)
    assert len(build_records)==1, "exactly one canonical target build must be retained"
    build_record=build_records[0]
    build_output="".join(build_record.with_suffix("."+stream+".log").read_text(errors="replace") for stream in ("stdout","stderr"))
    build_output=re.sub(r"\x1b\[[0-?]*[ -/]*[@-~]","",build_output)
    strict_build_log(build_output,[*IMPORT_KEYS,WITNESS,TEMPORAL,*COMPILED_ONLY])
    assert len(re.findall(r"\bBuilt\s+"+re.escape(FRESH_MODULE)+r"(?:\s|$)",build_output))==1
    checker_identity()
    assert digest(LEAN/".lake/lean4checker/.lake/build/bin/lean4checker")==json.loads((EVIDENCE/"official-checker-identity.json").read_text())["executable_sha256"]
    record("accepted-target.json",{"status":"PASS","source_commit":actual["source_commit"],
        "bindings":bindings,"endpoints":names,"observed_axioms":ax["observed_axioms"],
        "old_dependency_credit":0,"old_witness7_credit":0,"old_source_count":5,"old_companion_count":35,"temporal_dependency_credit":0,
        "temporal_dependency_status":"restored-original-native-accepted-dependency",
        "temporal_original_source_commit":RETRY_HEAD,"new_temporal_native_stages":0,
        "original_retry_archive_sha256":RETRY_ARCHIVE_SHA,
        "original_retry_manifest_sha256":RETRY_MANIFEST_SHA,
        "restored_compiled_only_modules":partial["modules"],
        "restored_compiled_only_companions":14,"new_target_compilations":1,
        "first_official_target_replays":3,
        "temporal_original_source_sha256":TEMPORAL_ORIGINAL_SOURCE_SHA,
        "temporal_verified_source_sha256":TEMPORAL_SOURCE_SHA,
        "canonical_report_sha256":digest(TEMP/"r95-consumers-verification.json")})
    print("R95_CONSUMERS_ACCEPTED "+json.dumps(json.loads((EVIDENCE/"accepted-target.json").read_text())))

def collect():
    load_scope(require_frozen=False)
    temporal_source=Path("lean")/Path(*TEMPORAL.split(".")).with_suffix(".lean")
    for rel in [*SOURCES,REGISTRY,temporal_source]:
        if (ROOT/rel).is_file():
            dest=EVIDENCE/rel;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/rel,dest)
    for module in [*MODULES,TEMPORAL]:
        for suffix in [".olean",".olean.hash",".trace",".ilean",".ilean.hash"]:
            rel=Path("lean/.lake/build/lib/lean")/Path(*module.split(".")).with_suffix(suffix)
            if (ROOT/rel).is_file():
                dest=EVIDENCE/rel;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/rel,dest)
        for suffix in [".c",".c.hash"]:
            rel=Path("lean/.lake/build/ir")/Path(*module.split(".")).with_suffix(suffix)
            if (ROOT/rel).is_file():
                dest=EVIDENCE/rel;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/rel,dest)
    ledger=ROOT/"lean/.lake/kernel-replay-ok.json"
    if ledger.is_file(): shutil.copyfile(ledger,EVIDENCE/"actual-kernel-replay-ok.json")
    for name in ["r95-consumers-verification.json","r95-consumers-verification.log"]:
        if (TEMP/name).is_file(): shutil.copyfile(TEMP/name,EVIDENCE/name)
    logs=TEMP/"r95-consumers-native-logs"
    if logs.exists(): shutil.copytree(logs,EVIDENCE/"raw-native-logs",dirs_exist_ok=True)
    for name in ["prepare_consumers_gate.py","capture_consumers_verifier.py","accepted-witness7-lock.json","scope.json","TemporalDependencyAudit.lean.txt"]:
        shutil.copyfile(PACKET/name,EVIDENCE/name)
    for index,target in enumerate(TARGETS):
        shutil.copyfile(ROOT/target["audit_path"],EVIDENCE/("ImportedAudit"+str(index)+".lean.txt"))
    shutil.copyfile(ORIGINAL_PACKET/"original92_SHA256SUMS.json",EVIDENCE/"original92_SHA256SUMS.json")
    record("artifact-bindings.json",{"head":git("rev-parse","HEAD").decode().strip(),"base":BASE,
        "files":{str(p.relative_to(EVIDENCE)):digest(p) for p in EVIDENCE.rglob("*") if p.is_file()}})
    bundle=TEMP/"r95-consumers-evidence.tar.gz"
    with tarfile.open(bundle,"w:gz") as tar:
        for path in sorted(EVIDENCE.rglob("*")):
            if path.is_file(): tar.add(path,arcname=str(path.relative_to(EVIDENCE)),recursive=False)
    raw=bundle.read_bytes()
    print("R95_CONSUMERS_BUNDLE "+json.dumps({"bytes":len(raw),"sha256":sha(raw)}))
    encoded=base64.b64encode(raw).decode()
    for i in range(0,len(encoded),6000): print("R95_CONSUMERS_B64 "+encoded[i:i+6000])

if __name__=="__main__":
    commands={"preflight":preflight,"restore":restore,"audit":audit,"post":post,"collect":collect,"base":base,"recover_temporal":recover_temporal}
    commands[sys.argv[1]]()
