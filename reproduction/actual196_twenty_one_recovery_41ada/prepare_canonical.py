"""Recover pinned inputs and freeze the canonical proof sources."""
from pathlib import Path
import base64,gzip,hashlib,json,os,re,subprocess,sys
ROOT=Path(__file__).resolve().parents[2]
PKG=Path(__file__).resolve().parent
WORK=Path(os.environ["RUNNER_TEMP"])/"p196_twenty_one_recovery"
SLICE=WORK/"defect_research/twenty_one_state_slice"
PROJECT="Actual196TwentyOneStateLowerBound"
REPORT=ROOT/"reports/research"/PROJECT
NATIVE="35928a26f15e4ba6f9368d2785b8ec28d20620eb"
BASE="0409bfc07c294fedce1efb1ea9cdbd6d319e76ce"
PREFIX="reproduction/actual196_ice21_continuation_41ada/"
BRANCH="research/41ada-actual196-minimum-twenty-one"
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def require(ok,msg):
    if not ok:raise RuntimeError(msg)
def git(*args):return subprocess.check_output(["git",*args],cwd=ROOT)
def write(path,data):
    path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists():require(path.read_bytes()==data,"Unequal existing bytes: "+str(path))
    else:path.write_bytes(data)
def js(path,value):write(path,(json.dumps(value,indent=2)+"\n").encode())
require(os.environ["GITHUB_REF_NAME"]==BRANCH,"Wrong branch")
if (REPORT/"publication_manifest.json").is_file():
    saved=json.loads((REPORT/"publication_manifest.json").read_text())
    require(saved["source_count"]==8 and saved["audited_endpoint_count"]==24,"Retained scope differs")
    require(sha((REPORT/"certificate.json").read_bytes())=="171f1b318f51d2040f92f56d85f51c9a87949aeafdc96abd5a7c7f6f03061d12","Retained certificate differs")
    for row in saved["modules"]:
        raw=(ROOT/row["path"]).read_bytes()
        require(sha(raw)==row["source_sha256"] and blob(raw)==row["git_blob"],"Retained source differs")
    print("Retained exact source packet already present; no recovery repeated.")
    sys.exit(0)
require(not WORK.exists(),"Existing recovery output retained")
SLICE.mkdir(parents=True)
manifest=json.loads(git("show",NATIVE+":"+PREFIX+"manifest.json"))
for path,name,pin in [
 ("native_artifact_recovery/continuation/actual196_after_actions4589_short19_samples.json","samples.json","2e1c52854d1b51219c3d731efc3bc835ac20eecef5ef797794ba0848ef1b47c8"),
 ("defect_research/actual196_twenty_prefix_certificate.json","base.json","50ca9bb6c4347103e1f828e462e317ffe68f5ee31b364abcd72f6d407a2ac4fb")]:
    row=next(r for r in manifest["files"] if r["path"]==path)
    encoded=git("show",NATIVE+":"+PREFIX+row["payload"])
    require(sha(encoded)==row["payload_sha256"],"Encoded input differs")
    raw=gzip.decompress(base64.b64decode(encoded))
    require(len(raw)==row["bytes"] and sha(raw)==row["sha256"]==pin,"Decoded input differs")
    write(WORK/name,raw)
subprocess.run([sys.executable,str(PKG/"recover_certificate.py"),
 "--retained",str(PKG/"retained_data.json"),"--samples",str(WORK/"samples.json"),
 "--base",str(WORK/"base.json"),"--original-extractor",str(PKG/"original_extractor.py"),
 "--outdir",str(SLICE)],check=True,cwd=ROOT)
require(sha((SLICE/"certificate.json").read_bytes())=="171f1b318f51d2040f92f56d85f51c9a87949aeafdc96abd5a7c7f6f03061d12","Recovery pin differs")
write(SLICE/"generate_negatives.py",(PKG/"generate_negative_sources.py").read_bytes())
require(sha((SLICE/"generate_negatives.py").read_bytes())=="aa6827c72f9ae87cea884d89108c9c4b76239f9a0e92d9249ee6d3c8365d5991","Negative generator differs")
subprocess.run([sys.executable,str(SLICE/"generate_negatives.py")],check=True,cwd=WORK)

GENERATED=WORK/"research/lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound"
subprocess.run([sys.executable,str(PKG/"restore_comparisons_data.py"),
 "--certificate",str(SLICE/"certificate.json"),"--outdir",str(GENERATED)],check=True,cwd=ROOT)
expected_sha={
 "NegativeParts/Part01.lean":"820035899ae3a52fae64487495c276c7d56280eef304b63c44eb5ea7eb11164b",
 "NegativeParts/Part02.lean":"9c2ed1ed30a83bc58db7aa3148204f229aabc327c06113800079ad0e16a6b732",
 "NegativeParts/Part03.lean":"1fef482a671dd7abc3e517867725d9e619424d90a97702524ccf9b7049f17f12",
 "Negatives.lean":"6185c718e6d2c8979b08819d05a5e6fa4fffe76067ead35cf33bd847b0472083",
 "ComparisonsData.lean":"4b45acc2035e3cb3de78613131b06ae40f493fcac4d1ff73247fbd8db86996f7"}
canonical=ROOT/"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound"
for name,pin in expected_sha.items():
    raw=(GENERATED/name).read_bytes()
    require(sha(raw)==pin,"Generated source differs: "+name)
    write(canonical/name,raw)
expected_blobs={"Coverage.lean":"654a03806ea3add566424223e6d8ef53fc6c8c47",
 "Comparisons.lean":"b03c79c9b9bc14ac3d725e6c674292442e6b781e",
 "MinimumStates.lean":"b660fef0e19470f497212e71d0f699754a2a98dc"}
for name,pin in expected_blobs.items():
    require(blob((canonical/name).read_bytes())==pin,"Retained source differs: "+name)
paths=sorted(canonical.rglob("*.lean"))
require(len(paths)==8,"Unexpected source count")
sources=[];endpoint_modules={};endpoints=[];new_modules=set()
for path in paths:
    raw=path.read_bytes();text=raw.decode()
    module=str(path.relative_to(ROOT/"lean").with_suffix("")).replace("/",".")
    ns=re.findall(r"^namespace (\S+)",text,re.M)
    require(len(ns)==1,"Unexpected source namespace")
    owned=[]
    for name in re.findall(r"^#print axioms (\S+)",text,re.M):
        short=name.split(".")[-1]
        require(re.search(r"^(?:private )?(?:theorem|def) "+re.escape(short)+r"\b",text,re.M),"Borrowed endpoint")
        owned.append(name if name.startswith("Agent104.") else ns[0]+"."+name)
    require(owned,"No audit endpoints")
    sources.append(dict(module=module,path=str(path.relative_to(ROOT)),
        source_sha256=sha(raw),git_blob=blob(raw),endpoints=owned))
    new_modules.add(module);endpoints+=owned
    endpoint_modules.update({name:module for name in owned})
require(len(endpoints)==len(set(endpoints))==24,"Unexpected audit scope")
pins={};pending=[]
for path in paths:pending+=re.findall(r"^import (P196\.\S+)",path.read_text(),re.M)
while pending:
    module=pending.pop()
    if module in new_modules or module in pins:continue
    path="lean/"+module.replace(".","/")+".lean"
    raw=(ROOT/path).read_bytes()
    expected=git("rev-parse",BASE+":"+path).decode().strip()
    require(blob(raw)==expected,"Canonical dependency changed: "+path)
    pins[module]=dict(module=module,path=path,source_sha256=sha(raw),git_blob=expected)
    pending+=re.findall(r"^import (P196\.\S+)",raw.decode(),re.M)
registry={PROJECT:dict(id=PROJECT,title="At least21 total states for an actual196 folded invariant",
 scope="Original Closed/Safe/actual196-seed hypotheses; no invariant existence or P196 resolution.",
 roots=["P196.FoldedDFAMonitor.TwentyOneStateLowerBound.MinimumStates"],
 modules=[s["module"]for s in sources],endpoints=endpoints,endpoint_modules=endpoint_modules)}
js(ROOT/("lean/registry.d/"+PROJECT+".json"),registry)
js(REPORT/"source_manifest.json",dict(schema="p196-compact21-recovered-sources-v1",
 status="RECOVERED_SOURCE_PENDING_CANONICAL_VERIFICATION",sources=sources,
 module_count=8,endpoint_count=24,certificate_sha256="171f1b318f51d2040f92f56d85f51c9a87949aeafdc96abd5a7c7f6f03061d12",
 minimum_states_proof_repair="Replace unsupported by_contra with by_cases; statement unchanged.",
 new_trajectories=0,new_solver_calls=0))
js(REPORT/"canonical_dependency_pins.json",dict(existing_certificate_closure=list(pins.values())))
js(REPORT/"publication_manifest.json",dict(schema="p196-source-publication-manifest-v1",
 project=PROJECT,source_count=8,audited_endpoint_count=24,modules=sources,
 source_manifest_sha256=sha((REPORT/"source_manifest.json").read_bytes()),
 existing_dependency_pins_sha256=sha((REPORT/"canonical_dependency_pins.json").read_bytes()),
 mathematical_status="P196_UNRESOLVED",full_repository_gate_claim=False))
for name in ["certificate.json","recovery_receipt.json","negative_sources_manifest.json"]:
    write(REPORT/name,(SLICE/name).read_bytes())
write(REPORT/"README.md",("# Actual196 twenty-one-state lower bound\n\n"
 "Eight recovered Lean sources and 24 owned audit endpoints are pending canonical verification. No P196 resolution or satisfying invariant is claimed.\n\n"
 "The compact contradiction reuses the existing 20-prefix certificate and ShortExtension19. It uses 76 common-suffix comparisons, 74 negative heads, 43 newly formalized saved chains, and one physical transition. It assumes only original Closed/Safe and actual196-seed acceptance. Recovery generates no trajectories or solver queries.\n").encode())
subprocess.run(["git","config","user.name","github-actions[bot]"],check=True,cwd=ROOT)
subprocess.run(["git","config","user.email","41898282+github-actions[bot]@users.noreply.github.com"],check=True,cwd=ROOT)
subprocess.run(["git","add","--","lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound",
 "lean/registry.d/"+PROJECT+".json","reports/research/"+PROJECT],check=True,cwd=ROOT)
subprocess.run(["git","commit","-m","Recover exact compact twenty-one-state certificate and freeze eight Lean sources"],check=True,cwd=ROOT)
subprocess.run(["git","push","origin","HEAD:refs/heads/"+BRANCH],check=True,cwd=ROOT)
print(json.dumps(dict(status="EXACT_SOURCES_RECOVERED_PROOF_PENDING",modules=8,endpoints=24,
 negative_heads=74,old_proofs_reused=31,new_saved_chains=43,new_trajectory_steps=0)))
