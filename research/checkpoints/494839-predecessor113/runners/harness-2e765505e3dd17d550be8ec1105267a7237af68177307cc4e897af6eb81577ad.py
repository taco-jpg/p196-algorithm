import hashlib, json, os, re, resource, subprocess, time
from pathlib import Path
root=Path("/workspace/scratch/494839441414")
work=Path("/workspace/scratch/494839441414/cp99_root")
src=work/"src"/"P196"/"W20ScalarT240"
out=work/"lib"/"lean"/"P196"/"W20ScalarT240"
src.mkdir(parents=True,exist_ok=True)
out.mkdir(parents=True,exist_ok=True)
name=os.environ["P196_DIAGNOSTIC_TARGET"]
if name not in ("Terminal20TwelvePhase36Sixth","Terminal31N12GoodLateTrees","Terminal31N12GoodLateStep31","Terminal31N12GoodLateStep32","Terminal31N12GoodLateStep33","Terminal31N12GoodLateStep34","Terminal31N12GoodLateStep35","Terminal20TwelveDeepPhase31Profile","Terminal22N12GoodElevenTrees","Terminal22N12GoodElevenSeed","Terminal22N12GoodElevenStep22","Terminal22N12GoodElevenStep23","Terminal22N12GoodElevenStep24","Terminal22N12GoodElevenStep25","Terminal22N12GoodElevenStep26","Terminal22N12GoodElevenStep27","Terminal22N12GoodElevenStep28","Terminal22N12GoodElevenStep29","Terminal22N12GoodElevenStep30","Terminal20TwelvePhase36Profile","Terminal20TwelveGuardedPairs","Terminal22N12BadElevenCut","Terminal31N12ThirdCarryCut","Terminal20TwelvePhase31Profile","Terminal27N12Phase31Support","Terminal20TwelvePhase27Prefix","Terminal22N12Phase27Support","Terminal22N12BadElevenPhase29Support","Terminal22N12BadElevenStep28","Terminal22N12BadElevenStep27","Terminal22N12BadElevenStep26","Terminal22N12BadElevenStep25","Terminal22N12BadElevenStep24","Terminal22N12BadElevenStep23","Terminal22N12BadElevenStep22","Terminal22N12BadElevenSeedSupport","Terminal22N12BadElevenTrees","Terminal20TwelveGuardedTenth","Terminal22N12DepthElevenTo36Probe","Terminal36N12DepthSevenTo53Probe","Terminal21N12BadTenthCut","Terminal21N12BadPhase29Support","Terminal21N12BadTenthLevels","Terminal20N12DepthElevenTo36Probe","Terminal22ElevenGuardedCut","Terminal22ElevenGuardedLevels","Terminal22ElevenPhase30Support","Terminal22ElevenGuardedExclusion","Terminal22To53NewDepthElevenProbe","Terminal17Z14PositiveTwelfthProfiles","Terminal17Z14PositiveTwelfthSupport","Terminal20FourteenZ14PositiveProfile","Terminal16Z14TwoCorner","Terminal16E15NextActualCut","Terminal16E15NextSourceCut","Terminal17EightNextActualCut","Terminal17EightNextScalarCut","Terminal21NineNextZeroProfile","Terminal22InteriorNinePathProbe","Terminal22LowPhysicalPathProbe","Terminal20FourteenPhase36Refinement","Terminal24NineHighForwardGuard","Terminal24NineHighPathProbe","Terminal22NineStationaryCoupling","Terminal16EightOutputSources","Terminal21FourteenPhase27Guard","Terminal21HighCarryToTwentySevenProbe","Terminal21HighCarryToTwentyFiveProbe","Terminal21FourteenForwardPrefix","Terminal21FourteenPrefixProbe","Terminal20FourteenUniformZeroCarry","Terminal18ThreeTwelveNextBound","Terminal20FourteenSevenZeroSource","Terminal16EleventhElevenSources","Terminal20FourteenSixNextZeroCarry","Terminal20FourteenSixZeroHighProfile","Terminal20FourteenSixNextCut","Terminal16EleventhThreeTwelveBound","Terminal17FourteenEleventhAffine","Terminal18FourteenEleventhSources","Terminal20ThreeThreeLowTwelveEleventh","Terminal16NeutralNineBalance","Terminal20ThreeThreeLowTwelveTenth","Terminal17LowTwelveBackward","Terminal20LowTwelveSources","Terminal20LowTwelveSupport","Terminal20ThreeThreeLowFourteenEleventh","Terminal20ThreeThreeLowFourteenTenth","Terminal17LowTenthBackward","Terminal20LowTenthUpper","Terminal20LowTenthUpperSupport","Terminal20ThreeThreeLowTenthProfile","Terminal16LowTenthSupport","Terminal16LowTenthProfile","Terminal20ThreeThreeLowNinthProfile","Terminal16LowNinthSupport","Terminal16LowNinthDomain","Terminal17LowNinthFromTwenty","Terminal17LowFirstEight","Terminal20ThreeThreeHighNinthCut","Terminal16NinthThreeTwelveCut","Terminal18HighNinthShiftSupport","Terminal17HighNinthFromTwenty","Terminal17HighFirstEight","Terminal18HighNinthSupport","Terminal18LowFirstSixCorrelation","Terminal18HighFirstSix","Terminal20ThreeFiveFourteenLowCoreSupport","Terminal20ThreeFiveFourteenLowCore","Terminal20ThreeThreeFourteenTail"):
    raise RuntimeError("unexpected target")
instrumented=os.environ.get("P196_DIAGNOSTIC_TRACE")=="1"
if instrumented:
    target=src/(name+".lean")
    body=target.read_text()
    def marker(match):
        return '#eval IO.FS.writeFile "/dev/shm/p196_root_support_494839/progress.txt" "BEGIN '+match.group(2)+'"\n\n'+match.group(0)
    body=re.sub(r'^(private )?theorem (\w+)',marker,body,flags=re.MULTILINE)
    body=body.replace("#print axioms",'#eval do\n  IO.println "ALL_THEOREMS_FINISHED"\n  (← IO.getStdout).flush\n\n#print axioms')
    target.write_text(body)
binary="/workspace/scratch/efe76f9f3d86/manager181/local_runtime_recovery_0412/owned_instance_v2/runtime/toolchain/bin/lean"
env=dict(os.environ)
cache=root/"runtime_diagnostic_accepted50_51834259328"/"lib"/"lean"
accepted=list(cache.rglob("*.olean"))
if len(accepted)!=50:
    raise RuntimeError("accepted diagnostic closure must contain exactly50 oleans")
for path in accepted:
    dest=work/"lib"/"lean"/path.relative_to(cache)
    dest.parent.mkdir(parents=True,exist_ok=True)
    if not dest.exists():
        dest.symlink_to(path)
env["LEAN_PATH"]=str(work/"lib"/"lean")
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
source_hash_before=hashlib.sha256((src/(name+".lean")).read_bytes()).hexdigest()
runner_bytes=Path(__file__).read_bytes()
runner_hash=hashlib.sha256(runner_bytes).hexdigest()
runner_copy=work/("harness-"+runner_hash+".py")
if not runner_copy.exists(): runner_copy.write_bytes(runner_bytes)
start=time.monotonic()
for suffix in (".log",".run.json"):
    prior=work/(name+suffix)
    if prior.exists():
        prior.rename(work/(name+".attempt00"+suffix))
attempt=1+max([int(m.group(1)) for p in work.glob(name+".attempt*") if (m:=re.match(re.escape(name)+r"\.attempt(\d+)",p.name))]+[0])
stem=name+".attempt"+str(attempt).zfill(2)
log=work/(stem+".log")
status=None
with log.open("wb") as f:
    try:
        p=subprocess.run([binary,"--profile","-j","1","-o",str(out/(name+".olean")),"P196/W20ScalarT240/"+name+".lean"],
            cwd=work/"src",env=env,stdout=f,stderr=subprocess.STDOUT,timeout=1200,preexec_fn=limits)
        status=p.returncode
    except subprocess.TimeoutExpired:
        status="TIMEOUT_1200"
usage=resource.getrusage(resource.RUSAGE_CHILDREN)
record={"module":"P196.W20ScalarT240."+name,"exit_code":status,"runner_sha256":runner_hash,"runner_snapshot":str(runner_copy),"source_sha256_before":source_hash_before,"source_unchanged_during_run":source_hash_before==hashlib.sha256((src/(name+".lean")).read_bytes()).hexdigest(),"elapsed_seconds":time.monotonic()-start,
    "peak_rss_kib":usage.ru_maxrss,"child_user_seconds":usage.ru_utime,"child_system_seconds":usage.ru_stime,
    "inherited_cpu_rlimit":resource.getrlimit(resource.RLIMIT_CPU),"diagnostic_lean_memory_mb":None,
    "diagnostic_command_markers":instrumented,"actual_source_sha256":hashlib.sha256((src/(name+".lean")).read_bytes()).hexdigest(),
    "source":str(src/(name+".lean")),"output":str(out/(name+".olean")),"log":str(log),
    "accepted_foundation_compiles":0,"accepted_foundation_replays":0,"distribution_provenance":"unauthenticated reportedLean4.19",
    "canonical_acceptance":False,"bounds":{"seconds":1200,"address_space_bytes":6*1024**3}}
(work/(stem+".run.json")).write_text(json.dumps(record,indent=2)+"\n")
print(json.dumps(record))
text=log.read_text()
print(text if len(text)<12000 else "\n".join(line for line in text.splitlines() if ": error:" in line or "axioms" in line))

