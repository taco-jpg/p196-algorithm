from pathlib import Path
import argparse, hashlib, json, os, shutil, subprocess, time
ROOT=Path(__file__).resolve().parent
WORK=Path("/workspace/scratch/2636d75f0462")
BASE=Path("/workspace/scratch/p196-387-I-six-J-native-v110")
LEAN="/tmp/lean-4.19.0-linux/bin/lean"
CHECKER="/workspace/scratch/b18db2e8ff6b/work/checker/lean4checker"
MODULE="TenNineElevenPrefixExclusion"
SOURCE=ROOT/(MODULE+".lean")
OBJECT=ROOT/"objects"/(MODULE+".olean")
SPECS=[]
for name in ["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]:
    rel=Path(*name.split("."))
    SPECS.append((name,BASE/"sources"/rel.with_suffix(".lean"),BASE/"objects"/rel.with_suffix(".olean")))
for name,folder in [("PFiveFourFifteenNineGrowing","p5_growing"),("PFiveFourFifteenNineCanonical","p5_growing"),("P5GrowingWidthBounds","p5_width")]:
    SPECS.append((name,WORK/folder/(name+".lean"),WORK/folder/(name+".olean")))
SPECS.append(("P196.Direct196Nongrowth.FourteenNineFiveQParents",WORK/"p5_qparents/FourteenNineFiveQParents.lean",WORK/"p5_qparents/objects/P196/Direct196Nongrowth/FourteenNineFiveQParents.olean"))
for name,src,obj in [
    ("P196.Direct196Nongrowth.ThreeTwelveFiveObstruction", "p5_terminal/sources/P196/Direct196Nongrowth/ThreeTwelveFiveObstruction.lean", "p5_terminal/objects/P196/Direct196Nongrowth/ThreeTwelveFiveObstruction.olean"),
    ("P196.Direct196Nongrowth.SevenFourTwelveRParents", "p5_rparents/SevenFourTwelveRParents.lean", "p5_rparents/objects/P196/Direct196Nongrowth/SevenFourTwelveRParents.olean"),
    ("P196.Direct196Nongrowth.FiveFourFifteenIncomingGrowing", "p5_incoming/sources/P196/Direct196Nongrowth/FiveFourFifteenIncomingGrowing.lean", "p5_incoming/objects/P196/Direct196Nongrowth/FiveFourFifteenIncomingGrowing.olean"),
    ("P5GrowingThreeRowChain", "p5_chain/P5GrowingThreeRowChain.lean", "p5_chain/objects/P5GrowingThreeRowChain.olean"),
    ("P5AfterFiveExclusion", "p5_cut/P5AfterFiveExclusion.lean", "p5_cut/P5AfterFiveExclusion.olean")
]:
    SPECS.append((name,WORK/src,WORK/obj))
SPECS.append(("P5AllTime196Exclusion",WORK/"p5_alltime/P5AllTime196Exclusion.lean",WORK/"p5_alltime/objects/P5AllTime196Exclusion.olean"))
for name in ["FirstThreePrefixPredecessors", "FirstThreePrefixExclusion"]:
    module="P196.Direct196Nongrowth."+name
    rel=Path(*module.split("."))
    SPECS.append((module,WORK/"p5_prefix/sources"/rel.with_suffix(".lean"),WORK/"p5_prefix/objects"/rel.with_suffix(".olean")))
SPECS.append(("P5AllTimePrefix196",WORK/"p5_alltime_prefix/P5AllTimePrefix196.lean",WORK/"p5_alltime_prefix/objects/P5AllTimePrefix196.olean"))
SPECS.append(("P196.Direct196Nongrowth.TenZeroNineThirdGrowingBound",Path("/workspace/scratch/p196-387-ten-nine-eleven-high-native-v115/sources/P196/Direct196Nongrowth/TenZeroNineThirdGrowingBound.lean"),Path("/workspace/scratch/p196-387-ten-nine-eleven-high-native-v115/objects/P196/Direct196Nongrowth/TenZeroNineThirdGrowingBound.olean")))
SPECS.append(("P196.Direct196Nongrowth.TenNineElevenFirstThreeInverse",WORK/"o10911_prefix/sources/P196/Direct196Nongrowth/TenNineElevenFirstThreeInverse.lean",WORK/"o10911_prefix/objects/P196/Direct196Nongrowth/TenNineElevenFirstThreeInverse.olean"))
def ident(p):
    p=Path(p); b=p.read_bytes()
    return {"path":str(p),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def providers():
    return [{"module":n,"source":ident(s),"object":ident(o)} for n,s,o in SPECS]
parser=argparse.ArgumentParser()
parser.add_argument("kind",choices=["compile","replay","audit"])
parser.add_argument("tag")
args=parser.parse_args()
for folder in ["logs","history","objects"]:(ROOT/folder).mkdir(exist_ok=True)
for name,src,obj in SPECS:
    dst=ROOT/"objects"/Path(*name.split(".")).with_suffix(".olean")
    dst.parent.mkdir(parents=True,exist_ok=True)
    if not dst.exists():dst.symlink_to(obj)
env=os.environ.copy()
env["LEAN_PATH"]=str(ROOT/"objects")
env["PATH"]="/tmp/lean-4.19.0-linux/bin:"+env.get("PATH","")
env["LEAN_NUM_THREADS"]="1"
before=providers()
if args.kind=="compile":
    snapshot=ROOT/"history"/(args.tag+".lean.txt")
    if snapshot.exists():raise RuntimeError("Refusing duplicate snapshot")
    shutil.copy2(SOURCE,snapshot)
    argv=[LEAN,"-j1","-DautoImplicit=false","-DwarningAsError=true","-DElab.async=false","-o",str(OBJECT),str(SOURCE)]
elif args.kind=="replay":argv=[CHECKER,"-v",MODULE]
else:argv=[LEAN,"-j1","-DautoImplicit=false","-DwarningAsError=true","-DElab.async=false",str(ROOT/"ImportedAudit.lean")]
meta={"kind":args.kind,"tag":args.tag,"argv":argv,"cwd":str(ROOT),"environment":{"LEAN_PATH":env["LEAN_PATH"],"PATH":env["PATH"],"LEAN_NUM_THREADS":env["LEAN_NUM_THREADS"]},"source":ident(SOURCE),"providers_before":before,"object_before":ident(OBJECT) if OBJECT.exists() else None,"started_unix":time.time()}
(ROOT/"logs"/(args.tag+".started.json")).write_text(json.dumps(meta,indent=2)+"\n")
start=time.monotonic()
with (ROOT/"logs"/(args.tag+".stdout.log")).open("wb") as out,(ROOT/"logs"/(args.tag+".stderr.log")).open("wb") as err:
    try:
        p=subprocess.run(argv,cwd=ROOT,env=env,stdout=out,stderr=err,timeout=180)
        code=p.returncode
    except subprocess.TimeoutExpired:code="TIMEOUT"
meta.update({"exit_code":code,"wall_seconds":time.monotonic()-start,"providers_after":providers(),"object_after":ident(OBJECT) if OBJECT.exists() else None})
meta["providers_unchanged"]=meta["providers_before"]==meta["providers_after"]
if args.kind!="compile":meta["object_unchanged"]=meta["object_before"]==meta["object_after"]
(ROOT/"logs"/(args.tag+".result.json")).write_text(json.dumps(meta,indent=2)+"\n")
print(json.dumps({k:meta[k] for k in ["kind","tag","exit_code","wall_seconds","providers_unchanged"]}))
print((ROOT/"logs"/(args.tag+".stdout.log")).read_text())
print((ROOT/"logs"/(args.tag+".stderr.log")).read_text())
