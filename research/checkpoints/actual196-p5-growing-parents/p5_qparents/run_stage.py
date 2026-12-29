from pathlib import Path
import argparse, hashlib, json, os, shutil, subprocess, time
ROOT = Path(__file__).resolve().parent
PROVIDERS = Path("/workspace/scratch/p196-387-I-six-J-native-v110")
LEAN = "/tmp/lean-4.19.0-linux/bin/lean"
CHECKER = "/workspace/scratch/b18db2e8ff6b/work/checker/lean4checker"
MODULE = "P196.Direct196Nongrowth.FourteenNineFiveQParents"
SOURCE = ROOT / "FourteenNineFiveQParents.lean"
OBJECT = ROOT / "objects/P196/Direct196Nongrowth/FourteenNineFiveQParents.olean"
def ident(p):
    p=Path(p); b=p.read_bytes()
    return {"path":str(p),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def providers():
    out=[]
    for name in ["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]:
        rel=Path(*name.split("."))
        out.append({"module":name,"source":ident(PROVIDERS/"sources"/rel.with_suffix(".lean")),"object":ident(PROVIDERS/"objects"/rel.with_suffix(".olean"))})
    return out
parser=argparse.ArgumentParser()
parser.add_argument("kind",choices=["compile","replay","audit"])
parser.add_argument("tag")
args=parser.parse_args()
(ROOT/"logs").mkdir(exist_ok=True)
(ROOT/"history").mkdir(exist_ok=True)
OBJECT.parent.mkdir(parents=True,exist_ok=True)
for name in ["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]:
    rel=Path(*name.split(".")).with_suffix(".olean")
    dst=ROOT/"objects"/rel
    dst.parent.mkdir(parents=True,exist_ok=True)
    if not dst.exists():dst.symlink_to(PROVIDERS/"objects"/rel)
env=os.environ.copy()
env["LEAN_PATH"]=str(ROOT/"objects")
env["PATH"]="/tmp/lean-4.19.0-linux/bin:"+env.get("PATH","")
before=providers()
if args.kind=="compile":
    snapshot=ROOT/"history"/(args.tag+".lean.txt")
    if snapshot.exists():raise RuntimeError("Refusing duplicate stage snapshot")
    shutil.copy2(SOURCE,snapshot)
    argv=[LEAN,"-j1","-DautoImplicit=false","-DwarningAsError=true","-DElab.async=false","-o",str(OBJECT),str(SOURCE)]
elif args.kind=="replay":
    argv=[CHECKER,"-v",MODULE]
else:
    argv=[LEAN,"-j1","-DautoImplicit=false","-DwarningAsError=true","-DElab.async=false",str(ROOT/"ImportedAudit.lean")]
meta={"kind":args.kind,"tag":args.tag,"argv":argv,"cwd":str(ROOT),"environment":{"LEAN_PATH":env["LEAN_PATH"],"PATH":env["PATH"]},"source":ident(SOURCE),"providers_before":before,"object_before":ident(OBJECT) if OBJECT.exists() else None,"started_unix":time.time()}
(ROOT/"logs"/(args.tag+".started.json")).write_text(json.dumps(meta,indent=2)+"\n")
start=time.monotonic()
with (ROOT/"logs"/(args.tag+".stdout.log")).open("wb") as out,(ROOT/"logs"/(args.tag+".stderr.log")).open("wb") as err:
    try:
        p=subprocess.run(argv,cwd=ROOT,env=env,stdout=out,stderr=err,timeout=180)
        code=p.returncode
    except subprocess.TimeoutExpired:
        code="TIMEOUT"
meta.update({"exit_code":code,"wall_seconds":time.monotonic()-start,"providers_after":providers(),"object_after":ident(OBJECT) if OBJECT.exists() else None})
meta["providers_unchanged"]=meta["providers_before"]==meta["providers_after"]
if args.kind!="compile":meta["object_unchanged"]=meta["object_before"]==meta["object_after"]
(ROOT/"logs"/(args.tag+".result.json")).write_text(json.dumps(meta,indent=2)+"\n")
print(json.dumps({k:meta[k] for k in ["kind","tag","exit_code","wall_seconds","providers_unchanged"]}))
print((ROOT/"logs"/(args.tag+".stdout.log")).read_text())
print((ROOT/"logs"/(args.tag+".stderr.log")).read_text())
