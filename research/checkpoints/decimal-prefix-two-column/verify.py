"""One bounded compile, exact-object kernel replay and imported endpoint audit."""
from pathlib import Path
import os, subprocess, hashlib, time, re, sys, shutil
mod=sys.argv[1]
src=Path(mod+".lean")
lib=Path(os.environ["LEAN_PATH"])
obj=lib/(mod+".olean")
ev=Path("evidence")
attempt=Path("attempts")
i=1
while (ev/(mod+f".{i}.log")).exists(): i+=1
tag=f"{mod}.{i}"
log=ev/(tag+".log")
audit=Path(mod+"Audit.lean")
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def run(cmd,record):
    start=time.monotonic()
    with log.open("a") as file:
        print("command: "+" ".join(cmd),file=file,flush=True)
        proc=subprocess.run(cmd,stdout=file,stderr=subprocess.STDOUT,timeout=1200)
        print("exit:",proc.returncode,"elapsed:",round(time.monotonic()-start,3),file=file)
        for p in record:
            if p.exists(): print(p.name,sha(p),file=file)
    if proc.returncode:
        shutil.copyfile(src,attempt/(tag+".lean.txt"))
        if audit.exists():shutil.copyfile(audit,attempt/(tag+".audit.lean.txt"))
        print(log.read_text()[:4200])
        sys.exit(proc.returncode)
src0=sha(src)
log.write_text(f"{src.name} {src0}\n")
run(["lean","--trust=0","-j1","-DElab.async=false","-DwarningAsError=true","-o",str(obj),src.name],[src,obj])
original=sha(obj)
run([os.environ["CHECKER"],mod],[src,obj])
assert sha(obj)==original and sha(src)==src0
ns="PrefixCycleLift.TwoColumn"
names=re.findall(r"^(?:def|theorem|structure|inductive)\s+(\w+)",src.read_text(),re.M)
audit.write_text("import "+mod+"\n"+"\n".join("#check "+ns+"."+n+"\n#print axioms "+ns+"."+n for n in names)+"\n")
run(["lean","--trust=0","-j1","-DElab.async=false","-DwarningAsError=true",audit.name],[src,obj,audit])
s=log.read_text()
assert len(names)==s.count("depends on axioms")+s.count("does not depend on any axioms")
assert all(set(g.replace(" ","").split(","))<={"propext","Classical.choice","Quot.sound"} for g in re.findall(r"depends on axioms: \[([^\]]*)\]",s))
assert sha(obj)==original and sha(src)==src0
print("checked",mod,len(names),src0,original,log)

