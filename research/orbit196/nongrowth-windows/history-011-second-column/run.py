"""Run one deterministic Lean check against fixed dependencies in a unified tree."""
from pathlib import Path
import hashlib, json, os, resource, shutil, subprocess, sys, time

def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def limit():
    resource.setrlimit(resource.RLIMIT_AS, (8 << 30, 8 << 30))

name, action, tag = sys.argv[1:]
module = "P196.Direct196Nongrowth." + name
base = module.replace(".", "/")
src, obj, audit = base+".lean", base+".olean", "audits/"+name+"Audit.lean"
cmd = ["lean", "-j1", "-DautoImplicit=false", "-DwarningAsError=true", "-DElab.async=false"]
if action == "compile":
    cmd += ["-o", obj, src]
elif action == "audit":
    cmd.append(audit)
elif action == "replay":
    cmd = ["lean4checker", "-v", module]
else:
    raise ValueError(action)
logs = Path("logs")
logs.mkdir(exist_ok=True)
out = logs / (name+"."+action+"."+tag+".json")
assert not out.exists()
inputs = [s.partition("  ")[2] for s in (logs/"inputs.sha256").read_text().splitlines()]
assert all(digest(s[66:]) == s[:64] for s in (logs/"inputs.sha256").read_text().splitlines())
inputs += [src] + ([audit] if action == "audit" else [])
inputs += [str(p) for p in sorted(Path("P196/Direct196Nongrowth").glob("*.olean"))
           if str(p) != obj or action != "compile"]
before = {p:digest(p) for p in inputs}
env = dict(os.environ, LEAN_PATH=str(Path.cwd()))
start = time.monotonic()
try:
    r = subprocess.run(cmd,env=env,capture_output=True,text=True,timeout=1180,preexec_fn=limit)
    code,stdout,stderr = r.returncode,r.stdout,r.stderr
except subprocess.TimeoutExpired as e:
    code,stdout,stderr = 124, (e.stdout or b"").decode(errors="replace"), (e.stderr or b"").decode(errors="replace")
elapsed = time.monotonic()-start
stats = resource.getrusage(resource.RUSAGE_CHILDREN)
unchanged = all(digest(p)==v for p,v in before.items())
report = dict(command=cmd,executable_sha256=digest(shutil.which(cmd[0])),lean_path=".",input_sha256=before,inputs_unchanged=unchanged,
              exit=code,elapsed_seconds=elapsed,max_rss_kib=stats.ru_maxrss,
              object_sha256=digest(obj) if Path(obj).exists() else None,stdout=stdout,stderr=stderr)
out.write_text(json.dumps(report,indent=2)+"\n")
print(out,code,round(elapsed,3),stats.ru_maxrss,unchanged,report["object_sha256"])
print(stdout if action!="replay" or code else stdout[-600:],stderr)
if code or not unchanged:
    failed = Path("failures") / out.stem
    failed.mkdir(parents=True)
    for f in ([audit] if action == "audit" else [src]):
        shutil.copyfile(f,failed/(Path(f).name+".in"))
    sys.exit(1)
