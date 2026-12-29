#!/usr/bin/env python3
"""Observe only the selected new native driver's descendants; never change its gates."""
import argparse,hashlib,json,os,pathlib,subprocess,sys,time
P=pathlib.Path
def identity(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(("blob "+str(len(b))+"\0").encode()+b).hexdigest()}
def pin(path,want):
 got=identity(P(path).read_bytes())
 for k in ("bytes","sha256","git_blob"):
  if got[k]!=want[k]: raise RuntimeError("Observer identity mismatch "+str(path)+" "+k)
 return got
ap=argparse.ArgumentParser();ap.add_argument("--plan",required=True);ap.add_argument("--out",required=True);a=ap.parse_args()
plan=json.loads(P(a.plan).read_text());cfg=plan["resource_observer"]
pin(__file__,cfg["identity"]);pin(cfg["driver_path"],cfg["driver_identity"])
obs=P(a.out+".resource-observations.jsonl");final=P(a.out+".resource-summary.json")
if obs.exists() or final.exists(): raise RuntimeError("Existing observation output")
started=time.time();ticks=os.sysconf("SC_CLK_TCK")
p=subprocess.Popen([sys.executable,cfg["driver_path"],"--plan",a.plan,"--out",a.out])
rows=0;errors=[];peak_rss={};peak_cpu={}
def snapshot():
 proc={}
 for d in P("/proc").iterdir():
  if not d.name.isdigit(): continue
  try:
   raw=(d/"stat").read_text();f=raw[raw.rfind(")")+2:].split()
   proc[int(d.name)]=(int(f[1]),f,d)
  except (OSError,ValueError,IndexError): pass
 selected={p.pid};changed=True
 while changed:
  changed=False
  for pid,(ppid,f,d) in proc.items():
   if ppid in selected and pid not in selected: selected.add(pid);changed=True
 out=[]
 for pid in sorted(selected):
  if pid not in proc: continue
  ppid,f,d=proc[pid]
  try:
   args=[x.decode(errors="replace") for x in (d/"cmdline").read_bytes().split(b"\0") if x]
   fields={}
   for line in (d/"status").read_text().splitlines():
    key,_,value=line.partition(":")
    if key in ("Name","State","VmRSS","VmHWM","VmSize","VmPeak","Threads"):fields[key]=value.strip()
   cpu=(int(f[11])+int(f[12]))/ticks
   rss=int(f[21])*os.sysconf("SC_PAGE_SIZE")
   peak_rss[pid]=max(peak_rss.get(pid,0),rss);peak_cpu[pid]=max(peak_cpu.get(pid,0),cpu)
   out.append({"pid":pid,"ppid":ppid,"state":f[0],"cpu_seconds":cpu,"rss_bytes":rss,"status":fields,"arguments":args})
  except (OSError,ValueError,IndexError) as e: errors.append(type(e).__name__)
 return out
with obs.open("x") as f:
 while True:
  try: row={"unix":time.time(),"elapsed_seconds":time.time()-started,"processes":snapshot()}
  except Exception as e: row={"unix":time.time(),"observer_error":type(e).__name__+": "+str(e)};errors.append(str(e))
  f.write(json.dumps(row,sort_keys=True)+"\n");f.flush();rows+=1
  code=p.poll()
  if code is not None:break
  time.sleep(1)
summary={"schema":"p196.native-process-observation.v1","plan":identity(P(a.plan).read_bytes()),"driver":cfg["driver_identity"],"observer":cfg["identity"],"driver_returncode":code,"observations":identity(obs.read_bytes()),"rows":rows,"peak_observed_rss_bytes":peak_rss,"peak_observed_cpu_seconds":peak_cpu,"observer_errors":errors,"started_unix":started,"finished_unix":time.time(),"gate_commands_limits_and_inputs_changed":False,"native_admission_inferred":False}
final.write_text(json.dumps(summary,indent=2,sort_keys=True)+"\n")
print(json.dumps({"observer_summary":str(final),"driver_returncode":code}),flush=True)
raise SystemExit(code)
