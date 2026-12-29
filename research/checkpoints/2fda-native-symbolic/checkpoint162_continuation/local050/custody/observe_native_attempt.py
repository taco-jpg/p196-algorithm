from pathlib import Path
import sys,os,json,time,subprocess,hashlib,re
n,expected=sys.argv[1:]
assert re.fullmatch(r"[0-9]{3}",n) and re.fullmatch(r"[0-9a-f]{40}",expected)
root=Path("/tmp/p196-2fda-cp162-hosted")
launcher=root/("run_local"+n+".py")
raw=launcher.read_bytes()
assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==expected
obs=root/("local"+n+"-resource-observations.jsonl")
summary=root/("local"+n+"-resource-observation-summary.json")
assert not obs.exists() and not summary.exists()
marker=("/tmp/p196-2fda-local"+n+"/").encode()
peaks={};samples=0;errors=0
with obs.open("x") as out:
    child=subprocess.Popen([sys.executable,str(launcher)],cwd="/tmp")
    while True:
        record={"time_ns":time.time_ns(),"processes":[]}
        try:
            for p in Path("/proc").glob("[0-9]*"):
                try:
                    args=(p/"cmdline").read_bytes().split(b"\0")
                    if not args or args[0].rsplit(b"/",1)[-1] not in [b"lean",b"lean4checker"]:continue
                    if not any(marker in a for a in args):continue
                    st={}
                    for line in (p/"status").read_text().splitlines():
                        if ":" in line:
                            k,v=line.split(":",1)
                            if k in ["Name","State","VmPeak","VmSize","VmHWM","VmRSS","Threads"]:st[k]=v.strip()
                    row={"pid":int(p.name),"argv":[a.decode(errors="replace") for a in args if a],"status":st}
                    record["processes"].append(row)
                    rss=int(st.get("VmRSS","0 kB").split()[0])
                    prev=peaks.get(p.name)
                    if prev is None or rss>prev["observed_rss_kib"]:peaks[p.name]={"observed_rss_kib":rss,**row}
                except (OSError,ProcessLookupError,ValueError):pass
            mem={}
            for line in Path("/proc/meminfo").read_text().splitlines():
                k,v=line.split(":",1)
                if k in ["MemAvailable","MemFree","Shmem","SwapFree"]:mem[k]=v.strip()
            record["memory"]=mem
        except OSError as e:
            record["observer_error"]=str(e);errors+=1
        out.write(json.dumps(record)+"\n");out.flush();samples+=1
        code=child.poll()
        if code is not None:break
        time.sleep(0.2)
result={"schema":"p196.read-only-native-resource-observer.v1","attempt":n,
"launcher_blob":expected,"native_launcher_exit":code,"sample_interval_seconds":0.2,
"samples":samples,"observation_errors":errors,"peak_observed_processes":list(peaks.values()),
"resource_limits_changed":False,"native_commands_changed":False,
"cause_of_any_external_signal":"Not inferred from RSS alone."}
summary.write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({"resource_observer":summary.as_posix(),"samples":samples,
"peak_observed_rss_kib":[p["observed_rss_kib"] for p in peaks.values()],"native_launcher_exit":code}),flush=True)
sys.exit(code)
