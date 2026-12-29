#!/usr/bin/env python3
"""One separately charged official runtime-tool build; no P196 provider or target command."""
from pathlib import Path
import io, json, os, resource, signal, stat, subprocess, tarfile, time
from RESTORE_EXACT import ROOT, require, identity, fingerprint, same, exact_write, save, safe_relative
def group_members(group_id):
    rows=[];rss=0;vms=0
    for p in Path("/proc").iterdir():
        if not p.name.isdigit(): continue
        try:
            raw=(p/"stat").read_text();a=raw[raw.rfind(")")+2:].split()
            if int(a[2])!=group_id: continue
            d={}
            for line in (p/"status").read_text().splitlines():
                if line.startswith(("VmRSS:","VmSize:")): d[line.split(":")[0]]=int(line.split()[1])*1024
            rows.append(dict(pid=int(p.name),state=a[0],rss=d.get("VmRSS",0),vms=d.get("VmSize",0)))
            rss+=d.get("VmRSS",0);vms+=d.get("VmSize",0)
        except (FileNotFoundError,ProcessLookupError,PermissionError,ValueError): pass
    return rows,rss,vms
def setup_cap():
    resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    resource.setrlimit(resource.RLIMIT_STACK,(64*1024**2,64*1024**2))
def build_checker(network,R,evidence):
    route=R["checker_build"];limits=route["limits"]
    require(route["authorized_setup_only"] is True and route["source_commit"]=="e11f65c651edd58d68ba260015d2bfde5102cd7f","Official checker build not approved")
    require(limits==dict(active_seconds=90,cleanup_seconds=5,address_space_bytes=8*1024**3,sampled_group_rss_bytes=3*1024**3,stack_bytes=64*1024**2),"Checker setup limits changed")
    url="https://codeload.github.com/leanprover/lean4checker/tar.gz/"+route["source_commit"]
    require(route["archive"]["url"]==url and route["archive"]["bytes"]==13846 and route["archive"]["sha256"]=="232175865b9e207480425051373d50d68328aa21eeaf2c1b438f2bd686a1aa85","Checker source route changed")
    raw=network.get(url,13846);got=identity(raw)
    require(got["bytes"]==13846 and got["sha256"]==route["archive"]["sha256"],"Official checker source mismatch")
    exact_write(evidence/"lean4checker.source.tar.gz",raw)
    work=ROOT/"evidence"/"runtime-build"/"checker";work.mkdir(parents=True,exist_ok=False)
    top="lean4checker-"+route["source_commit"];names=set();source_records=[];total=0
    with tarfile.open(fileobj=io.BytesIO(raw),mode="r:gz") as tar:
        for member in tar:
            rel=safe_relative(member.name.rstrip("/"));require(rel.parts[0]==top,"Checker archive root mismatch")
            require(member.isdir() or member.isfile(),"Checker archive link/special file rejected")
            if len(rel.parts)==1: continue
            name=str(Path(*rel.parts[1:]));require(name not in names,"Duplicate checker source member");names.add(name)
            p=work/name;require(p.resolve(strict=False).is_relative_to(work.resolve()),"Checker source path escape")
            if member.isdir(): p.mkdir(parents=True,exist_ok=True)
            else:
                total+=member.size;require(total<=2*1024**2 and member.size<=1024**2,"Checker source expansion limit")
                stream=tar.extractfile(member);require(stream is not None,"Missing source stream")
                data=stream.read(member.size+1);require(len(data)==member.size,"Checker source length mismatch")
                source_records.append(dict(path=name,identity=exact_write(p,data,member.mode&0o777)))
    require((work/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.19.0","Official checker toolchain mismatch")
    toolchain=ROOT/"runtime36"/"lean4";lake=toolchain/"bin"/"lake"
    require(lake.is_file() and not lake.is_symlink(),"Pinned official archive has no regular lake")
    argv=[str(lake),"build","Lean4Checker","lean4checker"]
    env=os.environ.copy();env.update(PATH=str(toolchain/"bin")+":/usr/bin:/bin",LEAN_SYSROOT=str(toolchain),LEAN_PATH=str(toolchain/"lib"/"lean"),LD_LIBRARY_PATH=str(toolchain/"lib"/"lean"),LEAN_NUM_THREADS="1",CMAKE_BUILD_PARALLEL_LEVEL="1",MAKEFLAGS="-j1",NO_COLOR="1",TERM="dumb")
    begin=time.monotonic();before=resource.getrusage(resource.RUSAGE_CHILDREN);proc=None;reason=None;peak=0;peakv=0;count=0;killed=False;error=None
    try:
        with (evidence/"checker-build.stdout").open("xb") as out,(evidence/"checker-build.stderr").open("xb") as err:
            proc=subprocess.Popen(argv,cwd=work,env=env,stdout=out,stderr=err,start_new_session=True,preexec_fn=setup_cap)
            save(evidence/"CHECKER_BUILD_STARTED.json",dict(pid=proc.pid,pgid=proc.pid,argv=argv,cwd=str(work),source_archive=got,limits=limits,observed_unix_ns=time.time_ns()))
            while proc.poll() is None:
                group,rss,vms=group_members(proc.pid);peak=max(peak,rss);peakv=max(peakv,vms);count+=1
                if time.monotonic()-begin>=89.8: reason="CHECKER_SETUP_ACTIVE_LIMIT"
                elif rss>3*1024**3: reason="CHECKER_SETUP_GROUP_RSS_LIMIT"
                if reason: break
                time.sleep(.05)
    except BaseException as exc:
        error=repr(exc);reason="CHECKER_SETUP_EXCEPTION"
    active=time.monotonic()-begin;cleanup_start=time.monotonic();live=[];cleanup_error=None
    if proc is not None:
        group,_,_=group_members(proc.pid)
        if proc.poll() is None or group:
            try: os.killpg(proc.pid,signal.SIGKILL);killed=True
            except ProcessLookupError: pass
        try: proc.wait(timeout=max(.001,5-(time.monotonic()-cleanup_start)))
        except subprocess.TimeoutExpired: cleanup_error="CHECKER_LEADER_REAP_LIMIT"
        while True:
            group,_,_=group_members(proc.pid);live=[r for r in group if r["state"]!="Z"]
            if not live: break
            if time.monotonic()-cleanup_start>=5: cleanup_error="CHECKER_GROUP_CLEANUP_LIMIT";break
            try: os.killpg(proc.pid,signal.SIGKILL);killed=True
            except ProcessLookupError: pass
            time.sleep(.02)
    cleanup=time.monotonic()-cleanup_start;after=resource.getrusage(resource.RUSAGE_CHILDREN)
    outcome=dict(schema="p196-ancestor832-official-checker-setup-result-v1",argv=argv,cwd=str(work),source_archive=got,source_records=source_records,lake_from_pinned_whole_archive=fingerprint(lake),exit_code=proc.returncode if proc else None,active_seconds=active,cleanup_seconds=cleanup,cpu_seconds=after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime,sampled_peak_group_rss_bytes=peak,sampled_peak_group_virtual_bytes=peakv,rss_sample_count=count,limit_reason=reason,exception=error,kill_sent=killed,cleanup_error=cleanup_error,remaining_live_group_members=live,setup_accounting_separate_from_target=True,P196_provider_compilations=0,P196_target_native_calls=0,checker_executions=0)
    print(json.dumps(outcome,indent=2),flush=True);save(evidence/"CHECKER_BUILD_RESULT.json",outcome)
    require(proc is not None and proc.returncode==0 and reason is None and error is None and cleanup_error is None and not live and active<=90 and cleanup<=5,"Official checker setup failed; no target invocation")
    selected=next(r for r in R["records"] if r["kind"]=="checker")
    output=work/".lake"/"build"/"bin"/"lean4checker"
    require(same(fingerprint(output),selected) and stat.S_IMODE(output.stat().st_mode)==selected["permissions"],"Official checker output differs from exact accepted executable; no fallback")
    destination=Path(selected["path"]);destination.parent.mkdir(parents=True,exist_ok=True)
    require(not destination.exists() and not destination.is_symlink(),"Refuse existing checker destination")
    os.link(output,destination);require(same(fingerprint(destination),selected),"Exact checker installation readback")
    save(evidence/"CHECKER_EXACT_OUTPUT.json",dict(original_output_path=str(output),selected_runtime_path=str(destination),identity=fingerprint(output),permissions=stat.S_IMODE(output.stat().st_mode),required=selected,historical_original_build=route["original_receipt"],new_setup_costs=dict(active_seconds=active,cleanup_seconds=cleanup),not_an_accepted_provider_proof=True))
