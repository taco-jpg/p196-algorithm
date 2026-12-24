"""Check unfinished modules with immutable attempts and persisted CPU/RSS data."""
from pathlib import Path
import hashlib,json,os,resource,subprocess,sys,time
B=Path('/workspace/scratch/d64b00a14a2d');O=B/'closure_audit/pair173_quartets_proof'
C=B/'closure_audit/canonical';R=Path('/workspace/scratch/3bf3583add39/p196_runtime/installed')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
V=Path('/tmp/p196_d64b_lean_cache_recovery2/olean')
REFRESH=B/'closure_audit/import_cache_recovery2/refresh_completed_target.py'
CACHE_MANIFEST=B/'closure_audit/import_cache_recovery2/exact_import_cache.initial.json'
assert sha(REFRESH)=='6f612ca30edb3bbd6aaa0216e72768c92481a8337dd3456c64ea6a73210e69ea'
assert sha(CACHE_MANIFEST)=='a87c5d9292cf44d3ee746c8ecb2876969d2f77245fa61532d6c4911946f21f65'
env=os.environ.copy();env['LEAN_PATH']=str(V)
env['LEAN_SYSROOT']=str(R/'lean-4.19.0-linux')
env['PATH']=str(R/'lean-4.19.0-linux/bin')+':'+env['PATH']
os.sched_setaffinity(0,{7})
def limits():
    os.sched_setaffinity(0,{7})
    resource.setrlimit(resource.RLIMIT_AS,(3*1024**3,)*2)
    resource.setrlimit(resource.RLIMIT_CPU,(600,600))
def write(p,value,required=False):
    temp=p.with_suffix(p.suffix+'.next')
    try:
        temp.write_text(json.dumps(value,indent=2)+'\n');os.replace(temp,p)
    except OSError as e:
        if e.errno!=28:raise
        if required:
            backup=Path('/tmp/p196_d64b_173quartet_proof_receipts');backup.mkdir(exist_ok=True)
            q=backup/p.name;q.write_text(json.dumps(value,indent=2)+'\n')
            print(json.dumps({'receipt_temporarily_saved_at':str(q),'primary':str(p)}),flush=True)
            raise

installation_path=O/'installation_manifest.json'
installation=json.loads(installation_path.read_text())
assert installation['status']=='EXACT22_REVIEWED_CORE_SOURCES_INSTALLED_DATA_DEPENDENCY_ALREADY_CHECKED'
proof_ref=installation['data_dependency_gate']
assert sha(proof_ref['path'])==proof_ref['sha256']
proof=json.loads(Path(proof_ref['path']).read_text())
for module,item in proof['modules'].items():
    assert sha(item['source'])==item['source_sha256']
    obj=Path(item['source']).with_suffix('.olean')
    cached=V/Path(module.replace('.','/')).with_suffix('.olean')
    assert cached.exists() and not cached.is_symlink() and sha(cached)==sha(obj)
owned_names=[f'Phase{t:02d}' for t in range(21)]+['Basic']
expected_sources={x['module']:x['source_sha256'] for x in installation['modules']}
names=sys.argv[1:] or owned_names
assert all(name in owned_names for name in names), 'Data gates belong exclusively to root.' 
for name in names:
    module='P196.N228RootPrefix173Third.'+name
    src=C/Path(module.replace('.','/')).with_suffix('.lean');before=sha(src)
    assert before==expected_sources[module]
    completed=[];successful_builds=[];used=[]
    for p in O.glob(name+'.attempt*.build.json'):
        used.append(int(p.name.split('.attempt')[1].split('.')[0]))
        if not p.stat().st_size:continue
        b=json.loads(p.read_text())
        if b['exit_code']==0 and b['source_sha256']==before:
            assert b['olean_sha256']==sha(src.with_suffix('.olean'))
            successful_builds.append(p)
            rp=Path(str(p).replace('.build.json','.replay.json'))
            if rp.exists() and rp.stat().st_size:
                rr=json.loads(rp.read_text())
                if rr['exit_code']==0 and rr['source_sha256']==before:
                    assert rr['olean_sha256']==b['olean_sha256'];completed.append((p,rp))
    if completed:
        assert len(completed)==1
        print(json.dumps({'skipped_completed_module':module,'receipts':[str(x) for x in completed[0]]}),flush=True)
        continue
    attempt=max(used,default=0)+1
    snap=O/f'{name}.attempt{attempt:02d}.source.lean'
    assert not snap.exists();snap.write_bytes(src.read_bytes())
    for mode in ['build','replay']:
        receipt=O/f'{name}.attempt{attempt:02d}.{mode}.json';assert not receipt.exists()
        log=receipt.with_suffix('.log')
        if mode=='build' and successful_builds:
            previous=successful_builds[-1];rec=json.loads(previous.read_text())
            rec['reused_successful_receipt']={'path':str(previous),'sha256':sha(previous)}
            rec['source_snapshot']=str(snap);rec['source_snapshot_sha256']=sha(snap)
            log.write_bytes(previous.with_suffix('.log').read_bytes())
            write(receipt,rec,True)
            print(json.dumps({'reused_successful_build':str(previous),'new_receipt':str(receipt)}),flush=True)
            continue
        args=([str(R/'lean-4.19.0-linux/bin/lean'),'-j1','--profile','-o',str(src.with_suffix('.olean')),str(src)]
              if mode=='build' else [str(R/'bin/lean4checker'),'-v',module])
        target_olean=src.with_suffix('.olean')
        cache_refresh=None
        if mode=='replay':
            build_receipt=O/f'{name}.attempt{attempt:02d}.build.json'
            copied=subprocess.run([sys.executable,str(REFRESH),'--receipt',str(build_receipt),
                '--receipt-sha',sha(build_receipt)],check=True,capture_output=True,text=True)
            cache_refresh=json.loads(copied.stdout)
            target_olean=V/Path(module.replace('.','/')).with_suffix('.olean')
            assert target_olean.exists() and not target_olean.is_symlink()
            assert sha(target_olean)==sha(src.with_suffix('.olean'))
        start=time.monotonic();timed=False;peak=0;last_sample={}
        with log.open('w') as stream:
            p=subprocess.Popen(args,cwd=C,env=env,stdout=stream,stderr=subprocess.STDOUT,preexec_fn=limits)
            try:
                while True:
                    sample={'module':module,'mode':mode,'elapsed_seconds':time.monotonic()-start,'pid':p.pid}
                    try:
                        f=Path(f'/proc/{p.pid}/stat').read_text().split();ticks=os.sysconf('SC_CLK_TCK')
                        rss=int(f[23])*os.sysconf('SC_PAGE_SIZE');peak=max(peak,rss)
                        sample.update(process_state=f[2],user_cpu_seconds=int(f[13])/ticks,system_cpu_seconds=int(f[14])/ticks,resident_bytes=rss,peak_sampled_rss_bytes=peak)
                    except (FileNotFoundError,ProcessLookupError):pass
                    last_sample=sample;code=p.poll();sample['exit_code']=code
                    write(receipt.with_suffix('.progress.json'),sample)
                    if code is not None:break
                    if time.monotonic()-start>=1200:
                        timed=True;p.kill();code=p.wait();break
                    time.sleep(5)
            except KeyboardInterrupt:
                p.kill();p.wait();code=130
        rec={'module':module,'mode':mode,'source':str(src),'source_sha256':before,
             'source_snapshot':str(snap),'source_snapshot_sha256':sha(snap),
             'source_identity_unchanged':sha(src)==before,'exit_code':code,
             'seconds':time.monotonic()-start,'cpu_affinity':[7],
             'cpu_limit_seconds':600,'wall_limit_seconds':1200,'wall_timeout':timed,
             'lean_build_memory_limit_MB':None,'os_address_space_limit_bytes':3*1024**3,'command':args,'log_sha256':sha(log),
             'olean_sha256':sha(src.with_suffix('.olean')) if src.with_suffix('.olean').exists() else None,
             'peak_sampled_rss_bytes':peak,'last_process_sample':last_sample,
             'checker_wrapper_sha256':sha(__file__),'lean_path':env['LEAN_PATH'],
             'runtime_library_path':env.get('LD_LIBRARY_PATH'),
             'exact_import_cache_manifest_sha256':sha(CACHE_MANIFEST),
             'installation_manifest_sha256':sha(installation_path),
             'external_data_gate_sha256':proof_ref['sha256'],
             'cache_refresh':cache_refresh,
             'replay_target_sha256':sha(target_olean) if mode=='replay' else None}
        write(receipt,rec,True);print(json.dumps(rec),flush=True)
        if code:print(log.read_text()[-5000:],flush=True)
        assert code==0 and rec['source_identity_unchanged']
