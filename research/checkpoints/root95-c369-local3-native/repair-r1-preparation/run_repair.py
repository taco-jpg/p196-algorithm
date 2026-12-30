#!/usr/bin/env python3
import hashlib,json,os,pathlib,re,resource,shutil,signal,subprocess,sys,time
ROOT=pathlib.Path(__file__).resolve().parent
MANIFEST=json.loads((ROOT/'NATIVE_MANIFEST.json').read_text())
BASE=ROOT/'execution'/'durable'
OUT=ROOT/'execution'/'evidence'
ALLOWED={'propext','Classical.choice','Quot.sound'}
def sha(data): return hashlib.sha256(data).hexdigest()


def save(name,value):
    path=OUT/name;path.parent.mkdir(parents=True,exist_ok=True)
    temporary=path.with_name(path.name+".tmp")
    temporary.write_text(json.dumps(value,indent=2,sort_keys=True)+"\n")
    os.replace(temporary,path)


def run(name,cmd,cwd=ROOT,timeout=1200,environment=None):
    def limits():
        resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,)*2)
        resource.setrlimit(resource.RLIMIT_STACK,(64*1024**2,)*2)
        resource.setrlimit(resource.RLIMIT_CPU,(1200,)*2)
        resource.setrlimit(resource.RLIMIT_CORE,(0,0))
        os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    rec={"command":cmd,"cwd":str(cwd),"status":"running","started_at":time.time(),
         "cpu_affinity":[min(os.sched_getaffinity(0))],"wall_seconds_limit":timeout,
         "address_space_bytes":8*1024**3,"stack_bytes":64*1024**2}
    if environment is not None: rec["lean_path"]=environment.get("LEAN_PATH")
    save(name+".json",rec);t=time.monotonic();log=OUT/(name+".log")
    try:
        with log.open("wb") as stream:
            p=subprocess.Popen(cmd,cwd=cwd,stdout=stream,stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=limits,env=environment)
            rec["pid"]=p.pid;save(name+".json",rec)
            try: rec["returncode"]=p.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                os.killpg(p.pid,signal.SIGKILL);p.wait();rec.update(returncode=124,timeout=True)
    except Exception as exc:
        rec["launch_error"]=type(exc).__name__;raise
    finally:
        rec["elapsed_seconds"]=time.monotonic()-t
        rec["status"]="passed" if rec.get("returncode")==0 else "failed"
        if log.exists(): rec.update(log_sha256=sha(log.read_bytes()),log_bytes=log.stat().st_size)
        save(name+".json",rec);print(json.dumps({"stage":name,**rec}),flush=True)
        if log.exists(): print(log.read_text(errors="replace"),flush=True)
    assert rec["returncode"]==0,name+" failed; actual output preserved"
    return log.read_text(errors="replace")


def audit_axioms(log,expected):
    text=log.replace("\n "," ");observed={}
    for endpoint in expected:
        pattern=re.escape("'"+endpoint+"'")+r" (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
        matches=list(re.finditer(pattern,text));assert len(matches)==1,endpoint
        axioms=[x.strip() for x in (matches[0].group(1) or "").split(",") if x.strip()]
        assert set(axioms)<=ALLOWED,(endpoint,axioms);observed[endpoint]=axioms
    names=re.findall(r"^'(.+)' (?:depends on axioms:|does not depend on any axioms)",text,re.M)
    assert len(names)==len(expected) and set(names)==set(expected)
    return observed


def pin(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def check(path,expected):
    b=path.read_bytes();p=pin(b)
    assert all(p[k]==expected[k] for k in p),(str(path),p,expected)
    return p

def imports(s):
    return [x for line in s.splitlines() if line.startswith('import ') for x in line[7:].split()]

def verify_known(known):
    for path,expected in known.items():check(pathlib.Path(path),expected)

def main():
    assert MANIFEST['schema']=='p196-root95-c369-two-target-repair-v1'
    assert len(MANIFEST['providers'])==124 and len(MANIFEST['targets'])==2
    assert set(MANIFEST['allowed_axioms'])==ALLOWED
    assert MANIFEST['newly_accepted_first_target_selected_again'] is False
    review=MANIFEST['repair_review'];assert review is not None,'Distinct repair review required'
    review_path=ROOT/'REPAIR_REVIEW.json';check(review_path,review)
    review_data=json.loads(review_path.read_text())
    assert review_data['checks_failed']==0 and review_data['source']['git_blob']==MANIFEST['targets'][0]['source']['git_blob']
    BASE.mkdir(parents=True,exist_ok=False);OUT.mkdir(parents=True,exist_ok=False)
    sources=BASE/'sources';objects=BASE/'objects';audits=BASE/'audits'
    for p in [sources,objects,audits]:p.mkdir()
    shutil.copyfile(ROOT/'NATIVE_MANIFEST.json',OUT/'NATIVE_MANIFEST.json')
    for n in ['run_repair.py','SOURCE_API_BINDING.json','REPAIR_REVIEW.json','ORIGINAL_CONTROLLER_FUNCTIONS.json','build_local3_repair.py','local3_repair_runner_body.py']:shutil.copyfile(ROOT/n,OUT/n)
    known={};provider_modules={r['module'] for r in MANIFEST['providers']}
    for row in MANIFEST['provider_records']:
        original=pathlib.Path(row['path']);expected={k:row[k] for k in ['bytes','sha256','git_blob']};check(original,expected)
        target=(sources if row['role']=='source' else objects)/(row['module'].replace('.','/')+('.lean' if row['role']=='source' else '.olean'))
        target.parent.mkdir(parents=True,exist_ok=True);os.link(original,target);check(target,expected)
        known[str(target)]=expected;known[str(original)]=expected
    for provider in MANIFEST['providers']:
        assert imports((sources/(provider['module'].replace('.','/')+'.lean')).read_text())==provider['imports']
    lean_root=pathlib.Path('/workspace/shared/p196-d13-recovery641/runtime/lean4').resolve(strict=True)
    checker=pathlib.Path('/workspace/shared/p196-d13-recovery641/runtime/checker/.lake/build/bin/lean4checker')
    checker_lib=pathlib.Path('/workspace/shared/p196-d13-recovery641/runtime/checker/.lake/build/lib/lean')
    assert checker_lib.is_dir()
    runtime_path=ROOT/'runtime_manifest.json';check(runtime_path,MANIFEST['runtime_manifest']);runtime=json.loads(runtime_path.read_text())
    verified=[]
    for row in runtime['files']:
        if row['type']!='file':continue
        rel=row['path']
        if not (rel.endswith('.olean') or '.so' in rel or rel=='bin/lean'):continue
        p=lean_root/rel;got=pin(p.read_bytes());assert got['bytes']==row['bytes'] and got['sha256']==row['sha256'],rel;verified.append({'path':rel,**got})
    assert len(verified)==1491
    checker_pin=pin(checker.read_bytes());assert checker_pin['bytes']==154840392 and checker_pin['sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
    env={k:os.environ[k] for k in ['HOME','USER','LOGNAME'] if k in os.environ}
    env.update({'PATH':str(lean_root/'bin')+':/usr/bin:/bin','LEAN_SYSROOT':str(lean_root),'LEAN_PATH':str(objects)+':'+str(checker_lib),'LEAN_NUM_THREADS':'1','KERNEL_REPLAY_JOBS':'1','KERNEL_REPLAY_BATCH_SIZE':'1','LC_ALL':'C'})
    version=subprocess.run([str(lean_root/'bin/lean'),'--version'],capture_output=True,check=True,env=env,timeout=30).stdout.decode().strip();assert version==runtime['version']
    save('RUNTIME_VERIFICATION.json',{'status':'PASS_EXISTING_RUNTIME_REUSE','version':version,'files':verified,'count':len(verified),'checker':checker_pin,'runtime_manifest':MANIFEST['runtime_manifest'],'checker_builds':0,'accepted_provider_builds':0,'accepted_provider_replays':0})
    save('IMPORT_BINDING.json',{'status':'124_EXACT_ACCEPTED_PROVIDERS_RESTORED','providers':MANIFEST['providers'],'records':MANIFEST['provider_records'],'accepted_provider_compilations':0,'accepted_provider_replays':0})
    flags=['-j1','-s65536','-DwarningAsError=true','-DautoImplicit=false','-DElab.async=false'];results=[];failed=False
    immutable_inputs={str(ROOT/'NATIVE_MANIFEST.json'):pin((ROOT/'NATIVE_MANIFEST.json').read_bytes()),str(review_path):pin(review_path.read_bytes())}
    for t in MANIFEST['targets']:
        for role in ['source','audit']:
            p=ROOT/t[role+'_file'];check(p,t[role]);immutable_inputs[str(p)]=t[role]
    for t in MANIFEST['targets']:
        r={'module':t['module'],'accepted':False,'status':'NOT_RUN','source':t['source'],'audit':t['audit'],'endpoints':t['endpoints'],'interfaces':t['interfaces'],'stages':[],'accepted_provider_builds':0,'accepted_provider_replays':0,'accepted_provider_count':len(provider_modules)}
        evidence=OUT/'targets'/t['name'];evidence.mkdir(parents=True)
        for role in ['source','audit']:shutil.copyfile(ROOT/t[role+'_file'],evidence/(role+'.lean.txt'))
        if failed:r['status']='SKIPPED_FAILED_DEPENDENCY';results.append(r);save('targets/'+t['name']+'/RESULT.json',r);continue
        assert all(i in provider_modules or i in ['Lean','Std','Init'] for i in t['imports'])
        source=sources/(t['module'].replace('.','/')+'.lean');obj=objects/(t['module'].replace('.','/')+'.olean');audit=audits/('Audit_'+t['name']+'.lean');audit_obj=audit.with_suffix('.olean')
        assert not source.exists() and not obj.exists();source.parent.mkdir(parents=True,exist_ok=True);obj.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(ROOT/t['source_file'],source);shutil.copyfile(ROOT/t['audit_file'],audit)
        known[str(source)]=t['source'];known[str(audit)]=t['audit'];compiled=None
        try:
            commands=[('compile',[str(lean_root/'bin/lean'),*flags,'--root='+str(sources),'-o',str(obj),str(source)]),('official-replay',[str(checker),t['module']]),('imported-type-audit',[str(lean_root/'bin/lean'),*flags,'--root='+str(audits),'-o',str(audit_obj),str(audit)])]
            for kind,command in commands:
                verify_known(known);verify_known(immutable_inputs)
                if kind!='compile':assert pin(obj.read_bytes())==compiled
                name=kind+'-'+t['name'];log=run(name,command,cwd=sources,timeout=1200,environment=env)
                verify_known(known);verify_known(immutable_inputs)
                actual=pin(obj.read_bytes())
                if kind=='compile':compiled=actual
                else:assert actual==compiled
                record=json.loads((OUT/(name+'.json')).read_text());r['stages'].append({'kind':kind,'record':record,'providers_unchanged':True,'inputs_unchanged':True,'object':actual})
                if kind=='imported-type-audit':r['observed_axioms']=audit_axioms(log,t['endpoints'])
            r.update(accepted=True,status='COMPILE_REPLAY_FULL_AUDIT_PASS',object=compiled,same_object_preserved=True)
            target_obj=evidence/'objects'/(t['module'].replace('.','/')+'.olean');target_obj.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(obj,target_obj)
            shutil.copyfile(audit_obj,evidence/('Audit_'+t['name']+'.olean'))
            known[str(obj)]=compiled;provider_modules.add(t['module'])
        except Exception as exc:
            failed=True;r.update(status='FAILED',error_type=type(exc).__name__,error=str(exc))
            if obj.exists():
                r['unaccepted_partial_object']=pin(obj.read_bytes());shutil.copyfile(obj,evidence/'UNACCEPTED_PARTIAL.olean')
        results.append(r);save('targets/'+t['name']+'/RESULT.json',r)
        save('STATE.json',{'status':'RUNNING' if not failed else 'FAILED','targets':results,'accepted_provider_builds':0,'accepted_provider_replays':0})
    verify_known(known);verify_known(immutable_inputs)
    save('FINAL_INTEGRITY.json',{'status':'PASS','known_roles_including_original_paths':len(known),'all_accepted_sources_objects_unchanged':True,'all_target_sources_audits_unchanged':True,'first_target_recompiled':False})
    state={'status':'ALL_SELECTED_TARGETS_PASS' if not failed else 'FAILED_WITH_EXACT_RESULTS','execution_backend':'local','github_run_id':None,'github_job_id':None,'remote_ref':None,'targets':results,'global_integrity_confirmed':True,'accepted_provider_builds':0,'accepted_provider_replays':0}
    save('STATE.json',state)
    index={p.relative_to(OUT).as_posix():pin(p.read_bytes()) for p in OUT.rglob('*') if p.is_file()};save('FILE_INDEX.json',index)
    print(json.dumps({'status':state['status'],'targets':[{'module':r['module'],'accepted':r['accepted'],'status':r['status']} for r in results]}),flush=True)
    return 1 if failed else 0

if __name__=='__main__':sys.exit(main())
