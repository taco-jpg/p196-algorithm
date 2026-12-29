#!/usr/bin/env python3
"""Explicit exact-source cache recovery only. Root reserves and owns execution."""
from pathlib import Path
import argparse,fcntl,hashlib,json,os,re,resource,shutil,signal,subprocess,sys,time,traceback
ROOT=Path('/dev/shm/p196-orbit-ninezero-recovery161')
LOCK=Path('/workspace/scratch/p196-2fda-cp161-recovery/native-heavy.lock')
RUN=ROOT/'cache-recovery001'
SOURCES=RUN/'sources'
LIB=RUN/'lib'
CONFIG_PIN={"blob":"f31ef5eb5d184b1276f46d4f2bcefe0ad3724609","sha256":"a37fd26bdf2ee145de141800f50a7a0492713d2ce67f2ed6ff4eb84f8cad7024","bytes":21890}
MATERIALIZATION_PIN={"blob":"85f046ba811d34216505b4c3b3f5417577953c2a","sha256":"cf90246429f42ce8091d9fbcd59245ca56ee7b8da00b53e23b0405cd2f9ffaf6","bytes":24958}
ORIGINAL_GATE_PIN={"blob":"f1989a1994a4d505fbf4469ac87166c3cf6adade","sha256":"5f28e1a5133e88ef2b1ed3b75d7a5bc10d68bea46a49b6a805854ebcdf8fc77a","bytes":6692}
AUDIT_PIN={"blob":"956e6d9bc22f55aef7389928007f393c213e0569","sha256":"ccb24e3b75894e4561463719fdf4fcb1fd62e013d5d38db00e7cb98413627839","bytes":962}
COMPILER={'path':'/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/bin/lean','sha256':'92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023','bytes':8880}
CHECKER={'path':'/workspace/scratch/p196-manager365-native-recovery/runtime36/checker/.lake/build/bin/lean4checker','sha256':'4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9','bytes':154840392,'revision':'e11f65c651edd58d68ba260015d2bfde5102cd7f'}
LIMIT={'address_space_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1210,'threads':1}
ALLOWED=['propext','Classical.choice','Quot.sound']
CPU=min(os.sched_getaffinity(0))
ENV=dict(os.environ,LEAN_PATH=str(LIB),LEAN_NUM_THREADS='1')
ENV['PATH']=str(Path(COMPILER['path']).parent)+os.pathsep+os.environ.get('PATH','')
for name in ('LEAN_SYSROOT','GH_TOKEN','GITHUB_TOKEN'):ENV.pop(name,None)
def pin(b):
    return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),
            'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def file_pin(p):
    n=p.stat().st_size;a=hashlib.sha1(b'blob '+str(n).encode()+b'\0');b=hashlib.sha256()
    with p.open('rb') as f:
        for q in iter(lambda:f.read(1048576),b''):a.update(q);b.update(q)
    return {'blob':a.hexdigest(),'sha256':b.hexdigest(),'bytes':n}
def exact_file(p,expected):
    assert p.is_file() and not p.is_symlink(),str(p)
    observed=file_pin(p);assert observed==expected,{'path':str(p),'expected':expected,'observed':observed}
    return p
def exact_json(p,expected):
    exact_file(p,expected);return json.loads(p.read_bytes())
def save(name,obj):
    p=RUN/name;tmp=RUN/(name+'.write-tmp')
    tmp.write_text(json.dumps(obj,indent=2)+'\n');os.replace(tmp,p)
def copy_exact(src,dest,expected):
    exact_file(src,expected);dest.parent.mkdir(parents=True,exist_ok=True)
    with src.open('rb') as f,dest.open('xb') as g:shutil.copyfileobj(f,g)
    dest.chmod(0o444);exact_file(dest,expected)
def child_limits():
    resource.setrlimit(resource.RLIMIT_AS,(LIMIT['address_space_bytes'],LIMIT['address_space_bytes']))
    resource.setrlimit(resource.RLIMIT_CPU,(LIMIT['cpu_seconds'],LIMIT['cpu_seconds']))
    os.sched_setaffinity(0,{CPU})
def stage(name,command):
    log=RUN/(name+'.log');started=time.monotonic();timeout=False
    with log.open('xb') as f:
        proc=subprocess.Popen(command,cwd=SOURCES,env=ENV,stdout=f,stderr=subprocess.STDOUT,
                              preexec_fn=child_limits,start_new_session=True)
        try:code=proc.wait(timeout=LIMIT['wall_seconds'])
        except subprocess.TimeoutExpired:
            timeout=True;os.killpg(proc.pid,signal.SIGKILL);code=proc.wait()
    result={'name':name,'command':command,'cwd':str(SOURCES),'LEAN_PATH':str(LIB),
            'PATH_compiler_prefix':str(Path(COMPILER['path']).parent),'LEAN_NUM_THREADS':'1',
            'limits':LIMIT,'cpu_affinity':[CPU],'pid':proc.pid,'exit_code':code,
            'wall_timeout':timeout,'elapsed_seconds':time.monotonic()-started,
            'log':str(log),'log_pin':file_pin(log),
            'status':'PASS' if code==0 and not timeout else 'FAIL'}
    save(name+'.json',result);return result
def axioms(path,names):
    observed={}
    pattern=r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for m in re.finditer(pattern,path.read_text(),re.S):
        assert m.group(1) not in observed
        observed[m.group(1)]=[x.strip() for x in (m.group(2) or '').split(',') if x.strip()]
    assert list(observed)==names,{'expected':names,'observed':list(observed)}
    for row in observed.values():assert len(row)==len(set(row)) and set(row)<=set(ALLOWED)
    return observed
def main():
    assert not RUN.exists(), 'Never overwrite or retry an existing target recovery attempt.'
    RUN.mkdir();SOURCES.mkdir();LIB.mkdir()
    state={'schema':'p196.orbit.ninezero-explicit-cache-recovery.native-gate.v1',
           'status':'PREFLIGHT','owner':'/root','preparer':'/root/orbit_route',
           'driver':file_pin(Path(__file__)),'configuration':CONFIG_PIN,
           'materialization':MATERIALIZATION_PIN,'original_native003':ORIGINAL_GATE_PIN,
           'purpose':'Recover the exact original object from unchanged source after cache loss.',
           'new_mathematical_credit':0,'provider_compilations':0,'provider_replays':0,
           'object_encoding_invocations':0,'historical_log_or_raw_window_reopenings':0,
           'target_strict_invocations':0,'target_replay_invocations':0,
           'target_imported_audit_invocations':0,
           'original_missing_opaque_status':'BYTES_REMAIN_MISSING_NOT_RECREATED_OR_RELABELED',
           'compiler':COMPILER,'checker':CHECKER,'limits':LIMIT,'stages':[]}
    used={};originals={};source=None;obj=RUN/'candidate.olean';dest=None
    save('result.json',state)
    try:
        cfg=exact_json(ROOT/'controls/configuration.json',CONFIG_PIN)
        mat=exact_json(ROOT/'parent-materialization-attempt001.json',MATERIALIZATION_PIN)
        old=exact_json(ROOT/'controls/original-native003.json',ORIGINAL_GATE_PIN)
        assert mat['status']=='PASS_EXACT_ELEVEN_PARENT_MATERIALIZATION_ZERO_TARGET_INVOCATIONS'
        assert len(mat['rows'])==len(cfg['parent_rows'])==11
        assert mat['configuration']==CONFIG_PIN
        for tool in (COMPILER,CHECKER):
            q=file_pin(Path(tool['path']))
            assert q['sha256']==tool['sha256'] and q['bytes']==tool['bytes']
        module=cfg['candidate']['module'];source_pin=cfg['candidate']['source']
        expected_object=cfg['candidate']['expected_original_object'];names=old['endpoints']
        assert old['source']==source_pin and old['object']==expected_object and len(names)==5
        assert old['status']=='PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT'
        state.update({'module':module,'source':source_pin,'expected_original_object':expected_object,
                      'endpoints':names,'original_expected_axioms':old['strict_axioms']})
        expected={r['module']:r for r in cfg['parent_rows']}
        assert len(expected)==11
        for r in mat['rows']:
            e=expected[r['module']]
            assert all(r[k]==e[k] for k in ('source','object','imports'))
            for kind,section,suffix,pathkey in [('source','sources','.lean','source_path'),
                                               ('object','lib','.olean','object_path')]:
                original=Path(r[pathkey]);exact_file(original,r[kind])
                assert original.stat().st_mode & 0o777==0o444
                actual=(SOURCES if section=='sources' else LIB)/(r['module'].replace('.','/')+suffix)
                copy_exact(original,actual,r[kind])
                originals[str(original)]=r[kind];used[str(actual)]=r[kind]
        assert set(LIB.rglob('*.olean'))=={Path(p) for p in used if p.endswith('.olean')}
        project=[[r['module'],n] for r in mat['rows'] for n in r['imports'] if n!='Std']
        standard=[[r['module'],n] for r in mat['rows'] for n in r['imports'] if n=='Std']
        assert project==cfg['project_edges'] and standard==cfg['standard_edges']
        assert len(project)==10 and len(standard)==1
        source=SOURCES/(module.replace('.','/')+'.lean')
        copy_exact(Path(cfg['candidate']['source_path']),source,source_pin)
        text=source.read_text()
        imports=re.findall(r'^import\s+(\S+)\s*$',text,re.M)
        assert imports==['P196.Actual196OneGrowthFirstHitNineNinePredecessors']
        assert all(n in expected for n in imports)
        assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b',text,re.M)
        assert 'set_option warningAsError false' not in text
        namespaces=re.findall(r'^namespace\s+(\S+)\s*$',text,re.M)
        assert namespaces==['Actual196OneGrowthFirstHitNineZeroExclusion']
        ns=namespaces[0]
        assert [ns+'.'+n for n in re.findall(r'^theorem\s+([A-Za-z0-9_]+)',text,re.M)]==names
        prints=re.findall(r'^#print axioms\s+(\S+)\s*$',text,re.M)
        assert [n if '.' in n else ns+'.'+n for n in prints]==names
        audit=RUN/'ImportedAudit.lean'
        copy_exact(ROOT/'controls/ImportedAudit.lean',audit,AUDIT_PIN)
        assert audit.read_text()=='import '+module+'\n'+''.join('#check @'+n+'\n#print axioms '+n+'\n' for n in names)
        used[str(source)]=source_pin
        plan={'schema':'p196.orbit.ninezero-explicit-cache-recovery.plan.v1','module':module,
              'source':source_pin,'expected_original_object':expected_object,
              'original_native003':ORIGINAL_GATE_PIN,'materialization':MATERIALIZATION_PIN,
              'endpoints':names,'imports':imports,'parent_rows':mat['rows'],
              'actual_used_input_files':used,'source_materialization_files':originals,
              'project_edges':project,'standard_edges':standard,'compiler':COMPILER,
              'checker':CHECKER,'limits':LIMIT,'allowed_axioms':ALLOWED,
              'audit_source':AUDIT_PIN,'new_mathematical_credit':0,
              'original_missing_opaque_status':state['original_missing_opaque_status']}
        save('plan.json',plan)
        state.update({'status':'RUNNING','plan':file_pin(RUN/'plan.json'),'parent_pairs':11})
        save('result.json',state)
        s=stage('strict',[COMPILER['path'],'-j1','-DwarningAsError=true','-o',str(obj),str(source)])
        state['stages'].append(s);state['target_strict_invocations']+=1;save('result.json',state)
        if s['status']!='PASS':state['status']='FAILED_STRICT';return
        obj.chmod(0o444);state['object']=file_pin(obj)
        state['matches_original_object']=state['object']==expected_object
        if not state['matches_original_object']:
            state['status']='FAILED_ORIGINAL_OBJECT_IDENTITY';return
        state['strict_axioms']=axioms(Path(s['log']),names)
        assert state['strict_axioms']==old['strict_axioms']
        dest=LIB/(module.replace('.','/')+'.olean')
        copy_exact(obj,dest,expected_object)
        s=stage('official-replay',[CHECKER['path'],module])
        state['stages'].append(s);state['target_replay_invocations']+=1;save('result.json',state)
        if s['status']!='PASS':state['status']='FAILED_OFFICIAL_REPLAY';return
        exact_file(obj,expected_object);exact_file(dest,expected_object)
        s=stage('imported-axioms',[COMPILER['path'],'-j1','-DwarningAsError=true',str(audit)])
        state['stages'].append(s);state['target_imported_audit_invocations']+=1;save('result.json',state)
        if s['status']!='PASS':state['status']='FAILED_IMPORTED_AUDIT';return
        state['imported_axioms']=axioms(Path(s['log']),names)
        assert state['imported_axioms']==state['strict_axioms']==old['imported_axioms']
        exact_file(obj,expected_object);exact_file(dest,expected_object)
        state.update({'status':'PASS_EXACT_ORIGINAL_OBJECT_CACHE_RECOVERY_ZERO_NEW_MATH',
                      'same_object_unchanged':True,'audited_public_theorems':5})
    except BaseException as exc:
        state['status']='DRIVER_EXCEPTION'
        state['exception']={'type':type(exc).__name__,'message':str(exc),'traceback':traceback.format_exc()}
    finally:
        errors=[]
        for path,expected in {**originals,**used}.items():
            try:
                observed=file_pin(Path(path))
                if observed!=expected:errors.append({'path':path,'expected':expected,'observed':observed})
            except BaseException as exc:errors.append({'path':path,'error':str(exc)})
        state['terminal_identity_errors']=errors
        state['actual_used_inputs_unchanged']=not errors
        for p,label in [(obj,'terminal_object'),(dest,'terminal_import_object')]:
            if p is not None and p.exists():state[label]=file_pin(p)
        if errors:
            state['previous_status']=state['status'];state['status']='FAILED_TERMINAL_IDENTITY'
        save('result.json',state)
        (RUN/'result.json').chmod(0o444)
        print(json.dumps({'status':state['status'],'result':str(RUN/'result.json'),
                          'result_pin':file_pin(RUN/'result.json'),'object':state.get('object'),
                          'matches_original_object':state.get('matches_original_object'),
                          'native_stages':len(state['stages']),'new_mathematical_credit':0,
                          'error':state.get('exception')}),flush=True)
    return state['status']=='PASS_EXACT_ORIGINAL_OBJECT_CACHE_RECOVERY_ZERO_NEW_MATH'
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--execute-root-reserved-slot',action='store_true')
    args=parser.parse_args()
    if not args.execute_root_reserved_slot:parser.error('Execution requires the explicit Root-reserved-slot argument.')
    with LOCK.open('a+') as lock:
        fcntl.flock(lock.fileno(),fcntl.LOCK_EX|fcntl.LOCK_NB)
        passed=main()
    sys.exit(0 if passed else 1)
