#!/usr/bin/env python3
"""Strict compile, same-object official replay, and imported axiom audit.

Only the three current candidate modules are compiled. Every existing accepted
source/object member is read-only and checked against its canonical identity.
"""
from pathlib import Path
import hashlib, json, os, re, resource, signal, stat, subprocess, time

BASE=Path('/workspace/scratch/2fda1e9ac317/native-eighteen').resolve(strict=True)
RUN=BASE/'gate002'
PLAN=json.loads((BASE/'gate-plan-002.json').read_text())
LIB=BASE/'lib';SOURCES=BASE/'sources'
CPU=min(os.sched_getaffinity(0))
LIMIT=PLAN['strict_limits']
ENV=dict(os.environ,LEAN_PATH=str(LIB),LEAN_NUM_THREADS='1')
ENV.pop('LEAN_SYSROOT',None)

def pin(b):
    return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}

def checked_file(path,expected,readonly=True):
    assert path.is_file() and not path.is_symlink()
    info=path.stat();assert info.st_nlink==1
    if readonly:assert stat.S_IMODE(info.st_mode)==0o444
    actual=pin(path.read_bytes());assert actual==expected
    return actual

def save(name,value):
    dest=RUN/name;temp=dest.with_suffix(dest.suffix+'.tmp')
    temp.write_text(json.dumps(value,indent=2)+'\n');temp.replace(dest)

def child_limits():
    resource.setrlimit(resource.RLIMIT_AS,(LIMIT['address_space_bytes'],LIMIT['address_space_bytes']))
    resource.setrlimit(resource.RLIMIT_CPU,(LIMIT['cpu_seconds'],LIMIT['cpu_seconds']))
    os.sched_setaffinity(0,{CPU})

def stage(label,command):
    path=RUN/(label+'.log');started=time.monotonic();timed_out=False
    with path.open('xb') as log:
        proc=subprocess.Popen(command,cwd=SOURCES,env=ENV,stdout=log,stderr=subprocess.STDOUT,
                              preexec_fn=child_limits,start_new_session=True)
        try:code=proc.wait(timeout=LIMIT['wall_seconds'])
        except subprocess.TimeoutExpired:
            timed_out=True;os.killpg(proc.pid,signal.SIGKILL);code=proc.wait()
    result={'name':label,'command':command,'cwd':str(SOURCES),'LEAN_PATH':str(LIB),
            'LEAN_NUM_THREADS':'1','cpu_affinity':[CPU],'limits':LIMIT,'exit_code':code,
            'wall_timeout':timed_out,'elapsed_seconds':time.monotonic()-started,
            'status':'passed' if code==0 and not timed_out else 'failed',
            'log':str(path),'log_pin':pin(path.read_bytes())}
    save(label+'.json',result);return result

def axiom_map(path,endpoints):
    text=path.read_text();observed={}
    for match in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text,re.S):
        name=match.group(1);assert name not in observed
        observed[name]=[x.strip() for x in match.group(2).split(',') if x.strip()]
    for match in re.finditer(r"'([^']+)' does not depend on any axioms",text):
        name=match.group(1);assert name not in observed;observed[name]=[]
    assert list(observed)==endpoints,(list(observed),endpoints)
    for value in observed.values():assert len(value)==len(set(value)) and set(value)<=set(PLAN['allowed_axioms'])
    return observed

def main():
    assert __debug__ and not RUN.exists()
    materialization=json.loads((BASE/'accepted189-materialization.json').read_text())
    assert materialization['status']=='PASS_EXACT_EXISTING_INPUT_MATERIALIZATION_NO_NEW_ACCEPTANCE'
    assert materialization['accepted_pairs']==189 and materialization['members']==378 and materialization['raw_member_bytes']==143888946
    assert materialization['subset_pairs']==89 and materialization['subset_members']==178
    runtime=json.loads((BASE/'runtime-file-identity.json').read_text());assert runtime['failed']==0 and runtime['files']==4648
    for key in ('compiler','checker'):
        assert hashlib.sha256(Path(PLAN[key]['path']).read_bytes()).hexdigest()==PLAN[key]['sha256']
    accepted_body=(BASE/'accepted89-inputs.json').read_bytes();assert pin(accepted_body)==PLAN['accepted_manifest']
    accepted=json.loads(accepted_body)['rows'];assert len(accepted)==89
    snapshot={}
    for row in accepted:
        for kind,prefix,suffix in [('source','accepted/sources','.lean'),('object','lib','.olean')]:
            path=BASE/prefix/(row['module'].replace('.','/')+suffix)
            snapshot[str(path)]=checked_file(path,row[kind])
    expected_lib={str(BASE/'lib'/(r['module'].replace('.','/')+'.olean')) for r in accepted}
    assert {str(p) for p in LIB.rglob('*.olean')}==expected_lib
    assert len(PLAN['targets'])==3 and sum(len(t['endpoints']) for t in PLAN['targets'])==25
    for target in PLAN['targets']:
        path=SOURCES/(target['module'].replace('.','/')+'.lean');checked_file(path,target['source_pin'])
        body=path.read_text();assert re.findall(r'^import\s+([A-Za-z0-9_.]+)\s*$',body,re.M)==target['imports']
        assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b',body,re.M)
        assert 'set_option warningAsError false' not in body
    RUN.mkdir()
    state={'schema':'p196.native.eighteen.strict-gate-result.v1','status':'RUNNING','attempt':2,
           'plan_pin':pin((BASE/'gate-plan-002.json').read_bytes()),'driver_pin':pin(Path(__file__).read_bytes()),
           'materialization_pin':pin((BASE/'accepted189-materialization.json').read_bytes()),
           'runtime_identity_pin':pin((BASE/'runtime-file-identity.json').read_bytes()),
           'accepted_input_count':89,'accepted_member_count':178,'accepted_rebuilds':0,'targets':[],
           'proof_invocations':0,'actual196_resolved':False}
    save('result.json',state)
    version=stage('compiler-version',[PLAN['compiler']['path'],'--version'])
    assert version['status']=='passed' and 'version 4.19.0' in Path(version['log']).read_text()
    state['compiler_version']=version;save('result.json',state)
    for index,target in enumerate(PLAN['targets']):
        name=target['module'];source=SOURCES/(name.replace('.','/')+'.lean');obj=LIB/(name.replace('.','/')+'.olean')
        assert not obj.exists();obj.parent.mkdir(parents=True,exist_ok=True)
        row={'module':name,'source':str(source),'source_pin':target['source_pin'],'object':str(obj),
             'endpoints':target['endpoints'],'status':'RUNNING','stages':[]}
        state['targets'].append(row);save('result.json',state)
        build=stage('strict-build-'+str(index),[PLAN['compiler']['path'],'-j1','-DwarningAsError=true','-o',str(obj),str(source)])
        row['stages'].append(build);state['proof_invocations']+=1;save('result.json',state)
        if build['status']!='passed':row['status']='FAILED_STRICT';state['status']='FAILED';save('result.json',state);break
        checked_file(source,target['source_pin']);assert obj.is_file() and not obj.is_symlink()
        obj.chmod(0o444);object_pin=pin(obj.read_bytes());row['object_pin']=object_pin
        row['build_axioms']=axiom_map(Path(build['log']),target['endpoints'])
        replay=stage('official-same-object-replay-'+str(index),[PLAN['checker']['path'],name])
        row['stages'].append(replay);state['proof_invocations']+=1;save('result.json',state)
        checked_file(obj,object_pin);checked_file(source,target['source_pin'])
        if replay['status']!='passed':row['status']='FAILED_REPLAY';state['status']='FAILED';save('result.json',state);break
        audit=RUN/('AuditTarget'+str(index)+'.lean')
        audit.write_text('import '+name+'\n'+''.join('#print axioms '+ep+'\n' for ep in target['endpoints']));audit.chmod(0o444)
        audit_stage=stage('audit-imported-endpoints-'+str(index),[PLAN['compiler']['path'],'-j1','-DwarningAsError=true',str(audit)])
        row['stages'].append(audit_stage);state['proof_invocations']+=1;save('result.json',state)
        checked_file(obj,object_pin);checked_file(source,target['source_pin'])
        if audit_stage['status']!='passed':row['status']='FAILED_IMPORTED_AUDIT';state['status']='FAILED';save('result.json',state);break
        row['imported_axioms']=axiom_map(Path(audit_stage['log']),target['endpoints'])
        assert row['imported_axioms']==row['build_axioms']
        for p,expected in snapshot.items():checked_file(Path(p),expected)
        snapshot[str(obj)]=object_pin
        row['same_object_after_replay_and_audit']=True;row['accepted_inputs_unchanged']=True;row['status']='PASSED'
        save('result.json',state)
        print(json.dumps({'module':name,'status':row['status'],'endpoints':len(row['endpoints']),'object':object_pin}),flush=True)
    if len(state['targets'])==3 and all(t['status']=='PASSED' for t in state['targets']):state['status']='PASSED'
    state['completed']=sum(t['status']=='PASSED' for t in state['targets'])
    state['failed']=sum(t['status'].startswith('FAILED') for t in state['targets'])
    state['blocked']=3-len(state['targets']);save('result.json',state)
    print(json.dumps({'status':state['status'],'completed':state['completed'],'failed':state['failed'],'blocked':state['blocked'],'proof_invocations':state['proof_invocations']}),flush=True)

if __name__=='__main__':main()
