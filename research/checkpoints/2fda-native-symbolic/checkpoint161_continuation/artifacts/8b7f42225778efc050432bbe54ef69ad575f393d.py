#!/usr/bin/env python3
"""Isolated strict candidate compile and same-object replay/imported audit.

Existing import objects are checked and never rebuilt. Each attempt preserves
its complete source, plan, logs and result. The compiler and checker are pinned.
"""
from pathlib import Path
import argparse,hashlib,json,os,re,resource,signal,subprocess,time,shutil
BASE=Path(__file__).resolve().parent
MODULE='P196.Actual196OneGrowthFirstHitNineNinePredecessors'
SOURCE=BASE/'sources'/(MODULE.replace('.','/')+'.lean')
CLOSURE=json.loads((BASE/'reports/import-closure.json').read_text())
LIMIT=CLOSURE['limits']
def pin(data):
    return {'blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),
            'sha256':hashlib.sha256(data).hexdigest(),'bytes':len(data)}
def save(path,obj):path.write_text(json.dumps(obj,indent=2)+'\n')
def check_inputs():
    for row in CLOSURE['rows']:
        assert pin(Path(row['source_path']).read_bytes())==row['source']
        assert pin(Path(row['object_path']).read_bytes())==row['object']
    for key in ('compiler','checker'):
        assert hashlib.sha256(Path(CLOSURE[key]['path']).read_bytes()).hexdigest()==CLOSURE[key]['sha256']
def axiom_map(path,endpoints):
    result={}
    pattern=r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for m in re.finditer(pattern,path.read_text(),re.S):
        assert m.group(1) not in result
        value=[] if m.group(2) is None else [x.strip() for x in m.group(2).split(',') if x.strip()]
        assert len(value)==len(set(value)) and set(value)<= {'propext','Classical.choice','Quot.sound'}
        result[m.group(1)]=value
    assert list(result)==endpoints,(list(result),endpoints)
    return result
def main():
    ap=argparse.ArgumentParser();ap.add_argument('attempt',type=int);ap.add_argument('--finish',action='store_true');args=ap.parse_args()
    directory=BASE/('attempt'+str(args.attempt).zfill(3))
    cpu=min(os.sched_getaffinity(0))
    env=dict(os.environ,LEAN_PATH=str(BASE/'lib'),LEAN_NUM_THREADS='1',PATH=str(Path(CLOSURE['compiler']['path']).parent)+os.pathsep+os.environ.get('PATH',''))
    env.pop('LEAN_SYSROOT',None)
    def limits():
        resource.setrlimit(resource.RLIMIT_AS,(LIMIT['address_space_bytes'],LIMIT['address_space_bytes']))
        resource.setrlimit(resource.RLIMIT_CPU,(LIMIT['cpu_seconds'],LIMIT['cpu_seconds']))
        os.sched_setaffinity(0,{cpu})
    def stage(label,command):
        log=directory/(label+'.log');started=time.monotonic();timeout=False
        with log.open('xb') as f:
            p=subprocess.Popen(command,cwd=BASE/'sources',env=env,stdout=f,stderr=subprocess.STDOUT,preexec_fn=limits,start_new_session=True)
            try:code=p.wait(timeout=LIMIT['wall_seconds'])
            except subprocess.TimeoutExpired:
                timeout=True;os.killpg(p.pid,signal.SIGKILL);code=p.wait()
        row={'name':label,'command':command,'cwd':str(BASE/'sources'),'LEAN_PATH':env['LEAN_PATH'],'PATH_compiler_prefix':str(Path(CLOSURE['compiler']['path']).parent),
             'limits':LIMIT,'cpu_affinity':[cpu],'exit_code':code,'wall_timeout':timeout,'elapsed_seconds':time.monotonic()-started,'log':str(log),'log_pin':pin(log.read_bytes()),
             'status':'PASS' if code==0 and not timeout else 'FAIL'}
        save(directory/(label+'.json'),row);return row
    check_inputs()
    if not args.finish:
        assert not directory.exists();directory.mkdir()
        body=SOURCE.read_bytes();endpoints=json.loads((BASE/'reports/current-endpoints.json').read_text())
        assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b',body.decode(),re.M)
        assert 'set_option warningAsError false' not in body.decode()
        frozen=directory/SOURCE.name;frozen.write_bytes(body);frozen.chmod(0o444)
        plan={'schema':'p196.orbit.global-k1-nine-nine-predecessors.strict-plan.v1','attempt':args.attempt,'module':MODULE,'source':pin(body),'endpoints':endpoints,
              'imports':re.findall(r'^import\s+([A-Za-z0-9_.]+)\s*$',body.decode(),re.M),'input_closure':pin((BASE/'reports/import-closure.json').read_bytes()),
              'compiler':CLOSURE['compiler'],'checker':CLOSURE['checker'],'limits':LIMIT,'accepted_rebuilds':0,'historical_proof_replays':0}
        save(directory/'plan.json',plan)
        result={'schema':'p196.orbit.global-k1-nine-nine-predecessors.strict-result.v1','attempt':args.attempt,'module':MODULE,'status':'RUNNING','plan':pin((directory/'plan.json').read_bytes()),
                'driver':pin(Path(__file__).read_bytes()),'source':pin(body),'endpoints':endpoints,'input_modules':len(CLOSURE['rows']),'stages':[],'accepted_rebuilds':0,'actual196_resolved':False}
        save(directory/'result.json',result)
        obj=directory/'candidate.olean'
        row=stage('strict',[CLOSURE['compiler']['path'],'-j1','-DwarningAsError=true','-o',str(obj),str(SOURCE)])
        result['stages'].append(row)
        if row['status']=='PASS':
            assert pin(SOURCE.read_bytes())==result['source'];obj.chmod(0o444)
            result['object']=pin(obj.read_bytes());result['strict_axioms']=axiom_map(directory/'strict.log',endpoints);result['status']='STRICT_PASS_REPLAY_PENDING'
            dest=BASE/'lib'/(MODULE.replace('.','/')+'.olean')
            if dest.exists():
                old=pin(dest.read_bytes());result['superseded_local_object']=old;dest.unlink()
            shutil.copyfile(obj,dest);dest.chmod(0o444)
        else:result['status']='STRICT_FAILED'
    else:
        result=json.loads((directory/'result.json').read_text());assert result['status']=='STRICT_PASS_REPLAY_PENDING'
        endpoints=result['endpoints'];obj=BASE/'lib'/(MODULE.replace('.','/')+'.olean')
        assert pin(SOURCE.read_bytes())==result['source'] and pin(obj.read_bytes())==result['object']
        row=stage('official-replay',[CLOSURE['checker']['path'],MODULE]);result['stages'].append(row)
        assert pin(obj.read_bytes())==result['object']
        if row['status']!='PASS':result['status']='REPLAY_FAILED'
        else:
            audit=directory/'ImportedAudit.lean';audit.write_text('import '+MODULE+'\n'+''.join('#print axioms '+ep+'\n' for ep in endpoints));audit.chmod(0o444)
            row=stage('imported-axioms',[CLOSURE['compiler']['path'],'-j1','-DwarningAsError=true',str(audit)]);result['stages'].append(row)
            if row['status']=='PASS':
                result['imported_axioms']=axiom_map(directory/'imported-axioms.log',endpoints)
                assert result['imported_axioms']==result['strict_axioms'] and pin(obj.read_bytes())==result['object']
                result['status']='PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT';result['same_object_unchanged']=True
            else:result['status']='IMPORTED_AUDIT_FAILED'
    check_inputs();result['inputs_unchanged']=True;save(directory/'result.json',result)
    print(json.dumps({k:result[k] for k in ('status','attempt','source','input_modules')}),flush=True)
if __name__=='__main__':main()
