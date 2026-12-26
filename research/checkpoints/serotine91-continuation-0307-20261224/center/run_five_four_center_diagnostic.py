"""Root-owned three-stage center-gap full1 diagnostic. Preparation does not run this file."""
from pathlib import Path
import hashlib,json,os,re,resource,subprocess,time

B=Path(__file__).resolve().parent
PLAN=B/'five_four_center_diagnostic_preparation/DEPENDENCIES.json'
PLAN_SHA='8d57018ba4d1d42efe5fe5c5501c4e360b29c07a5fe52d6f8258c3d2ccc73ee3'
SOURCE_SHA='ff037bbf6da161b3c08356c5d32b7681d4cac8cbd32d5d68ed339ce3da0d82cb'
AUDIT_SHA='54a19767c0dcc86390dba3d3e46f50d35ee3c968f584f4f3ec47581016fcd365'

def sha(path):
    h=hashlib.sha256()
    with Path(path).open('rb') as f:
        for part in iter(lambda:f.read(1024*1024),b''):h.update(part)
    return h.hexdigest()

def checked(info):
    p=Path(info['path'])
    assert p.is_file() and p.stat().st_size==info['bytes'] and sha(p)==info['sha256'],str(p)
    return p

def caps():
    resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
    resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))

def main():
    assert sha(PLAN)==PLAN_SHA
    plan=json.loads(PLAN.read_text())
    assert plan['execution_owner']=='root'
    module=plan['module']
    assert module=='P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourCenterGap'
    assert plan['reused_import_count']==len(plan['reused_imports'])==40
    assert plan['new_targets']==plan['full_endpoints']==1 and plan['new_stages']==3
    assert plan['old_compilations']==plan['old_replays']==0
    assert plan['limits']=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'threads':1,'warning_as_error':True}
    source_origin=checked(plan['source']);audit_origin=checked(plan['audit'])
    assert sha(source_origin)==SOURCE_SHA and sha(audit_origin)==AUDIT_SHA
    meta=json.loads(checked(plan['metadata']).read_text())
    assert len(meta['endpoints'])==len(meta['type_examples'])==1
    assert meta['audit_header']+'\n'.join(meta['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in meta['endpoints'])==audit_origin.read_text()
    for info in plan['input_evidence']:checked(info)
    checked(plan['source_review'])
    runtime=plan['runtime'];lean=checked(runtime['lean']);checker=checked(runtime['checker'])
    assert sha(lean)=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
    assert sha(checker)=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
    P=B/'five_four_center_diagnostic';P.mkdir(exist_ok=False)
    W=P/'work';W.mkdir()
    pins={};restored={};seen=set()
    for name in plan['topological_import_order']:
        row=plan['reused_imports'][name]
        assert name!=module and name not in seen and all(d in seen for d in row['imports']),name
        assert re.findall(r'^import\s+(P196\.\S+)',Path(row['files']['.lean']['path']).read_text(),re.M)==row['imports'],name
        restored[name]={'source_status':row['status'],'imports':row['imports'],'evidence':row['evidence'],'files':{}}
        for ext,info in row['files'].items():
            origin=checked(info)
            dest=W/(name.replace('.','/')+ext);dest.parent.mkdir(parents=True,exist_ok=True)
            dest.symlink_to(origin.resolve())
            pins[str(dest)]={'bytes':info['bytes'],'sha256':info['sha256']}
            restored[name]['files'][ext]={'path':str(dest),'origin':str(origin),'resolved_origin':str(origin.resolve()),
                'bytes':info['bytes'],'sha256':info['sha256'],'transport':'read_only_symlink'}
        seen.add(name)
    assert seen==set(plan['reused_imports'])
    source=W/(module.replace('.','/')+'.lean');source.parent.mkdir(parents=True,exist_ok=True)
    source.write_bytes(source_origin.read_bytes())
    obj=source.with_suffix('.olean');assert not obj.exists()
    audit=P/'ImportedAudit.lean';audit.write_bytes(audit_origin.read_bytes())
    assert re.findall(r'^import\s+(\S+)',source.read_text(),re.M)==plan['direct_imports']
    assert all(n in seen for n in plan['direct_imports'])
    def verify():
        assert sha(PLAN)==PLAN_SHA
        for path,info in pins.items():
            p=Path(path);assert p.stat().st_size==info['bytes'] and sha(p)==info['sha256'],path
        assert sha(source)==SOURCE_SHA and sha(audit)==AUDIT_SHA
    verify()
    env=os.environ.copy();env.update(LEAN_PATH=str(W),LEAN_SYSROOT=str(lean.parent.parent),LEAN_NUM_THREADS='1',PATH=str(lean.parent)+os.pathsep+env.get('PATH',''))
    prep={'status':'LOCAL_NEW_FULL1_DIAGNOSTIC_PREPARED','execution_owner':'root','module':module,
      'source_packet':plan['source_packet'],'source_owner':plan['source_owner'],
      'source_sha256':sha(source),'audit_sha256':sha(audit),'source_bytes':source.stat().st_size,'audit_bytes':audit.stat().st_size,
      'dependency_plan':{'path':str(PLAN),'bytes':PLAN.stat().st_size,'sha256':PLAN_SHA},
      'reused_imports':restored,'reused_import_count':40,'project_module_closure_count':41,'input_pins':pins,
      'source_review':plan['source_review'],'runtime':runtime,'old_compilations':0,'old_replays':0,
      'new_targets':1,'full_endpoints':1,'new_stages':3,'canonical_acceptance_claim':False,
      'runtime_full_manifest_verified':False,'shared_runtime_modified':False,'ref_mutations':0,
      'diagnostic_script_sha256':sha(Path(__file__))}
    (P/'PREPARATION.json').write_text(json.dumps(prep,indent=2)+'\n')
    result={**prep,'status':'RUNNING_NEW_FULL1_DIAGNOSTIC','records':[]}
    def save():(P/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
    save()
    for stage,cmd in [('compile',[str(lean),'-DwarningAsError=true','-j1','-o',str(obj),str(source)]),
                      ('replay',[str(checker),'-v',module]),
                      ('audit',[str(lean),'-DwarningAsError=true','-j1',str(audit)])]:
        verify();before=sha(obj) if obj.exists() else None
        assert (before is None) if stage=='compile' else (before is not None)
        log=P/(stage+'.log');assert not log.exists()
        result['active_stage']={'stage':stage,'command':cmd};save();start=time.monotonic()
        with log.open('wb') as out:
            process=subprocess.Popen(cmd,cwd=W,env=env,stdout=out,stderr=subprocess.STDOUT,preexec_fn=caps)
            try:code=process.wait(timeout=1200)
            except subprocess.TimeoutExpired:process.kill();process.wait();code=124
        verify();after=sha(obj) if obj.exists() else None
        if code==0:
            assert after is not None
            if stage!='compile':assert after==before
        row={'stage':stage,'command':cmd,'exit_code':code,'seconds':time.monotonic()-start,
             'log_bytes':log.stat().st_size,'log_sha256':sha(log),
             'input_object_sha256':before if stage!='compile' else None,'object_sha256':after,
             'object_bytes':obj.stat().st_size if obj.exists() else None,
             'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'threads':1,'warning_as_error':True}
        result['records'].append(row);result.pop('active_stage',None);save();print(json.dumps(row),flush=True)
        if code:
            result['status']='FAILED_LOCAL_DIAGNOSTIC';save();raise SystemExit(1)
    result['status']='PASS_LOCAL_COMPILE_SAME_OBJECT_REPLAY_FULL1_AUDIT_CANONICAL_PENDING'
    result['all_reused_inputs_unchanged']=True;save();print(result['status'],flush=True)

if __name__=='__main__':main()
