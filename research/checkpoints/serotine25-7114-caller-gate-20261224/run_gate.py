#!/usr/bin/env python3
"""Exactly one frozen raw7114 target: strict compile, same-object replay, full2 audit."""
from pathlib import Path
import argparse, hashlib, importlib.util, json, math, os, sys, time
sys.dont_write_bytecode=True
def sha(b): return hashlib.sha256(b).hexdigest()
def save(p,d):
    p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(d,indent=2,sort_keys=True)+'\n')
def load(name,p):
    s=importlib.util.spec_from_file_location(name,p);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--packet',type=Path,required=True)
    ap.add_argument('--output',type=Path,required=True);ap.add_argument('--expected-control',required=True)
    a=ap.parse_args();a.packet=a.packet.resolve();a.output=a.output.resolve()
    prep=load('fixed_preparation',a.packet/'prepare.py');c=prep.read_control(a.packet,a.expected_control)
    assert os.environ.get('GITHUB_ACTIONS')=='true'
    assert os.environ.get('GITHUB_REF_NAME')==c['authorized_branch']
    assert (a.output/'control.json').read_bytes()==(a.packet/'control.json').read_bytes()
    before=json.loads((a.output/'before.json').read_bytes())
    assert before['status']=='EXACT_ORIGINAL_27_IMPORTS_STAGED' and not before['local_data_only']
    assert len(before['dependencies'])==27
    h=load('unchanged_original17_stage_helper',a.packet/'successor_gate.py')
    runtime=json.loads((a.output/'runtime/runtime-identity.json').read_bytes())
    assert runtime['status']=='PINNED_OFFICIAL_TOOLCHAIN_AND_CHECKER_READY'
    assert runtime['toolchain']==c['toolchain'] and runtime['checker_source_commit']==c['checker_commit']
    assert runtime['compiler_sha256']==c['compiler_sha256']
    a.compiler=Path(runtime['compiler']);a.checker=Path(runtime['checker'])
    for path,digest in runtime['bound_runtime_files'].items():assert sha(Path(path).read_bytes())==digest
    work=a.output/'work';target=c['target'];module=target['module']
    source=work/(module.replace('.','/')+'.lean');obj=source.with_suffix('.olean');audit=work/'ImportedAudit.lean'
    assert sha(source.read_bytes())==target['source_sha256'] and sha(audit.read_bytes())==target['audit_sha256']
    assert not obj.exists() and len(target['endpoints'])==2
    def old_state():
        for m,row in before['dependencies'].items():
            stem=work/m.replace('.','/')
            assert sha(stem.with_suffix('.lean').read_bytes())==row['source_sha256'],m
            assert sha(stem.with_suffix('.olean').read_bytes())==row['object_sha256'],m
        return before['dependencies']
    old_state()
    snapshots={str(p):sha(p.read_bytes()) for p in work.rglob('*') if p.is_file()}
    snapshots.update({str(a.packet/name):pin['sha256'] for name,pin in c['files'].items()})
    snapshots[str(a.packet/'control.json')]=a.expected_control
    snapshots.update(runtime['bound_runtime_files'])
    snapshots[str(a.output/'runtime/runtime-identity.json')]=sha((a.output/'runtime/runtime-identity.json').read_bytes())
    env=dict(os.environ);env['LEAN_PATH']=str(work)+os.pathsep+str(Path(runtime['sysroot'])/'lib/lean')
    env['LEAN_NUM_THREADS']='1';env['LEAN_SYSROOT']=runtime['sysroot']
    env['PATH']=str(a.compiler.parent)+os.pathsep+os.environ.get('PATH','')
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    output=a.output/'target';(output/'evidence').mkdir(parents=True)
    save(output/'evidence/dependency-reuse.json',{'status':'EXACT_ORIGINAL_27_IMPORTS_REUSED',
         'dependencies':old_state(),'dependency_compilations':0,'dependency_replays':0,'fabricated_traces':0})
    local=argparse.Namespace(**vars(a));local.output=output
    h.NATIVE_PROCESSES=0;start=time.monotonic();records=[];result=None
    def stage(kind,command):
        remaining=c['combined_native_budget_seconds']-(time.monotonic()-start)
        assert remaining>0,'Combined native budget exhausted'
        h.SECONDS=max(1,math.floor(remaining));h.MEMORY=c['memory_bytes']
        h.LIMITS={'memory_bytes':h.MEMORY,'cpu_seconds':h.SECONDS,'wall_seconds':h.SECONDS,
                  'combined_budget_seconds':c['combined_native_budget_seconds']}
        return h.run_stage(kind,command,work,local,env,source,obj,audit,snapshots)
    try:
        flags=['--root='+str(work),'-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true','-j1','-s65536']
        records.append(stage('compile',[str(a.compiler),*flags,'-o',str(obj),str(source)]))
        assert obj.is_file();object_hash=sha(obj.read_bytes());snapshots[str(obj)]=object_hash
        records.append(stage('replay',[str(a.checker),'-v',module]))
        records.append(stage('audit',[str(a.compiler),*flags,'-o',str(work/'ImportedAudit.olean'),str(audit)]))
        axioms=h.parse_axioms((output/'evidence/audit.log').read_text(),target['endpoints'])
        assert h.NATIVE_PROCESSES==3 and sha(obj.read_bytes())==object_hash
        h.check_snapshots(snapshots);old_state()
        result={'status':'ONE_MODULE_TWO_ENDPOINTS_STRICT_SAME_OBJECT_FULL_TYPE_PASS',
                'module':module,'source_commit':os.environ['GITHUB_SHA'],'workflow_run':os.environ['GITHUB_RUN_ID'],
                'source_sha256':target['source_sha256'],'object_sha256':object_hash,'object_bytes':obj.stat().st_size,
                'audit_source_sha256':target['audit_sha256'],'records':records,'endpoints':target['endpoints'],
                'axioms':axioms,'native_processes':3,'old_dependency_compilations':0,'old_dependency_replays':0,
                'target_lake_trace':None,'canonical_accepted_key':None,'verification_scope':'TARGET_ONLY',
                'original_import_count':27,'compiled_cache_context_rows':c['compiled_cache_context_rows'],
                'combined_native_seconds':time.monotonic()-start,
                'scope':'Only the exact raw7114 two-endpoint caller. No fifth/global scope or original P196 verdict.'}
    except Exception as error:
        result={'status':'FAILED','error':repr(error),'module':module,'records':records,
                'native_processes':h.NATIVE_PROCESSES,'source_commit':os.environ.get('GITHUB_SHA'),
                'workflow_run':os.environ.get('GITHUB_RUN_ID'),'combined_native_seconds':time.monotonic()-start}
        raise
    finally:
        try:
            old_state();h.check_snapshots(snapshots)
            save(a.output/'after.json',{'status':'EXACT_ORIGINAL_27_IMPORTS_UNCHANGED',
                 'dependencies':before['dependencies'],'native_processes':h.NATIVE_PROCESSES,
                 'old_dependency_compilations':0,'old_dependency_replays':0,'fabricated_traces':0})
        except Exception as error:
            if result is None:result={}
            result.update(status='FAILED',after_binding_error=repr(error))
        if result is not None:save(a.output/'result.json',result)
    assert result['status']=='ONE_MODULE_TWO_ENDPOINTS_STRICT_SAME_OBJECT_FULL_TYPE_PASS'
    print(json.dumps({'status':result['status'],'new_modules':1,'new_endpoints':2,'native_processes':3}))

if __name__=='__main__':
    try:main()
    except Exception as error:
        try:
            p=Path(sys.argv[sys.argv.index('--output')+1]);save(p/'controller-failure.json',{'status':'FAILED','error':repr(error),
                'actual_stage_receipts':[str(f.relative_to(p)) for f in p.glob('target/evidence/*.json')]})
        except Exception:pass
        raise
