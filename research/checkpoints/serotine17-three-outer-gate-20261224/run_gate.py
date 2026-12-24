#!/usr/bin/env python3
"""One remaining frozen module only, with exact old objects and three real native stages."""
from pathlib import Path
import argparse,hashlib,importlib.util,json,math,os,sys,time
sys.dont_write_bytecode=True
def sha(b):return hashlib.sha256(b).hexdigest()
def load(name,p):
    spec=importlib.util.spec_from_file_location(name,p);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
def save(p,d):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(d,indent=2,sort_keys=True)+'\n')
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--packet',type=Path,required=True);ap.add_argument('--output',type=Path,required=True);ap.add_argument('--expected-control',required=True);a=ap.parse_args()
    a.packet=a.packet.resolve();a.output=a.output.resolve();work=a.output/'work';raw=(a.packet/'control.json').read_bytes()
    assert sha(raw)==a.expected_control and (a.output/'control.json').read_bytes()==raw
    c=json.loads(raw);assert os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_REF_NAME')=='research/serotine17-000-adjacency-verify-20261224'
    assert c['schema']=='p196-r17-outer-three-four-continuation-v1' and len(c['modules'])==1
    for name,pin in c['files'].items():
        b=(a.packet/name).read_bytes();assert sha(b)==pin['sha256'] and len(b)==pin['bytes'],name
    h=load('original_successor_gate',a.packet/'successor_gate.py')
    runtime=Path('/workspace/scratch/ffba608bf883/native_runtime')
    a.compiler=runtime/'runtime/toolchain/bin/lean';a.checker=runtime/'runtime/checker/.lake/build/bin/lean4checker';a.runtime_receipt=runtime/'export_evidence/export_receipt.json'
    runtime_receipt=h.validate_runtime(a,c)
    hydration=json.loads((a.output/'runtime-hydration.json').read_bytes())
    assert hydration['status']=='EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH' and hydration['records_verified']==5145 and hydration['native_processes_launched']==0
    before=json.loads((a.output/'before.json').read_bytes());assert len(before['dependencies'])==6
    def old_state():
        rows={}
        for m,row in before['dependencies'].items():
            stem=work/m.replace('.','/')
            s=stem.with_suffix('.lean').read_bytes();o=stem.with_suffix('.olean').read_bytes()
            assert sha(s)==row['source_sha256'] and sha(o)==row['object_sha256'],m
            rows[m]=dict(row)
            if 'original_trace_sha256' in row:assert sha(stem.with_suffix('.trace').read_bytes())==row['original_trace_sha256']
        return rows
    old_state()
    snapshots={str(p):h.digest(p) for p in work.rglob('*') if p.is_file()}
    snapshots.update({str(a.packet/name):pin['sha256'] for name,pin in c['files'].items()})
    snapshots[str(a.packet/'control.json')]=a.expected_control
    env=dict(os.environ);env['LEAN_PATH']=str(work)+os.pathsep+str(runtime/'runtime/toolchain/lib/lean');env['LEAN_NUM_THREADS']='1';env['LEAN_SYSROOT']=str(runtime/'runtime/toolchain')
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    accepted=[];current=None;records=[];h.NATIVE_PROCESSES=0;start=time.monotonic()
    def stage(kind,command,local_args,source,obj,audit):
        remaining=1200-(time.monotonic()-start);assert remaining>0,'Combined1200-second native budget exhausted'
        h.SECONDS=max(1,math.floor(remaining));h.LIMITS={'memory_bytes':8*1024**3,'cpu_seconds':h.SECONDS,'wall_seconds':h.SECONDS,'combined_budget_seconds':1200}
        return h.run_stage(kind,command,work,local_args,env,source,obj,audit,snapshots)
    result=None
    try:
        for index,row in enumerate(c['modules']):
            current=row['module'];records=[]
            source=work/(current.replace('.','/')+'.lean');obj=source.with_suffix('.olean');audit=work/(row['short']+'Audit.lean')
            assert not obj.exists() and sha(source.read_bytes())==row['source_sha256'] and sha(audit.read_bytes())==row['audit_sha256']
            output=a.output/'modules'/('%02d-'%index+row['short']);(output/'evidence').mkdir(parents=True)
            save(output/'evidence/dependency-reuse.json',{'status':'EXACT_ACCEPTED_DEPENDENCIES_REUSED','dependencies':old_state(),'dependency_compilations':0,'dependency_replays':0,'fabricated_traces':0})
            local=argparse.Namespace(**vars(a));local.output=output
            flags=['--root='+str(work),'-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true','-j1']
            records.append(stage('compile',[str(a.compiler),*flags,'-o',str(obj),str(source)],local,source,obj,audit))
            assert obj.is_file();object_hash=sha(obj.read_bytes());snapshots[str(obj)]=object_hash
            records.append(stage('replay',[str(a.checker),'-v',current],local,source,obj,audit))
            records.append(stage('audit',[str(a.compiler),*flags,str(audit)],local,source,obj,audit))
            axioms=h.parse_axioms((output/'evidence/audit.log').read_text(),row['endpoints'])
            assert sha(obj.read_bytes())==object_hash;h.check_snapshots(snapshots);h.validate_runtime(a,c);old_state()
            item={'status':'STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS','module':current,'source_sha256':row['source_sha256'],'object_sha256':object_hash,'object_bytes':obj.stat().st_size,'audit_source_sha256':row['audit_sha256'],'original_source_commit':row['original_source_commit'],'source_commit':os.environ['GITHUB_SHA'],'workflow_run':os.environ['GITHUB_RUN_ID'],'records':records,'endpoints':row['endpoints'],'axioms':axioms,'native_processes':3,'dependency_compilations':0,'dependency_replays':0,'fabricated_traces':0,'scope':'Exact four endpoints only; no canonical activation or whole196 verdict'}
            save(output/'result.json',item);accepted.append(item);save(a.output/'progress.json',{'accepted_modules':accepted,'native_processes':h.NATIVE_PROCESSES})
        assert h.NATIVE_PROCESSES==3 and len(accepted)==1
        result={'status':'ONE_MODULE_FOUR_ENDPOINTS_PASS','source_commit':os.environ['GITHUB_SHA'],'workflow_run':os.environ['GITHUB_RUN_ID'],'accepted_modules':accepted,'native_processes':3,'dependency_compilations':0,'dependency_replays':0,'combined_native_seconds':time.monotonic()-start,'scope':'Standalone exact-source proof gate; canonical integration remains separate'}
    except Exception as error:
        result={'status':'FAILED','error':repr(error),'failed_module':current,'accepted_modules':accepted,'completed_records':records,'native_processes':h.NATIVE_PROCESSES,'combined_native_seconds':time.monotonic()-start,'source_commit':os.environ.get('GITHUB_SHA'),'workflow_run':os.environ.get('GITHUB_RUN_ID')}
        raise
    finally:
        try:
            rows=old_state();h.check_snapshots(snapshots);h.validate_runtime(a,c)
            save(a.output/'after.json',{'status':'EXACT_SIX_ACCEPTED_IMPORTS_UNCHANGED','dependencies':rows,'native_processes':h.NATIVE_PROCESSES,'dependency_compilations':0,'dependency_replays':0,'fabricated_traces':0})
        except Exception as error:
            if result is None:result={}
            result.update(status='FAILED',after_binding_error=repr(error))
        if result is not None:save(a.output/'result.json',result)
    assert result['status']=='ONE_MODULE_FOUR_ENDPOINTS_PASS'
    print(json.dumps({'status':result['status'],'modules':1,'endpoints':4,'native_processes':3}))
if __name__=='__main__':
    try:main()
    except Exception as error:
        try:
            out=Path(sys.argv[sys.argv.index('--output')+1])
            save(out/'controller-failure.json',{'status':'CONTROLLER_FAILED','error':repr(error),'source_commit':os.environ.get('GITHUB_SHA'),'workflow_run':os.environ.get('GITHUB_RUN_ID'),'actual_stage_receipts':[str(p.relative_to(out)) for p in out.glob('modules/*/evidence/*.json')]})
        except Exception:pass
        raise
