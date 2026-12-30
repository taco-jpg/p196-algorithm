#!/usr/bin/env python3
"""Strict compile/replay/imported audit for the exact twenty reviewed candidates."""
from pathlib import Path
import importlib.util, json, os, re, traceback, sys
ROOT=Path('/workspace/scratch/2fda1e9ac317').resolve(strict=True)
BASE=ROOT/'native-core27'
spec=importlib.util.spec_from_file_location('ordered_helpers',ROOT/'native-eighteen/resume_gate_006.py')
h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h);g=h.g
PLAN=json.loads((BASE/sys.argv[1]).read_text())
g.BASE=BASE;g.PLAN=PLAN;g.SOURCES=BASE/'sources';g.LIB=BASE/'lib';g.RUN=BASE/PLAN['run_directory']
g.LIMIT=PLAN['strict_limits'];g.CPU=sorted(os.sched_getaffinity(0))[min(1,len(os.sched_getaffinity(0))-1)]
g.ENV=dict(os.environ,LEAN_PATH=str(g.LIB),LEAN_NUM_THREADS='1')
g.ENV.pop('LEAN_SYSROOT',None)
g.ENV['PATH']=str(Path(PLAN['compiler']['path']).parent)+os.pathsep+os.environ['PATH']

def main():
    assert __debug__ and not g.RUN.exists()
    prep=json.loads((BASE/'preparation001.json').read_text());assert prep['status']=='PASS'
    assert prep['plan']==g.pin((BASE/'plan001.json').read_bytes())
    prior=json.loads((BASE/PLAN['prior_completed_gate']).read_text())
    previous=[t for t in prior['targets'] if t['status']=='PASSED']
    assert len(previous)==PLAN['reuse_completed_count'] and prior['status']=='FAILED'
    assert all(prior['targets'][i] is previous[i] for i in range(len(previous)))
    assert len(PLAN['accepted'])==95 and len(PLAN['targets'])==20
    assert sum(len(t['endpoints']) for t in PLAN['targets'])==200
    assert sum(t['source_pin']['bytes'] for t in PLAN['targets'])==PLAN['counts']['source_bytes']
    for key in ('compiler','checker'):
        assert g.hashlib.sha256(Path(PLAN[key]['path']).read_bytes()).hexdigest()==PLAN[key]['sha256']
    snapshot={};existing=set();seen=set()
    for row in PLAN['accepted']:
        for kind,prefix,suffix in [('source','accepted/sources','.lean'),('object','lib','.olean')]:
            path=BASE/prefix/(row['module'].replace('.','/')+suffix)
            snapshot[str(path)]=g.checked_file(path,row[kind+'_pin'])
            if kind=='object':existing.add(str(path))
        seen.add(row['module'])
    for row in previous:
        g.checked_file(Path(row['object']),row['object_pin'])
        snapshot[row['object']]=row['object_pin'];existing.add(row['object'])
    assert {str(p) for p in g.LIB.rglob('*.olean')}==existing
    for target in PLAN['targets']:
        source=g.SOURCES/(target['module'].replace('.','/')+'.lean');g.checked_file(source,target['source_pin'])
        text=source.read_text();assert re.findall(r'^import\s+(\S+)\s*$',text,re.M)==target['imports']
        assert all(dep in seen for dep in target['imports'])
        assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b',text,re.M)
        assert 'set_option warningAsError false' not in text
        seen.add(target['module'])
    g.RUN.mkdir()
    state={'schema':'p196.native.core27.strict-gate-result.v1','status':'RUNNING',
           'driver_pin':g.pin(Path(__file__).read_bytes()),
           'parser_driver_pin':g.pin((ROOT/'native-eighteen/resume_gate_006.py').read_bytes()),
           'stage_driver_pin':g.pin((ROOT/'native-eighteen/run_gate_002.py').read_bytes()),
           'plan_pin':g.pin((BASE/sys.argv[1]).read_bytes()),
           'preparation_pin':g.pin((BASE/'preparation001.json').read_bytes()),
           'sourcecut_peer':PLAN['sourcecut_peer'],'runtime_peer':PLAN['runtime_peer'],
           'accepted_input_count':95,'accepted_member_count':190,'accepted_rebuilds':0,
           'targets':[],'proof_invocations':0,'actual196_resolved':False,
           'reused_completed_candidates':len(previous),'prior_gate_pin':g.pin((BASE/PLAN['prior_completed_gate']).read_bytes())}
    g.save('result.json',state)
    try:
        for index,target in enumerate(PLAN['targets']):
            name=target['module'];source=g.SOURCES/(name.replace('.','/')+'.lean');obj=g.LIB/(name.replace('.','/')+'.olean')
            if index<len(previous):
                row=previous[index]
                assert row['module']==name and row['source_pin']==target['source_pin']
                state['targets'].append(row);g.save('result.json',state);continue
            assert not obj.exists()
            row={'module':name,'source':str(source),'source_pin':target['source_pin'],'object':str(obj),
                 'endpoints':target['endpoints'],'status':'RUNNING','stages':[]}
            state['targets'].append(row);g.save('result.json',state)
            build=g.stage('strict-build-'+str(index),[PLAN['compiler']['path'],'-j1','-DwarningAsError=true','-o',str(obj),str(source)])
            row['stages'].append(build);state['proof_invocations']+=1;g.save('result.json',state)
            if build['status']!='passed':row['status']='FAILED_STRICT';state['status']='FAILED';break
            obj.chmod(0o444);row['object_pin']=g.pin(obj.read_bytes());g.checked_file(source,target['source_pin'])
            row['build_axioms']=h.ordered_axiom_map(Path(build['log']),target['endpoints'])
            replay=g.stage('official-same-object-replay-'+str(index),[PLAN['checker']['path'],name])
            row['stages'].append(replay);state['proof_invocations']+=1;g.save('result.json',state)
            g.checked_file(obj,row['object_pin']);g.checked_file(source,target['source_pin'])
            if replay['status']!='passed':row['status']='FAILED_REPLAY';state['status']='FAILED';break
            audit=g.RUN/('AuditTarget'+str(index)+'.lean')
            audit.write_text('import '+name+'\n'+''.join('#print axioms '+ep+'\n' for ep in target['endpoints']));audit.chmod(0o444)
            audit_stage=g.stage('audit-imported-endpoints-'+str(index),[PLAN['compiler']['path'],'-j1','-DwarningAsError=true',str(audit)])
            row['stages'].append(audit_stage);state['proof_invocations']+=1;g.save('result.json',state)
            if audit_stage['status']!='passed':row['status']='FAILED_IMPORTED_AUDIT';state['status']='FAILED';break
            row['imported_axioms']=h.ordered_axiom_map(Path(audit_stage['log']),target['endpoints'])
            assert row['imported_axioms']==row['build_axioms']
            g.checked_file(obj,row['object_pin']);g.checked_file(source,target['source_pin'])
            for p,expected in snapshot.items():g.checked_file(Path(p),expected)
            snapshot[str(obj)]=row['object_pin']
            row.update(status='PASSED',same_object_after_replay_and_audit=True,accepted_inputs_unchanged=True)
            g.save('result.json',state)
            print(json.dumps({'module':name,'status':'PASSED','endpoints':len(target['endpoints']),'object':row['object_pin']}),flush=True)
        if len(state['targets'])==20 and all(t['status']=='PASSED' for t in state['targets']):state['status']='PASSED'
        state.update(completed=sum(t['status']=='PASSED' for t in state['targets']),failed=sum(t['status'].startswith('FAILED') for t in state['targets']),blocked=20-len(state['targets']))
        g.save('result.json',state)
        print(json.dumps({k:state[k] for k in ['status','completed','failed','blocked','proof_invocations']}),flush=True)
    except BaseException:
        state['status']='FAILED_DRIVER';state['driver_exception']=traceback.format_exc();g.save('result.json',state);raise

if __name__=='__main__':main()
