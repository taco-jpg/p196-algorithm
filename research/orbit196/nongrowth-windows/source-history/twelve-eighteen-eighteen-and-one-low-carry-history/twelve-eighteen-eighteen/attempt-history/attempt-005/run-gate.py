#!/usr/bin/env python3
"""Reuse both completed modules; compile only the repaired Restriction."""
from pathlib import Path
import importlib.util, json, os, re

BASE=Path('/workspace/scratch/2fda1e9ac317/native-eighteen').resolve(strict=True)
spec=importlib.util.spec_from_file_location('gate_helpers',BASE/'run_gate_002.py')
g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
g.PLAN=json.loads((BASE/'gate-plan-005.json').read_text())
g.RUN=BASE/'gate005'
g.ENV['PATH']=str(Path(g.PLAN['compiler']['path']).parent)+os.pathsep+os.environ['PATH']

def main():
    assert __debug__ and not g.RUN.exists()
    prior=json.loads((BASE/'gate004/result.json').read_text())
    assert prior['status']=='FAILED' and len(prior['targets'])==3
    first=prior['targets'][0]
    assert first['status']=='PASSED'
    for key in ('compiler','checker'):
        assert g.hashlib.sha256(Path(g.PLAN[key]['path']).read_bytes()).hexdigest()==g.PLAN[key]['sha256']
    accepted=json.loads((BASE/'accepted89-inputs.json').read_text())['rows']
    assert len(accepted)==89
    snapshot={}
    for row in accepted:
        for kind,prefix,suffix in [('source','accepted/sources','.lean'),('object','lib','.olean')]:
            path=BASE/prefix/(row['module'].replace('.','/')+suffix)
            snapshot[str(path)]=g.checked_file(path,row[kind])
    existing={str(BASE/'lib'/(r['module'].replace('.','/')+'.olean')) for r in accepted}
    for previous in prior['targets'][:2]:
        assert previous['status']=='PASSED'
        existing.add(previous['object'])
        g.checked_file(Path(previous['object']),previous['object_pin'])
    assert {str(p) for p in g.LIB.rglob('*.olean')}==existing
    g.checked_file(Path(first['object']),first['object_pin'])
    for target in g.PLAN['targets']:
        source=g.SOURCES/(target['module'].replace('.','/')+'.lean')
        g.checked_file(source,target['source_pin'])
        assert re.findall(r'^import\s+([A-Za-z0-9_.]+)\s*$',source.read_text(),re.M)==target['imports']
        assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b',source.read_text(),re.M)
    g.RUN.mkdir()
    state={'schema':'p196.native.eighteen.strict-gate-result.v1','status':'RUNNING','attempt':5,
           'driver_pin':g.pin(Path(__file__).read_bytes()),
           'reused_driver_pin':g.pin((BASE/'run_gate_002.py').read_bytes()),
           'prior_gate_pin':g.pin((BASE/'gate004/result.json').read_bytes()),
           'plan_pin':g.pin((BASE/'gate-plan-005.json').read_bytes()),
           'materialization_pin':g.pin((BASE/'accepted189-materialization.json').read_bytes()),
           'runtime_identity_pin':g.pin((BASE/'runtime-file-identity.json').read_bytes()),
           'environment_repair':'Prepend exact pinned compiler bin directory to PATH for official checker subprocess.',
           'checker_PATH':g.ENV['PATH'],'accepted_input_count':89,'accepted_member_count':178,
           'accepted_rebuilds':0,'reused_candidate_builds':2,'proof_invocations':0,'targets':[],
           'actual196_resolved':False}
    g.save('result.json',state)
    for index,target in enumerate(g.PLAN['targets']):
        name=target['module'];source=g.SOURCES/(name.replace('.','/')+'.lean');obj=g.LIB/(name.replace('.','/')+'.olean')
        row={'module':name,'source':str(source),'source_pin':target['source_pin'],'object':str(obj),
             'endpoints':target['endpoints'],'status':'RUNNING','stages':[]}
        state['targets'].append(row);g.save('result.json',state)
        if index<2:
            previous=prior['targets'][index]
            assert previous['module']==name and previous['source_pin']==target['source_pin']
            row.update(previous)
            row['reused_completed_gate']='gate004/result.json'
            snapshot[str(obj)]=row['object_pin']
            g.save('result.json',state)
            continue
        else:
            assert not obj.exists()
            build=g.stage('strict-build-'+str(index),[g.PLAN['compiler']['path'],'-j1','-DwarningAsError=true','-o',str(obj),str(source)])
            row['stages'].append(build);state['proof_invocations']+=1;g.save('result.json',state)
            if build['status']!='passed':row['status']='FAILED_STRICT';state['status']='FAILED';g.save('result.json',state);break
            g.checked_file(source,target['source_pin']);obj.chmod(0o444)
            row['object_pin']=g.pin(obj.read_bytes())
            row['build_axioms']=g.axiom_map(Path(build['log']),target['endpoints'])
        replay=g.stage('official-same-object-replay-'+str(index),[g.PLAN['checker']['path'],name])
        row['stages'].append(replay);state['proof_invocations']+=1;g.save('result.json',state)
        g.checked_file(obj,row['object_pin']);g.checked_file(source,target['source_pin'])
        if replay['status']!='passed':row['status']='FAILED_REPLAY';state['status']='FAILED';g.save('result.json',state);break
        audit=g.RUN/('AuditTarget'+str(index)+'.lean')
        audit.write_text('import '+name+'\n'+''.join('#print axioms '+ep+'\n' for ep in target['endpoints']));audit.chmod(0o444)
        audit_stage=g.stage('audit-imported-endpoints-'+str(index),[g.PLAN['compiler']['path'],'-j1','-DwarningAsError=true',str(audit)])
        row['stages'].append(audit_stage);state['proof_invocations']+=1;g.save('result.json',state)
        g.checked_file(obj,row['object_pin']);g.checked_file(source,target['source_pin'])
        if audit_stage['status']!='passed':row['status']='FAILED_IMPORTED_AUDIT';state['status']='FAILED';g.save('result.json',state);break
        row['imported_axioms']=g.axiom_map(Path(audit_stage['log']),target['endpoints'])
        assert row['imported_axioms']==row['build_axioms']
        for p,expected in snapshot.items():g.checked_file(Path(p),expected)
        snapshot[str(obj)]=row['object_pin']
        row['same_object_after_replay_and_audit']=True;row['accepted_inputs_unchanged']=True;row['status']='PASSED'
        g.save('result.json',state)
        print(json.dumps({'module':name,'status':row['status'],'endpoints':len(row['endpoints']),'object':row['object_pin']}),flush=True)
    if len(state['targets'])==3 and all(t['status']=='PASSED' for t in state['targets']):state['status']='PASSED'
    state['completed']=sum(t['status']=='PASSED' for t in state['targets'])
    state['failed']=sum(t['status'].startswith('FAILED') for t in state['targets'])
    state['blocked']=3-len(state['targets']);g.save('result.json',state)
    print(json.dumps({k:state[k] for k in ['status','completed','failed','blocked','proof_invocations']}),flush=True)

if __name__=='__main__':main()
