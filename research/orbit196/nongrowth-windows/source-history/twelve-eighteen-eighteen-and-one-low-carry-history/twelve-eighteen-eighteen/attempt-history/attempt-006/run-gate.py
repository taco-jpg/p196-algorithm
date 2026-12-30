#!/usr/bin/env python3
"""Finish the compiled Restriction object using a source-order axiom parser."""
from pathlib import Path
import importlib.util, json, os, re

BASE=Path('/workspace/scratch/2fda1e9ac317/native-eighteen').resolve(strict=True)
spec=importlib.util.spec_from_file_location('gate_helpers',BASE/'run_gate_002.py')
g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
g.PLAN=json.loads((BASE/'gate-plan-005.json').read_text())
g.RUN=BASE/'gate006'
g.ENV['PATH']=str(Path(g.PLAN['compiler']['path']).parent)+os.pathsep+os.environ['PATH']

def ordered_axiom_map(path,endpoints):
    observed={}
    pattern=r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for match in re.finditer(pattern,path.read_text(),re.S):
        name=match.group(1);assert name not in observed
        observed[name]=[x.strip() for x in (match.group(2) or '').split(',') if x.strip()]
    assert list(observed)==endpoints,(list(observed),endpoints)
    for value in observed.values():
        assert len(value)==len(set(value)) and set(value)<=set(g.PLAN['allowed_axioms'])
    return observed

def main():
    assert __debug__ and not g.RUN.exists()
    prior=json.loads((BASE/'gate005/result.json').read_text())
    assert prior['status']=='RUNNING' and len(prior['targets'])==3
    assert all(x['status']=='PASSED' for x in prior['targets'][:2])
    last=prior['targets'][2];assert last['status']=='RUNNING'
    build=last['stages'][0];assert build['status']=='passed' and build['exit_code']==0
    assert len(last['stages'])==1 and g.pin(Path(build['log']).read_bytes())==build['log_pin']
    for key in ('compiler','checker'):
        assert g.hashlib.sha256(Path(g.PLAN[key]['path']).read_bytes()).hexdigest()==g.PLAN[key]['sha256']
    accepted=json.loads((BASE/'accepted89-inputs.json').read_text())['rows'];assert len(accepted)==89
    snapshot={}
    for row in accepted:
        for kind,prefix,suffix in [('source','accepted/sources','.lean'),('object','lib','.olean')]:
            path=BASE/prefix/(row['module'].replace('.','/')+suffix)
            snapshot[str(path)]=g.checked_file(path,row[kind])
    for index,target in enumerate(g.PLAN['targets']):
        g.checked_file(g.SOURCES/(target['module'].replace('.','/')+'.lean'),target['source_pin'])
        if index<2:
            previous=prior['targets'][index]
            assert previous['source_pin']==target['source_pin']
            snapshot[previous['object']]=g.checked_file(Path(previous['object']),previous['object_pin'])
    obj=Path(last['object']);object_pin=g.pin(obj.read_bytes());g.checked_file(obj,object_pin)
    expected={str(BASE/'lib'/(r['module'].replace('.','/')+'.olean')) for r in accepted}
    expected.update(x['object'] for x in prior['targets'])
    assert {str(p) for p in g.LIB.rglob('*.olean')}==expected
    parsed=ordered_axiom_map(Path(build['log']),last['endpoints'])
    g.RUN.mkdir()
    state={'schema':'p196.native.eighteen.strict-gate-result.v1','status':'RUNNING','attempt':6,
           'driver_pin':g.pin(Path(__file__).read_bytes()),
           'reused_driver_pin':g.pin((BASE/'run_gate_002.py').read_bytes()),
           'prior_gate_pin':g.pin((BASE/'gate005/result.json').read_bytes()),
           'plan_pin':g.pin((BASE/'gate-plan-005.json').read_bytes()),
           'materialization_pin':g.pin((BASE/'accepted189-materialization.json').read_bytes()),
           'runtime_identity_pin':g.pin((BASE/'runtime-file-identity.json').read_bytes()),
           'parser_repair':'A single ordered regex handles both axiom-dependent and axiom-free reports. Exact endpoint order and allowed-axiom checks retained.',
           'checker_PATH':g.ENV['PATH'],'accepted_input_count':89,'accepted_member_count':178,
           'accepted_rebuilds':0,'reused_candidate_builds':3,'proof_invocations':0,
           'targets':prior['targets'][:2],'actual196_resolved':False}
    row=dict(last);row.update(object_pin=object_pin,build_axioms=parsed,reused_build=build,stages=[])
    state['targets'].append(row);g.save('result.json',state)
    g.save('prior-driver-exception.json',{'status':'PRESERVED_PARSER_ORDER_FAILURE_AFTER_STRICT_PASS',
           'prior_result':state['prior_gate_pin'],'strict_build':build,
           'unchanged_compiled_object':object_pin,'correctly_parsed_endpoint_count':len(parsed),
           'no_source_change':True,'no_rebuild':True})
    replay=g.stage('official-same-object-replay-2',[g.PLAN['checker']['path'],row['module']])
    row['stages'].append(replay);state['proof_invocations']+=1;g.save('result.json',state)
    g.checked_file(obj,object_pin)
    if replay['status']!='passed':
        row['status']='FAILED_REPLAY';state['status']='FAILED';g.save('result.json',state);return
    audit=g.RUN/'AuditTarget2.lean'
    audit.write_text('import '+row['module']+'\n'+''.join('#print axioms '+ep+'\n' for ep in row['endpoints']));audit.chmod(0o444)
    audit_stage=g.stage('audit-imported-endpoints-2',[g.PLAN['compiler']['path'],'-j1','-DwarningAsError=true',str(audit)])
    row['stages'].append(audit_stage);state['proof_invocations']+=1;g.save('result.json',state)
    g.checked_file(obj,object_pin);g.checked_file(Path(row['source']),row['source_pin'])
    if audit_stage['status']!='passed':
        row['status']='FAILED_IMPORTED_AUDIT';state['status']='FAILED';g.save('result.json',state);return
    row['imported_axioms']=ordered_axiom_map(Path(audit_stage['log']),row['endpoints'])
    assert row['imported_axioms']==row['build_axioms']
    for p,expected in snapshot.items():g.checked_file(Path(p),expected)
    row.update(status='PASSED',same_object_after_replay_and_audit=True,accepted_inputs_unchanged=True)
    state.update(status='PASSED',completed=3,failed=0,blocked=0)
    g.save('result.json',state)
    print(json.dumps({'status':state['status'],'completed':3,'endpoints':25,'object':object_pin,'new_proof_invocations':state['proof_invocations']}),flush=True)

if __name__=='__main__':main()
