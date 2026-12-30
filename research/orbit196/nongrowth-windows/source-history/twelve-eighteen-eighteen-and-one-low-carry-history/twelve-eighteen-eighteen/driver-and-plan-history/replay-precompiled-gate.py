#!/usr/bin/env python3
"""Reuse the pinned successful author build; perform same-object replay and imported audit."""
from pathlib import Path
import importlib.util, json, os, re, sys, traceback
BASE=Path('/workspace/scratch/2fda1e9ac317/native-eighteen').resolve(strict=True)
spec=importlib.util.spec_from_file_location('ordered_helpers',BASE/'resume_gate_006.py')
h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h);g=h.g
plan_path=BASE/sys.argv[1];PLAN=json.loads(plan_path.read_text())
g.PLAN=PLAN;g.RUN=BASE/PLAN['run_directory']
g.ENV['PATH']=str(Path(PLAN['compiler']['path']).parent)+os.pathsep+os.environ['PATH']

def main():
    assert __debug__ and not g.RUN.exists()
    prior_path=BASE/PLAN['prior_completed'];prior=json.loads(prior_path.read_text())
    assert prior['status']=='PASSED'
    previous=prior['targets'];assert all(t['status']=='PASSED' for t in previous)
    for key in ('compiler','checker'):
        assert g.hashlib.sha256(Path(PLAN[key]['path']).read_bytes()).hexdigest()==PLAN[key]['sha256']
    accepted_body=(BASE/'accepted89-inputs.json').read_bytes()
    assert g.pin(accepted_body)==PLAN['accepted_manifest']
    accepted=json.loads(accepted_body)['rows'];assert len(accepted)==89
    snapshot={};existing=set()
    for row in accepted:
        for kind,prefix,suffix in [('source','accepted/sources','.lean'),('object','lib','.olean')]:
            path=BASE/prefix/(row['module'].replace('.','/')+suffix)
            snapshot[str(path)]=g.checked_file(path,row[kind])
            if kind=='object':existing.add(str(path))
    for row in previous:
        for kind in ('source','object'):
            snapshot[row[kind]]=g.checked_file(Path(row[kind]),row[kind+'_pin'])
        existing.add(row['object'])
    assert {str(p) for p in g.LIB.rglob('*.olean')}==existing
    t=PLAN['target'];source=g.SOURCES/(t['module'].replace('.','/')+'.lean')
    obj=g.LIB/(t['module'].replace('.','/')+'.olean')
    g.checked_file(source,t['source_pin']);assert not obj.exists()
    src=source.read_text()
    assert re.findall(r'^import\s+(\S+)\s*$',src,re.M)==t['imports']
    assert all(str(g.LIB/(x.replace('.','/')+'.olean')) in existing for x in t['imports'])
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b',src,re.M)
    assert 'set_option warningAsError false' not in src
    assert PLAN['counts']['new_source_bytes']==t['source_pin']['bytes']
    assert PLAN['counts']['new_endpoints']==len(t['endpoints'])
    assert PLAN['counts']['all_current_source_bytes']==sum(x['source_pin']['bytes'] for x in previous)+t['source_pin']['bytes']
    g.RUN.mkdir()
    state={'schema':'p196.native.eighteen.strict-gate-result.v1','status':'RUNNING',
           'driver_pin':g.pin(Path(__file__).read_bytes()),'parser_driver_pin':g.pin((BASE/'resume_gate_006.py').read_bytes()),
           'stage_driver_pin':g.pin((BASE/'run_gate_002.py').read_bytes()),'plan_pin':g.pin(plan_path.read_bytes()),
           'prior_completed_gate_pin':g.pin(prior_path.read_bytes()),'checker_PATH':g.ENV['PATH'],
           'accepted_input_count':89,'accepted_member_count':178,'accepted_rebuilds':0,
           'reused_completed_candidates':len(previous),'proof_invocations':0,'targets':previous,
           'actual196_resolved':False}
    row={'module':t['module'],'source':str(source),'source_pin':t['source_pin'],'object':str(obj),
         'endpoints':t['endpoints'],'status':'RUNNING','stages':[]}
    state['targets'].append(row);g.save('result.json',state)
    try:
        pc=PLAN['precompiled']
        report_bytes=Path(pc['report']).read_bytes();assert g.pin(report_bytes)==pc['report_pin']
        inherited=json.loads(report_bytes)
        assert inherited['status']=='PASSED_STRICT_ONLY' and inherited['exit_code']==0 and inherited['wall_timeout']==False
        assert inherited['source']==t['source_pin'] and inherited['object']==pc['object_pin']
        assert inherited['compiler']['sha256']==PLAN['compiler']['sha256']
        assert inherited['command'][0]==PLAN['compiler']['path'] and '-DwarningAsError=true' in inherited['command'] and '-j1' in inherited['command']
        assert inherited['limits']==PLAN['strict_limits'] and inherited['LEAN_PATH']==str(g.LIB)
        assert inherited['unchanged_dependency_objects']==len(existing)
        raw_object=Path(pc['object']).read_bytes();assert g.pin(raw_object)==pc['object_pin']
        assert g.pin(Path(pc['log']).read_bytes())==pc['log_pin']==inherited['log']
        obj.write_bytes(raw_object);obj.chmod(0o444)
        build={'name':'reused-author-strict-build','status':'passed','exit_code':0,'log':pc['log'],'log_pin':pc['log_pin'],'author_report':pc['report_pin'],'command':inherited['command'],'source_pin':t['source_pin'],'object_pin':pc['object_pin']}
        row['stages'].append(build);state['reused_current_candidate_strict_build']=True;g.save('result.json',state)
        if build['status']!='passed':
            row['status']='FAILED_STRICT';state['status']='FAILED';g.save('result.json',state);return
        obj.chmod(0o444);row['object_pin']=g.pin(obj.read_bytes())
        row['build_axioms']=h.ordered_axiom_map(Path(build['log']),t['endpoints'])
        g.checked_file(source,t['source_pin'])
        replay=g.stage('official-same-object-replay',[PLAN['checker']['path'],t['module']])
        row['stages'].append(replay);state['proof_invocations']+=1;g.save('result.json',state)
        g.checked_file(obj,row['object_pin']);g.checked_file(source,t['source_pin'])
        if replay['status']!='passed':
            row['status']='FAILED_REPLAY';state['status']='FAILED';g.save('result.json',state);return
        audit=g.RUN/'AuditTarget.lean'
        audit.write_text('import '+t['module']+'\n'+''.join('#print axioms '+ep+'\n' for ep in t['endpoints']));audit.chmod(0o444)
        run=g.stage('audit-imported-endpoints',[PLAN['compiler']['path'],'-j1','-DwarningAsError=true',str(audit)])
        row['stages'].append(run);state['proof_invocations']+=1;g.save('result.json',state)
        if run['status']!='passed':
            row['status']='FAILED_IMPORTED_AUDIT';state['status']='FAILED';g.save('result.json',state);return
        row['imported_axioms']=h.ordered_axiom_map(Path(run['log']),t['endpoints'])
        assert row['build_axioms']==row['imported_axioms']
        g.checked_file(obj,row['object_pin']);g.checked_file(source,t['source_pin'])
        for p,pin in snapshot.items():g.checked_file(Path(p),pin)
        row.update(status='PASSED',same_object_after_replay_and_audit=True,accepted_inputs_unchanged=True)
        state.update(status='PASSED',completed=len(state['targets']),failed=0,blocked=0)
        g.save('result.json',state)
        print(json.dumps({'status':'PASSED','completed':state['completed'],'new_endpoints':len(t['endpoints']),'object':row['object_pin']}),flush=True)
    except BaseException:
        state['status']='FAILED_DRIVER';row['status']='FAILED_DRIVER';state['driver_exception']=traceback.format_exc()
        g.save('result.json',state);raise

if __name__=='__main__':main()
