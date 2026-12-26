"""Verify only the concrete SpanFlux provenance repair using the unchanged metadata checker."""
from pathlib import Path
import hashlib, json, subprocess, sys, traceback

HERE=Path(__file__).resolve().parent
ROOT=HERE/'reference_fixture'
OUT=HERE/'provenance_fixture_comparison.json'
inputs=json.loads((HERE/'provenance_fixture_inputs.json').read_text())
checks=[]
def pin(raw):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}
def ck(label,condition,details=None):
    checks.append({'label':label,'passed':bool(condition),'details':details})
    if not condition: raise AssertionError(label)
record={'schema':'p196-span-flux-focused-provenance-comparison-v1','status':'FAIL','scope':inputs['scope'],'checks':checks,'operation_counts':inputs['operation_limits'],'full_repository_reference_gate_claimed':False,'canonical_acceptance_claimed':False}
try:
    ck('output absent before first metadata comparison',not OUT.exists())
    ck('fixture absent before exact materialization',not ROOT.exists())
    ck('input set has no repository model or compiler invocation',len(inputs['inputs'])==15)
    ROOT.mkdir(parents=True)
    materialized=[]
    for row in inputs['inputs']+[inputs['changed_input']]:
        raw=Path(row['physical_source']).read_bytes()
        actual=pin(raw)
        ck('exact Git input '+row['path'],actual['git_blob']==row['git_blob'],actual)
        if row.get('bytes') is not None:ck('exact input length '+row['path'],actual['bytes']==row['bytes'])
        if row.get('sha256'):ck('exact input SHA256 '+row['path'],actual['sha256']==row['sha256'])
        dst=ROOT/row['path']
        dst.parent.mkdir(parents=True,exist_ok=True)
        with dst.open('xb') as f:f.write(raw)
        ck('fixture copy exact '+row['path'],dst.read_bytes()==raw)
        materialized.append({'path':row['path'],**actual})
    old_path=HERE/'payload/research/checkpoints/d64b-carry-span-flux/history/attempt01/REFERENCE_DISPOSITIONS.json'
    before=json.loads(old_path.read_text())
    after=json.loads((ROOT/'docs/REFERENCE_DISPOSITIONS.json').read_text())
    ck('68 original disposition rows retained exactly',after['references'][:68]==before['references'] and len(before['references'])==68)
    ck('exactly five rows appended',len(after['references'])==73)
    ck('every existing non-row field retained',{k:v for k,v in before.items() if k!='references'}=={k:v for k,v in after.items() if k!='references'})
    keys=[(x['source'],x['initial_reference']) for x in after['references']]
    ck('new source-reference pairs distinct',len(set(keys[-5:]))==5 and not(set(keys[-5:])&set(keys[:-5])))
    for row in after['references'][68:]:
        raw=(ROOT/row['source']).read_bytes()
        ck('unchanged referenced template '+row['id'],hashlib.sha256(raw).hexdigest()==row['source_document_sha256'])
        if row['disposition']=='conditional_generated_output':
            ck('nonempty producer-consumer authority '+row['id'],len(row['supporting_files'])==4)
            for item in row['supporting_files']:
                ck('exact supporting evidence '+row['id']+' '+item['path'],hashlib.sha256((ROOT/item['path']).read_bytes()).hexdigest()==item['sha256'])
        else:
            ck('one historical selector mapped to preserved handoff',row['disposition']=='historical_branch_identifier')
            ck('historical handoff exact',hashlib.sha256((ROOT/row['resolved_path']).read_bytes()).hexdigest()==row['source_sha256'])
    ck('no generated Lake path fabricated',not (ROOT/'lean/.lake').exists())
    command=[sys.executable,str(ROOT/'tools/check_references.py'),'--root',str(ROOT),'--check','--json',str(HERE/'provenance_fixture_reference_report.json')]
    completed=subprocess.run(command,cwd=ROOT,capture_output=True,text=True,timeout=60)
    (HERE/'provenance_fixture_execution.log').write_text(completed.stdout+completed.stderr)
    record['metadata_command']=command
    record['metadata_returncode']=completed.returncode
    ck('unchanged public metadata checker exits zero',completed.returncode==0,{'stdout':completed.stdout,'stderr':completed.stderr})
    report=json.loads((HERE/'provenance_fixture_reference_report.json').read_text())
    ck('no fixture reference errors',report['errors']==[])
    ck('no unresolved fixture literal paths',report['unresolved_literal_paths']==[])
    selected=[]
    for expected in inputs['expected_resolved_pairs']:
        hits=[r for r in report['references'] if r['source']==expected['source'] and r['target']==expected['target']]
        ck('all actual failed line occurrences retained '+expected['id'],sorted(r['line'] for r in hits)==expected['lines'],hits)
        ck('exact disposition resolution '+expected['id'],all(r['status']==expected['status'] and r.get('disposition_id')==expected['id'] for r in hits),hits)
        selected.extend(hits)
    ck('six actual occurrences resolved by five exact records',len(selected)==6)
    ck('only the three failed template documents checked',report['document_count']==3 and report['archived_document_count']==0)
    record.update(status='PASS',materialized_inputs=materialized,reference_report=pin((HERE/'provenance_fixture_reference_report.json').read_bytes()),metadata_execution_log=pin((HERE/'provenance_fixture_execution.log').read_bytes()),resolved_original_failure_lines=selected)
except Exception as exc:
    record['error']=repr(exc)
    record['traceback']=traceback.format_exc()
finally:
    record['checks_passed']=sum(x['passed'] for x in checks)
    record['checks_total']=len(checks)
    OUT.write_text(json.dumps(record,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':record['status'],'checks_passed':record['checks_passed'],'checks_total':record['checks_total'],'comparison':str(OUT),'error':record.get('error')},sort_keys=True))
sys.exit(0 if record['status']=='PASS' else 1)
