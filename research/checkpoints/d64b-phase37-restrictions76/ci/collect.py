"""Retain actual canonical results, source bodies, replay identities and limits."""
from pathlib import Path
import hashlib, json, os, shutil, subprocess

ROOT=Path.cwd()
HERE=Path(__file__).resolve().parent
PACKAGE=HERE.parent
m=json.loads((HERE/'verification_inputs.json').read_text())
out=Path(os.environ['RUNNER_TEMP'])/'d64b-phase37-restrictions76'
out.mkdir(parents=True,exist_ok=True)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def copy(source,relative):
    source=Path(source)
    if not source.is_file():return None
    target=out/relative;target.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(source,target)
    return {'path':relative,'sha256':sha(target),'bytes':target.stat().st_size}

identity={'schema':'p196-main-integration-source-bound-receipt-v1','status':'INCOMPLETE_OR_FAILED','repository':m['repository'],'source_commit':os.environ.get('GITHUB_SHA'),'baseline_commit':m['baseline_commit'],'branch':os.environ.get('GITHUB_REF_NAME'),'run_id':os.environ.get('GITHUB_RUN_ID'),'run_attempt':os.environ.get('GITHUB_RUN_ATTEMPT'),'P196_status':'UNRESOLVED','main_publication_claimed':False,'preflight_outcome':os.environ.get('PREFLIGHT_OUTCOME'),'organization_outcome':os.environ.get('ORGANIZATION_OUTCOME'),'canonical_outcome':os.environ.get('CANONICAL_OUTCOME'),'files':[],'module_objects':{},'errors':[],'original_queries':0,'exploratory_probes':0}
for path in sorted(PACKAGE.rglob('*')):
    if path.is_file() and '__pycache__' not in path.parts:
        identity['files'].append(copy(path,'integration/'+path.relative_to(PACKAGE).as_posix()))
for path in m['tools']:identity['files'].append(copy(ROOT/path,'canonical_tools/'+path))
identity['files'].append(copy(ROOT/m['workflow']['path'],'workflow/'+Path(m['workflow']['path']).name))
for module,row in m['source_modules'].items():
    identity['files'].append(copy(ROOT/row['path'],'source/'+row['path']))
for path in m['registries']:identity['files'].append(copy(ROOT/path,'source/'+path))
ledger=ROOT/'lean/.lake/kernel-replay-ok.json'
identity['files'].append(copy(ledger,'kernel-replay-ok.json'))
toolchain=(ROOT/'lean/lean-toolchain').read_text().strip()
for module in m['selected_modules']:
    prefix=ROOT/'lean/.lake/build/lib/lean'/Path(*module.split('.'))
    item={}
    for suffix in ['.olean','.trace']:
        path=prefix.with_suffix(suffix)
        if path.is_file():item[suffix]={'sha256':sha(path),'bytes':path.stat().st_size}
    trace=prefix.with_suffix('.trace')
    if trace.is_file():identity['files'].append(copy(trace,'lake_traces/'+module+'.trace'))
    obj=prefix.with_suffix('.olean')
    if obj.is_file():
        digest=hashlib.sha256(toolchain.encode())
        with obj.open('rb') as stream:
            for chunk in iter(lambda:stream.read(1048576),b''):digest.update(chunk)
        if trace.is_file():digest.update(trace.read_bytes())
        item['canonical_replay_key']=digest.hexdigest()
    identity['module_objects'][module]=item

report=out/'verification.json'
try:
    assert all(identity[k]=='success' for k in ['preflight_outcome','organization_outcome','canonical_outcome'])
    r=json.loads(report.read_text());execution=json.loads((out/'canonical_execution.json').read_text())
    assert int((out/'verification_exit_code.txt').read_text())==0
    assert execution['status']=='EXIT_ZERO' and execution['returncode']==0
    assert execution['resource_violation'] is None and execution['monitor_error'] is None
    assert execution['command']==['python3','tools/verify.py','--changed',m['baseline_commit'],'--report-json',str(report)]
    assert execution['source_commit']==os.environ['GITHUB_SHA']
    assert r['status']=='passed' and r['mode']=='changed' and not r.get('errors')
    assert r['source_commit']==os.environ['GITHUB_SHA'] and r['base']==m['baseline_commit']
    assert r['verification_script_sha256']==m['tools']['tools/verify.py']['sha256']
    assert r['verification_support_sha256']['lean_source.py']==m['tools']['tools/lean_source.py']['sha256']
    assert r['toolchain']==m['toolchain']==toolchain
    assert set(r['allowed_axioms'])==set(m['allowed_axioms'])
    assert all(r['phases'][x]['status']=='passed' for x in ['rules','build','kernel_replay','axioms'])
    assert set(r['requested_build_modules'])==set(m['selected_modules'])
    assert set(r['requested_audit_projects'])=={x['project'] for x in m['registries'].values()}
    assert r['phases']['build']['returncode']==0 and r['phases']['build']['selected_module_count']==1
    replay=r['phases']['kernel_replay']
    assert replay['module_count']==1 and replay['batch_size']==1
    assert replay['requested_replay_count']+replay['accepted_unchanged_count']==1
    assert replay['incomplete_count']==0 and not replay['errors']
    assert set(replay['accepted_module_keys'])==set(m['selected_modules'])
    accepted=json.loads(ledger.read_text())
    before=json.loads((out/'kernel-replay-before.json').read_text())
    intent=json.loads((out/'canonical_intent.json').read_text())
    assert intent['prior_replay_ledger_sha256']==sha(out/'kernel-replay-before.json')
    unchanged={module for module,item in identity['module_objects'].items()
               if before.get(module)==item.get('canonical_replay_key')}
    fresh=set(m['selected_modules'])-unchanged
    assert len(unchanged)==replay['accepted_unchanged_count']
    assert len(fresh)==replay['requested_replay_count']
    assert fresh==set(m['required_fresh_modules']) and not unchanged
    assert replay['requested_replay_count']==1 and replay['accepted_unchanged_count']==0
    prior_keys=m['accepted_parent_replay_keys']
    assert set(prior_keys)==set(m['required_fresh_modules'])
    for module in m['required_fresh_modules']:
        assert identity['module_objects'][module]['canonical_replay_key']!=prior_keys[module],('The new source must have a distinct replay key.',module)
    for module,key in before.items():
        if module not in m['selected_modules']:
            assert accepted.get(module)==key,('An unrelated cached replay key changed.',module)
    identity['actual_fresh_replay_modules']=sorted(fresh)
    identity['actual_unchanged_replay_modules']=sorted(unchanged)
    organization=json.loads((out/'organization_execution.json').read_text())
    assert organization['status']=='PASS'
    assert [x['command'] for x in organization['commands']]==m['required_maintenance_commands']
    assert all(x['returncode']==0 for x in organization['commands'])
    for module,item in identity['module_objects'].items():
        assert '.olean' in item and '.trace' in item,module
        assert accepted[module]==replay['accepted_module_keys'][module]==item['canonical_replay_key'],module
    for module,row in m['source_modules'].items():assert r['source_modules_sha256'][module]==row['sha256'],module
    assert r['phases']['axioms']['endpoint_entries_checked']==24
    assert set(r['endpoint_audits'])=={x['project'] for x in m['registries'].values()}
    assert set(m['required_original_final_endpoints'])<=set().union(*(set(a['observed_axioms']) for a in r['endpoint_audits'].values()))
    for row in m['registries'].values():
        audit=r['endpoint_audits'][row['project']]
        assert set(audit['requested'])==set(row['endpoints'])
        assert set(audit['observed_axioms'])==set(row['endpoints'])
        assert all(set(a)<=set(m['allowed_axioms']) for a in audit['observed_axioms'].values())
    identity.update(status='VERIFIED_CHANGED_ONLY',verification_sha256=sha(report),canonical_execution_sha256=sha(out/'canonical_execution.json'),source_modules={x:r['source_modules_sha256'][x] for x in m['source_modules']},requested_build_modules=r['requested_build_modules'],endpoint_audits=r['endpoint_audits'],phases=r['phases'])
except Exception as error:
    identity['errors'].append(repr(error))

identity['files']=[x for x in identity['files'] if x is not None]
for name in ['preflight.json','organization.log','organization_execution.json','canonical_intent.json','kernel-replay-before.json','canonical_execution.json','verification_exit_code.txt','verification.log','verification.json']:
    path=out/name
    if path.is_file():identity['files'].append({'path':name,'sha256':sha(path),'bytes':path.stat().st_size})
(out/'source_bound_receipt.json').write_text(json.dumps(identity,indent=2,sort_keys=True)+'\n')
print('D64B_MAIN_SOURCE_BOUND_RECEIPT_BEGIN',flush=True)
print((out/'source_bound_receipt.json').read_text(),end='',flush=True)
print('D64B_MAIN_SOURCE_BOUND_RECEIPT_END',flush=True)
print('D64B_MAIN_SOURCE_BOUND_RECEIPT_SHA256='+sha(out/'source_bound_receipt.json'),flush=True)
print(json.dumps({'status':identity['status'],'source_commit':identity['source_commit'],'errors':identity['errors']},sort_keys=True),flush=True)
if report.is_file():
    print('D64B_CANONICAL_REPORT_BEGIN',flush=True)
    print(report.read_text(),end='',flush=True)
    print('D64B_CANONICAL_REPORT_END',flush=True)
    print('D64B_CANONICAL_REPORT_SHA256='+sha(report),flush=True)
if os.environ.get('CANONICAL_OUTCOME')=='success' and identity['status']!='VERIFIED_CHANGED_ONLY':raise SystemExit(1)
