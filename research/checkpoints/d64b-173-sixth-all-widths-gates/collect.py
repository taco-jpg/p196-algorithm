"""Preserve canonical evidence after success, failure or interruption."""
from pathlib import Path
import hashlib, json, os, shutil

ROOT=Path.cwd()
HERE=Path(__file__).resolve().parent
MANIFEST_SHA='78e1bc31989d874db0c41c0073cee7cd8c7c44e3dff8dd96147bdfff5f4ff9c7'
m=json.loads((HERE/'manifest.json').read_text())
out=Path(os.environ['RUNNER_TEMP'])/'d64b-173-sixth-all-widths-gates'
out.mkdir(parents=True,exist_ok=True)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def copy(path,relative):
    source=Path(path)
    if source.is_file():
        target=out/relative;target.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(source,target)
        return {'path':relative,'sha256':sha(target),'bytes':target.stat().st_size}

identity={'schema':'p196-source-bound-canonical-remote-v1','status':'INCOMPLETE_OR_FAILED',
 'repository':m['repository'],'source_commit':os.environ.get('GITHUB_SHA'),
 'base_commit':m['base_commit'],'branch':os.environ.get('GITHUB_REF_NAME'),
 'run_id':os.environ.get('GITHUB_RUN_ID'),'run_attempt':os.environ.get('GITHUB_RUN_ATTEMPT'),
 'run_url':os.environ.get('GITHUB_SERVER_URL','https://github.com')+'/'+
   os.environ.get('GITHUB_REPOSITORY',m['repository'])+'/actions/runs/'+os.environ.get('GITHUB_RUN_ID',''),
 'P196_status':'UNRESOLVED','main_branch_integration_claimed':False,
 'catalog_outcome':os.environ.get('CATALOG_OUTCOME'),
 'preflight_outcome':os.environ.get('PREFLIGHT_OUTCOME'),
 'verification_outcome':os.environ.get('VERIFICATION_OUTCOME'),
 'manifest_sha256':sha(HERE/'manifest.json'),'files':[], 'module_objects':{},'errors':[],
 'local_receipts_are_historical_only':True,
 'remote_module_build_exit_codes_invented':False,'local_replay_claimed':False}
for path in sorted(HERE.rglob('*')):
    if path.is_file() and '__pycache__' not in path.parts:
        identity['files'].append(copy(path,'control/'+str(path.relative_to(HERE))))
for path in m['retained_diagnostic_files']:
    identity['files'].append(copy(ROOT/path,'historical_diagnostics/'+path))
for module,row in m['modules'].items():
    identity['files'].append(copy(ROOT/row['path'],'source/'+row['path']))
for module in m['new_modules']:
    prefix=ROOT/'lean/.lake/build/lib/lean'/Path(*module.split('.'))
    item={}
    for suffix in ['.olean','.trace']:
        p=prefix.with_suffix(suffix)
        if p.exists():item[suffix]={'sha256':sha(p),'bytes':p.stat().st_size}
    trace=prefix.with_suffix('.trace')
    if trace.exists():identity['files'].append(copy(trace,'lake_traces/'+module+'.trace'))
    identity['module_objects'][module]=item
for path in m['registry_fragments']:
    identity['files'].append(copy(ROOT/path,'source/'+path))
ledger=ROOT/'lean/.lake/kernel-replay-ok.json'
if ledger.exists():identity['files'].append(copy(ledger,'kernel-replay-ok.json'))
for name in m['unchanged_tools_git_blobs']:
    identity['files'].append(copy(ROOT/'tools'/name,'canonical_tools/'+name))
workflow='.github/workflows/research-d64b-173-sixth-all-widths-gates.yml'
identity['files'].append(copy(ROOT/workflow,'workflow.yml'))
report=out/'verification.json';exitfile=out/'verification_exit_code.txt'
if report.exists() and exitfile.exists():
    try:
        assert sha(HERE/'manifest.json')==MANIFEST_SHA
        r=json.loads(report.read_text())
        assert int(exitfile.read_text().strip())==0,'canonical verifier exit was not0'
        for name in ['VERIFICATION_OUTCOME','CATALOG_OUTCOME','PREFLIGHT_OUTCOME']:
            assert os.environ.get(name)=='success',name
        assert r['status']=='passed' and r['mode']=='changed' and not r['errors']
        assert r['source_commit']==os.environ['GITHUB_SHA'] and r['base']==m['base_commit']
        assert r['verification_script_sha256']==m['canonical_verifier_sha256']
        assert sha(ROOT/'tools/verify.py')==m['canonical_verifier_sha256']
        assert r['toolchain']==m['toolchain']
        assert set(r['allowed_axioms'])==set(m['allowed_axioms'])
        assert set(r['phases'])=={'rules','build','kernel_replay','axioms'}
        assert all(x['status']=='passed' and not x.get('errors',[]) for x in r['phases'].values())
        new=set(m['new_modules'])
        assert set(r['requested_build_modules'])==new
        assert r['phases']['build']['returncode']==0
        assert r['phases']['build']['selected_module_count']==len(new)
        replay=r['phases']['kernel_replay']
        assert replay['module_count']==len(new) and replay['incomplete_count']==0
        assert set(replay['accepted_module_keys'])==new
        assert replay['accepted_unchanged_count']+replay['requested_replay_count']==len(new)
        accepted=json.loads(ledger.read_text())
        for module,key in replay['accepted_module_keys'].items():
            assert accepted[module]==key,module
            assert identity['module_objects'][module]['.olean']['bytes']>0,module
        for module,row in m['modules'].items():
            assert r['source_modules_sha256'][module]==row['sha256'],module
            assert sha(ROOT/row['path'])==row['sha256'],module
        expected_projects={x['project'] for x in m['registry_fragments'].values()}
        assert set(r['requested_audit_projects'])==set(r['endpoint_audits'])==expected_projects
        endpoint_modules={}
        for path,row in m['registry_fragments'].items():
            assert sha(ROOT/path)==row['sha256'],path
            entry=row['entry'];audit=r['endpoint_audits'][row['project']]
            assert audit['requested']==entry['endpoints']
            assert set(audit['observed_axioms'])==set(entry['endpoints'])==set(entry['endpoint_modules'])
            for endpoint in entry['endpoints']:
                assert set(audit['observed_axioms'][endpoint])<=set(m['allowed_axioms'])
                endpoint_modules[endpoint]=entry['endpoint_modules'][endpoint]
        assert set(m['required_final_endpoints'])<=set(endpoint_modules)
        assert r['phases']['axioms']['endpoint_entries_checked']==len(endpoint_modules)
        identity.update(status='VERIFIED_CHANGED_ONLY',verification_sha256=sha(report),
            requested_build_modules=r['requested_build_modules'],
            endpoint_audits=r['endpoint_audits'],endpoint_modules=endpoint_modules,
            required_final_endpoints=m['required_final_endpoints'],phases=r['phases'],
            official_replay_counts={'fresh':replay['requested_replay_count'],
                                    'accepted_unchanged':replay['accepted_unchanged_count']})
    except Exception as error:
        identity['errors'].append(repr(error))
else:
    identity['errors'].append('Canonical receipt or process exit record absent; no completed verification claim.')
identity['files']=[x for x in identity['files'] if x is not None]
(out/'source_bound_receipt.json').write_text(json.dumps(identity,indent=2)+'\n')
print(json.dumps({k:identity[k] for k in ['status','source_commit','run_url','errors']}),flush=True)
if os.environ.get('VERIFICATION_OUTCOME')=='success' and identity['status']!='VERIFIED_CHANGED_ONLY':
    raise SystemExit(1)

# Emit the actual reports so an executor outage does not hide their contents.
for label,path in [('SOURCE_BOUND_RECEIPT',out/'source_bound_receipt.json'),
                   ('CANONICAL_REPORT',report)]:
    if path.exists():
        print('D64B_'+label+'_BEGIN',flush=True)
        print(path.read_text(),end='',flush=True)
        print('D64B_'+label+'_END',flush=True)
        print('D64B_'+label+'_SHA256='+sha(path),flush=True)

# Preserve compact selected-source evidence at the end of long job logs.
if report.exists():
    r=json.loads(report.read_text())
    compact={k:r.get(k) for k in ['status','mode','source_commit','base','toolchain',
        'verification_script_sha256','allowed_axioms','requested_build_modules',
        'source_modules_sha256','endpoint_audits','errors']}
    compact['source_modules_sha256']={n:r['source_modules_sha256'][n] for n in m['modules']}
    compact['phases']={}
    for phase,keys in {
        'rules':['status'],
        'build':['status','returncode','selected_module_count'],
        'kernel_replay':['status','module_count','requested_replay_count',
            'accepted_unchanged_count','incomplete_count','accepted_module_keys'],
        'axioms':['status','endpoint_entries_checked']}.items():
        phase_record=r.get('phases',{}).get(phase,{})
        compact['phases'][phase]={k:phase_record.get(k) for k in keys}
    compact['canonical_report_sha256']=sha(report)
    compact['source_bound_receipt_sha256']=sha(out/'source_bound_receipt.json')
    compact['manifest_sha256']=sha(HERE/'manifest.json')
    compact['source_bound_status']=identity['status']
    compact['run_id']=os.environ.get('GITHUB_RUN_ID')
    compact['run_attempt']=os.environ.get('GITHUB_RUN_ATTEMPT')
    compact['new_sources']={}
    compact['trace_contents']={}
    for module in m['new_modules']:
        source=ROOT/m['modules'][module]['path']
        compact['new_sources'][module]={'utf8':source.read_text(),
            'sha256':sha(source),'git_blob':m['modules'][module]['git_blob']}
        trace=out/'lake_traces'/(module+'.trace')
        if trace.exists():
            compact['trace_contents'][module]={'utf8':trace.read_text(),'sha256':sha(trace)}
    compact['module_objects']=identity['module_objects']
    compact['replay_ledger_selected']={}
    if ledger.exists():
        parsed_ledger=json.loads(ledger.read_text())
        compact['replay_ledger_selected']={module:parsed_ledger.get(module)
            for module in m['new_modules']}
    compact['scope']='Exact selected-source CI evidence; full report and ZIP remain separate artifacts.'
    encoded=json.dumps(compact,indent=2)+'\n'
    (out/'compact_selected_evidence.json').write_text(encoded)
    print('D64B_COMPACT_SELECTED_EVIDENCE_BEGIN',flush=True)
    print(encoded,end='',flush=True)
    print('D64B_COMPACT_SELECTED_EVIDENCE_END',flush=True)
    print('D64B_COMPACT_SELECTED_EVIDENCE_SHA256='+sha(out/'compact_selected_evidence.json'),flush=True)
