"""Read-only validation of the actual Current76 existing-module canonical artifact.

actual_pins.json must be prepared from completed GitHub delivery metadata and
independently reviewed before this program is executed. This is not a compiler.
"""
from pathlib import Path, PurePosixPath
import hashlib, json, re, stat, subprocess, zipfile

HERE=Path(__file__).resolve().parent
CHECKOUT=HERE.parent/'d64b-phase37-restrictions76-intake-checkout'
PACKAGE='research/checkpoints/d64b-phase37-restrictions76'
COMMIT='9d789a34b781a87799d721788e17bc49cb21967e'
TREE='3522904fe18da5952a73246a01436376c1c02d83'
BASE='442202e77a628034b26ccaa1a6f45133752d94e5'
PARENTS=['442202e77a628034b26ccaa1a6f45133752d94e5']
INPUTS_SHA256='3db04a78ffacdcddc18c1e919cac1256a722f84118a166d6019e8534e01c3d24'
RUN=51947611862
JOB=160612010255
ACTUAL_INPUTS_BOUND=True
assert ACTUAL_INPUTS_BOUND is True and isinstance(RUN,int) and isinstance(JOB,int), 'Prospective source only; actual successful canonical inputs and final controls are unbound.'
sha=lambda b:hashlib.sha256(b).hexdigest()
oid=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
pins=json.loads((HERE/'actual_pins.json').read_text())
assert pins['source_commit']==COMMIT and pins['source_tree']==TREE
assert pins['run_id']==RUN and pins['job_id']==JOB
assert pins['status']=='READY_FOR_FIRST_REVIEWED_REMOTE_VALIDATION'
assert not (HERE/'validated_gate.json').exists(),'Do not rerun an existing intake.'
def local(name):
    row=pins['files'][name];path=HERE/name;raw=path.read_bytes()
    assert len(raw)==row['bytes'] and sha(raw)==row['sha256'],name
    return raw
run=json.loads(local('actual_run.json'));job=json.loads(local('actual_job.json'))
commit=json.loads(local('actual_commit.json'));delivery=json.loads(local('actual_artifact.json'))
assert run['id']==RUN and run['head_sha']==COMMIT and run['conclusion']=='success'
assert run['status']=='completed' and run['event']=='push'
assert run['run_attempt']==1 and run['head_branch']=='research/d64b-phase37-restrictions76'
assert run['path']=='.github/workflows/research-d64b-phase37-restrictions76.yml'
assert job['id']==JOB and job['run_id']==RUN
# The exact run record above binds this job's run_id to COMMIT; the job wrapper does not expose head_sha.
assert job['status']=='completed' and job['conclusion']=='success'
steps={x['name']:x for x in job['steps']}
for name in ['Verify exact integration inputs','Check repository organization',
             'Run unchanged canonical verifier','Collect actual evidence',
             'Preserve source-bound canonical evidence']:
    assert steps[name]['status']=='completed' and steps[name]['conclusion']=='success'
assert commit['sha']==COMMIT and commit['tree']['sha']==TREE
assert [x['sha'] for x in commit['parents']]==PARENTS
assert delivery['id']==pins['artifact_id'] and delivery['workflow_run']['id']==RUN
assert delivery['workflow_run']['head_sha']==COMMIT and delivery['expired'] is False
archive=local('original_artifact.zip')
assert len(archive)==delivery['size_in_bytes']
assert delivery['digest']=='sha256:'+sha(archive)
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=CHECKOUT).decode().strip()==COMMIT
assert subprocess.check_output(['git','rev-parse','HEAD^{tree}'],cwd=CHECKOUT).decode().strip()==TREE
assert subprocess.check_output(['git','rev-parse',COMMIT+'^{tree}'],cwd=CHECKOUT).decode().strip()==TREE
assert not subprocess.check_output(['git','diff','--name-only','HEAD'],cwd=CHECKOUT).strip()

with zipfile.ZipFile(HERE/'original_artifact.zip') as z:
    entries=z.infolist();assert len(entries)<=2000
    assert sum(e.file_size for e in entries)<=512*1024**2
    names=[e.filename for e in entries];assert len(names)==len(set(names))
    for e in entries:
        p=PurePosixPath(e.filename)
        assert not p.is_absolute() and '..' not in p.parts and '\\' not in e.filename
        assert e.filename and not e.flag_bits&1 and not stat.S_ISLNK(e.external_attr>>16)
    data={e.filename:z.read(e) for e in entries if not e.is_dir()}
hashes={name:{'bytes':len(raw),'sha256':sha(raw)} for name,raw in data.items()}
assert set(data)==set(pins['expected_archive_members']) and len(data)==139
assert sum(len(raw) for raw in data.values())==pins['expected_uncompressed_bytes']
receipt=json.loads(data['source_bound_receipt.json'])
report=json.loads(data['verification.json'])
assert sha(data['verification.json'])==pins['expected_canonical_report']['sha256']
assert len(data['verification.json'])==pins['expected_canonical_report']['bytes']
assert sha(data['source_bound_receipt.json'])==pins['expected_source_bound_receipt']['sha256']
assert len(data['source_bound_receipt.json'])==pins['expected_source_bound_receipt']['bytes']
execution=json.loads(data['canonical_execution.json'])
preflight=json.loads(data['preflight.json'])
organization=json.loads(data['organization_execution.json'])
m=json.loads(data['integration/ci/verification_inputs.json'])
assert sha(data['integration/ci/verification_inputs.json'])==INPUTS_SHA256
assert receipt['status']=='VERIFIED_CHANGED_ONLY' and not receipt['errors']
assert receipt['source_commit']==COMMIT and receipt['baseline_commit']==BASE
assert int(receipt['run_id'])==RUN and receipt['main_publication_claimed'] is False
assert int(receipt['run_attempt'])==run['run_attempt']==1
assert receipt['original_queries']==receipt['exploratory_probes']==0
assert receipt['P196_status']=='UNRESOLVED'
assert all(receipt[k]=='success' for k in ['preflight_outcome','organization_outcome','canonical_outcome'])
declared={x['path']:x for x in receipt['files']}
assert len(declared)==len(receipt['files'])
assert set(data)==set(declared)|{'source_bound_receipt.json'}
for name,row in declared.items():assert hashes[name]=={'bytes':row['bytes'],'sha256':row['sha256']},name
assert receipt['verification_sha256']==sha(data['verification.json'])
assert receipt['canonical_execution_sha256']==sha(data['canonical_execution.json'])

log=local('actual_job.log').decode('utf-8-sig')
lines=[re.sub(r'^\d{4}-\d{2}-\d{2}T\S+\s','',line) for line in log.splitlines()]
begin=lines.index('D64B_MAIN_SOURCE_BOUND_RECEIPT_BEGIN')
end=lines.index('D64B_MAIN_SOURCE_BOUND_RECEIPT_END',begin+1)
assert ('\n'.join(lines[begin+1:end])+'\n').encode()==data['source_bound_receipt.json']
assert 'D64B_MAIN_SOURCE_BOUND_RECEIPT_SHA256='+sha(data['source_bound_receipt.json']) in lines

assert m['baseline_commit']==BASE and m['expected_parents']==PARENTS
assert m['endpoint_count']==24 and len(m['selected_modules'])==1
assert len(m['source_modules'])==84 and len(m['registries'])==1
assert m['original_queries']==m['standalone_predicate_evaluations']==0
assert m['repository_tools_unchanged'] is True
package_files={'integration/'+p.relative_to(CHECKOUT/PACKAGE).as_posix():p
               for p in (CHECKOUT/PACKAGE).rglob('*')
               if p.is_file() and '__pycache__' not in p.parts}
assert {name for name in data if name.startswith('integration/')}==set(package_files)
for name,path in package_files.items():assert data[name]==path.read_bytes(),name
def bound(raw,row):
    assert sha(raw)==row['sha256'] and len(raw)==row['bytes'] and oid(raw)==row['git_blob']
for name,row in m['tools'].items():
    bound(data['canonical_tools/'+name],row)
    assert data['canonical_tools/'+name]==(CHECKOUT/name).read_bytes()
for name,row in m['evidence_files'].items():
    bound(data['integration/'+name],row)
    assert data['integration/'+name]==(CHECKOUT/PACKAGE/name).read_bytes()
for name,row in m['control_files'].items():
    bound(data['integration/'+name],row)
    assert data['integration/'+name]==(CHECKOUT/PACKAGE/name).read_bytes()
workflow='workflow/'+Path(m['workflow']['path']).name
bound(data[workflow],m['workflow'])
assert data[workflow]==(CHECKOUT/m['workflow']['path']).read_bytes()
for module,row in m['source_modules'].items():
    bound(data['source/'+row['path']],row)
    assert data['source/'+row['path']]==(CHECKOUT/row['path']).read_bytes()
for name,row in m['registries'].items():
    bound(data['source/'+name],row)
    assert data['source/'+name]==(CHECKOUT/name).read_bytes()

assert preflight['status']=='PASS' and preflight['source_commit']==COMMIT
assert preflight['source_tree']==TREE and preflight['parents']==PARENTS
assert preflight['verification_inputs_sha256']==INPUTS_SHA256
assert organization['status']=='PASS' and organization['source_commit']==COMMIT
assert len(organization['commands'])==6 and all(x['returncode']==0 for x in organization['commands'])
assert [x['command'] for x in organization['commands']]==m['required_maintenance_commands']==[
    ['python3','tools/research_catalog.py','--write'],
    ['python3','tools/research_catalog.py','--check'],
    ['python3','tools/check_references.py','--check'],
    ['python3','tools/audit_checkpoints.py','--check'],
    ['python3','tools/audit_preservation.py','--check'],
    ['python3','tools/check_documentation_language.py','--check'],
]
assert execution['source_commit']==COMMIT and execution['status']=='EXIT_ZERO'
assert execution['returncode']==0 and execution['resource_violation'] is None and execution['monitor_error'] is None
assert execution['limits']==m['resource_limits']
assert len(execution['command'])==6
assert execution['command'][:5]==['python3','tools/verify.py','--changed',BASE,'--report-json']
assert Path(execution['command'][5]).name=='verification.json'
assert Path(execution['command'][5]).parent.name=='d64b-phase37-restrictions76'
assert int(data['verification_exit_code.txt'])==0
assert report['status']=='passed' and report['mode']=='changed' and not report['errors']
assert report['source_commit']==COMMIT and report['base']==BASE
assert report['verification_script_sha256']==m['tools']['tools/verify.py']['sha256']
assert report['verification_support_sha256']['lean_source.py']==m['tools']['tools/lean_source.py']['sha256']
assert report['toolchain']==m['toolchain']=='leanprover/lean4:v4.19.0'
registry=json.loads((CHECKOUT/'lean/registry.json').read_text())
for path in sorted((CHECKOUT/'lean/registry.d').glob('*.json')):
    fragment=json.loads(path.read_text())
    assert list(fragment)==[path.stem] and path.stem not in registry['projects']
    registry['projects'][path.stem]=fragment[path.stem]
assert report['registry_sha256']==sha(json.dumps(registry,sort_keys=True).encode())
assert set(report['allowed_axioms'])==set(m['allowed_axioms'])=={'propext','Classical.choice','Quot.sound'}
assert all(report['phases'][k]['status']=='passed' for k in ['rules','build','kernel_replay','axioms'])
actual_sources={str(p.relative_to(CHECKOUT/'lean'))[:-5].replace('/','.'):sha(p.read_bytes()) for p in (CHECKOUT/'lean/P196').rglob('*.lean')}
assert actual_sources==report['source_modules_sha256']
assert set(report['requested_build_modules'])==set(m['selected_modules'])
assert report['phases']['build']['selected_module_count']==1 and report['phases']['build']['returncode']==0
replay=report['phases']['kernel_replay'];ledger=json.loads(data['kernel-replay-ok.json'])
before=json.loads(data['kernel-replay-before.json']);intent=json.loads(data['canonical_intent.json'])
assert isinstance(before,dict)
assert intent['status']=='STARTED' and intent['source_commit']==COMMIT and intent['baseline_commit']==BASE
assert intent['prior_replay_ledger_sha256']==sha(data['kernel-replay-before.json'])
assert intent['command']==execution['command'] and intent['limits']==m['resource_limits']
assert intent['original_queries']==0
assert replay['module_count']==1 and replay['batch_size']==1 and replay['incomplete_count']==0
assert replay['requested_replay_count']>=0 and replay['accepted_unchanged_count']>=0
assert replay['requested_replay_count']+replay['accepted_unchanged_count']==1
assert not replay['errors'] and set(replay['accepted_module_keys'])==set(m['selected_modules'])
assert set(receipt['module_objects'])==set(m['selected_modules'])
for module,item in receipt['module_objects'].items():
    assert item['canonical_replay_key']==replay['accepted_module_keys'][module]==ledger[module]
    assert re.fullmatch('[0-9a-f]{64}',item['.olean']['sha256']) and item['.olean']['bytes']>0
    assert hashes['lake_traces/'+module+'.trace']==item['.trace']
unchanged={module for module,item in receipt['module_objects'].items() if before.get(module)==item['canonical_replay_key']}
fresh=set(m['selected_modules'])-unchanged
assert sorted(unchanged)==receipt['actual_unchanged_replay_modules']
assert sorted(fresh)==receipt['actual_fresh_replay_modules']
assert len(unchanged)==replay['accepted_unchanged_count'] and len(fresh)==replay['requested_replay_count']
assert fresh==set(m['required_fresh_modules']) and not unchanged
assert replay['requested_replay_count']==1 and replay['accepted_unchanged_count']==0
prior_keys=m['accepted_parent_replay_keys']
assert set(prior_keys)==set(m['required_fresh_modules'])
for module in m['required_fresh_modules']:
    assert module not in before or before[module]==prior_keys[module],module
    assert receipt['module_objects'][module]['canonical_replay_key']!=prior_keys[module],module
for module,key in before.items():
    if module not in m['selected_modules']:
        assert ledger.get(module)==key,module
assert report['phases']['axioms']['endpoint_entries_checked']==24
assert set(report['requested_audit_projects'])==set(report['endpoint_audits'])=={x['project'] for x in m['registries'].values()}
for row in m['registries'].values():
    audit=report['endpoint_audits'][row['project']]
    assert set(audit['requested'])==set(audit['observed_axioms'])==set(row['endpoints'])
    assert all(set(a)<=set(m['allowed_axioms']) for a in audit['observed_axioms'].values())
assert len(m['required_original_final_endpoints'])==10
assert set(m['required_original_final_endpoints'])<=set().union(*(set(a['observed_axioms']) for a in report['endpoint_audits'].values()))
assert receipt['phases']==report['phases'] and receipt['endpoint_audits']==report['endpoint_audits']
assert receipt['source_modules']=={k:actual_sources[k] for k in m['source_modules']}

gate={'schema':'p196-current76-actual-artifact-gate-v1','status':'PASS_CHANGED_ONLY_CANONICAL_ARTIFACT','source_commit':COMMIT,'source_tree':TREE,'baseline_commit':BASE,'parents':PARENTS,'run_id':RUN,'job_id':JOB,'artifact_id':delivery['id'],'artifact_zip':{'bytes':len(archive),'sha256':sha(archive)},'member_hashes':hashes,'source_bound_receipt_sha256':sha(data['source_bound_receipt.json']),'canonical_report_sha256':sha(data['verification.json']),'canonical_execution_sha256':sha(data['canonical_execution.json']),'verification_inputs_sha256':INPUTS_SHA256,'selected_modules':m['selected_modules'],'source_closure':{k:v['sha256'] for k,v in m['source_modules'].items()},'all_checkout_source_count':len(actual_sources),'fresh_replays':replay['requested_replay_count'],'accepted_unchanged':replay['accepted_unchanged_count'],'endpoint_audits':report['endpoint_audits'],'accepted_module_keys':replay['accepted_module_keys'],'module_objects':receipt['module_objects'],'prior_replay_ledger_sha256':sha(data['kernel-replay-before.json']),'canonical_intent_sha256':sha(data['canonical_intent.json']),'fresh_selected_modules':sorted(fresh),'accepted_unchanged_selected_modules':sorted(unchanged),'P196_status':'UNRESOLVED','main_publication_claimed':False,'qualification':'Direct original-ZIP and full raw 84-source inspection. All other source hashes are compared with the exact immutable checkout tree. Object bytes remain remote; their hashes and replay-key equality are bound to the reviewed collector executed in the completed canonical job. No compiler, replay or original query is repeated.','original_queries':0,'compiler_invocations':0,'artifact_transport_accounting':pins['transport_accounting']}
with (HERE/'validated_gate.json').open('x') as f:
    json.dump(gate,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'status':gate['status'],'selected':len(m['selected_modules']),'closure':len(m['source_modules']),'audits':24,'fresh':gate['fresh_replays'],'accepted_unchanged':gate['accepted_unchanged'],'zip_members':len(data),'gate_sha256':sha((HERE/'validated_gate.json').read_bytes())},sort_keys=True))
