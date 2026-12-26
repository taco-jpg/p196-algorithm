"""Bind the exact new SpanOrderFlux gate before the unchanged canonical verifier."""
from pathlib import Path
import hashlib, json, os, subprocess, sys

ROOT=Path.cwd()
HERE=Path(__file__).resolve().parent
PACKAGE=HERE.parent
EXPECTED_INPUTS='02e433b2cb73bd67de0d02679834f3e401e094d798971e63ceb3435bbeadbf61'
raw=(HERE/'verification_inputs.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()==EXPECTED_INPUTS
m=json.loads(raw)
assert m['accepted_parent_fully_bound'] is True
def git(*args):
    return subprocess.check_output(['git',*args],cwd=ROOT).decode().strip()
def check(path,row):
    raw=path.read_bytes()
    assert hashlib.sha256(raw).hexdigest()==row['sha256'],str(path)
    assert len(raw)==row['bytes'],str(path)
    assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==row['git_blob'],str(path)
    return raw

assert os.environ['GITHUB_EVENT_NAME']=='push'
assert os.environ['GITHUB_REPOSITORY']==m['repository']
assert os.environ['GITHUB_REF_NAME']==m['temporary_branch']
assert git('rev-parse','HEAD')==os.environ['GITHUB_SHA']
header=git('cat-file','-p','HEAD').split('\n\n',1)[0]
parents=[line.split()[1] for line in header.splitlines() if line.startswith('parent ')]
assert parents==m['expected_parents']
assert parents[0]==m['immediate_parent_commit']
assert git('rev-parse',m['immediate_parent_commit']+'^{tree}')==m['immediate_parent_tree']
parent_header=git('cat-file','-p',m['immediate_parent_commit']).split('\n\n',1)[0]
parent_parents=[line.split()[1] for line in parent_header.splitlines() if line.startswith('parent ')]
assert parent_parents==m['immediate_parent_parents']
assert m['immediate_parent_commit']==m['baseline_commit']
assert m['immediate_parent_tree']==m['baseline_tree']
assert m['immediate_parent_parents']==m['accepted_parent_original_parents']
assert git('rev-parse',m['baseline_commit']+'^{tree}')==m['baseline_tree']
assert os.environ['LEAN_NUM_THREADS']==os.environ['KERNEL_REPLAY_JOBS']=='1'
assert os.environ['KERNEL_REPLAY_BATCH_SIZE']=='1'
assert not os.environ.get('LEAN4CHECKER'),'The official checker may not be overridden.'
for path,row in m['tools'].items():check(ROOT/path,row)
for path,row in m['dependency_files'].items():check(ROOT/path,row)
assert set(m['provenance_inputs'])=={'docs/REFERENCE_DISPOSITIONS.json'}
for path,row in m['provenance_inputs'].items():
    check(ROOT/path,row)
    assert git('rev-parse',m['baseline_commit']+':'+path)==row['baseline_git_blob'],path
    assert git('rev-parse',m['immediate_parent_commit']+':'+path)==row['immediate_parent_git_blob'],path
for path,row in m['baseline_workflows'].items():check(ROOT/path,row)
for path,row in m['evidence_files'].items():check(PACKAGE/path,row)
for path,row in m['control_files'].items():check(PACKAGE/path,row)
check(ROOT/m['workflow']['path'],m['workflow'])

# Bind the already accepted parent without rerunning its proof or intake.
assert git('rev-parse',m['baseline_commit']+':'+m['workflow']['path'])==m['accepted_parent_workflow_git_blob']
accepted=json.loads((PACKAGE/'accepted_spanexcess/accepted_handoff.json').read_text())
assert accepted['status']=='FULLY_ACCEPTED_AND_SOURCE_RESULT_PUBLISHED'
assert accepted['source_commit']==m['baseline_commit'] and accepted['source_tree']==m['baseline_tree']
assert accepted['canonical_artifact_accepted'] is True and accepted['source_result_published'] is True
assert accepted['all_comment_readbacks_exact'] is True and accepted['full_source_reconstruction_exact'] is True
assert accepted['roles']==m['accepted_parent_roles']
accepted_inputs_wrapper=json.loads((PACKAGE/'accepted_spanexcess/canonical_manifest.json').read_text())
assert accepted_inputs_wrapper['schema']=='p196-retained-accepted-verification-input-wrapper-v1'
assert accepted_inputs_wrapper['files']=={'verification_inputs.json':m['accepted_parent_roles']['canonical_manifest']}
assert m['evidence_files']['accepted_spanexcess/verification_inputs.json']==m['accepted_parent_roles']['canonical_manifest']
assert accepted_inputs_wrapper['accepted_source_commit']==m['baseline_commit'] and accepted_inputs_wrapper['accepted_source_tree']==m['baseline_tree']
assert accepted_inputs_wrapper['original_git_blob']==m['accepted_parent_roles']['canonical_manifest']['git_blob']
accepted_original_inputs=json.loads((PACKAGE/'accepted_spanexcess/verification_inputs.json').read_text())
assert accepted_original_inputs['expected_parents']==m['accepted_parent_original_parents']
assert len(accepted['source_modules'])==92
retained={module:row for module,row in accepted['source_modules'].items() if module in m['source_modules']}
assert len(retained)==91
assert set(accepted['source_modules'])-set(retained)=={'P196.N228CarryHistory.SpanExcess'}
assert all(m['source_modules'][module]==row for module,row in retained.items())
gate=json.loads((PACKAGE/'accepted_spanexcess/gate.json').read_text())
execution=json.loads((PACKAGE/'accepted_spanexcess/execution.json').read_text())
peer=json.loads((PACKAGE/'accepted_spanexcess/peer.json').read_text())
frozen=json.loads((PACKAGE/'accepted_spanexcess/frozen.json').read_text())
publication=json.loads((PACKAGE/'accepted_spanexcess/publication.json').read_text())
assert gate['status']=='PASS_CHANGED_ONLY_CANONICAL_ARTIFACT'
assert execution['status']=='PASS' and execution['validator_runs']==1 and execution['validator_returncode']==0 and execution['failure'] is None
assert peer['status']=='PASS' and peer['canonical_artifact_accepted'] is True
assert frozen['status']=='ACCEPTED_CANONICAL_AND_ORIGINAL_ARTIFACT'
assert publication['status']=='PASS_FULL_SOURCE_RESULT_PUBLICATION'
for record in [gate,execution,peer,frozen,publication]:
    assert record['source_commit']==m['baseline_commit']
for record in [frozen,publication]:
    assert record['validated_gate_sha256']==m['accepted_parent_roles']['gate']['sha256']
    assert record['validation_execution_sha256']==m['accepted_parent_roles']['execution']['sha256']
assert peer['gate_sha256']==m['accepted_parent_roles']['gate']['sha256']
assert peer['execution_sha256']==m['accepted_parent_roles']['execution']['sha256']
for record in [gate,frozen,publication]:
    assert record['run_id']==accepted['run_id'] and record['job_id']==accepted['job_id'] and record['artifact_id']==accepted['artifact_id']
assert peer['canonical_run_id']==accepted['run_id'] and peer['canonical_job_id']==accepted['job_id'] and peer['canonical_artifact_id']==accepted['artifact_id']
assert execution['canonical_run_id']==accepted['run_id'] and execution['canonical_job_id']==accepted['job_id'] and execution['canonical_artifact_id']==accepted['artifact_id']
assert publication['all_comment_readbacks_exact'] is True and publication['full_source_reconstruction_exact'] is True

sys.path.insert(0,str(ROOT/'tools'))
from lean_source import imports
from research_catalog import OUTPUTS
selected=set(m['selected_modules'])
assert len(m['source_modules'])==92 and len(selected)==1
assert len(m['registries'])==1 and m['endpoint_count']==4
seen=set()
for module in m['topological_order']:
    row=m['source_modules'][module]
    source=check(ROOT/row['path'],row).decode()
    assert sorted(imports(source))==sorted(row['imports']),module
    assert {x for x in row['imports'] if x.startswith('P196.')}<=seen,module
    seen.add(module)
    old=subprocess.run(['git','rev-parse','--verify',m['baseline_commit']+':'+row['path']],cwd=ROOT,capture_output=True,text=True)
    if module in selected:
        assert old.returncode!=0,'Unexpected pre-existing module: '+module
    else:
        assert old.returncode==0 and old.stdout.strip()==row['git_blob'],module
assert seen==set(m['source_modules'])
registered=set();endpoints=[]
for path,row in m['registries'].items():
    entry=json.loads(check(ROOT/path,row))[row['project']]
    assert entry['modules']==row['modules'] and entry['endpoints']==row['endpoints']
    assert entry.get('endpoint_modules',{})==row.get('endpoint_modules',{})
    registered.update(entry['modules']);endpoints.extend(entry['endpoints'])
assert selected<=registered<=set(m['source_modules']) and len(registered)==92
assert len(endpoints)==len(set(endpoints))==4

delta=subprocess.check_output(['git','diff','--name-status','--no-renames',m['baseline_commit'],'HEAD'],cwd=ROOT).decode().splitlines()
allowed_new={m['source_modules'][x]['path'] for x in selected}|set(m['registries'])
package_prefix=PACKAGE.relative_to(ROOT).as_posix()+'/'
for line in delta:
    status,path=line.split('\t',1)
    if path==m['workflow']['path']:
        assert status=='M',(status,path)
    elif path in m['provenance_inputs']:
        assert status=='M',(status,path)
    elif path in allowed_new or path.startswith(package_prefix):
        assert status=='A',(status,path)
    else:
        assert path in OUTPUTS and status=='M',(status,path)
actual_lean={line.split('\t',1)[1] for line in delta if line.split('\t',1)[1].startswith('lean/')}
assert actual_lean==allowed_new
out=Path(os.environ['RUNNER_TEMP'])/'d64b-carry-span-order-flux'
out.mkdir(parents=True,exist_ok=True)
receipt={'schema':'p196-span-order-flux-preflight-v1','status':'PASS','source_commit':os.environ['GITHUB_SHA'],'source_tree':git('rev-parse','HEAD^{tree}'),'parents':parents,'verification_inputs_sha256':EXPECTED_INPUTS,'source_modules':len(seen),'selected_modules':len(selected),'registry_fragments':len(m['registries']),'endpoint_count':len(endpoints),'delta_paths':len(delta),'original_queries':0,'compiler_invocations':0}
(out/'preflight.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
print(json.dumps(receipt,sort_keys=True),flush=True)
