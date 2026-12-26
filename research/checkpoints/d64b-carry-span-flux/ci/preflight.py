"""Bind the exact new SpanFlux gate before the unchanged canonical verifier."""
from pathlib import Path
import hashlib, json, os, subprocess, sys

ROOT=Path.cwd()
HERE=Path(__file__).resolve().parent
PACKAGE=HERE.parent
EXPECTED_INPUTS='bf9c1aeff0780a9ca5ea07bea7656d128f46929e25ee683ba2757c6a8206b0a6'
raw=(HERE/'verification_inputs.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()==EXPECTED_INPUTS
m=json.loads(raw)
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
assert parent_parents==m['immediate_parent_parents']==[m['preceding_failed_parent']['commit']]
preceding=m['preceding_failed_parent']
assert git('rev-parse',preceding['commit']+'^{tree}')==preceding['tree']
preceding_header=git('cat-file','-p',preceding['commit']).split('\n\n',1)[0]
preceding_parents=[line.split()[1] for line in preceding_header.splitlines() if line.startswith('parent ')]
assert preceding_parents==preceding['parents']==[m['earlier_failed_parent']['commit']]
earlier=m['earlier_failed_parent']
assert git('rev-parse',earlier['commit']+'^{tree}')==earlier['tree']
earlier_header=git('cat-file','-p',earlier['commit']).split('\n\n',1)[0]
earlier_parents=[line.split()[1] for line in earlier_header.splitlines() if line.startswith('parent ')]
assert earlier_parents==earlier['parents']==[m['baseline_commit']]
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

sys.path.insert(0,str(ROOT/'tools'))
from lean_source import imports
from research_catalog import OUTPUTS
selected=set(m['selected_modules'])
assert len(m['source_modules'])==91 and len(selected)==1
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
assert selected<=registered<=set(m['source_modules']) and len(registered)==91
assert len(endpoints)==len(set(endpoints))==4

delta=subprocess.check_output(['git','diff','--name-status','--no-renames',m['baseline_commit'],'HEAD'],cwd=ROOT).decode().splitlines()
allowed_new={m['source_modules'][x]['path'] for x in selected}|set(m['registries'])|{m['workflow']['path']}
package_prefix=PACKAGE.relative_to(ROOT).as_posix()+'/'
for line in delta:
    status,path=line.split('\t',1)
    if path in allowed_new or path.startswith(package_prefix):
        assert status=='A',(status,path)
    elif path in m['provenance_inputs']:
        assert status=='M',(status,path)
    else:
        assert path in OUTPUTS and status=='M',(status,path)
actual_lean={line.split('\t',1)[1] for line in delta if line.split('\t',1)[1].startswith('lean/')}
assert actual_lean==allowed_new-{m['workflow']['path']}
out=Path(os.environ['RUNNER_TEMP'])/'d64b-carry-span-flux'
out.mkdir(parents=True,exist_ok=True)
receipt={'schema':'p196-span-flux-preflight-v1','status':'PASS','source_commit':os.environ['GITHUB_SHA'],'source_tree':git('rev-parse','HEAD^{tree}'),'parents':parents,'verification_inputs_sha256':EXPECTED_INPUTS,'source_modules':len(seen),'selected_modules':len(selected),'registry_fragments':len(m['registries']),'endpoint_count':len(endpoints),'delta_paths':len(delta),'original_queries':0,'compiler_invocations':0}
(out/'preflight.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
print(json.dumps(receipt,sort_keys=True),flush=True)
