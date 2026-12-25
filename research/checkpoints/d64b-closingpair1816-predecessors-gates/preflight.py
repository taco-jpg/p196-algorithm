"""Check the exact isolated source scope before any Lean invocation."""
from pathlib import Path
import hashlib, json, os, subprocess, traceback

ROOT=Path.cwd()
HERE=Path(__file__).resolve().parent
MANIFEST=HERE/'manifest.json'
EXPECTED_MANIFEST='bf75407bd04120d03c17c233b4b9a8528dd72b2e357afa1c09e1eb5ed28bb8c6'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def git(*args):
    return subprocess.run(['git',*args],cwd=ROOT,check=True,capture_output=True,text=True).stdout.strip()
out=Path(os.environ['RUNNER_TEMP'])/'d64b-closingpair1816-predecessors-gates'
out.mkdir(parents=True,exist_ok=True)
record={'status':'PREFLIGHT_INCOMPLETE','Lean_launches':0,'original_queries':0}
try:
    assert sha(MANIFEST)==EXPECTED_MANIFEST
    m=json.loads(MANIFEST.read_text())
    assert m['prerequisite_binding']['status']=='PASS_EXACT_COMPONENT_ACCEPTANCE_BINDING'
    assert os.environ['GITHUB_REF_NAME']==m['branch']
    assert os.environ['GITHUB_EVENT_NAME']=='push'
    assert git('rev-parse','HEAD')==os.environ['GITHUB_SHA']
    assert git('rev-parse','HEAD^')==m['expected_branch_parent']
    assert git('merge-base',m['base_commit'],'HEAD')==m['base_commit']
    assert m['git_mapping_settings']=={'core.packedGitWindowSize':16777216,'core.packedGitLimit':134217728}
    for key,value in m['git_mapping_settings'].items():
        assert git('config','--type=int','--get',key)==str(value),key
    baseline=m['baseline_registry_read_guard']
    assert git('rev-parse',m['base_commit']+':lean/registry.d')==baseline['tree']
    names=git('ls-tree','-r','--name-only',m['base_commit'],'lean/registry.d').splitlines()
    names=[n for n in names if n.endswith('.json')]
    assert names==[row['path'] for row in baseline['fragments']]
    batch=subprocess.run(['git','cat-file','--batch'],cwd=ROOT,check=True,capture_output=True,
        input=''.join(m['base_commit']+':'+name+'\n' for name in names).encode()).stdout
    pos=0
    for row in baseline['fragments']:
        end=batch.index(b'\n',pos)
        header=batch[pos:end].split()
        assert len(header)==3 and header[1]==b'blob',row['path']
        assert header[0].decode('ascii')==row['git_blob'],row['path']
        size=int(header[2])
        assert size==row['bytes'],row['path']
        pos=end+1
        body=batch[pos:pos+size]
        assert len(body)==size and batch[pos+size:pos+size+1]==b'\n',row['path']
        assert hashlib.sha1(b'blob '+str(size).encode()+b'\0'+body).hexdigest()==row['git_blob'],row['path']
        assert hashlib.sha256(body).hexdigest()==row['sha256'],row['path']
        fragment=json.loads(body)
        assert list(fragment)==[Path(row['path']).stem],row['path']
        pos+=size+1
    assert pos==len(batch)
    record.update(git_mapping_settings=m['git_mapping_settings'],
        baseline_registry_fragment_count=len(names),
        baseline_registry_batch_bytes=len(batch),
        baseline_registry_read_guard='PASS_EXACT_HISTORICAL_FRAGMENTS')
    for path,row in m['retained_evidence'].items():
        assert sha(ROOT/path)==row['sha256'],path
        assert git('hash-object',path)==row['git_blob'],path
    for row in m['modules'].values():
        assert sha(ROOT/row['path'])==row['sha256'],row['path']
        assert git('hash-object',row['path'])==row['git_blob'],row['path']
    for path,row in m['registry_fragments'].items():
        assert sha(ROOT/path)==row['sha256'],path
    for name,expected in m['unchanged_tools_git_blobs'].items():
        assert git('hash-object','tools/'+name)==expected,name
    for name,expected in m['unchanged_lean_inputs_git_blobs'].items():
        assert git('hash-object','lean/'+name)==expected,name
    assert sha(ROOT/'tools/verify.py')==m['canonical_verifier_sha256']
    assert (ROOT/'lean/lean-toolchain').read_text().strip()==m['toolchain']
    expected_sources={m['modules'][x]['path'] for x in m['new_modules']}
    expected_registry=set(m['registry_fragments'])
    workflow='.github/workflows/research-d64b-closingpair1816-predecessors.yml'
    changed=git('diff','--name-only',m['base_commit'],'HEAD').splitlines()
    assert expected_sources<=set(changed)
    assert expected_registry<=set(changed)
    assert workflow in changed
    for path in changed:
        assert path in expected_sources|expected_registry|{workflow} or path.startswith(m['control_path']+'/'),path
    record.update(status='PASS_EXACT_SOURCE_AND_BRANCH_BINDING',
        source_commit=os.environ['GITHUB_SHA'],base_commit=m['base_commit'],
        branch=m['branch'],manifest_sha256=sha(MANIFEST),
        closure_modules=len(m['modules']),new_modules=m['new_modules'],
        existing_baseline_modules=len(m['baseline_modules']),changed_paths=changed,
        canonical_verifier_sha256=m['canonical_verifier_sha256'])
except BaseException:
    record.update(status='FAILED_PREFLIGHT_NO_LEAN_STARTED',error=traceback.format_exc())
    raise
finally:
    (out/'preflight.json').write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps(record),flush=True)
