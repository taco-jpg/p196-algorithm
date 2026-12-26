"""Check the exact isolated source scope before any Lean invocation."""
from pathlib import Path
import hashlib, json, os, subprocess, traceback

ROOT=Path.cwd()
HERE=Path(__file__).resolve().parent
MANIFEST=HERE/'manifest.json'
EXPECTED_MANIFEST='9d4bcdab0bb65526f1ce0cac928de42df3adbd91fdfed30be7e25600318f17fa'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def git(*args):
    return subprocess.run(['git',*args],cwd=ROOT,check=True,capture_output=True,text=True).stdout.strip()
out=Path(os.environ['RUNNER_TEMP'])/'d64b-closing-prefix86-phase67-earlier-sources'
out.mkdir(parents=True,exist_ok=True)
record={'status':'PREFLIGHT_INCOMPLETE','Lean_launches':0,'original_queries':0}
try:
    assert sha(MANIFEST)==EXPECTED_MANIFEST
    m=json.loads(MANIFEST.read_text())
    assert m['accepted_components_bound'] is True,'Exact accepted Phase69TwelveExclusion records remain pending'
    assert os.environ['GITHUB_REF_NAME']==m['branch']
    assert os.environ['GITHUB_EVENT_NAME']=='push'
    assert git('rev-parse','HEAD')==os.environ['GITHUB_SHA']
    assert git('rev-parse','HEAD^')==m['expected_branch_parent']
    assert git('merge-base',m['base_commit'],'HEAD')==m['base_commit']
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
    workflow='.github/workflows/research-d64b-closing-prefix86-phases7273.yml'
    changed=git('diff','--name-only',m['base_commit'],'HEAD').splitlines()
    assert expected_sources<=set(changed)
    assert expected_registry<=set(changed)
    assert workflow in changed
    retained_diagnostic_paths=set(m['retained_diagnostic_paths'])
    assert len(retained_diagnostic_paths)==9
    assert retained_diagnostic_paths<=set(m['retained_evidence'])
    assert set(m['retained_diagnostic_mirrors'])==retained_diagnostic_paths
    for path,mirror in m['retained_diagnostic_mirrors'].items():
        assert mirror in m['retained_evidence']
        assert m['retained_evidence'][path]==m['retained_evidence'][mirror],path
    for path in changed:
        assert path in expected_sources|expected_registry|{workflow}|retained_diagnostic_paths or path.startswith(m['control_path']+'/'),path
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
