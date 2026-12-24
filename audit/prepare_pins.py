#!/usr/bin/env python3
"""Fetch only explicit historical source pins needed by the unchanged gates."""
import hashlib,json,pathlib,re,subprocess,sys
root=pathlib.Path(sys.argv[1]).resolve()
def git(*args):
    return subprocess.check_output(['git','-C',str(root),*args]).decode().strip()
assert git('rev-parse','HEAD')=='dc10e2473f67a1036dd4ae8b387e51621dd0a0ff'
commits={'ac6c154bdc8d5c9a4dafc08ffba9e34579f28476','4d4dd7f7a6b7310187c28fd19a79ecd81b584b27','83dc1c40f76e8377d287d416f95efc83adcfbbb8','36ab46071a80eff056a92aa3fb3cec9ebf8b6cb5','0409bfc07c294fedce1efb1ea9cdbd6d319e76ce'}
commits.update({'a648437c6bea18809b93c5895315d44bbba1d3d1','a8a9706bc871b64c7d8771ac19b5577a5c21e7d9','485abd0364fe5188b996da7f0bf326c3b5fc8a7c','dc10e2473f67a1036dd4ae8b387e51621dd0a0ff'})
for path in root.rglob('source_manifest.json'):
    manifest=json.loads(path.read_text())
    commit=manifest.get('verified_source_commit') or manifest.get('source_commit')
    if commit is not None:
        assert re.fullmatch('[0-9a-f]{40}',commit),str(path)
        commits.add(commit)
for commit in sorted(commits):
    available=subprocess.run(['git','-C',str(root),'cat-file','-e',commit+'^{commit}'],capture_output=True).returncode==0
    if not available:
        subprocess.run(['git','-C',str(root),'fetch','--no-tags','--no-write-fetch-head','--depth=1','origin',commit],check=True)
    assert git('rev-parse',commit+'^{commit}')==commit
print(json.dumps({'candidate_commit':git('rev-parse','HEAD'),'candidate_tree':git('rev-parse','HEAD^{tree}'),'historical_source_pins':sorted(commits)},sort_keys=True))
