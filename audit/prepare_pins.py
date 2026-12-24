#!/usr/bin/env python3
"""Fetch only explicit historical source pins needed by the unchanged gates."""
import hashlib,json,pathlib,re,subprocess,sys
root=pathlib.Path(sys.argv[1]).resolve()
def git(*args):
    return subprocess.check_output(['git','-C',str(root),*args]).decode().strip()
assert git('rev-parse','HEAD')=='6d65a8afa21ba01341beec96df552d2ea03e02ef'
assert git('rev-parse','HEAD^{tree}')=='5b19d9de6cc96bf49477f04f097fb33ba04c68c8'
commits={'4d4dd7f7a6b7310187c28fd19a79ecd81b584b27','83dc1c40f76e8377d287d416f95efc83adcfbbb8','36ab46071a80eff056a92aa3fb3cec9ebf8b6cb5','4caf3a4c0df09ee679f38b08d32ac9ecd78cfc13'}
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
