#!/usr/bin/env python3
"""Run the unchanged repository maintenance checks without active proof selection."""
from pathlib import Path
import hashlib,json,os,re,subprocess,sys
from io_exact import pin,exact
D=Path(__file__).resolve().parent;p=json.loads((D/'activation_policy.json').read_bytes())
root=Path(os.environ['GITHUB_WORKSPACE']);W=Path(p['workspace']);E=W/'stage/maintenance';E.mkdir(parents=True)
commands=[]
def run(name,args):
 log=E/(name+'.log')
 with log.open('w') as f:r=subprocess.run(args,cwd=root,stdout=f,stderr=subprocess.STDOUT,timeout=900)
 row=dict(name=name,command=args,exit_code=r.returncode,log=pin(log.read_bytes()));commands.append(row)
 (E/'commands.json').write_text(json.dumps(commands,indent=2)+'\n')
 assert r.returncode==0,('Repository maintenance check failed',name)
base=p['expected_branch_head']
changed=subprocess.check_output(['git','diff','--name-only',base,'HEAD'],cwd=root,text=True).splitlines()
assert not any(x.startswith(('lean/','tools/')) or x=='.github/workflows/verify.yml' for x in changed)
# Fetch only immutable snapshots requested by the unchanged checkpoint manifests.
commits={'4d4dd7f7a6b7310187c28fd19a79ecd81b584b27','ac6c154bdc8d5c9a4dafc08ffba9e34579f28476','39e7ef50f24e0034472ea72c41fae81991c9eba7','3f9c7b11fd03445bef34094afc33fdd6512778e1','8f7276c5772cedfd5fdc7e7c0b9b9198bd08eaa7','9ff57c54751da220f1d2b1bac9e7774ccca7d0e6','c479ac69d22ef7313c70b64769ce94ab1021c59f','e879d8e8ca113534f8f0ad56649d1719d42c3b74','ea713112f7766907e748751b1c599da42edd0c15','f53d96cfc8711d27bf2c3088667bcd0af26a66ed'}
for q in root.rglob('source_manifest.json'):
 m=json.loads(q.read_bytes());v=m.get('verified_source_commit') or m.get('source_commit')
 if v is not None:assert isinstance(v,str) and re.fullmatch('[0-9a-f]{40}',v);commits.add(v)
for commit in sorted(commits):
 run('fetch_'+commit,['git','fetch','--no-tags','--depth=1','origin',commit])
run('maintenance_tests',[sys.executable,'-B','-m','unittest','discover','-s','tools','-p','test_*.py'])
run('catalog_write',[sys.executable,'-B','tools/research_catalog.py','--write'])
for name in ['research_catalog','check_references','audit_checkpoints','audit_preservation','check_documentation_language']:
 run(name,[sys.executable,'-B','tools/'+name+'.py','--check'])
dirty=subprocess.check_output(['git','status','--porcelain'],cwd=root,text=True)
(E/'generated_changes.txt').write_text(dirty)
if dirty:
 (E/'generated_changes.diff').write_bytes(subprocess.check_output(['git','diff','--binary'],cwd=root))
 raise RuntimeError('Catalog or maintenance generated changes require review before native activation')
# Exact changed-only scope is empty: the active Lean tree, registries and verifier are unchanged.
run('changed_only_no_active_modules',[sys.executable,'-B','tools/verify.py','--changed',base])
(W/'input/maintenance_result.json').write_text(json.dumps(dict(status='PASS_UNCHANGED_ACTIVE_PROOF_SELECTION',commands=commands,active_lean_changes=0,accepted_provider_builds=0,accepted_provider_replays=0),indent=2)+'\n')
