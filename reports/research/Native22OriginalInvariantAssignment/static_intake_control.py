import ast,hashlib,json,pathlib,re,subprocess,yaml
root=pathlib.Path('publication_original_invariant_assignment/packet').resolve()
directory=root/'reports/research/Native22OriginalInvariantAssignment'
sha=lambda b:hashlib.sha256(b).hexdigest()
source=json.loads((directory/'source_manifest.json').read_text())
publication=json.loads((directory/'publication_manifest.json').read_text())
checks=0
for manifest in (source,publication):
 for key,row in manifest['files'].items():
  p=(directory/key).resolve() if key.startswith('../') or key.startswith('./') else root/key
  assert p.resolve().is_relative_to(root)
  b=p.read_bytes();assert len(b)==row['bytes'] and sha(b)==row['sha256'],key
  checks+=1
assert source['source_count']==publication['source_count']==1
assert source['audited_endpoint_count']==publication['audited_endpoint_count']==2
assert source['modules']==publication['modules']
row=source['modules'][0];raw=(root/row['path']).read_bytes()
assert row['source_sha256']==sha(raw)=='03e74f455a8739d482a0e0cbff8e2d3d25780a308358172aa2eeffc1fb136b6e'
assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==row['git_blob']
assert set(re.findall(r'^import (P196\.[A-Za-z0-9_.]+)$',raw.decode(),re.M))==set(source['direct_dependency_source_pin'])
seen=set()
for i,g in enumerate(source['accepted_dependency_receipts']):
 b=(root/g['report_path']).read_bytes();assert sha(b)==g['report_sha256']
 r=json.loads(b);k=r['phases']['kernel_replay']
 assert r['status']=='passed' and not r['errors'] and r['source_commit']==g['source_commit']
 assert k['module_count']==k['requested_replay_count']==[80,260][i] and k['incomplete_count']==k['accepted_unchanged_count']==0
 assert r['phases']['axioms']['endpoint_entries_checked']==[159,307][i]
 assert {x['module'] for x in g['required_modules']}==set(k['accepted_module_keys'])
 for x in g['required_modules']:
  assert x['module'] not in seen;seen.add(x['module'])
  assert x['source_sha256']==r['source_modules_sha256'][x['module']] and x['accepted_key']==k['accepted_module_keys'][x['module']]
assert len(seen)==340 and row['module'] not in seen
registry=json.loads((root/publication['registry_path']).read_text())[publication['project']]
assert registry['modules']==registry['roots']==[row['module']] and registry['endpoints']==row['endpoints']
assert registry['endpoint_modules']=={e:row['module'] for e in row['endpoints']}
workflow=root/'.github/workflows/research-41ada-native22-original-invariant-assignment.yml'
w=workflow.read_text();doc=yaml.safe_load(w);bash=0
assert w.count('tools/verify.py --changed "$P196_ACCEPTED_BASE"')==1
assert '--restore-ledger' not in w and 'refs/heads/main' not in w and '--rules-only' not in w
for step in doc['jobs']['verify']['steps']:
 if 'run' in step:
  s=re.sub(r'\$\{\{.*?\}\}','STATIC_EXPRESSION',step['run'],flags=re.S)
  p=subprocess.run(['bash','-n'],input=s,text=True,capture_output=True)
  assert p.returncode==0,(step.get('name'),p.stderr);bash+=1
helpers=list(directory.glob('*.py'))
for p in helpers:ast.parse(p.read_text(),filename=str(p))
p=subprocess.run(['python','tools/audit_checkpoints.py','--check'],cwd=root,capture_output=True,text=True)
assert p.returncode==0,(p.stdout,p.stderr)
receipt={'status':'PASS_STATIC_SOURCE_METADATA_AND_WORKFLOW_BOUNDARIES','owned_modules':1,'owned_endpoints':2,'accepted_import_modules':340,'common_import_modules':163,'file_pin_checks':checks,'bash_blocks':bash,'python_helpers':len(helpers),'original_focused_auditor_stdout':p.stdout,'workflow_sha256':sha(workflow.read_bytes()),'source_manifest_sha256':sha((directory/'source_manifest.json').read_bytes()),'publication_manifest_sha256':sha((directory/'publication_manifest.json').read_bytes()),'Lean_invocations':0,'official_replays':0,'solver_calls':0,'remote_ref_mutations':0,'scope':'New packet static metadata and transport only; not a full repository or mathematical verification.'}
out=root.parent/'static_intake_control.json';out.write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
