"""Independent static check; no compiler, checker, or CI is invoked."""
from pathlib import Path
import ast, hashlib, json, yaml
repo=Path('/workspace/scratch/041c1f705321/p196')
root=repo/'research/checkpoints/serotine3-stationary-coverage'
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
pins={
 'hosted/hosted_controller.py':'8d4f41e00e964dcda8471aae9d29fcacc959f1870207b01712f1d4c359b6847f',
 'hosted/research-serotine3-stationary-coverage.yml':'a1faf209068f36b18366b2a8e2d3a65b196e11eacab46f23237d5e170dcb5a61',
 'hosted/hosted_input_manifest.json':'0be17b2f1574b93e4a280362132bedce628aba037181c5b76e4ce6b3e58ae3bb',
 'data/resume_stationary_graph_gate_hosted.py':'df78095b866d9c6a99b8d37b56938672c4b636fbba3da89bbb34798d0727b5c0',
 'data/restore_partial_graph_checkpoint_02.py':'3edbbfddf30ed8490f2b45fe41b25ca85cd00d5cb8b774bba9aeddf4570d7cb3'}
for name,h in pins.items(): assert sha(root/name)==h,name
m=json.loads((root/'hosted/hosted_input_manifest.json').read_text())
files=m['pinned_files']+m['canonical_inputs']+[m['archive'],m['closure_bindings']]+m['supplements']
for r in files:
 p=repo/r['path']; assert p.is_file() and not p.is_symlink()
 assert p.stat().st_size==r['bytes'] and sha(p)==r['sha256'],r['path']
pinned={x['path']:x for x in m['pinned_files']}; assert len(pinned)==len(m['pinned_files'])
for role in ['restorer_path','runner_path','runner_manifest_path']: assert m[role] in pinned
assert m['workflow']['draft_path'] in pinned
assert m['workflow']['sha256']==pinned[m['workflow']['draft_path']]['sha256']
assert {'tools/verify.py','tools/lean_source.py','lean/lean-toolchain','lean/lakefile.toml','lean/lake-manifest.json'} <= {x['path'] for x in m['canonical_inputs']}
assert set(json.loads((repo/'lean/registry.json').read_text())['allowed_axioms'])=={'propext','Classical.choice','Quot.sound'}
gm=json.loads((repo/m['runner_manifest_path']).read_text())
eps=[e for t in gm['targets'] for e in t['endpoints']]
assert m['expected_endpoints']==eps and len(eps)==len(set(eps))==130
assert len(gm['targets'])==116 and len(gm['accepted_dependencies'])==6
for b,t in enumerate(gm['targets'][:114]):
 n=b*722; v='Chunk' if n in (11552,23826) else 'Linear'
 assert t['module']=='P196.UniformSixRelaxationProbe.StationaryGraphData%s%06d'%(v,n)
 assert t['endpoints']==['UniformSixRelaxationProbe.StationaryGraphCertificate.%sBlock%06d.checked'%(v,n)]
assert [len(x['endpoints']) for x in gm['targets'][-2:]]==[5,11]
for f in ['hosted/hosted_controller.py','data/resume_stationary_graph_gate_hosted.py']: ast.parse((root/f).read_text())
w=yaml.load((repo/m['workflow']['draft_path']).read_text(),Loader=yaml.BaseLoader)
assert w['on']=={'push':{'branches':[m['branch']],'paths':[m['workflow']['trigger_manifest_path']]}}
assert w['permissions']=={'contents':'read'}
steps=w['jobs']['missing_stages']['steps']; assert len(steps)==66
assert steps[0]['with']['ref']=='${{ github.sha }}' and steps[0]['with']['persist-credentials']=='false'
assert steps[0]['uses']=='actions/checkout@11d5960a326750d5838078e36cf38b85af677262'
names=[]
for n in range(1,21):
 e,c,u=steps[3+3*(n-1):6+3*(n-1)]; tag='%02d'%n
 assert [e['id'],c['id'],u['id']]==['batch'+tag,'collect'+tag,'upload'+tag]
 assert 'execute --batch %d '%n in e['run'] and 'collect --batch %d --allow-incomplete '%n in c['run']
 if n>1:
  p='%02d'%(n-1); cond=e['if'].removeprefix('${{').removesuffix('}}').strip()
  assert {x.strip() for x in cond.split('&&')}=={'!cancelled()',"steps.batch"+p+".outputs.needs_continuation == 'true'","steps.collect"+p+".outcome == 'success'","steps.upload"+p+".outcome == 'success'"}
 for x in [c,u]:
  cond=x['if'].removeprefix('${{').removesuffix('}}').strip()
  assert {z.strip() for z in cond.split('&&')}=={'always()',"steps.batch"+tag+".outcome != 'skipped'"}
 assert u['uses']=='actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02'
 assert u['with']['path']=='${{ runner.temp }}/p196-serotine3-stationary/artifact/batch'+tag+'/'
 assert u['with']['name'].endswith('-batch'+tag) and u['with']['if-no-files-found']=='error'
 names.append(u['with']['name'])
assert len(set(names))==20
assert 'assert_complete' in steps[-1]['run'] and steps[-1]['if']=='always()'
assert m['limits']=={'batch_wall_seconds':900,'batches':20,'per_file_memory_bytes':8589934592,'per_file_wall_seconds':1200,'total_seconds':18000}
r={'status':'INDEPENDENT_STATIC_CONTRACT_CHECK_PASS','reviewed_hashes':pins,'checked_input_descriptors':len(files),'selected_leaf_modules':114,'accepted_dependency_modules':6,'exact_endpoint_count':130,'checkpoint_batches':20,'compiler_invocations':0,'checker_invocations':0,'ci_launches':0,'script_sha256':sha(Path(__file__)),'scope':'Static pins, endpoint partition, unchanged canonical inputs and workflow artifact/continuation contract; not mathematical acceptance'}
(root/'evidence/hosted_review/CONTRACT_CHECK.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
