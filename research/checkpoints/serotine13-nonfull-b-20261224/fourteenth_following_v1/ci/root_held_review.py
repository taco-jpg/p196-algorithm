"""Independent data-only source/control review. No proof execution."""
from pathlib import Path
from datetime import datetime, timezone
import ast, hashlib, json, re, tarfile
root=Path(__file__).resolve().parents[1];work=root.parent;gate=root/'gate'
sha=lambda b:hashlib.sha256(b).hexdigest()
read=lambda p:json.loads(p.read_text())
p=read(gate/'pins.json')
ip=work/'p196_fourteenth_filter_inventory_v2/source_dependency_inventory.json'
assert sha(ip.read_bytes())=='88c6c567d1d17269b1791b01a63765ffafb9c74153f78533532639a1f2c11ae9'
inv=read(ip);families=inv['selected_by_original_evidence_family']
assert p['preparation_hold'] and p['module_count']==len(p['modules'])==21
assert sum(r['typed_examples'] for r in p['modules'])==43
assert (len(p['dependencies']),len(p['accepted_research_modules']),len(p['accepted_phase_modules']))==(93,68,7)
assert p['original_job_provenance_only_dependencies']==[] and p['original_job_provenance_compatibility']=={}
assert not any(p['claims'].values())
assert {r['module']:r for r in p['dependencies']}=={r['module']:r for r in families['base93']}
allrows=p['modules']+p['dependencies']+p['accepted_research_modules']+p['accepted_phase_modules']+[p['accepted_sharp_guard_module']]
assert len(allrows)==len({r['module'] for r in allrows})==190
assert {r['module'] for r in allrows}==set(inv['topological_module_order'])
frozen={r['module']:r for r in families['new_candidates']}
for row in p['modules']:
 old=frozen[row['module']]
 for kind in ['source','audit']:
  raw=(gate/row[kind+'_file']).read_bytes()
  assert raw==Path(old[kind+'_path']).read_bytes()
  assert sha(raw)==row[kind+'_sha256']==old[kind+'_sha256']
  assert len(raw)==row[kind+'_bytes']==old[kind+'_bytes']
 assert row['audited_endpoints']==old['audited_endpoints'] and row['imports']==old['imports']
 assert row['typed_examples']==old['full_type_examples']==len(re.findall(r'^example\b',(gate/row['audit_file']).read_text(),re.M))
accepted=read(work/'nonfull_b_thirteenth_canonical_run51687877016/accepted_tuples.json')
actual={r['module']:r for r in accepted['modules']}
newdeps=[r for r in p['accepted_research_modules'] if r['artifact_label']=='accepted_thirteenth_interfaces']
assert len(newdeps)==7 and p['accepted_research_artifacts']['accepted_thirteenth_interfaces']==accepted['artifact_pin']
for row in newdeps:
 old=actual[row['module']]
 for key in ['module_status','source_bytes','source_sha256','object_bytes','object_sha256','source_file_in_artifact','object_file_in_artifact','audited_endpoints']:
  assert row[key]==old[key],(row['module'],key)
 binding=row['full_type_audit']
 assert binding['sha256']==old['audit_sha256']==sha((gate/binding['file']).read_bytes())
 assert binding['bytes']==old['audit_bytes'] and binding['typed_examples']==len(old['audited_endpoints'])
oldgate=work/'nonfull_b_thirteenth_canonical_run51687877016/evidence/frozen_packet'
def funcs(path):
 return {n.name:n for n in ast.walk(ast.parse(path.read_text())) if isinstance(n,ast.FunctionDef)}
before,after=funcs(oldgate/'runner.py'),funcs(gate/'runner.py')
critical=['run_native','parse_axioms','parse_axioms_text','artifact_path','dedup','main','utc_now','source_file','imports','save']
for name in critical:
 assert ast.dump(before[name],include_attributes=False)==ast.dump(after[name],include_attributes=False),name
oldloop=next(n for n in before['verify_candidates'].body if isinstance(n,ast.For))
newloop=next(n for n in after['verify_candidates'].body if isinstance(n,ast.For))
assert ast.dump(oldloop,include_attributes=False)==ast.dump(newloop,include_attributes=False)
for name in ['accepted_objects.py','runtime_reuse.py']:
 assert (gate/name).read_bytes()==(oldgate/name).read_bytes()
expected=(oldgate/'accepted_research.py').read_text().replace("== 62, 'exact62 accepted research objects'","== 68, 'exact68 accepted research objects'").replace("['prior_compilations_reused'] = 62","['prior_compilations_reused'] = 68")
assert (gate/'accepted_research.py').read_text()==expected
assert sha((gate/'accepted_phase.py').read_bytes())=='3961a1a8b7846189e542a37290e41c2720c00d22a40c0d9b6378a5b62f04961c'
oldpin=read(work/'nonfull_b_thirteenth_canonical_run51687877016/evidence/pins.json')
assert p['runtime']==oldpin['runtime'] and p['resource_limits']==oldpin['resource_limits']
manifest=read(root/'ci/MANIFEST.json');expectedfiles={r['path']:r for r in manifest['files']}
archive=root/'ci/packet.tar.gz'
with tarfile.open(archive,'r:gz') as tar:
 members=tar.getmembers();assert len(members)==len({m.name for m in members})==136 and len(expectedfiles)==135
 assert {m.name for m in members}==set(expectedfiles)|{'MANIFEST.json'}
 for m in members:
  assert m.isfile() and not Path(m.name).is_absolute() and '..' not in Path(m.name).parts
  if m.name=='MANIFEST.json':
   assert tar.extractfile(m).read()==(root/'ci/MANIFEST.json').read_bytes()==(root/'ci/materialized_packet/MANIFEST.json').read_bytes()
   continue
  raw=tar.extractfile(m).read();identity=expectedfiles[m.name]
  assert raw==(gate/m.name).read_bytes()==(root/'ci/materialized_packet'/m.name).read_bytes()
  assert sha(raw)==identity['sha256'] and len(raw)==identity['bytes']
assert len(p['prepared_files'])==134
for name,identity in p['prepared_files'].items():assert sha((gate/name).read_bytes())==identity
pre=read(root/'ci/archive_preflight/receipt.json');execution=read(root/'ci/archive_preflight_execution.json')
assert execution['exit']==execution['actual_native_processes']==0
assert pre['status']=='SOURCE_PREFLIGHT_ONLY_NO_NATIVE' and pre['native_processes_started']==0 and pre['steps']==[]
assert pre['exact_transitive_dependency_count']==169
assert pre['pins_sha256']==sha((gate/'pins.json').read_bytes()) and pre['runner_sha256']==sha((gate/'runner.py').read_bytes())
for stream in ['stdout','stderr']:assert sha((root/f'ci/archive_preflight.{stream}').read_bytes())==execution[stream+'_sha256']
review={'status':'ROOT_FOLLOWING21_HELD_SOURCE_CONTROL_REVIEW_PASSED','reviewed_at_utc':datetime.now(timezone.utc).isoformat(),'scope':[21,43],'accepted_closure':[93,68,7,1],'source_inventory_sha256':sha(ip.read_bytes()),'pins_sha256':sha((gate/'pins.json').read_bytes()),'runner_sha256':sha((gate/'runner.py').read_bytes()),'archive_sha256':sha(archive.read_bytes()),'archive_bytes':archive.stat().st_size,'manifest_sha256':sha((root/'ci/MANIFEST.json').read_bytes()),'prepared_members':134,'archive_members':136,'genuine_new_dependency_acceptance_commit':'240955fc8ea8bfb34f6e5d9c3ed514f440b2516e','critical_function_asts_unchanged':critical,'entire_per_module_native_loop_ast_unchanged':True,'full_type_helper_only_count_delta':[62,68],'guard_helper_sha256':'3961a1a8b7846189e542a37290e41c2720c00d22a40c0d9b6378a5b62f04961c','actual_archive_source_preflight_exit':0,'new_native_processes':0,'accepted_stages_repeated':0,'limitations':'Source/control review only. All21 new modules remain native pending. No P196 decision is asserted.'}
out=root/'ci/root_held_review.json';out.write_text(json.dumps(review,indent=2)+'\n')
print(json.dumps({'status':review['status'],'review_sha256':sha(out.read_bytes())}))
