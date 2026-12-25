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
for name in ['runtime_reuse.py']:
 assert (gate/name).read_bytes()==(oldgate/name).read_bytes()
expected=(oldgate/'accepted_research.py').read_text().replace("== 62, 'exact62 accepted research objects'","== 68, 'exact68 accepted research objects'").replace("['prior_compilations_reused'] = 62","['prior_compilations_reused'] = 68")
assert (gate/'accepted_research.py').read_text()==expected
assert sha((gate/'accepted_phase.py').read_bytes())=='3961a1a8b7846189e542a37290e41c2720c00d22a40c0d9b6378a5b62f04961c'
oldpin=read(work/'nonfull_b_thirteenth_canonical_run51687877016/evidence/pins.json')
assert p['runtime']==oldpin['runtime'] and p['resource_limits']==oldpin['resource_limits']
manifest=read(root/'ci/MANIFEST.json');expectedfiles={r['path']:r for r in manifest['files']}
archive=root/'ci/packet.tar.gz'
with tarfile.open(archive,'r:gz') as tar:
 members=tar.getmembers();assert len(members)==len({m.name for m in members})==142 and len(expectedfiles)==141
 assert {m.name for m in members}==set(expectedfiles)|{'MANIFEST.json'}
 for m in members:
  assert m.isfile() and not Path(m.name).is_absolute() and '..' not in Path(m.name).parts
  if m.name=='MANIFEST.json':
   assert tar.extractfile(m).read()==(root/'ci/MANIFEST.json').read_bytes()==(root/'ci/materialized_packet/MANIFEST.json').read_bytes()
   continue
  raw=tar.extractfile(m).read();identity=expectedfiles[m.name]
  assert raw==(gate/m.name).read_bytes()==(root/'ci/materialized_packet'/m.name).read_bytes()
  assert sha(raw)==identity['sha256'] and len(raw)==identity['bytes']
assert len(p['prepared_files'])==140
for name,identity in p['prepared_files'].items():assert sha((gate/name).read_bytes())==identity
pre=read(root/'ci/archive_preflight/receipt.json');execution=read(root/'ci/archive_preflight_execution.json')
assert execution['exit']==execution['actual_native_processes']==0
assert pre['status']=='SOURCE_PREFLIGHT_ONLY_NO_NATIVE' and pre['native_processes_started']==0 and pre['steps']==[]
assert pre['exact_transitive_dependency_count']==169
assert pre['pins_sha256']==sha((gate/'pins.json').read_bytes()) and pre['runner_sha256']==sha((gate/'runner.py').read_bytes())
for stream in ['stdout','stderr']:assert sha((root/f'ci/archive_preflight.{stream}').read_bytes())==execution[stream+'_sha256']
failure=read(work/'nonfull_b_fourteenth_following_run51690293759/evidence/receipt.json')
assert failure['status']=='FAILED' and failure['phase']=='accepted_dependency_identity'
assert failure['native_processes_started']==0 and failure['steps']==failure['modules']==[]
failedgate=work/'nonfull_b_fourteenth_following_release_v1/gate'
fix=p['object_helper_repair']
oldobject=(failedgate/'accepted_objects.py').read_text()
assert oldobject.count(fix['before'])==1
assert oldobject.replace(fix['before'],fix['after'],1)==(gate/'accepted_objects.py').read_text()
assert sha((gate/'accepted_objects.py').read_bytes())==fix['repaired_helper_sha256']=='13bb3c9b1ed3ee242a4851c7e9cbf26f465843da3568af415c0bf089f9ca673c'
priorfuncs,currentfuncs=funcs(failedgate/'accepted_objects.py'),funcs(gate/'accepted_objects.py')
for name in ['accepted_archive','require_accepted_report']:
 assert ast.dump(priorfuncs[name],include_attributes=False)==ast.dump(currentfuncs[name],include_attributes=False)
oldloops=[ast.dump(n,include_attributes=False) for n in ast.walk(priorfuncs['restore_p196']) if isinstance(n,ast.For)]
newloops=[ast.dump(n,include_attributes=False) for n in ast.walk(currentfuncs['restore_p196']) if isinstance(n,ast.For)]
assert oldloops==newloops
import zipfile
carrier=p['accepted_research_artifacts']['accepted_twelfth_control']
archive93=work/'nonfull_b_twelfth_final_run51678333356/artifact17806057316.zip'
assert sha(archive93.read_bytes())==carrier['zip_sha256']
with zipfile.ZipFile(archive93) as z:
 raw93=z.read('pins.json')
 assert raw93==(gate/'provenance/required_original93_pins.json').read_bytes()
 assert sha(raw93)==carrier['pins_sha256']=='a1365cd38568b152b702b79d8b1a4a3280837c0c006d04e1e1cedca3e6fd6f59'
 assert json.loads(raw93)['dependencies']==p['dependencies']
 assert sha(z.read('receipt.json'))==carrier['receipt_sha256']
identity=read(root/'ci/original93_identity_execution.json')
identityreceipt=read(root/'ci/original93_identity_evidence/receipt.json')
assert identity['status']=='GENUINE_ORIGINAL93_RESTORATION_PATH_PASSED_WITHOUT_NATIVE'
assert identity['new_native_processes']==identity['accepted_native_stages_repeated']==identity['mathematical_candidates_verified']==0
assert identity['installed_original_modules']==93 and len(identity['installed_original_files'])==279
assert identityreceipt['accepted_dependencies']==p['dependencies'] and identityreceipt['steps']==identityreceipt['modules']==[]
expectedtriples={f['path']:(r['module'],f['bytes'],f['sha256']) for r in p['dependencies'] for f in r['files']}
assert {f['path']:(f['module'],f['bytes'],f['sha256']) for f in identity['installed_original_files']}==expectedtriples
for name,(module,length,digest) in expectedtriples.items():
 raw=(root/'ci/original93_identity_work/objects'/name[5:]).read_bytes()
 assert len(raw)==length and sha(raw)==digest
assert identity['source_script_sha256']==sha((root/'preparation/exercise_original93_identity.py').read_bytes())
assert identity['pins_sha256']==sha((gate/'pins.json').read_bytes())
assert identity['helper_sha256']==sha((gate/'accepted_objects.py').read_bytes())

review={'status':'ROOT_ORIGINAL93_HELPER_REPAIR_REVIEW_PASSED','reviewed_at_utc':datetime.now(timezone.utc).isoformat(),'scope':[21,43],'accepted_closure':[93,68,7,1],'source_inventory_sha256':sha(ip.read_bytes()),'pins_sha256':sha((gate/'pins.json').read_bytes()),'runner_sha256':sha((gate/'runner.py').read_bytes()),'archive_sha256':sha(archive.read_bytes()),'archive_bytes':archive.stat().st_size,'manifest_sha256':sha((root/'ci/MANIFEST.json').read_bytes()),'prepared_members':140,'archive_members':142,'genuine_new_dependency_acceptance_commit':'240955fc8ea8bfb34f6e5d9c3ed514f440b2516e','critical_function_asts_unchanged':critical,'entire_per_module_native_loop_ast_unchanged':True,'full_type_helper_only_count_delta':[62,68],'guard_helper_sha256':'3961a1a8b7846189e542a37290e41c2720c00d22a40c0d9b6378a5b62f04961c','actual_archive_source_preflight_exit':0,'new_native_processes':0,'accepted_stages_repeated':0,'limitations':'Source/control review only. All21 new modules remain native pending. No P196 decision is asserted.'}
review.update(original93_installed_modules_checked=93,original93_installed_files_checked=279,unchanged_original_object_check_loops=True,original_failure_receipt_sha256=sha((work/'nonfull_b_fourteenth_following_run51690293759/evidence/receipt.json').read_bytes()),original93_identity_receipt_sha256=sha((root/'ci/original93_identity_evidence/receipt.json').read_bytes()),new_object_helper_sha256=sha((gate/'accepted_objects.py').read_bytes()));out=root/'ci/root_original93_repair_review.json';out.write_text(json.dumps(review,indent=2)+'\n')
print(json.dumps({'status':review['status'],'review_sha256':sha(out.read_bytes())}))
