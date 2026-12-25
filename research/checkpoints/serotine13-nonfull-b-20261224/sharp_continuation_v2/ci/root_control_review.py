from pathlib import Path
import ast,hashlib,json,re,tarfile,zipfile
p=Path(__file__).resolve().parents[1];g=p/'gate';sha=lambda b:hashlib.sha256(b).hexdigest();read=lambda f:json.loads(f.read_bytes())
pins=read(g/'pins.json');package=read(p/'ci/package_receipt.json')
z=zipfile.ZipFile(p.parent/'nonfull_b_sharp_controls_run51705308456/artifact17817165879.zip')
old=json.loads(z.read('pins.json'));old_runner=z.read('frozen_packet/runner.py').decode()
assert sha(z.read('receipt.json'))=='2c36a2f94fd8500589e54f887a1ffae8dd1d672f021382b42c881c99b74ce46d'
assert pins['preparation_hold'] is True and pins['module_count']==len(pins['modules'])==11
assert [x['module'] for x in pins['modules']]==[x['module'] for x in old['modules'][1:]]
repairs={'P196Research13.BOriginalTime113':113,'P196Research13.BOriginalTime119':119}
for before,after in zip(old['modules'][1:],pins['modules']):
 assert {k:v for k,v in before.items() if k not in ['source_bytes','source_sha256']}=={k:v for k,v in after.items() if k not in ['source_bytes','source_sha256']}
 sb=(g/after['source_file']).read_bytes();ab=(g/after['audit_file']).read_bytes()
 assert sha(sb)==after['source_sha256'] and len(sb)==after['source_bytes']
 assert ab==z.read('frozen_packet/'+before['audit_file']) and sha(ab)==after['audit_sha256']
 if after['module'] in repairs:
  n=repairs[after['module']];assert sb==(p.parent/f'p196_original_time{n}_membership_repair_v1/BOriginalTime{n}.lean.txt').read_bytes()
 else:assert before==after and sb==z.read('frozen_packet/'+before['source_file'])
assert sum(len(r['audited_endpoints']) for r in pins['modules'])==48
stable=['dependencies','dependency_count','accepted_phase_modules','accepted_phase_artifact','accepted_phase_temporal_carrier','accepted_sharp_guard_module','accepted_sharp_guard_artifact','accepted_fourteenth_prefix_modules','accepted_fourteenth_prefix_artifact','accepted_A6','accepted_Gate12','accepted_Gate5','runtime','toolchain','resource_limits','allowed_axioms','claims','prior_restoration_failure','object_helper_repair','prior_compile_replay','prior_control_failure','prior_memory_failure','prior_center_failure','prior_history_acceptance','original_job_provenance_only_dependencies','original_job_provenance_compatibility']
for key in stable:assert pins[key]==old[key],key
assert not any(pins['claims'].values())
assert pins['resource_limits']=={'address_space_bytes':8589934592,'cpu_seconds':1200,'kernel_processes':1,'wall_seconds':1200}
assert pins['accepted_research_modules'][:-1]==old['accepted_research_modules'] and len(pins['accepted_research_modules'])==80
extra=pins['accepted_research_modules'][-1]
assert extra['module']=='P196Research13.BOriginalFrom100WidthBounds' and extra['object_sha256']=='8dc74fba4e28f8bfb4750f571ff7b068417c2f39f2c2ec756019ebb6c22d5039'
assert extra['source_sha256']==old['modules'][0]['source_sha256'] and extra['full_type_audit']['sha256']==old['modules'][0]['audit_sha256'] and extra['audited_endpoints']==old['modules'][0]['audited_endpoints']
helpers=['accepted_objects.py','accepted_phase.py','runtime_reuse.py','prior_compile_replay.py','accepted_fourteenth_prefixes.py','memory_continuation.py','center_continuation.py']
for name in helpers:assert (g/name).read_bytes()==z.read('frozen_packet/'+name),name
assert (g/'accepted_research.py').read_text()==z.read('frozen_packet/accepted_research.py').decode().replace("== 79, 'exact79","== 80, 'exact80").replace("self.report['prior_compilations_reused'] = 79","self.report['prior_compilations_reused'] = 80")
ref=(g/'sharp_context.py').read_text().replace('        reference = self.sharp_continuation_original_pins\n','').replace('reference[','self.p[')
assert ref==z.read('frozen_packet/sharp_context.py').decode()
def functions(s):
 t=ast.parse(s);d={n.name:n for n in t.body if isinstance(n,ast.FunctionDef)}
 for c in t.body:
  if isinstance(c,ast.ClassDef) and c.name=='Gate':d.update({n.name:n for n in c.body if isinstance(n,ast.FunctionDef)})
 return d
a,b=functions(old_runner),functions((g/'runner.py').read_text())
critical=['utc_now','imports','parse_axioms','__init__','save','source_file','restore_accepted_phase','parse_axioms_text','dedup','artifact_path','run_native','check_prior_restoration_failure','main']
for k in critical:assert ast.dump(a[k])==ast.dump(b[k]),k
loops=lambda f:[ast.dump(n) for n in f.body if isinstance(n,ast.For)]
assert loops(a['verify_candidates'])==loops(b['verify_candidates']) and len(loops(b['verify_candidates']))==1
assert len(pins['prepared_files'])==265
for name,s in pins['prepared_files'].items():assert sha((g/name).read_bytes())==s,name
sources={r['module']:(g/r['source_file']).read_text() for r in pins['modules']+pins['accepted_research_modules']+pins['accepted_phase_modules']+[pins['accepted_sharp_guard_module']]+pins['accepted_fourteenth_prefix_modules']}
external={r['module']:r for r in pins['dependencies']};seen=set();todo=[r['module'] for r in pins['modules']]
while todo:
 name=todo.pop()
 if name in seen:continue
 if name in sources:seen.add(name);todo.extend(re.findall(r'^import\s+(\S+)',sources[name],re.M))
 elif name in external:seen.add(name);todo.extend(external[name]['imports'])
 else:assert name in ['Lean','Std','Init'] or name.startswith(('Lean.','Std.','Init.')),name
assert seen==set(sources)|set(external) and len(seen)==195 and len(seen)-11==184
archive=p/'ci/packet.tar.gz';manifest_raw=(p/'ci/MANIFEST.json').read_bytes();manifest=json.loads(manifest_raw)
assert archive.stat().st_size==970057 and sha(archive.read_bytes())==package['archive_sha256']=='50cec25f83431ae1d93038c014d0a9bac4b3d788ffa433b59d0b4754d5a9f537'
assert sha(manifest_raw)==package['manifest_sha256']=='c0d2d33efcdc2b2ecc8f9b711a6182c2995ae4c1a78111de9d34ab94406cb4e0'
with tarfile.open(archive,'r:gz') as t:
 members=t.getmembers();assert len(members)==len({m.name for m in members})==267
 assert all(m.isfile() and not Path(m.name).is_absolute() and '..' not in Path(m.name).parts for m in members)
 assert {m.name for m in members}=={r['path'] for r in manifest['files']}|{'MANIFEST.json'}
 assert t.extractfile('MANIFEST.json').read()==manifest_raw
 for row in manifest['files']:
  data=t.extractfile(row['path']).read();assert len(data)==row['bytes'] and sha(data)==row['sha256']
  assert data==(g/row['path']).read_bytes()==(p/'ci/materialized_packet'/row['path']).read_bytes()
pre_raw=(p/'ci/archive_preflight/receipt.json').read_bytes();pre=json.loads(pre_raw);run=read(p/'ci/archive_preflight_execution.json')
assert run['exit']==run['actual_native_processes']==0 and sha(pre_raw)=='e3f484c57d63da769d548b4a7e29ec30fe602b5ad95c093e08ca94942ca72147'
assert pre['status']=='SOURCE_PREFLIGHT_ONLY_NO_NATIVE' and pre['native_processes_started']==0 and pre['preparation_hold'] is True
assert pre['exact_transitive_dependency_count']==184 and pre['candidate_module_count']==11 and pre['audited_declaration_count']==48
assert pre['original_sharp_aggregate_failure_preserved'] is True and pre['accepted_from100_native_stages_repeated']==0
assert sha((p/'ci/original_sharp_root_acceptance_review.json').read_bytes())=='0373389e2c3a9d8e1ce2d242614b24f1b3a9556b2a099a2388aa1d3fdc298010'
assert sha((p.parent/'p196_original_membership_repairs_review_v1/root_review.json').read_bytes())=='8314fe4e1be786d395ae18371d3042ea745aafb1426f0f7736ac323a01bcb6f8'
out={'status':'HELD_SELECTIVE11_CONTROL_REVIEW_PASSED_NATIVE_PENDING','modules':11,'unchanged_full_endpoints':48,'accepted_source_metadata_closure':184,'prepared_files':265,'archive_members_compared':267,'pins_sha256':sha((g/'pins.json').read_bytes()),'runner_sha256':sha((g/'runner.py').read_bytes()),'sharp_continuation_sha256':sha((g/'sharp_continuation.py').read_bytes()),'archive_sha256':sha(archive.read_bytes()),'manifest_sha256':sha(manifest_raw),'critical_asts_unchanged':critical,'entire_per_target_native_loop_unchanged':True,'byte_identical_helpers':helpers,'historical_context_only_change':True,'old79_research_tuples_unchanged':True,'accepted_from100_added_without_repeated_native':True,'repairs_root_review_sha256':'8314fe4e1be786d395ae18371d3042ea745aafb1426f0f7736ac323a01bcb6f8','helper_manual_review':'Preserves actual failed aggregate, original3 passing stages/SAME From100 object/full2 audit, and exact failed Time113 log. Only2 reviewed source repairs; Time119 remains predictive/unattempted. All prior contexts and limits retained.','preflight_sha256':sha(pre_raw),'restored_objects_here':0,'native_processes_here':0,'closure_limit':'93 P196 imports use original accepted metadata here; hosted restoration must recheck actual source/object bytes.','P196_verdict':'UNRESOLVED'}
f=p/'ci/root_control_review.json';f.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'status':out['status'],'sha256':sha(f.read_bytes())}))
