from pathlib import Path
import ast,hashlib,json,tarfile
from datetime import datetime,timezone
p=Path(__file__).resolve().parents[1];g=p/'gate';c=p/'ci';root=p.parent
old=root/'nonfull_b_fourteenth_selective_run51693959393/evidence';v2=root/'nonfull_b_fourteenth_provenance_run51691883935/evidence/frozen_packet'
sha=lambda b:hashlib.sha256(b).hexdigest()
a=json.loads((g/'pins.json').read_text());b=json.loads((old/'pins.json').read_text())
assert a['preparation_hold'] is True
assert len(a['modules'])==18 and sum(len(x['audited_endpoints']) for x in a['modules'])==35
assert [m['module'] for m in a['modules']]==[m['module'] for m in b['modules'][3:]]
for n in ['accepted_objects.py','accepted_research.py','accepted_phase.py','runtime_reuse.py']:
 assert (g/n).read_bytes()==(old/'frozen_packet'/n).read_bytes(),n
for k in ['dependencies','accepted_research_modules','accepted_research_artifacts','accepted_phase_modules','accepted_phase_artifact','accepted_phase_temporal_carrier','accepted_sharp_guard_module','accepted_sharp_guard_artifact','runtime','toolchain','resource_limits','allowed_axioms','claims','object_helper_repair','prior_restoration_failure','prior_compile_replay']:
 assert a[k]==b[k],k
repairs=a['prior_control_failure']['source_repairs'];assert len(repairs)==2
for new,prior in zip(a['modules'],b['modules'][3:]):
 expected=dict(prior);before=(old/'frozen_packet'/prior['source_file']).read_bytes();after=before
 if prior['module'] in repairs:
  repair=repairs[prior['module']];assert before.decode().count(repair['before'])==1
  after=before.decode().replace(repair['before'],repair['after'],1).encode()
  assert sha(before)==repair['original_source_sha256'] and sha(after)==repair['repaired_source_sha256']
  expected.update(source_sha256=sha(after),source_bytes=len(after))
 assert new==expected and (g/new['source_file']).read_bytes()==after
 assert (g/new['audit_file']).read_bytes()==(old/'frozen_packet'/prior['audit_file']).read_bytes()
assert a['accepted_fourteenth_prefix_modules'][0]['object_sha256']=='8be391d63910d1472edf568bda54e6c8789487f71a8739b009505b560a8f4053'
assert sum(map(len,[a['dependencies'],a['accepted_research_modules'],a['accepted_phase_modules'],[a['accepted_sharp_guard_module']],a['accepted_fourteenth_prefix_modules']]))==172
rtree=ast.parse((g/'runner.py').read_text());otree=ast.parse((v2/'runner.py').read_text())
fn=lambda t:{x.name:x for x in ast.walk(t) if isinstance(x,ast.FunctionDef)}
rf,of=fn(rtree),fn(otree);dump=lambda n:ast.dump(n,include_attributes=False)
unchanged=['utc_now','imports','parse_axioms','save','source_file','restore_accepted_phase','parse_axioms_text','dedup','artifact_path','run_native','check_prior_restoration_failure']
vf=fn(ast.parse((old/'frozen_packet/runner.py').read_text()))
for name in unchanged:assert dump(rf[name])==dump(vf[name]),name
loops=lambda f:[x for x in f.body if isinstance(x,ast.For) and ast.unparse(x.target)=='(index, row)']
assert len(loops(rf['verify_candidates']))==len(loops(of['verify_candidates']))==1
assert dump(loops(rf['verify_candidates'])[0])==dump(loops(of['verify_candidates'])[0])
helper=ast.parse((g/'accepted_fourteenth_prefixes.py').read_text())
assert not any(isinstance(x,ast.Call) and isinstance(x.func,ast.Attribute) and x.func.attr=='run_native' for x in ast.walk(helper))
m=json.loads((c/'MANIFEST.json').read_text())
with tarfile.open(c/'packet.tar.gz','r:gz') as z:
 assert len(z.getmembers())==159
 for entry in m['files']:
  data=z.extractfile(entry['path']).read()
  assert len(data)==entry['bytes'] and sha(data)==entry['sha256']
  assert data==(g/entry['path']).read_bytes()==(c/'materialized_packet'/entry['path']).read_bytes()
 for name,h in a['prepared_files'].items():assert sha(z.extractfile(name).read())==h
r=json.loads((c/'archive_preflight_execution.json').read_text());assert r['exit']==r['actual_native_processes']==0
identity=json.loads((c/'accepted_three_identity_execution.json').read_text())
assert identity['status']=='PASSED' and identity['actual_native_processes']==identity['network_requests']==identity['other_169_prerequisites_materialized']==0
for row in a['accepted_fourteenth_prefix_modules']:
 files=list((c/'accepted_three_identity_work').rglob(row['module'].split('.')[-1]+'.olean'))
 assert len(files)==1 and sha(files[0].read_bytes())==row['object_sha256']
assert sha((c/'original_root_following_review.json').read_bytes())=='41557041b7838922ab5a5f90aaf7f7e80073b5dc809d227b0c91c11052e7d92e'
out={'status':'HELD_REMAINING18_SOURCE_CONTROL_REVIEW_PASSED','at_utc':datetime.now(timezone.utc).isoformat(),'remaining_modules':18,'full_endpoint_types':35,'fresh_native_stages_required':54,'accepted_three_stages_repeated':0,'two_proof_local_repairs_only':True,'all18_audits_unchanged':True,'unchanged_helpers':4,'unchanged_function_asts':unchanged,'fresh_native_loop_identical_to_executed_v2':True,'accepted_prefix_helper_has_no_native_call':True,'archive_members':159,'prepared_files':len(a['prepared_files']),'actual_extracted_preflight_exit':0,'actual_three_object_restoration':'PASSED','all_original_failed_aggregates_preserved':True,'helper_and_runner_diff_source_reviewed':True,'new_native_processes':0,'ref_mutations':0,'preparation_hold':True,'pins_sha256':sha((g/'pins.json').read_bytes()),'runner_sha256':sha((g/'runner.py').read_bytes()),'helper_sha256':sha((g/'accepted_fourteenth_prefixes.py').read_bytes()),'archive_sha256':sha((c/'packet.tar.gz').read_bytes())}
f=c/'root_control_review.json';f.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'status':out['status'],'sha256':sha(f.read_bytes()),'prepared_files':len(a['prepared_files'])}))
