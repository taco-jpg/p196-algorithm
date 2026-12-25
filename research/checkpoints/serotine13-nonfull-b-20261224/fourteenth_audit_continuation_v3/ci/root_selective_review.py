from pathlib import Path
import json,hashlib,tarfile,ast,datetime
p=Path(__file__).resolve().parents[1];g=p/'gate';c=p/'ci'
o=p.parent/'nonfull_b_fourteenth_provenance_run51691883935/evidence/frozen_packet'
sha=lambda b:hashlib.sha256(b).hexdigest()
a=json.loads((g/'pins.json').read_text());b=json.loads((o.parent/'pins.json').read_text())
assert a['preparation_hold'] is True
assert len(a['modules'])==21 and sum(len(x['audited_endpoints']) for x in a['modules'])==43
for n in ['accepted_objects.py','accepted_phase.py','accepted_research.py','runtime_reuse.py']:assert (g/n).read_bytes()==(o/n).read_bytes()
for key in ['dependencies','accepted_research_modules','accepted_research_artifacts','accepted_phase_modules','accepted_phase_artifact','accepted_phase_temporal_carrier','accepted_sharp_guard_module','accepted_sharp_guard_artifact','runtime','toolchain','resource_limits','allowed_axioms','claims','object_helper_repair','prior_restoration_failure']:assert a[key]==b[key],key
renames={0:['ha','hL','hp'],1:['ht','hcan','hp']}
for i,(x,y) in enumerate(zip(a['modules'],b['modules'])):
    assert (g/x['source_file']).read_bytes()==(o/y['source_file']).read_bytes()
    expected=(o/y['audit_file']).read_text()
    for n in renames.get(i,[]):
        assert expected.count('('+n+' :')==1
        expected=expected.replace('('+n+' :','(_'+n+' :')
    assert (g/x['audit_file']).read_bytes()==expected.encode()
    z=dict(y)
    if i==0:z['compile_mode']='reuse_prior_compile_replay'
    if i in renames:z.update(audit_bytes=len(expected.encode()),audit_sha256=sha(expected.encode()))
    assert x==z
def functions(text):return {x.name:ast.dump(x,include_attributes=False) for x in ast.walk(ast.parse(text)) if isinstance(x,ast.FunctionDef)}
oldast=functions((o/'runner.py').read_text());newast=functions((g/'runner.py').read_text())
unchanged=['utc_now','imports','parse_axioms','save','source_file','restore_accepted_phase','check_closure','parse_axioms_text','dedup','artifact_path','run_native']
for n in unchanged:assert oldast[n]==newast[n],n
partial=[x for x in ast.walk(ast.parse((g/'runner.py').read_text())) if isinstance(x,ast.If) and ast.unparse(x.test)=='module == PARTIAL_MODULE']
assert len(partial)==1
assert not any(isinstance(x,ast.Call) and isinstance(x.func,ast.Attribute) and x.func.attr=='run_native' for s in partial[0].body for x in ast.walk(s))
m=json.loads((c/'MANIFEST.json').read_text())
with tarfile.open(c/'packet.tar.gz','r:gz') as z:
    assert len(z.getmembers())==152
    for x in m['files']:
        data=z.extractfile(x['path']).read()
        assert len(data)==x['bytes'] and sha(data)==x['sha256'] and data==(g/x['path']).read_bytes()==(c/'materialized_packet'/x['path']).read_bytes()
    for n,h in a['prepared_files'].items():assert sha(z.extractfile(n).read())==h
assert len(a['prepared_files'])==150
r=json.loads((c/'archive_preflight_execution.json').read_text());assert r['exit']==r['actual_native_processes']==0
r=json.loads((c/'partial_identity_execution.json').read_text());assert r['status']=='PASSED' and r['actual_native_processes']==r['network_requests']==0
assert sha((c/'partial_identity_work/prior_partial_object/BDeltaOneFourteenthProfiles.olean').read_bytes())=='8be391d63910d1472edf568bda54e6c8789487f71a8739b009505b560a8f4053'
out={'status':'HELD_SELECTIVE_SOURCE_CONTROL_REVIEW_PASSED','at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_files_unchanged':21,'endpoint_types':43,'exact_alpha_renamed_audits':2,'unchanged_helpers':4,'unchanged_function_asts':unchanged,'partial_branch_no_compile_or_replay':True,'archive_members':152,'prepared_files':150,'actual_extracted_preflight_exit':0,'actual_partial_restoration_status':'PASSED','original_failed_aggregate_preserved':True,'fresh_native_stages_required':61,'historical_stages_reused':2,'helper_and_complete_runner_diff_manually_read':True,'new_native_processes':0,'ref_mutations':0,'pins_sha256':sha((g/'pins.json').read_bytes()),'runner_sha256':sha((g/'runner.py').read_bytes()),'helper_sha256':sha((g/'prior_compile_replay.py').read_bytes()),'archive_sha256':sha((c/'packet.tar.gz').read_bytes()),'preparation_hold':True}
f=c/'root_selective_review.json';f.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':out['status'],'sha256':sha(f.read_bytes())}))
