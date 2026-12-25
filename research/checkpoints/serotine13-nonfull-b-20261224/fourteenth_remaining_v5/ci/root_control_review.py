"""Independent held-v5 archive/controller review; no compiler or query."""
from pathlib import Path
from datetime import datetime,timezone
import ast,hashlib,json,tarfile
p=Path(__file__).resolve().parents[1];g=p/'gate';c=p/'ci'
old=p.parent/'nonfull_b_fourteenth_control_run51696656971/evidence'
sha=lambda b:hashlib.sha256(b).hexdigest()
a=json.loads((g/'pins.json').read_text());b=json.loads((old/'pins.json').read_text())
assert a['preparation_hold'] is True and a['schema']=='p196-r13-fourteenth-remaining-v5'
assert len(a['modules'])==10 and sum(len(x['audited_endpoints']) for x in a['modules'])==21
assert [m['module'] for m in a['modules']]==[m['module'] for m in b['modules'][8:]]
for i,(row,prior) in enumerate(zip(a['modules'],b['modules'][8:])):
    expected=dict(prior)
    if i==0:expected.update(source_sha256='8b5c228a4917fb4f0ba754fe5bfe78a12dcc90230f87cb4d9f202d76e1e8a04d',source_bytes=120934)
    assert row==expected
    for k in ['source','audit']:
        data=(g/row[k+'_file']).read_bytes()
        assert sha(data)==row[k+'_sha256'] and len(data)==row[k+'_bytes']
        if k=='audit' or i>0:assert data==(old/'frozen_packet'/prior[k+'_file']).read_bytes()
for name in ['accepted_objects.py','accepted_phase.py','runtime_reuse.py']:
    assert (g/name).read_bytes()==(old/'frozen_packet'/name).read_bytes()
for key in ['dependencies','accepted_phase_modules','accepted_phase_artifact','accepted_phase_temporal_carrier',
 'accepted_sharp_guard_module','accepted_sharp_guard_artifact','accepted_fourteenth_prefix_modules',
 'accepted_fourteenth_prefix_artifact','runtime','toolchain','resource_limits','allowed_axioms','claims',
 'prior_restoration_failure','object_helper_repair','prior_compile_replay','prior_control_failure']:
    assert a[key]==b[key],key
new=[r for r in a['accepted_research_modules'] if r['artifact_label']=='accepted_fourteenth_completed']
retained=[r for r in a['accepted_research_modules'] if r['artifact_label']!='accepted_fourteenth_completed']
assert retained==b['accepted_research_modules'] and len(retained)==68
assert [r['module'] for r in new]==[r['module'] for r in b['modules'][1:8]]
assert len(a['dependencies'])+len(a['accepted_research_modules'])+len(a['accepted_phase_modules'])+1+len(a['accepted_fourteenth_prefix_modules'])==179
prior=(old/'frozen_packet/accepted_research.py').read_text()
expected=prior.replace("== 68, 'exact68 accepted research objects'","== 75, 'exact75 accepted research objects'").replace("self.report['prior_compilations_reused'] = 68","self.report['prior_compilations_reused'] = 75")
assert (g/'accepted_research.py').read_text()==expected
fns=lambda path:{x.name:x for x in ast.walk(ast.parse(path.read_text())) if isinstance(x,ast.FunctionDef)}
dump=lambda x:ast.dump(x,include_attributes=False)
nf,of=fns(g/'runner.py'),fns(old/'frozen_packet/runner.py')
stable=['utc_now','imports','parse_axioms','save','source_file','restore_accepted_phase','parse_axioms_text','dedup','artifact_path','run_native','check_prior_restoration_failure']
for name in stable:assert dump(nf[name])==dump(of[name]),name
loop=lambda f:[x for x in f.body if isinstance(x,ast.For) and ast.unparse(x.target)=='(index, row)']
assert len(loop(nf['verify_candidates']))==len(loop(of['verify_candidates']))==1
assert dump(loop(nf['verify_candidates'])[0])==dump(loop(of['verify_candidates'])[0])
nh,oh=fns(g/'accepted_fourteenth_prefixes.py'),fns(old/'frozen_packet/accepted_fourteenth_prefixes.py')
assert set(nh)==set(oh)
for name in nh:
    if name!='check_prior_control_failure':assert dump(nh[name])==dump(oh[name]),name
for name in ['memory_continuation.py','accepted_fourteenth_prefixes.py']:
    t=ast.parse((g/name).read_text())
    assert not any(isinstance(x,ast.Call) and isinstance(x.func,ast.Attribute) and x.func.attr=='run_native' for x in ast.walk(t))
man=json.loads((c/'MANIFEST.json').read_text())
archive=c/'packet.tar.gz'
assert sha(archive.read_bytes())=='61302cdb603df916a0621b4cb0bacc186dad8b5c108839000ea38ca423fc1156'
with tarfile.open(archive,'r:gz') as z:
    members=z.getmembers();assert len(members)==len({m.name for m in members})==179
    assert all(m.isfile() for m in members)
    for row in man['files']:
        data=z.extractfile(row['path']).read()
        assert len(data)==row['bytes'] and sha(data)==row['sha256']
        assert data==(g/row['path']).read_bytes()==(c/'materialized_packet'/row['path']).read_bytes()
    for name,h in a['prepared_files'].items():assert sha(z.extractfile(name).read())==h
assert len(a['prepared_files'])==177
pre=json.loads((c/'archive_preflight_execution.json').read_text())
assert pre['exit']==pre['actual_native_processes']==0
for stream in ['stdout','stderr']:assert sha((c/('archive_preflight.'+stream)).read_bytes())==pre[stream+'_sha256']
sel=json.loads((c/'selected_reuse_validation.json').read_text())
assert sel['status']=='SELECTED_SEVEN_GENUINE_INPUT_IDENTITIES_PASSED_NO_NATIVE'
assert sel['actual_generic_restoration_loop_executed'] is False
assert sel['native_processes']==sel['network_requests']==sel['object_files_materialized']==0
assert sha((c/'original_root_native_evidence_review.json').read_bytes())=='3db66396a8a127c87e0099884609aa89482e6089782a0f189adf13ac57ff1998'
out={'status':'HELD_TEN_MODULE_CONTROLLER_AND_ARCHIVE_REVIEW_PASSED','at_utc':datetime.now(timezone.utc).isoformat(),
 'remaining_modules':10,'full_endpoint_types':21,'expected_fresh_native_stages':30,'accepted_prerequisites':179,
 'accepted_previous_stages_repeated':0,'sole_source_repair_sha256':a['modules'][0]['source_sha256'],
 'all_ten_full_audits_unchanged':True,'critical_native_function_asts_unchanged':stable,
 'per_target_native_loop_identical_to_actual_v4':True,'three_prefix_restoration_functions_unchanged':True,
 'new_validation_helpers_have_no_native_calls':True,'archive_members':179,'prepared_files':177,
 'actual_extracted_source_preflight_exit':0,'selected_seven_data_validation':'PASSED',
 'full_generic_restoration_loop_locally_executed':False,'preparation_hold':True,'new_native_processes':0,
 'pins_sha256':sha((g/'pins.json').read_bytes()),'runner_sha256':sha((g/'runner.py').read_bytes()),
 'archive_sha256':sha(archive.read_bytes()),'P196_verdict':'UNRESOLVED'}
dest=c/'root_control_review.json';dest.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':out['status'],'receipt_sha256':sha(dest.read_bytes()),'native':0}))
