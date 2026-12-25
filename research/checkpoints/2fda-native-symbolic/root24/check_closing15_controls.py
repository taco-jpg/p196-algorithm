from pathlib import Path
import ast, base64, hashlib, json, os, shutil, zlib

B=Path('/workspace/scratch/2fda1e9ac317')
D=B/'recovered_after_checkpoint16/orbit_closing15'
C=D/'controls'
O=B/'recovered_after_checkpoint16/orbit_closing14/controls'
R=B/'recovered_after_checkpoint16/root_closing15'
R.mkdir(exist_ok=True)
H=lambda b:hashlib.sha256(b).hexdigest()
packet_bytes=(D/'controls_packet.json').read_bytes()
assert H(packet_bytes)=='f4efb996fa336b0a5dd4bef386103119b23fa1c60f510905096b6214475cb7eb'
packet=json.loads(packet_bytes)
assert len(packet['files'])==249
for name,entry in packet['files'].items():
    assert '..' not in Path(name).parts
    assert entry['encoding']=='zlib-base64'
    data=zlib.decompress(base64.b64decode(entry['body']))
    assert len(data)==entry['bytes'] and H(data)==entry['sha256']
    assert (C/name).read_bytes()==data
    if name.endswith('.py'):ast.parse(data)
plan_bytes=(C/'native_plan.json').read_bytes()
assert H(plan_bytes)=='1357357489d87b6283ad1a527b1e8381db83105a370c51fe14a3ab7a42d5226e'
plan=json.loads(plan_bytes)
old=json.loads((O/'native_plan.json').read_bytes())
assert H((C/'native_gate.py').read_bytes())==plan['controller_sha256']=='5eda135825e12b00b67123e3ea9d2a3aef9603747b45860548cde4d45e924b96'
delta=json.loads((C/'CONTROL_DELTA_CLOSING15.json').read_bytes())
original=(O/'native_gate.py').read_text(); current=original
for change in delta['changes']:
    assert current.count(change['old'])==change['count']
    current=current.replace(change['old'],change['new'])
assert current==(C/'native_gate.py').read_text()
for change in reversed(delta['changes']):
    assert current.count(change['new'])==change['count']
    current=current.replace(change['new'],change['old'])
assert current==original
assert len(delta['changes'])==25 and sum(c['count'] for c in delta['changes'])==26
fields=packet['unchanged_foundation_fields'];assert len(fields)==68
for key in fields:assert plan[key]==old[key],key
assert len(old['modules'])==260 and len(plan['modules'])==261
for module,item in old['modules'].items():assert plan['modules'][module]==item
registry=json.loads((B/'restored_after_native05/root_checkpoint24/ACCEPTED_PAIR_REGISTRY.json').read_bytes())
pairs={(p['module'],p['source_sha256'],p['object_sha256']) for p in registry['pairs']}
assert all((m,p['source_sha256'],p['object_sha256']) in pairs for m,p in plan['modules'].items())
audit=json.loads((D/'STATIC_MATERIALIZATION_AUDIT.json').read_bytes())
assert set(audit['inputs'])==set(plan['modules'])
for module,item in audit['inputs'].items():
    for kind in ('source','object'):
        f=Path(item[kind]['path']); assert f.is_file() and not f.is_symlink()
        assert f.stat().st_mode&0o222==0
        assert H(f.read_bytes())==item[kind]['sha256']==plan['modules'][module][kind+'_sha256']
assert plan['target_order']==old['target_order'][1:]
assert len(plan['target_order'])==7
for module in plan['target_order'][1:]:assert plan['targets'][module]==old['targets'][module]
first=plan['targets'][plan['target_order'][0]]
assert first['source_sha256']=='302b3177ff29ca16a8be1badd81c4b69c0540690db2c2724eb67bf203e543595'
assert (C/first['control_source']).read_bytes()==(B/'restored_after_native05/root_checkpoint24/EightBulkClosingFiveCorridor_explicit_carries.lean').read_bytes()
seen=set(plan['modules'])
for module in plan['target_order']:
    p=plan['targets'][module];assert module not in seen
    assert {x for x in p['imports'] if x.startswith('P196.')}<=seen
    assert {x for x in p['imports'] if not x.startswith('P196.')}<={'Lean.PrivateName'}
    assert H((C/p['control_source']).read_bytes())==p['source_sha256']
    assert not any(x[0]==module for x in pairs)
    seen.add(module)
assert sum(len(p['endpoints']) for p in plan['targets'].values())==21
h18=json.loads((B/'recovered_after_checkpoint16/orbit_hosted18/controls/native_plan.json').read_bytes())
assert not set(plan['target_order'])&set(h18['target_order'])
review_path=B/'cap_analysis/reviews/CLOSING15_CONTROLS_REVIEW.json'
review_bytes=review_path.read_bytes();review=json.loads(review_bytes)
assert H(review_bytes)=='5bc548f1758615044a823f0140133836544d5a6a11aa5dc0966afdf590d3dd35'
assert review['status']=='SOURCE_REVIEW_PASS'
assert review['plan_sha256']==H(plan_bytes) and review['controller_sha256']==plan['controller_sha256']
assert review['counts']['input_pairs']==261 if 'input_pairs' in review['counts'] else True
assert plan['limits']=={'cpu_seconds':1200,'wall_seconds':1210,'address_space_bytes':8589934592,'cpu_count':1,'lean_threads':1}
assert plan['min_free_output_bytes']==67108864
for kind in ('compiler','checker'):assert H(Path(plan[kind+'_path']).read_bytes())==plan[kind+'_sha256']
out=Path(plan['declared_output_path']);assert not out.exists()
assert 0 in os.sched_getaffinity(0) and shutil.disk_usage(out.parent).free>=67108864
summary={'schema':'p196.closing15.root-data-checks.v1','status':'PASS','controls_blob':'623d8c94fb5cacba7dd6e4c1665330027993c078','controls_sha256':H(packet_bytes),'verified_records':249,'controller_exact_delta_groups':25,'controller_exact_replacements':26,'unchanged_foundation_fields':68,'unchanged_prior_input_records':260,'exact_accepted_inputs':261,'readonly_input_files':522,'global_registry_pairs':registry['count'],'new_targets':7,'audited_endpoints_if_completed':21,'remaining6_target_records_identical':True,'sole_source_repair':'FiveCorridor explicit carries302b','hosted18_targets_disjoint':True,'runtime_limits_unchanged':True,'controller_sha256':plan['controller_sha256'],'plan_sha256':H(plan_bytes),'independent_controls_review_blob':'f476e27a7f744edb4be6b4027f5f71eb32608107','independent_controls_review_sha256':H(review_bytes),'actual_gate_invocations':0,'p196_status':'UNRESOLVED'}
(R/'CLOSING15_ROOT_DATA_CHECKS.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
intent={'schema':'p196.closing15.single-activation-intent.v1','user_authorization':'Existing continuous research authorization','source_checkpoint':'62ff7c8357cfc32390dac7e743a35d751884b043','closing14_root_acceptance_blob':'4b642ff9d80433d89c4e4bb0b101b5b7644fed38','packet_blob':summary['controls_blob'],'packet_sha256':summary['controls_sha256'],'controller_path':str(C/'native_gate.py'),'controller_sha256':plan['controller_sha256'],'plan_sha256':H(plan_bytes),'independent_controls_review_blob':summary['independent_controls_review_blob'],'independent_controls_review_sha256':H(review_bytes),'root_data_checks':summary,'accepted_input_pairs':261,'new_targets':7,'printed_endpoints':21,'target_order':plan['target_order'],'output_path':str(out),'max_controller_invocations':1,'relaunch_allowed':False,'accepted_proofs_to_reexecute':0,'query_invocations':0,'required_actual_cpu_affinity':[0],'required_environment':{'PINS_SHA256':H(plan_bytes),'LEAN_NUM_THREADS':'1'},'limits':dict(plan['limits'],free_disk_reserve_bytes=67108864),'free_bytes_before_intent':shutil.disk_usage(out.parent).free,'original_closing14_failed_master_preserved':True,'accepted_six_five_input_only':True}
body=json.dumps(intent,indent=2,sort_keys=True)+'\n'
with (R/'ACTIVATION_INTENT.json').open('x') as f:f.write(body)
raw=body.encode();print(json.dumps({'intent':intent,'body':body,'sha256':H(raw),'git_blob':hashlib.sha1(('blob '+str(len(raw))+'\0').encode()+raw).hexdigest()}))
