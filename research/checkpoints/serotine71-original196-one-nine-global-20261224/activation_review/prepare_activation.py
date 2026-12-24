#!/usr/bin/env python3
"""Bind genuine accepted imports; no native process or network call."""
from pathlib import Path
import ast, hashlib, importlib.util, json, shutil, sys
sys.dont_write_bytecode = True
root = Path('/tmp/p196-global71')
old, final, out = [root / n for n in ('global_hosted_v2', 'global207_final', 'global_activation')]
sha = lambda b: hashlib.sha256(b).hexdigest()
def write(name, value):
    (out / name).write_text(json.dumps(value, indent=2) + '\n')
original = json.loads((old / 'accepted_imports.json').read_bytes())
merged = json.loads((final / 'accepted_imports.json').read_bytes())
bindings = json.loads((final / 'dependency_bindings.json').read_bytes())
indexed = {r['module']: r for r in merged['imports']}
assert len(original['imports']) == 203
assert len(merged['imports']) == len(indexed) == 207
assert all(indexed[r['module']] == r for r in original['imports'])
assert merged['enabled'] is True and bindings['enabled'] is True
assert merged['pending_roots'] == merged['pending_producers'] == merged['context_conflicts'] == []
assert bindings['status'] == 'original_acceptances_bound'
assert all(g['status'] == 'accepted' for g in bindings['groups'].values())
for f in final.iterdir():
    if f.is_file(): shutil.copyfile(f, out / f.name)
pins = json.loads((old / 'gate_pins.json').read_bytes())
assert pins['enabled'] is False and len(pins['files']) == 15
pins['enabled'] = True
for n in ('accepted_imports.json', 'dependency_bindings.json'):
    pins['files'][n] = sha((out / n).read_bytes())
pins['closure'].update(sha256=pins['files']['accepted_imports.json'], observed_original_import_records=207, pending_joint_target_count=0)
pins['dependency_bindings']['sha256'] = pins['files']['dependency_bindings.json']
pins['activation_blockers'] = []
pins['resolved_joint_four'] = {
    'source_commit': '02e39756e271ab9d023b471bcee5874deb137596',
    'consumer_intake_commit': '53072fd492355599c85948b0ffb69ca04561625e',
    'run_id': 51680555851, 'job_id': 159754679298, 'artifact_id': 17806856589,
    'result_sha256': 'f1458d79f8b0d02c9d8fde6c593dc70bbd130c1b6be87683f8f5f15b2ef255d0',
    'independent_review_sha256': 'a833a6536ae9941f3772193e8885ce456cdee043fdf16fb9d9a51c0b2c595fa9',
    'scope': 'original_four_modules_sixteen_endpoint_acceptance',
    'producer_recompilation_or_replay_in_this_gate': False}
write('gate_pins.json', pins)
for n, digest in pins['files'].items(): assert sha((out / n).read_bytes()) == digest, n
assert pins['targets'] == json.loads((old / 'gate_pins.json').read_bytes())['targets']
def module(name, filename):
    ast.parse((out / filename).read_text())
    spec = importlib.util.spec_from_file_location(name, out / filename)
    value = importlib.util.module_from_spec(spec); spec.loader.exec_module(value)
    return value
gate = module('r71_final_gate', 'run_gate.py')
targets, bound, frozen = gate.preflight(out.resolve(), pins)
assert len(targets) == 3 and sum(len(t['endpoints']) for t in targets) == 9
restore = module('r71_final_restore', 'restore_imports.py')
packet, loaded_pins, raw, manifest = restore.load_packet(out.resolve(), 'accepted_imports.json', True)
assert len(restore.validate_graph(manifest)) == 207
state = {
    'schema': 'p196-r71-original-global39-activation-preparation-v1',
    'status': 'PREPARED_EXACT_ORIGINAL_GLOBAL_THREE_NINE',
    'previous_disabled_packet_commit': '8e9d006774ea9015cff205df0d38e568c87593a9',
    'actual_dependency_intake_commit': '53072fd492355599c85948b0ffb69ca04561625e',
    'gate_enabled': True, 'accepted_import_count': 207,
    'new_module_count': 3, 'new_endpoint_count': 9, 'original_endpoint_split': [4,1,4],
    'planned_native_scope': {'strict_compiles':3,'same_object_replays':3,'full_type_axiom_audits':3},
    'preparation_native_commands':0,'preparation_network_requests':0,'preparation_API_writes':0,
    'global_acceptance':'PENDING_ACTUAL_EXECUTION_AND_INDEPENDENT_INTAKE',
    'original_source_audit_pairs_unchanged':True,'old203_import_rows_unchanged':True,
    'all_four_missing_imports_bound_to_actual_accepted_objects':True,
    'selected_seven_compatibility_pairs_unchanged':True,
    'active_workflow_sha256':sha((out/'workflow.active.yml').read_bytes()),
    'gate_pins_sha256':sha((out/'gate_pins.json').read_bytes()),
    'frozen_gate_input_count':len(pins['files']),'gate_preflight_passed':True,
    'unchanged_restorer_load_packet_and_validate_graph_passed':True,
    'workflow_branch':'research/serotine71-radix-carry-verify-20261224',
    'canonical_source_or_registry_activation':False,'p196_status':'UNRESOLVED'}
write('PACKET_STATE.active.json',state)
(out/'CONTINUITY.md').write_text('''# Original Global3/9 activation packet

Original three sources, three audits, 和 all nine statements remain unchanged. The same first-hit witness, all nongrowth cases, both global alternatives, canonical widths, 和 Decimal196Conjecture are retained. Global acceptance remains pending actual execution. P196 is unresolved.

All207 imported sources/objects have original provenance. Existing203 rows remain unchanged; only four genuinely accepted Joint rows were added. Source02e397/run51680555851 raw resultf1458d79, reviewa833a653, actual metadata, 和 all nine command/log pairs are preserved at53072fd492355599c85948b0ffb69ca04561625e. Standalone trace/key fields remain null. The selected seven-context receipt9d493f16/reviewb070d1f8 remains preserved at88dce1add3972120b354610036a5ed2a1df62427.

Controller8d438857, restorer0797f1f7, runtime7154b71e, hydrator801f3026, resource limits, 和 original source/audit bytes are unchanged. The single active workflow uses the same finite71 branch. Native scope is exactly three new strict compiles, three SAME-object replays, 和 three original imported type/axiom audits. No old producer is recompiled or replayed; no runtime version probe is added.

PACKET_STATE.active.json records preparation. Files named disabled or PENDING207 retain historical8e9 records. FINAL207_ASSEMBLY_REVIEW.json records the genuine later dependency assembly. FINAL_PACKET_ACTIVATION_REVIEW.json records the independent final binding review. Actual proof acceptance requires original run evidence 和 the frozen sibling actual_verification verifier. Canonical delivery remains separate under the integration owner; no main source, registry, lock, or later fourth/fifth scope changes here.
''')
rows=[]
for f in sorted(out.rglob('*')):
    if not f.is_file() or '__pycache__' in f.parts or f.name=='PACKET_FILEMAP.json': continue
    b=f.read_bytes();rows.append({'path':f.relative_to(out).as_posix(),'bytes':len(b),'sha256':sha(b),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()})
write('PACKET_FILEMAP.json',{'schema':'p196-r71-global39-exact-packet-files-v1','status':'PREPARED_ACTUAL_DEPENDENCIES_NATIVE_PENDING','self_excluded':True,'files':rows})
print(json.dumps({'status':'PASS_FINAL_PREPARATION','packet':str(out),'gate_pins_sha256':state['gate_pins_sha256'],'packet_filemap_sha256':sha((out/'PACKET_FILEMAP.json').read_bytes()),'files_without_map':len(rows),'native_processes':0},indent=2))
