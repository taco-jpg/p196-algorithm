#!/usr/bin/env python3
"""Recover exact durable 836 inputs and assemble new, explicitly versioned metadata.

This builder does not execute the gate, import Lean, or recreate lost bodies under
their former hashes. It reads only the two immutable recovered source archives
and the original published 734 controls.
"""
from pathlib import Path
import hashlib
import json
import shutil

ROOT = Path(__file__).resolve().parents[1]
HERE = Path(__file__).resolve().parent
CONTROL = HERE / 'controls'
BASE = ROOT / 'recovery/original734'
PREP = ROOT / 'recovered_preparation'
ORIGINAL = ROOT / 'original/next_interval_20104_20167'
BRANCH = 'research/serotine21-native22-20104-20167-836-20261224'
PREFIX = 'research/checkpoints/serotine21-native22-20104-20167-hosted-20261224'
NAMESPACE = 'P196.FoldedDFAMonitor.Native22Refutation.'
ORDER = [NAMESPACE + 'SavedRup20104_20167' + s for s in ['Local', 'GlobalBindings', 'Global']]

def digest(data):
    return hashlib.sha256(data).hexdigest()

def record(path):
    data = path.read_bytes()
    return {'bytes': len(data), 'sha256': digest(data),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}

def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + '\n')

def copy(source, relative):
    dest = CONTROL / relative
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, dest)

CONTROL.mkdir(parents=True, exist_ok=True)
old = json.loads((ROOT / 'recovery/original_controls_manifest.json').read_text())
assert record(ROOT / 'recovery/original_controls_manifest.json')['sha256'] == 'aa7393b654102a346ba5d889aa9e4109902e0a95cedf416430165d2a50475791'
baseline = json.loads((BASE / 'plan.json').read_text())
restoration = json.loads((PREP / 'intake/restoration/restoration_plan.json').read_text())
audit = json.loads((PREP / 'audits_preparation/manifest.json').read_text())
global_generation = json.loads((ORIGINAL / 'global_binding/generation.json').read_text())
sources = {
    ORDER[0]: ORIGINAL / 'sources/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20104_20167Local.lean.txt',
    ORDER[1]: ORIGINAL / 'global_binding/lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20104_20167GlobalBindings.lean.txt',
    ORDER[2]: ORIGINAL / 'global_binding/lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20104_20167Global.lean.txt',
}
for module in ORDER:
    short = module.rsplit('.', 1)[-1]
    copy(sources[module], 'sources/' + short + '.lean.txt')
    copy(PREP / 'audits_preparation' / (short + '.audit.lean.txt'), 'audits/' + short + '.lean.txt')
copy(PREP / 'audits_preparation/manifest.json', 'audit_inventory.json')
copy(PREP / 'audits_preparation/ordered_endpoints.json', 'endpoint_names.json')
copy(PREP / 'audits_preparation/original_declarations.json', 'original_declarations.json')
copy(PREP / 'intake/restoration/restoration_plan.json', 'restoration_plan.json')
copy(PREP / 'intake/restoration/restore_eight.py', 'restore_eight.py')
copy(BASE / 'restore_runtime_materialize.py', 'restore_runtime_materialize.py')
accepted = dict(baseline['input']['accepted_imports'])
assert len(accepted) == 99
assert {r['module']: {'source_sha256': r['source']['sha256'], 'object_sha256': r['object']['sha256']}
        for r in restoration['baseline']['source_object_pairs']} == accepted
for row in restoration['additional_accepted_pairs']:
    assert row['module'] not in accepted
    accepted[row['module']] = {'source_sha256': row['source']['sha256'], 'object_sha256': row['object']['sha256']}
assert len(accepted) == 107 and not set(ORDER) & accepted.keys()
save(CONTROL / 'accepted_imports107.json', accepted)
local_closure = sorted([r['module'] for r in restoration['additional_accepted_pairs']] + [NAMESPACE + 'RupComposition'])
binding_closure = sorted(global_generation['inherited_accepted_imports'])
global_closure = sorted(set(local_closure) | set(binding_closure))
assert len(local_closure) == 9 and len(binding_closure) == 31 and len(global_closure) == 39
assert all(module in accepted for module in global_closure)
targets = []
for module, count, inherited, prerequisites in zip(ORDER, [256, 515, 65],
        [local_closure, binding_closure, global_closure], [[], [], ORDER[:2]]):
    short = module.rsplit('.', 1)[-1]
    source_path = 'sources/' + short + '.lean.txt'
    audit_path = 'audits/' + short + '.lean.txt'
    s, a = record(CONTROL / source_path), record(CONTROL / audit_path)
    assert s == old['files'][source_path] and a == old['files'][audit_path]
    targets.append({'module': module, 'source_path': source_path, 'source_sha256': s['sha256'],
                    'source_bytes': s['bytes'], 'audit_path': audit_path, 'audit_sha256': a['sha256'],
                    'audit_bytes': a['bytes'], 'endpoint_count': count,
                    'accepted_imports': inherited, 'accepted_import_count': len(inherited),
                    'new_prerequisites': prerequisites,
                    'complete_closure_count': len(inherited) + len(prerequisites),
                    'status': 'SOURCE_ONLY_UNCOMPILED_NO_TARGET_OBJECT'})
plan = {
    'schema': 'p196-r21-fixed-existing836-hosted-recovery-v2',
    'status': 'PREPARATION_ONLY_UNLAUNCHED_NO_NEW_ACCEPTANCE',
    'recovery': {
        'old_control_manifest_sha256': 'aa7393b654102a346ba5d889aa9e4109902e0a95cedf416430165d2a50475791',
        'lost_generated_control_bodies': True,
        'new_control_revision': True,
        'old_verification_report_not_recreated': True,
        'fresh_static_review_required': True,
        'baseline_734_commit': '4b0d88bf7a5f57563233c53427da2748ae4d2b7a',
        'durable_836_preparation_commit': '60274c91cd80979837bbf213e45ce6839bcfc0ef',
    },
    'branch': BRANCH, 'target_order': ORDER, 'targets': targets, 'endpoint_count': 836,
    'scope': 'Only the three original 20104..20167 modules; learned ordinals 641 <= j.val < 705. No other proof targets.',
    'ownership': {'researcher': 21, 'preparation_only': True, 'activation': 'PARENT_ONLY_AFTER_REVIEW'},
    'original_source_checkpoint': old['source_checkpoint'],
    'input': baseline['input'], 'original_packet_target': baseline['target'],
    'additional_inputs': {
        'plan_file': 'restoration_plan.json',
        'plan_sha256': '67d3aaf48213b7802224e2b3cdc002707bf450e846adde781136d5423b79cc46',
        'helper_file': 'restore_eight.py',
        'helper_sha256': '05c1bb7b594fea65e35f03246c7bb1d19a9ea57bad9a0808ef2c3d354c4006ac',
        'carriers': restoration['carriers'], 'pair_count': 8, 'namespace_count': 107,
    },
    'protected_import_map': dict(path='accepted_imports107.json', **record(CONTROL / 'accepted_imports107.json')),
    'endpoint_names_sha256': record(CONTROL / 'endpoint_names.json')['sha256'],
    'full_declarations_sha256': record(CONTROL / 'original_declarations.json')['sha256'],
    'aggregate': audit['aggregate'],
    'runtime': baseline['runtime'], 'limits': baseline['limits'],
    'stages_per_target': ['strict_compile', 'official_same_object_replay', 'imported_ordered_type_and_axiom_audit'],
    'accepted_imports_rebuilt': 0, 'accepted_imports_replayed': 0, 'new_target_objects_included': False,
    'pending734_dependency': False,
}
save(CONTROL / 'plan.json', plan)
exact = []
for name, expected in old['files'].items():
    path = CONTROL / name
    if path.is_file() and record(path) == expected:
        exact.append(name)
save(HERE / 'EXACT_RECOVERY.json', {
    'schema': 'p196-existing836-post-reset-exact-recovery-v1',
    'original_manifest_sha256': record(ROOT / 'recovery/original_controls_manifest.json')['sha256'],
    'exact_files': exact,
    'original_file_bodies_not_available_or_not_recreated': [n for n in old['files'] if n not in exact],
    'new_plan_sha256': record(CONTROL / 'plan.json')['sha256'],
    'native_invocations': 0, 'target_source_changes': 0, 'audit_body_changes': 0,
})
print(json.dumps({'control_root': str(CONTROL), 'exact_old_files': len(exact),
                  'map': record(CONTROL / 'accepted_imports107.json'),
                  'new_plan': record(CONTROL / 'plan.json')}))
