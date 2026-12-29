"""Materialize a disabled activation template. No controller import, call, or test."""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
data = json.loads((ROOT / 'INPUT.json').read_text())

def pin_bytes(b):
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}

controller = pin_bytes(Path(data['controller_path']).read_bytes())
plan_bytes = Path(data['plan_path']).read_bytes()
plan_identity = pin_bytes(plan_bytes)
assert controller['git_blob'] == data['controller_git_blob']
assert plan_identity['git_blob'] == data['plan_git_blob']
assert plan_bytes.decode() == data['plan_text']
plan = json.loads(plan_bytes)
for ref in data['independent_peer'].values():
    assert pin_bytes(ref['text'].encode())['git_blob'] == ref['git_blob']

template = {
    'schema': 'root365-mlow-continuation-activation-v1',
    'status': 'DISABLED_TEMPLATE_ONLY',
    'template_only': True,
    'plan_git_blob': plan_identity['git_blob'],
    'controller_git_blob': controller['git_blob'],
    'source_git_blob': plan['selected']['source']['git_blob'],
    'audit_git_blob': plan['selected']['audit']['git_blob'],
    'object_git_blob': plan['selected']['object']['git_blob'],
    'historical_result_git_blob': plan['history']['RESULT.json']['git_blob'],
    'holder': 370,
    'native_operator': 370,
    'admission_owner': 365,
    'independent_review': {
        'reviewer': 388,
        'status': 'PASS_FOCUSED_ML04_CORRECTION_ONLY',
        'checks': 69,
        'isolated_mock_paths': 10,
        **{name + '_git_blob': ref['git_blob'] for name, ref in data['independent_peer'].items()},
        'qualification': 'Existing source-control decision only; no new comparison or execution.'
    },
    'allocation': {
        'authority_agent': 365,
        'status': 'UNALLOCATED',
        'receipt': None,
        'additional_active_seconds': 360,
        'checker_seconds': 240,
        'audit_seconds': 120,
        'memory_bytes': 8589934592,
        'cpu_count': 1,
        'qualification': 'Proposed values copied from the reviewed PLAN. Genuine exact manager365 allocation is required.'
    },
    'root_activation': {
        'holder': 370,
        'approved': False,
        'receipt': None
    },
    'claim': data['observed_claim'],
    'claim_metadata_only': True,
    'claim_qualification': data['claim_authority'] + ' Root must bind and revalidate the current genuine same-scope claim before activation.',
    'manager_request_event': data['manager_request_event'],
    'historical_ledger': plan['ledger'],
    'source_compile_allowed': False,
    'provider_compile_or_replay_allowed': False,
    'stop_on_first_failure': True,
    'preparation_execution_counts': {'new_comparisons': 0, 'controller_calls': 0, 'native_calls': 0},
    'completion_instruction': 'Preserve this immutable template. Root370 creates a separate activation file with genuine365 allocation and Root activation receipts, approved fields and current claim. No authority is supplied by this template.'
}

target = ROOT / 'ACTIVATION_TEMPLATE.json'
encoded = (json.dumps(template, indent=2) + '\n').encode()
with target.open('xb') as out:
    out.write(encoded)
receipt = {
    'schema': 'direct386-MLow-R4-template-materialization-v1',
    'status': 'FILE_ONLY_DISABLED_TEMPLATE',
    'input': pin_bytes((ROOT / 'INPUT.json').read_bytes()),
    'builder': pin_bytes(Path(__file__).read_bytes()),
    'template': {'path': str(target), **pin_bytes(encoded)},
    'unchanged_controller': controller,
    'unchanged_plan': plan_identity,
    'allocation_receipt': None,
    'root_activation_receipt': None,
    'native_operator': 370,
    'new_comparisons': 0,
    'controller_or_native_calls': 0,
    'historical_active_seconds': plan['ledger']['oldActiveSeconds'],
    'historical_cleanup_seconds': plan['ledger']['oldCleanupSeconds'],
    'proposed_additional_active_seconds': plan['ledger']['requestedAdditionalActiveSeconds']
}
with (ROOT / 'MATERIALIZATION_RECEIPT.json').open('x') as out:
    out.write(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt))
