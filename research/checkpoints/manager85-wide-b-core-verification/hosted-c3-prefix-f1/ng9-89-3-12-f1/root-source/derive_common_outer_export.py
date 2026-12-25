#!/usr/bin/env python3
"""Derive remaining3 controls from exact local source inputs; never run native work.

The input map contains absolute paths and full immutable byte pins.  Missing
allocation/review/input bindings reject before any output directory is made.
"""
import argparse
import ast
import copy
import difflib
import hashlib
import json
from pathlib import Path
import re

PRE = Path('/dev/shm/manager231_ng9_inactive_preparation/root/assembly_v2')
PUBLIC_PREFIX = 'research/checkpoints/manager85-wide-b-core-verification/hosted-c3-prefix-f1/ng9-89-3-12-f1/'
TASK = 'p196-c3-nongrowing-bit-classification-native-9-24-r231'
SCOPE_SHA = 'c01c00f6de6b79779422d618e0149e180cd90fb82b0b1462276ae3f728b60d11'
OLD_COMMON_SHA = 'bcf97921b69eef85df8624a32d8357d34240b60cead767a18382ac05d146c9ba'
ENGINE_SHA = '74e1e8bd962819ef1c4dc9e556765dba5c01b45d3e6429c2fb03e50870300bee'
SCOPE = {'original95_selected_count': 77, 'delta6_selected_count': 6,
         'accepted_first_selected_count': 0, 'accepted_ng9_prefix_selected_count': 6,
         'accepted_input_count': 89, 'new_module_count': 3, 'endpoint_count': 12,
         'full_audit_argument_count': 154, 'new_native_stages_max': 9,
         'old_dependency_builds': 0, 'old_dependency_replays': 0}
PRE_PINS = {
    'prefix83_transport_common.py': OLD_COMMON_SHA,
    'prefix83_native_outer.py': '64cce9220cadac77a3436d00c7d5c751b20d85b1a2aae95406b7734009514263',
    'prefix83_terminal_export.py': '147984847b900ce7c9acb1721e12ec3e9f628e576f145d4ddd06a3c7ca8e7022',
    'prefix83_resource_observer.py': '9e01b5ad5f68628268594d86dadc9bcb956a289ee878b87724566543dc189833',
}

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def pin(raw):
    return {'bytes': len(raw), 'sha256': sha(raw),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def canonical(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + '\n').encode()

def once(text, before, after):
    need(text.count(before) == 1, 'Nonunique or absent exact preimage: ' + before[:120])
    return text.replace(before, after, 1)

def assignment(text, name, value):
    lines = text.splitlines(keepends=True)
    indexes = [i for i, line in enumerate(lines) if re.match('^' + re.escape(name) + r'\s*=', line)]
    need(len(indexes) == 1, 'Unique constant required: ' + name)
    lines[indexes[0]] = name + ' = ' + repr(value) + '\n'
    return ''.join(lines)

def exact_input(row, role):
    need(set(row) == {'path', 'bytes', 'sha256', 'git_blob'}, 'Closed input pin: ' + role)
    path = Path(row['path'])
    need(path.is_absolute() and path.resolve() == path and path.is_file(), 'Exact input path: ' + role)
    raw = path.read_bytes()
    need(pin(raw) == {k: row[k] for k in ('bytes', 'sha256', 'git_blob')}, 'Changed input: ' + role)
    return raw

def inverse_delta(before, after):
    a, b = before.splitlines(keepends=True), after.splitlines(keepends=True)
    changes = []
    for tag, i, j, k, l in difflib.SequenceMatcher(a=a, b=b, autojunk=False).get_opcodes():
        if tag != 'equal':
            changes.append({'before_start': i, 'before_end': j, 'after_start': k,
                            'after_end': l, 'before': ''.join(a[i:j]), 'after': ''.join(b[k:l])})
    inverse = b[:]
    for item in reversed(changes):
        inverse[item['after_start']:item['after_end']] = item['before'].splitlines(keepends=True)
    need(''.join(inverse) == before, 'Exact preimage inverse failed')
    return changes

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--inputs', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    source_map = json.loads(args.inputs.read_bytes())
    roles = ('gate', 'authority', 'inactive_manifest', 'core_payload', 'source_review', 'host_helper')
    need(set(source_map) == set(roles), 'Exact six-role source map required')
    inputs = {name: exact_input(source_map[name], name) for name in roles}
    manifest = json.loads(inputs['inactive_manifest'])
    review = json.loads(inputs['source_review'])
    need(manifest['schema'] == 'manager231-ng9-remaining3-disabled-native-3-12-v1'
         and manifest['activation_enabled'] is False, 'Distinct inactive remaining3 manifest')
    for field, expected in [('accepted_input_count', 89), ('new_module_count', 3),
                            ('endpoint_count', 12), ('full_audit_argument_count', 154),
                            ('new_native_stage_count_max', 9)]:
        need(manifest[field] == expected, 'Exact remaining scope: ' + field)
    projection = {k: manifest[k] for k in ('accepted_imports', 'targets', 'same_witness_contract')}
    need(sha(canonical(projection)) == manifest['native_scope_sha256'] == SCOPE_SHA,
         'Exact one-LF canonical scope with public-type metadata correction')
    authority = manifest['execution_authority']
    allocation = authority['native_allocation_event']
    need(type(allocation) is int and allocation > 8492, 'Genuine new source allocation is missing')
    need(authority['native_task_id'] == TASK and authority['native_fence'] == 1
         and authority['native_owner_agent_number'] == authority['executor_agent_number'] == 231,
         'Same genuine task and owner')
    for key in ('current_claim', 'current_scope_event', 'priority_order_event', 'fresh_census',
                'serialized_handoff', 'final_grant'):
        need(authority[key] is None, 'Future live authority must remain null: ' + key)
    need(review['controller_sha256'] == sha(inputs['gate'])
         and review['inactive_manifest_sha256'] == sha(inputs['inactive_manifest'])
         and review['failed_checks'] == 0 and review['blockers'] == []
         and review['native_calls'] == 0 and review['executable_guard_checks_completed'] is False
         and review['status'].startswith('PASS_SOURCE_ONLY'),
         'Actual independent exact core-source review is required')
    engine = next(row for row in manifest['files'] if row['path'] == 'original_gate.py')
    need(engine['bytes'] == 16262 and engine['sha256'] == ENGINE_SHA, 'Original native engine must remain exact')
    original = {}
    for name, expected in PRE_PINS.items():
        raw = (PRE / name).read_bytes()
        need(sha(raw) == expected, 'Original control preimage: ' + name)
        original[name] = raw
    text = original['prefix83_transport_common.py'].decode()
    replacements = {
        'PUBLIC_PREFIX': PUBLIC_PREFIX, 'SOURCE_ALLOCATION_EVENT': allocation,
        'CONFIG_SCHEMA': 'manager231-hosted-c3-ng9-remaining3-89-transport-v1',
        'GATE_SHA': sha(inputs['gate']), 'AUTHORITY_SHA': sha(inputs['authority']),
        'CORE_MANIFEST_SHA': sha(inputs['inactive_manifest']),
        'CORE_MANIFEST_BYTES': len(inputs['inactive_manifest']),
        'CORE_PAYLOAD_SHA': sha(inputs['core_payload']), 'HOST_ADAPTER_SHA': sha(inputs['host_helper']),
        'SCOPE_SHA': SCOPE_SHA, 'TASK_ID': TASK, 'NATIVE_SCOPE': SCOPE,
        'SOURCE_REVIEW_STATUS': review['status'],
    }
    for name, value in replacements.items():
        text = assignment(text, name, value)
    text = once(text, '("original_gate", "intake", "prefix83_intake_adapter", "native_authority_adapter")',
                     '("original_gate", "intake", "prefix83_intake_adapter", "original83_intake_adapter", "prefix89_intake_adapter", "native_authority_adapter")')
    output = {'prefix83_transport_common.py': text.encode()}
    common_sha = sha(output['prefix83_transport_common.py'])
    outer = once(original['prefix83_native_outer.py'].decode(),
                 'COMMON_SHA = "' + OLD_COMMON_SHA + '"', 'COMMON_SHA = "' + common_sha + '"')
    need(outer.replace(common_sha, OLD_COMMON_SHA, 1).encode() == original['prefix83_native_outer.py'],
         'Native outer may change only the exact COMMON pin')
    output['prefix83_native_outer.py'] = outer.encode()
    export = assignment(original['prefix83_terminal_export.py'].decode(), 'MODULES',
                        tuple(row['module'] for row in manifest['targets']))
    export = once(export, 'r"ng9_[A-Za-z0-9][A-Za-z0-9_-]{0,56}"',
                          'r"ng9r3_[A-Za-z0-9][A-Za-z0-9_-]{0,56}"')
    export = once(export, '"Exact frozen nine-module export scope"',
                          '"Exact remaining three-module export scope"')
    names = {row['path'] for row in manifest['files']}
    need({'original83_intake_adapter.py', 'prefix89_intake_adapter.py'} <= names,
         'Exact inherited83 and current89 intake reader paths')
    need(export.count('"prefix83_intake_adapter.py"') == 2, 'Original fixed intake export selections')
    export = export.replace('"prefix83_intake_adapter.py"',
                            '"original83_intake_adapter.py","prefix89_intake_adapter.py"')
    export = once(export, '"host-admission/host-admission.json",',
                         '"host-admission/host-admission.json",\n'
                         '            "original83-host-admission/host-admission.json",\n'
                         '            "ng9-prefix6/BYTE_RESTORATION_RECEIPT.json",')
    output['prefix83_terminal_export.py'] = export.encode()
    output['prefix83_resource_observer.py'] = original['prefix83_resource_observer.py']
    rows = []
    for name, raw in output.items():
        ast.parse(raw.decode(), filename=name)
        rows.append({'path': name, **pin(raw), 'preimage': pin(original[name]),
                     'changes': inverse_delta(original[name].decode(), raw.decode())})
    receipt = {'schema': 'manager231-remaining3-root-common-outer-export-derivation-v1',
               'status': 'SOURCE_ONLY_NOT_ACTIVATED', 'native_calls': 0, 'provider_calls': 0,
               'source_inputs': {k: pin(v) for k, v in inputs.items()},
               'public_prefix': PUBLIC_PREFIX, 'native_scope': SCOPE,
               'native_scope_sha256': SCOPE_SHA, 'source_allocation_event': allocation,
               'outer_common_pin_only': True, 'observer_byte_identical': True,
               'all_exact_inverses_verified': True, 'files': rows}
    need(not args.output.exists(), 'A fresh owned output directory is required')
    args.output.mkdir(parents=True)
    for name, raw in output.items():
        with (args.output / name).open('xb') as stream:
            stream.write(raw)
    (args.output / 'EXACT_ROOT_BASE_DERIVATION.json').write_bytes(canonical(receipt))
    print(json.dumps({'status': receipt['status'], 'files': [{k: r[k] for k in ('path', 'bytes', 'sha256', 'git_blob')} for r in rows]}, sort_keys=True))

if __name__ == '__main__':
    main()
