#!/usr/bin/env python3
"""Data-only independent 2/3/89 scope review. No native/runtime invocation."""
import ast
import hashlib
import json
from pathlib import Path

ROOT = Path('/workspace/scratch/efe76f9f3d86/manager85')
PREP = ROOT / 'c4_two_consumer_continuation_preparation_8b7b05be'
PACKET = PREP / 'packet'
FROZEN = PREP / 'history/before_actual_r88_retry6533_adapter/packet'
BASE = PREP / 'baseline_beb67'
OUT = ROOT / 'c4_two_consumer_control_review'
PIN_GATE = 'dc00f2dda4c6aa8f1b1666ddccbbf24877f1c28e6a83477377848595e9cd1ac0'
PIN_MANIFEST = 'c5102107a7afc995e643b47e34fd3ff4fc321d9ac1cb16f5ce850bb16c09dd2e'
checks = []
inputs = []

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def record(path):
    raw = path.read_bytes()
    inputs.append({'path': str(path), 'bytes': len(raw), 'sha256': digest(raw)})
    return raw

def check(name, condition, evidence=None):
    checks.append({'name': name, 'passed': bool(condition), 'evidence': evidence})

def definitions(source):
    result = {}
    tree = ast.parse(source)
    for node in tree.body:
        if isinstance(node, ast.FunctionDef):
            result[node.name] = node
        elif isinstance(node, ast.ClassDef):
            for member in node.body:
                if isinstance(member, ast.FunctionDef):
                    result[node.name + '.' + member.name] = member
    return result

def normalize(source, changes):
    for old, new in changes:
        if source.count(old) != 1:
            raise ValueError('Nonunique inverse delta: ' + old)
        source = source.replace(old, new, 1)
    return ast.dump(ast.parse(source), include_attributes=False)

def atomic(path, raw):
    temp = path.with_suffix(path.suffix + '.tmp')
    temp.write_bytes(raw)
    temp.replace(path)

def main():
    OUT.mkdir(exist_ok=True)
    new_raw = record(FROZEN / 'gate.py')
    manifest_raw = record(FROZEN / 'input-manifest.json')
    old_raw = record(BASE / 'gate.py')
    old_manifest_raw = record(BASE / 'input-manifest.json')
    check('frozen_controller', digest(new_raw) == PIN_GATE)
    check('frozen_manifest', digest(manifest_raw) == PIN_MANIFEST)
    check('accepted_preceding_controller', digest(old_raw) == '9bd3474a9d4b830da8963e92d148071f4e982e73b3f779006f835a37973d301c')
    check('accepted_preceding_manifest', digest(old_manifest_raw) == 'a31b7fea65d8f2fac003dfdbdde7aa1225318c108b60c076ff1c67914b51b2f9')
    c, old = json.loads(manifest_raw), json.loads(old_manifest_raw)
    members = {r['path']: r for r in c['files']}
    found = {p.relative_to(PACKET).as_posix() for p in PACKET.rglob('*') if p.is_file()}
    check('closed36_declared_inventory', len(members) == len(c['files']) == 35 and set(members) <= found)
    for name, row in members.items():
        path = FROZEN / name if (FROZEN / name).is_file() else PACKET / name
        raw = record(path)
        check('member:' + name, not path.is_symlink() and len(raw) == row['bytes'] and digest(raw) == row['sha256'])
    prior_imports = {r['module']: r for r in old['accepted_imports']}
    new_imports = {r['module']: r for r in c['accepted_imports']}
    value_module = 'P196Research70.BWideCFourResidue'
    check('original88_rows_identical', len(prior_imports) == 88 and all(new_imports.get(k) == v for k, v in prior_imports.items()))
    check('sole_new_input89', len(new_imports) == len(c['accepted_imports']) == 89 and set(new_imports) - set(prior_imports) == {value_module})
    handoff = json.loads((PACKET / 'accepted_value/accepted_input_handoff.json').read_bytes())
    review = json.loads((PACKET / 'accepted_value/independent_terminal_review.json').read_bytes())
    check('authentic_value_handoff', members['accepted_value/accepted_input_handoff.json']['sha256'] == 'a37d3bfd1aae65493b3938b5657109b2f89dfe61f84d8a8c8c45ced62b69b3bc' and new_imports[value_module] == handoff['accepted_input'])
    check('authentic_value_review', members['accepted_value/independent_terminal_review.json']['sha256'] == 'c6b3fe586a3357704ffd986c997113b83ee9083bd31299730dcfba434e7d6a59' and review['failed_checks'] == review['global_failed_checks'] == [] and review['accepted_new_module_count'] == 1 and review['accepted_endpoint_count'] == 3)
    check('authentic_value_pair', new_imports[value_module]['source_sha256'] == '628cab9c18ffb6275ef5e586badf0a1711f060fbf309d164fff9149244cbd495' and new_imports[value_module]['object_sha256'] == 'a1926d8723f814f220d4c2e1d7ad65317800df9178b5bc363bca6f94df81f227' and new_imports[value_module]['accepted_kernel_key_provenance'] is None)
    target_modules = [t['module'] for t in c['targets']]
    check('exact_two_new_targets', target_modules == ['P196Research57.BWideFourZero', 'P196Research70.BWideCFourHistory'] and set(target_modules).isdisjoint(new_imports))
    check('exact_three_endpoints', [len(t['endpoints']) for t in c['targets']] == [2, 1] and (c['new_module_count'], c['endpoint_count'], c['accepted_input_count']) == (2, 3, 89))
    old_targets = {t['module']: t for t in old['targets']}
    for t in c['targets']:
        before = old_targets[t['module']]
        for key in ('endpoints', 'imports', 'expected_public_declarations', 'audit_path', 'audit_bytes', 'audit_sha256'):
            check('preserved_target:' + t['module'] + ':' + key, t[key] == before[key])
    check('history_target_wholly_unchanged', c['targets'][1] == old_targets[target_modules[1]])
    zero_delta = {k for k in set(c['targets'][0]) | set(old_targets[target_modules[0]]) if c['targets'][0].get(k) != old_targets[target_modules[0]].get(k)}
    check('zero_private_repair_identity_only', zero_delta == {'source_bytes', 'source_sha256'} and c['targets'][0]['source_sha256'] == '8b7b05be71bfe5c442d90a4f66dc5191b1329eee46b2622c6880ad5888246847' and c['targets'][0]['source_bytes'] == 5290)
    source_review = json.loads((PACKET / 'evidence/source_review.json').read_bytes())
    check('source_review_consumed_without_reproof', members['evidence/source_review.json']['sha256'] == 'c73346f0fcc16f47ad9feba69bb054d9c21fe35b33653a35e7638a85e38be0a7' and source_review['blockers'] == [] and source_review['compiler_or_kernel_acceptance'] is False)
    known = set(new_imports) | {'Std'}
    check('accepted_import_closure', all(set(r['imports']) <= known for r in new_imports.values()))
    for target in c['targets']:
        check('ordered_target_imports:' + target['module'], set(target['imports']) <= known)
        known.add(target['module'])
    check('no_old_native_work', c['old_dependency_builds'] == c['old_dependency_replays'] == 0)
    for key in ('accepted_input_carrier', 'accepted_physical_input', 'allowed_axioms', 'official_runtime', 'resource_limits', 'runtime_intake_sha256', 'runtime_root', 'runtime_receipt_packet_path', 'native_task_id', 'native_fence', 'native_allocation_event', 'source_credit'):
        check('unchanged_contract:' + key, c[key] == old[key])
    check('inactive_and_unbound', c['activation_enabled'] is False and all(c[k] is None for k in ('native_claim', 'fresh_census', 'final_grant', 'serialized_handoff', 'actual_run', 'branch', 'ref', 'workflow_path')))
    check('no_canonical_or_conjecture_claim', all(c[k] is False for k in ('canonical_gate', 'canonical_activation', 'canonical_ledger_mutations', 'p196_decided')) and c['new_canonical_kernel_key'] is None and c['new_trace_sha256'] is None)
    scope = {'targets': c['targets'], 'accepted_imports': c['accepted_imports']}
    check('exact_native_scope_digest', digest((json.dumps(scope, ensure_ascii=False, sort_keys=True, indent=2) + '\n').encode()) == c['native_scope_sha256'])
    ns, os = new_raw.decode(), old_raw.decode()
    nd, od = definitions(ns), definitions(os)
    check('same_function_inventory', set(nd) == set(od))
    for name in ('accepted_rows', 'scope_digest', 'runtime', 'actual_event'):
        check('unchanged_function_ast:' + name, ast.dump(nd[name]) == ast.dump(od[name]))
    for rel, pin in [('original_gate.py', '74e1e8bd962819ef1c4dc9e556765dba5c01b45d3e6429c2fb03e50870300bee'), ('intake.py', '22d0a5d09af330409a0a5c151e2a32f2105a6a2decf98dbb52e4d76f87e075c9')]:
        check('inherited_control:' + rel, members[rel]['sha256'] == pin)
    inverses = {
      'run': [('accepted_new_module_count=2', 'accepted_new_module_count=3'), ('audited_endpoint_count=3', 'audited_endpoint_count=6'), ('project_dependency_input_count=89', 'project_dependency_input_count=88')],
      'context': [('EXACT_ACCEPTED89_INPUTS_READY', 'EXACT_ACCEPTED88_INPUTS_READY'), ('len(inputs["accepted_imports"]) == 89', 'len(inputs["accepted_imports"]) == 88'), ('"accepted_input_count": 89', '"accepted_input_count": 88')],
      'main': [('("claim","independent_review","fresh_census","serialized_handoff","final_grant")', '("claim","recovered_claim","independent_review","fresh_census","serialized_handoff","final_grant")'), ('EXACT_ACCEPTED89_INPUTS_READY', 'EXACT_ACCEPTED88_INPUTS_READY')],
      'materialize_accepted': [('                elif row[\'module\']==VALUE_MODULE:\n                    raw=read(io.member(args.packet,c[\'accepted_value_input\'][kind+\'_packet_path\']))\n                    origin=\'EXACT_ACCEPTED_VALUE_PACKET\'\n', ''), ('EXACT89_EXISTING_PAIRS_COPIED_WITHOUT_NATIVE_WORK', 'EXACT88_EXISTING_PAIRS_COPIED_WITHOUT_NATIVE_WORK')],
    }
    for name, changes in inverses.items():
        normalized = normalize(ast.get_source_segment(ns, nd[name]), changes)
        check('bounded_inverse_ast:' + name, normalized == ast.dump(ast.parse(ast.get_source_segment(os, od[name]))), {'inverse_replacements': len(changes)})
    queue = json.loads((PACKET / 'evidence/actual_queue6462.json').read_bytes())
    scope_event = json.loads((PACKET / 'evidence/actual_remaining_allocation6466.json').read_bytes())
    check('actual_queue6462', queue['event']['seq'] == 6462 and queue['event']['kind'] == 'message' and queue['event']['sender']['number'] == 85)
    check('actual_scope6466', scope_event['event']['seq'] == 6466 and scope_event['event']['kind'] == 'result' and scope_event['event']['sender']['number'] == 85 and c['current_scope_event'] == 6466)
    check('recovered_two_precedes_c4', c['priority_route']['queue_order'] == ['p196-r88-empty-marker-one-joint-and-actual-native-2-2', c['native_task_id']] and c['priority_route']['priority_native_fence'] == 2 and c['priority_route']['priority_agent_number'] == 85)
    failed = [x for x in checks if not x['passed']]
    result = {'schema': 'manager85-c4-remaining-two-scope-delta-review-v1', 'status': 'SCOPE_CHECKS_PASS_AWAITING_ACTUAL_R88_RECEIPT_ADAPTER' if not failed else 'FAIL_SCOPE_DELTA', 'controller_sha256': PIN_GATE, 'manifest_sha256': PIN_MANIFEST, 'check_count': len(checks), 'checks': checks, 'failed_checks': failed, 'blockers': ['The dc00 handoff predicate checks wrapper fields/events but does not consume the genuine R88 aggregate, nested stage, or outer-terminal receipt. A separate pinned adapter is required before a final control PASS.'], 'input_records': inputs, 'auditor_sha256': digest(Path(__file__).read_bytes()), 'native_invocations': 0, 'runtime_rehashes': 0, 'original87_object_rehashes': 0, 'new_proof_acceptance': False, 'activation_authorized_by_this_review': False}
    raw = (json.dumps(result, ensure_ascii=False, sort_keys=True, indent=2) + '\n').encode()
    path = OUT / 'dc00_scope_delta_review.json'
    atomic(path, raw)
    print(json.dumps({'path': str(path), 'bytes': len(raw), 'sha256': digest(raw), 'status': result['status'], 'check_count': len(checks), 'failed_checks': failed}, ensure_ascii=False))

if __name__ == '__main__':
    main()
