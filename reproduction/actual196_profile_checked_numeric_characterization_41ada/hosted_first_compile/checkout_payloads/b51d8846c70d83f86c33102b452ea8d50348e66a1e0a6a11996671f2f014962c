"""Independent read-only review of the actual Reverse1/4 execution boundary."""
from pathlib import Path
import ast, hashlib, json

R = Path('/workspace/scratch/41adaf5a294f')
P = R / 'collector_reverse_correspondence'
G = P / 'official_gate'

def sha(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def read(p):
    return json.loads(p.read_bytes())

def main():
    pins = {
        'plan.json': '874131bb1c7a5c714cbd9810fb96f32afa987630a94cc46ae01a2289eab6939d',
        'run_first_replay.py': '07517a53fae8e8e8cc2d69b5c9d7c74f5290d558fac68364d836db30dc0a2807',
        'replay_owned_module.py': '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c',
        'run_first_replay.py.template': 'c0be251a3eec8218c27468df70e71bf77b6d09eecfef6c5fa66bff9a3b838c18',
    }
    for name, h in pins.items():
        assert sha(G / name) == h, name
    deriv = read(G / 'wrapper_derivation.json')
    old = G / 'history/accepted_profile_witness_wrapper.py.txt'
    assert sha(old) == deriv['original_wrapper_sha256'] == 'fbd0c54602a3953cb35ee8b37779661937598e1615da8f466a2801b34ba89869'
    before = old.read_text()
    after = before
    for edit in deriv['edits']:
        i = edit['offset']
        assert after[i:i + len(edit['before'])] == edit['before']
        after = after[:i] + edit['after'] + after[i + len(edit['before']):]
    assert after == (G / 'run_first_replay.py.template').read_text()
    inverse = after
    for edit in reversed(deriv['edits']):
        i = edit['offset']
        assert inverse[i:i + len(edit['after'])] == edit['after']
        inverse = inverse[:i] + edit['before'] + inverse[i + len(edit['after']):]
    assert inverse == before
    target = (G / 'run_first_replay.py').read_text()
    assert after.count('__ACTUAL_PLAN_SHA__') == 1
    assert after.replace('__ACTUAL_PLAN_SHA__', pins['plan.json']) == target
    ast.parse(target)
    plan = read(G / 'plan.json')
    assert plan['module_count'] == len(plan['modules']) == 1
    row = plan['modules'][0]
    assert plan['endpoint_count'] == len(row['endpoints']) == 4
    assert row['name'] == 'ProfileCollectorReverse'
    assert row['module'] == 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCollectorReverse'
    assert row['namespace'] == 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.CollectorReverse'
    assert plan['accepted_import_module_count'] == len(plan['accepted_module_pins']) == 77
    assert len(plan['files']) == 662
    for name, pin in plan['files'].items():
        path = R / name
        assert path.is_file() and path.stat().st_size == pin['bytes'] and sha(path) == pin['sha256'], name
    prior = read(R / 'inactive_tail_concrete_witness/official_gate/invocations/InactiveTailProfileWitness.json')
    assert prior['status'] == 'PASS' and prior['protected_before'] == prior['protected_after']
    inherited = {str(Path(n).relative_to(R)) if Path(n).is_absolute() else n: h for n, h in prior['protected_after'].items()}
    for name, h in inherited.items():
        assert plan['files'][name]['sha256'] == h, name
    expected = dict(plan['accepted_module_pins'])
    expected[row['module']] = {'source': row['source_sha256'], 'object': row['object_sha256']}
    assert len(expected) == 78 and plan['closures'][row['name']] == expected
    inventory = read(P / 'harness/import_inventory.json')
    assert len(inventory['modules']) == 77
    assert {r['module']: {'source': r['source_sha256'], 'object': r['object_sha256']} for r in inventory['modules']} == plan['accepted_module_pins']
    profile = read(R / 'inactive_tail_concrete_witness/verification.json')
    accepted = dict(profile['accepted_module_pins'])
    for r in profile['modules']:
        assert r['module'] not in accepted
        accepted[r['module']] = {'source': r['source_sha256'], 'object': r['object_sha256']}
    assert accepted == plan['accepted_module_pins']
    cr = read(R / row['compile_receipt'])
    assert sha(R / row['compile_receipt']) == row['compile_receipt_sha256'] == 'c19a1c8000ce0080de8d78cc771b62b563b673b96f572417715d31a8cc6a9a0e'
    assert row['compile_receipt'].endswith('attempt_0002/receipt.json')
    assert cr['status'] == 'COMPILER_SUCCESS' and cr['returncode'] == 0
    assert cr['protected_inputs_unchanged'] is True and cr['protected_inputs_before'] == cr['protected_inputs_after']
    assert cr['source_sha256'] == row['source_sha256'] == '1b820d4a810bfbe939b41f72a18b2f6efc5713ce88b243731efc14070a0fd06c'
    assert cr['object_sha256'] == row['object_sha256'] == '053a8804cab5cf9a8d3e3ecc11ead5ebb68b18f62778979a02f77dbc4cff3137'
    assert cr['object_bytes'] == row['object_bytes'] == 136856
    assert sha(R / row['object']) == row['object_sha256'] and not (R / row['object']).is_symlink()
    assert sha(R / row['source']) == sha(R / row['source_snapshot']) == row['source_sha256']
    assert sha(R / row['compile_log']) == cr['compiler_log_sha256'] == row['compile_log_sha256']
    assert cr['harness_sha256'] == row['compile_harness_sha256'] == '40c3ce886873e6c8f20cc7c209d7a1a6becd2e1c4bcb30a5887ebf66e1ab7cb5'
    assert cr['official_replay'] is False and cr['old_import_build'] is False
    assert cr['virtual_memory_limit_bytes'] == 8 * 1024**3 and cr['timeout_seconds'] <= 1200
    endpoints = read(P / 'harness/endpoint_plan.json')['endpoints']
    assert [row['namespace'] + '.' + e for e in row['endpoints']] == endpoints
    assert row['endpoints'] == ['group_reverse_clause_iff', 'route_reverse_clause_iff', 'canonical_reverse_rows', 'concrete_profile_reverse_witness']
    assert plan['per_step_seconds'] == 1200 and plan['address_space_limit_bytes'] == 8 * 1024**3
    assert set(plan['allowed_axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}
    assert plan['source_recompile'] is False and plan['accepted_imports_compiled'] == plan['accepted_imports_replayed'] == 0
    assert plan['full_native_cnf_equivalence_claimed'] is False and plan['concrete_dimacs_map_claimed'] is False
    assert not (G / 'invocations/ProfileCollectorReverse.json').exists()
    assert not list((G / 'transport_kernel_verification/ProfileCollectorReverse').glob('attempt_*'))
    # Read-only source review: never import or invoke the reviewed wrapper/helper.
    report = {
        'schema': 'p196-root-profile-collector-reverse-first-replay-review-v1',
        'status': 'PASS_PROFILE_COLLECTOR_REVERSE_FIRST_REPLAY_SOURCE_REVIEW',
        'plan_sha256': pins['plan.json'], 'wrapper_sha256': pins['run_first_replay.py'],
        'helper_sha256': pins['replay_owned_module.py'], 'template_sha256': pins['run_first_replay.py.template'],
        'actual_source_sha256': row['source_sha256'], 'actual_object_sha256': row['object_sha256'],
        'actual_compile_receipt_sha256': row['compile_receipt_sha256'],
        'exact_template_edits_and_inverse': len(deriv['edits']), 'populated_plan_substitutions': 1,
        'normalized_plan_files_verified': len(plan['files']),
        'prior_profile_protected_entries_preserved': len(prior['protected_after']),
        'original_normalized_paths_preserved': len(inherited),
        'accepted_imports': 77, 'complete_same_object_closure': 78, 'ordered_endpoint_audits': 4,
        'previous_official_attempts': 0, 'helper_unchanged': True,
        'source_recompiles': 0, 'old_proof_replays': 0, 'official_checker_calls': 0,
        'reviewed_stage_limits_unchanged': True, 'allowed_axioms_unchanged': True,
        'interrupted_compile_attempt_0001_reclassified': False,
        'full_numeric_cnf_equivalence_claimed': False, 'P196': 'UNRESOLVED',
    }
    out = G / 'independent_replay_review.json'
    assert not out.exists()
    out.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report))
    print('review_sha256=' + sha(out))

if __name__ == '__main__':
    main()
