"""Prepare genuine originals599-604 and their source-review/failure evidence."""
from pathlib import Path
import hashlib
import json

B = Path('/workspace/library-files/.p196-ffba-runtime39-private')
D = B / 'root61'
target, prior = 604, 598
A = B / f'accepted{target}_original_annex'
H = lambda data: hashlib.sha256(data).hexdigest()
core = json.loads((A / f'core{target}.json').read_text())
rich = json.loads((A / f'accepted{target}.json').read_text())
origins = json.loads((A / f'accepted{target}_origins.json').read_text())
assert len(core['pairs']) == len(rich) == len(origins) == target
assert H((A / 'core604.json').read_bytes()) == '6a3a7b94e83064d516dae4a0c68f1ccbb00102ee099ffd5e42d0de832724b1d9'
rows, index = [], []

def add(path, data):
    if isinstance(data, Path): data = data.read_bytes()
    if isinstance(data, str): data = data.encode()
    assert path not in {r['path'] for r in rows}
    rows.append({'path': path, 'content': data.decode(), 'bytes': len(data), 'sha256': H(data)})

for n in range(prior + 1, target + 1):
    o, r = origins[n - 1], rich[n - 1]
    W, rp = Path(o['root']), Path(o['receipt'])
    receipt = json.loads(rp.read_text())
    assert o['module'] == r['module'] and receipt['passed'] and receipt['source_unchanged']
    assert H(rp.read_bytes()) == o['receipt_sha256']
    assert [(s['name'], s['exit_code']) for s in receipt['steps']] == [('compile', 0), ('official_kernel_replay', 0)]
    assert all(set(x) <= {'propext', 'Classical.choice', 'Quot.sound'} for x in receipt['axioms'].values())
    assert H(Path(o['source']).read_bytes()) == o['source_sha256']
    pre = f'originals/{n}/'
    add(pre + Path(o['source']).name, Path(o['source']))
    for name in ['original_result.json', 'accepted_context.json']: add(pre + name, W / name)
    context = json.loads((W / 'accepted_context.json').read_text())
    assert context['accepted_compilations'] == context['accepted_replays'] == 0
    add(pre + 'receipt.json', rp)
    for step in receipt['steps']:
        log = Path(step['log'])
        assert H(log.read_bytes()) == step['log_sha256']
        add(pre + log.name, log)
    add(pre + 'acceptance_review.json', B / f'accepted{n}_original_annex/review.json')
    index.append({'accepted_number': n, 'pair': core['pairs'][n - 1], 'origin': o,
                  'authority': r['acceptance_authority'], 'receipt_sha256': o['receipt_sha256'],
                  'public_prefix': pre, 'axioms': receipt['axioms']})

add('core604.json', A / 'core604.json')
add('new_originals.json', json.dumps(index, indent=2) + '\n')
pending = json.loads((B / 'root59/pending_manifest.json').read_text())
lanes = {'k6', 'k3', 'k3_refinement', 'phase32_nine_repaired', 'phase32_nine_high_repaired', 'k6_later'}
for row in pending:
    if row['path'].split('/')[0] in lanes and row['path'].endswith('.json'):
        p = B / 'root59/pending' / row['path']
        assert H(p.read_bytes()) == row['sha256']
        add('source_reviews/' + row['path'], p)

for p in sorted((B / 'root60/phase32_high_repair').iterdir()):
    if p.is_file() and p.name != 'publication_rows.json':
        add('phase32_high_repair/' + p.name, p)
for name in ['cap_delta_peer.json']:
    add('phase32_length_repair/' + name, B / 'root60/phase32_length_repair' / name)

for directory in ['review_k5', 'review_k6']:
    for p in sorted((D / directory).iterdir()):
        if p.is_file(): add(directory + '/' + p.name, p)
add('validate_source_reviews.py', D / 'validate_source_reviews.py')
for name in ['archive_receipt.json', 'member_manifest.json', 'member_audit.json', 'library_save_result.json', 'library_custody.json']:
    add('library602_custody/' + name, B / 'checkpoint602_preparation' / name)
add('prior_native593_598_binding.json', B / 'root60/native_593_598_publication_binding.json')
add('prior_peer_repair_binding.json', B / 'root60/peer_and_repair_publication_binding.json')
for name in ['build_reviewed_original.py', 'prepare_reviewed_config.py',
             'k6_5d584_60_config.json', 'k3_719857_60_config.json',
             'k3_refinement_8d075_60_config.json', 'phase32_nine_3a854_60_config.json',
             'phase32_nine_high_d6cd_60_config.json', 'k6_later_e2dd_61_config.json']:
    add('native_build/' + name, B / 'root59' / name)

state = {
    'schema': 'p196-native-checkpoint/v1', 'accepted_count': target,
    'prior_published_count': prior,
    'prior_publication_commit': 'b3a1a799f00e45accf0864f25d2e1722254afbbc',
    'prior_branch_head': '4e90aa2c7bbd9f41775fb59a371a44f098685683',
    'current_core_sha256': H((A / 'core604.json').read_bytes()),
    'p196_status': 'UNRESOLVED', 'library_saved_through': 602,
    'library602': {'library_file_id': 'libfile_1847909973b88191909cc909eed8cdeb',
                   'archive_sha256': '2755509bb9a26ebf747b690484ad9cbc3371935f1faaba74db16250806357fb8'},
    'original544_whole_gate_passed': False,
    'new_originals': [{'number': x['accepted_number'], 'module': x['pair']['module'],
                      'source_sha256': x['pair']['source_sha256'],
                      'object_sha256': x['pair']['object_sha256'],
                      'receipt_sha256': x['receipt_sha256']} for x in index],
    'accepted_dependency_compilations': 0, 'accepted_dependency_replays': 0,
    'scope': '599 retains the actual K6 source and earlier correlated rows.600 retains the actual K3 source.601 reduces its seven later rows to five and supplies four earlier source rows.602 retains the complete phase32 charge and source classification.603 specializes the high phase31/32/33 source to actual prefixes8,15,8 /17,10,17 /12,9,9 while retaining the terminal16 map.604 removes the actual K6 c0/q0/r1 case and proves Q49.head is not4 under the existing branch hypotheses. No whole K3/K5/K6 exclusion, First228 witness or decimal196 resolution is asserted.',
    'preserved_failures': ['080716 singleton-length elaboration failure; only corrected3a854 is accepted602',
                           '866f equality-selection elaboration failure; only correctedd6cd is accepted603'],
    'review_only_candidate': {'module': 'RootEightPhaseFortyThreeFiveZeroHeadFour',
                              'source_sha256': '93f619cf286e6833cf33a36c99f33d0d678da6081d31e897a1e448b81f9e5744',
                              'status': 'PEER_COMPLETE_NATIVE_OUTCOME_SEPARATE'},
    'scope_clarification_596': 'The excluded prefix5,9 belongs to U in Q45=8::U, not to the whole Q45.',
}
add('CURRENT.json', json.dumps(state, indent=2) + '\n')
add('publication_preparation.py', Path(__file__))
add('manifest.json', json.dumps({'files': [{k: v for k, v in r.items() if k != 'content'} for r in rows],
                                'count': len(rows), 'self_not_listed': True}, indent=2) + '\n')
out = D / 'native_599_604_publication_rows.json'
assert not out.exists()
out.write_text(json.dumps(rows) + '\n')
print(json.dumps({'rows_file': str(out), 'files': len(rows), 'bytes': sum(r['bytes'] for r in rows),
                  'core_sha256': state['current_core_sha256']}))
