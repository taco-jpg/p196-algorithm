"""Publish new original evidence without compiling or replaying accepted work."""
from pathlib import Path
import hashlib, json

B = Path('/workspace/library-files/.p196-ffba-runtime39-private')
D = B / 'root60'
H = lambda data: hashlib.sha256(data).hexdigest()
target, prior = 598, 592
A = B / f'accepted{target}_original_annex'
core = json.loads((A / f'core{target}.json').read_text())
rich = json.loads((A / f'accepted{target}.json').read_text())
origins = json.loads((A / f'accepted{target}_origins.json').read_text())
assert len(core['pairs']) == len(rich) == len(origins) == target
rows, index = [], []

def add(path, data):
    if isinstance(data, Path):
        data = data.read_bytes()
    if isinstance(data, str):
        data = data.encode()
    assert path not in {row['path'] for row in rows}
    rows.append({'path': path, 'content': data.decode(), 'bytes': len(data), 'sha256': H(data)})

for n in range(prior + 1, target + 1):
    o, r = origins[n - 1], rich[n - 1]
    W, rp = Path(o['root']), Path(o['receipt'])
    receipt = json.loads(rp.read_text())
    assert o['module'] == r['module'] and receipt['passed']
    assert H(rp.read_bytes()) == o['receipt_sha256']
    assert [(step['name'], step['exit_code']) for step in receipt['steps']] == [('compile', 0), ('official_kernel_replay', 0)]
    for kind in ['source', 'object']:
        assert H(Path(o[kind]).read_bytes()) == o[kind + '_sha256']
    pre = f'originals/{n}/'
    add(pre + Path(o['source']).name, Path(o['source']))
    for name in ['original_result.json', 'accepted_context.json']:
        add(pre + name, W / name)
    add(pre + 'receipt.json', rp)
    for step in receipt['steps']:
        add(pre + Path(step['log']).name, Path(step['log']))
    add(pre + 'acceptance_review.json', B / f'accepted{n}_original_annex/review.json')
    index.append({'accepted_number': n, 'pair': core['pairs'][n - 1], 'origin': o, 'authority': r['acceptance_authority'], 'receipt_sha256': o['receipt_sha256'], 'public_prefix': pre})

add(f'core{target}.json', A / f'core{target}.json')
add('new_originals.json', json.dumps(index, indent=2) + '\n')
for path in sorted((B / 'root59/review76').iterdir()):
    if path.is_file():
        add('root76_full_peer/' + path.name, path)
lanes = ['k5_prefix', 'k5_zero_base', 'k5_zero_refinement', 'five_nine_repaired', 'k5_exclusion', 'phase48_eleven_nine']
pending = json.loads((B / 'root59/pending_manifest.json').read_text())
for lane in lanes:
    for row in pending:
        if row['path'].startswith(lane + '/') and row['path'].endswith('.json'):
            path = B / 'root59/pending' / row['path']
            assert H(path.read_bytes()) == row['sha256']
            add('source_reviews/' + row['path'], path)
for name in ['archive_receipt.json', 'member_manifest.json', 'member_audit.json', 'library_save_result.json', 'library_custody.json']:
    add('library594_custody/' + name, B / 'checkpoint594_preparation' / name)
for name in ['build_reviewed_original.py', 'prepare_reviewed_config.py', 'k5_prefix_5871_59_config.json', 'k5_zero_a84b_59_config.json', 'k5_zero_refinement_76a4_59_config.json', 'five_nine_1227_59_config.json', 'k5_exclusion_b013_60_config.json', 'phase48_eleven_nine_5b063_60_config.json']:
    add('native_build/' + name, B / 'root59' / name)
state = {
    'schema': 'p196-native-checkpoint/v1', 'accepted_count': target, 'prior_published_count': prior,
    'prior_publication_commit': '1c7efd362678e2d523089688ebc15a4399fe14e9',
    'current_core_sha256': H((A / f'core{target}.json').read_bytes()),
    'p196_status': 'UNRESOLVED', 'library_saved_through': 594,
    'library594': {'library_file_id': 'libfile_53acc4b1772481919bf76a6fe0d3c31b', 'archive_sha256': '52b82b14341e5c1b7c642c611de605860fc984e6ffc49e03468eaf70740fb904'},
    'original544_whole_gate_passed': False,
    'new_originals': [{'number': x['accepted_number'], 'module': x['pair']['module'], 'source_sha256': x['pair']['source_sha256'], 'object_sha256': x['pair']['object_sha256'], 'receipt_sha256': x['receipt_sha256']} for x in index],
    'accepted_dependency_compilations': 0, 'accepted_dependency_replays': 0,
    'scope': '593 fixes the K5/following-one prefix.594/595 retain the complete actual K5/following-zero source and six earlier rows, with phase47 head15 and phase49 head4/5.596 excludes actual phase45 prefix5,9 using the corrected reverse membership arguments.597 excludes the K5/following-one alternative under the original phase12-terminal2/phase33-second9 assumptions.598 excludes literal phase48 prefix11,9 using the complete terminal4 map and the identical phase49 following tail. No whole K5 exclusion, First228 witness or resolution of decimal196 is asserted.',
    'preserved_failure': 'Original8a946 failed at the two reverse-membership simplifications. Its complete source, receipt and diagnostics remain at afa7fd2488e859e8be548a86451e32279c26c04d and Library594. Accepted596 uses the exact reviewed1227 successor. No failure outcome was overwritten.',
    'active_research': {'environment': 'actual K5zero Q49-head4 to W-head0/tail-reverse1-zero', 'tail': 'actual K6 phase46/48 continuation', 'cap': 'actual K3 phase40/42 refinement'},
}
add('CURRENT.json', json.dumps(state, indent=2) + '\n')
add('publication_preparation.py', Path(__file__))
manifest = {'files': [{k: v for k, v in row.items() if k != 'content'} for row in rows], 'count': len(rows), 'self_not_listed': True}
add('manifest.json', json.dumps(manifest, indent=2) + '\n')
out = D / 'native_593_598_publication_rows.json'
assert not out.exists()
out.write_text(json.dumps(rows) + '\n')
print(json.dumps({'rows_file': str(out), 'files': len(rows), 'bytes': sum(row['bytes'] for row in rows), 'core_sha256': state['current_core_sha256']}))
