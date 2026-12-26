"""New data comparisons only. Never imports or executes any subject/validator."""
from pathlib import Path
import ast
import hashlib
import json

ROOT = Path('/workspace/scratch/41adaf5a294f/cache_trace_elaboration_repair1_independent_ops')
INDEX = json.loads((ROOT / 'inputs/input_index.json').read_text())
INPUTS = {r['alias']: r for r in INDEX['rows']}
P = 'author/construction_0001/packet/'
PREFIX = 'reproduction/actual196_native_acceptance_cache_trace_41ada/elaboration_repair1_compile'
EVIDENCE = PREFIX + '_evidence'
COMMIT = '9856103a72eda92b0d71a9c72c93ad390d2cc312'
PARENT = '541787689f498659ccad891c61a189a95e0f5f2e'
SIX = ['compile_source/harness/compile_new_module.py', 'workflow.yml.draft',
       'install_new_source.py', 'restore_inputs.py',
       'require_actual_dependencies.py', 'run_first_compile.py']
records = []

def pin(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def desc(v):
    return {k: v[k] for k in ('bytes', 'sha256', 'git_blob')}

def raw(alias):
    return (ROOT / INPUTS[alias]['retained_path']).read_bytes()

def obj(alias):
    return json.loads(raw(alias))

def check(name, actual, expected, detail=None):
    record = {'id': 'CT1-%05d' % (len(records)+1), 'name': name,
              'status': 'PASS' if actual == expected else 'FAIL',
              'actual': actual, 'expected': expected}
    if detail is not None:
        record['detail'] = detail
    records.append(record)

def tree_sha(entries):
    def key(e):
        return e['path'].encode() + (b'/' if e['type'] == 'tree' else b'')
    body = b''
    for e in sorted(entries, key=key):
        mode = '40000' if e['mode'] == '040000' else e['mode']
        body += mode.encode() + b' ' + e['path'].encode() + b'\0' + bytes.fromhex(e['sha'])
    return hashlib.sha1(b'tree ' + str(len(body)).encode() + b'\0' + body).hexdigest()

def offsets(data, part):
    result = []
    start = 0
    while True:
        at = data.find(part, start)
        if at < 0:
            return result
        result.append(at)
        start = at + len(part)

def replace_at(data, positions, old, new):
    for at in reversed(positions):
        if data[at:at+len(old)] != old:
            raise ValueError('literal offset mismatch at %d' % at)
        data = data[:at] + new + data[at+len(old):]
    return data

def functions(source):
    text = source.decode('utf-8')
    tree = ast.parse(text)
    found = {}
    def walk(nodes, prefix=''):
        for n in nodes:
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                name = prefix + n.name
                if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    found[name] = ast.get_source_segment(text, n).encode('utf-8')
                walk(n.body, name + '.')
    walk(tree.body)
    return found

def run():
    manifest = obj(P + 'source_manifest.json')
    request = obj(P + 'review_request.json')
    peer_request = obj('author/PEER_REQUEST.json')
    old_manifest = obj('accepted_parent/source_manifest.json')
    old_review = obj('accepted_reviews/independent_hosted_review.json')
    old_rows = {r['path']: r for r in old_manifest['files']}
    for path in ['source_manifest.json', 'review_request.json']:
        old_rows[path] = desc(INPUTS['accepted_parent/' + path])
    expected = {r['path']: r for r in manifest['files']}
    expected['source_manifest.json'] = peer_request['pins']['source_manifest']
    expected['review_request.json'] = peer_request['pins']['review_request']
    check('manifest declares 201 nonrecursive source rows', len(manifest['files']), 201)
    check('source package has exactly 203 unique blob paths', len(expected), 203)
    check('accepted parent review has the exact direct donor', old_review['reviewed_commit'], PARENT)
    check('accepted parent manifest adopted by exact prior review', INPUTS['accepted_parent/source_manifest.json']['sha256'], old_review['source_manifest_sha256'])
    check('accepted parent review is the exact requested accepted record', desc(INPUTS['accepted_reviews/independent_hosted_review.json']), desc(request['accepted_recipe']['source_review']))

    local_count = 0
    aliases = []
    for path, row in sorted(expected.items()):
        alias = P + path
        if alias in INPUTS:
            local_count += 1
            check('new local source body identity: ' + path, desc(INPUTS[alias]), desc(row))
        else:
            aliases.append(path)
            check('unfetched exact accepted checkout alias: ' + path, desc(row), desc(old_rows[path]))
    check('current local source body count', local_count, 164)
    check('current unfetched alias count', len(aliases), 39)
    check('unfetched aliases are explicitly declared', sorted(aliases), sorted(manifest['locally_absent_exact_published_paths']))

    provider = {k: json.loads((ROOT / 'provider' / (k + '.json')).read_bytes())
                for k in ['commit', 'root', 'reproduction', 'lane', 'owned', 'evidence', 'checkout']}
    check('actual immutable operations commit', provider['commit']['sha'], COMMIT)
    check('actual immutable source sole parent', [v['sha'] for v in provider['commit']['parents']], ['fcbbb5e3ff3d5d94fd8e0a880ebb896e05914b0a'])
    check('actual immutable source root tree', provider['commit']['tree']['sha'], '9deac812b7528aae2ff8524ccd20df52d44891a1')
    for key in ['root', 'reproduction', 'lane', 'owned', 'evidence', 'checkout']:
        v = provider[key]
        check('provider tree untruncated: ' + key, v['truncated'], False)
        immediate = [e for e in v['tree'] if '/' not in e['path']]
        check('canonical Git tree serialization: ' + key, tree_sha(immediate), v['sha'])
    root_entries = {e['path']: e for e in provider['root']['tree']}
    rep_entries = {e['path']: e for e in provider['reproduction']['tree']}
    lane_entries = {e['path']: e for e in provider['lane']['tree']}
    check('root-to-reproduction link', root_entries['reproduction']['sha'], provider['reproduction']['sha'])
    check('reproduction-to-project link', rep_entries['actual196_native_acceptance_cache_trace_41ada']['sha'], provider['lane']['sha'])
    check('project-to-current source link', lane_entries['elaboration_repair1_compile']['sha'], 'fae952df491f5b8612ba7e990f7b1ddac9732e4f')
    check('project-to-evidence link', lane_entries['elaboration_repair1_compile_evidence']['sha'], 'd204839ce675696b11257a25e6fef788a41c35e5')
    published = {e['path']: e for e in provider['owned']['tree'] if e['type'] == 'blob'}
    check('actual source path set', sorted(published), sorted(expected))
    for path, row in sorted(expected.items()):
        actual = published.get(path)
        check('actual published source identity: ' + path,
              None if actual is None else {'git_blob': actual['sha'], 'bytes': actual['size'], 'mode': actual['mode']},
              {'git_blob': row['git_blob'], 'bytes': row['bytes'], 'mode': '100644'})
    for name, local in [('manifest', 'source_manifest.json'), ('request', 'review_request.json'), ('plan', 'plan.json')]:
        check('fresh provider raw is exact local source: ' + name,
              pin((ROOT / 'provider' / (name + '.json')).read_bytes()), desc(INPUTS[P + local]))
    pub_plan = obj('author/publication_preparation_0002/publication_plan.json')
    evidence_rows = [r for r in pub_plan['paths'] if r['path'].startswith(EVIDENCE + '/')]
    actual_evidence = {r['path']: r for r in provider['evidence']['tree'] if r['type'] == 'blob'}
    check('evidence path count', len(evidence_rows), 13)
    check('evidence path set', sorted(actual_evidence), sorted(r['path'][len(EVIDENCE)+1:] for r in evidence_rows))
    by_original = {r['original_local_path']: r for r in INDEX['rows']}
    for row in evidence_rows:
        rel = row['path'][len(EVIDENCE)+1:]
        local = by_original[row['local_path']]
        current = actual_evidence[rel]
        check('evidence raw identity: ' + rel, desc(local), desc(row))
        check('evidence published path identity: ' + rel,
              [current['sha'], current['size'], current['mode']], [row['git_blob'], row['bytes'], '100644'])
    checkout = obj(P + 'checkout_payload_index.json')
    checkout_rows = {r['path']: r for r in provider['checkout']['tree'] if r['type'] == 'blob'}
    check('checkout tree is the source plan actual tree', provider['checkout']['sha'], checkout['git_tree'])
    check('checkout actual paths equal index', sorted(checkout_rows), sorted(e['sha256'] for e in checkout['entries']))
    for entry in checkout['entries']:
        v = checkout_rows[entry['sha256']]
        check('checkout tree alias: ' + entry['sha256'], [v['sha'], v['size'], v['mode']], [entry['git_blob'], entry['bytes'], '100644'])

    program_index = obj(P + 'derivation.json')
    programs = {v['path']: v for v in program_index['programs']}
    check('eight new direct program derivative descriptors', len(programs), 8)
    check('direct program donor commit', program_index['accepted_operations_donor'], PARENT)
    operation_count = 0
    substitution_count = 0
    unchanged_functions = []
    for path in SIX:
        item = programs[path]
        d = obj(P + item['derivation_path'])
        before = raw(P + d['parent_raw_history_path'])
        after = raw(P + path)
        check('direct parent path/commit: ' + path,
              [d['parent_commit'], d['parent_path'], d['path']],
              [PARENT, 'reproduction/actual196_native_acceptance_cache_trace_41ada/hosted_first_compile/' + path, path])
        check('parent program agrees with accepted manifest: ' + path, desc(d['parent']), desc(old_rows[path]))
        check('retained parent raw source: ' + path, desc(INPUTS[P + d['parent_raw_history_path']]), desc(d['parent']))
        check('current program descriptor: ' + path, desc(INPUTS[P + path]), desc(d['derived']))
        check('program operation/substitution accounting: ' + path,
              [len(d['edits']), sum(e['count'] for e in d['edits'])], [item['operations'], item['substitutions']])
        state = before
        stages = []
        for n, edit in enumerate(d['edits']):
            label = path + '#' + str(n)
            left, right = edit['from'].encode(), edit['to'].encode()
            check('literal edit representation: ' + label,
                  [edit['kind'], edit['offset_unit']], ['literal_replace_at_recorded_offsets', 'UTF8_bytes'])
            check('literal staged before identity: ' + label, pin(state), desc(edit['before']))
            found = offsets(state, left)
            check('literal exact before offsets: ' + label, found, edit['before_offsets'])
            check('literal occurrence count: ' + label, len(found), edit['count'])
            advanced = replace_at(state, edit['before_offsets'], left, right)
            shifted = [at + k * (len(right)-len(left)) for k, at in enumerate(edit['before_offsets'])]
            check('literal exact inverse offsets: ' + label, shifted, edit['after_offsets'])
            check('literal staged after identity: ' + label, pin(advanced), desc(edit['after']))
            reverted = replace_at(advanced, edit['after_offsets'], right, left)
            check('one new literal inverse: ' + label, reverted == state, True)
            stages.append(edit)
            state = advanced
            operation_count += 1
            substitution_count += edit['count']
        check('whole new program forward bytes: ' + path, state == after, True)
        inverse = after
        for edit in reversed(stages):
            inverse = replace_at(inverse, edit['after_offsets'], edit['to'].encode(), edit['from'].encode())
        check('whole new program inverse bytes: ' + path, inverse == before, True)
        if path.endswith('.py'):
            old_functions, new_functions = functions(before), functions(after)
            check('Python function-name set retained: ' + path, sorted(new_functions), sorted(old_functions))
            for name in sorted(old_functions):
                if old_functions[name] == new_functions.get(name):
                    row = {'program': path, 'function': name, **pin(old_functions[name])}
                    unchanged_functions.append(row)
                    check('new derivative unchanged Python span: ' + path + ':' + name,
                          pin(new_functions[name]), pin(old_functions[name]))
    check('main reviewer six-derivative operation count', operation_count, 33)
    check('main reviewer six-derivative substitution count', substitution_count, 52)

    metadata = obj('author/construction_0001/evidence/metadata_derivations.json')
    historical = [(v['path'], v['parent_history_path'], v['parent']) for v in metadata['files'] if v.get('parent') is not None]
    historical.extend((path, obj(P + v['derivation_path'])['parent_raw_history_path'], v['parent']) for path, v in programs.items())
    check('changed or removed parent body history count', len(historical), 42)
    for path, history, expected_pin in historical:
        check('new retained history locator: ' + path, desc(INPUTS[P + history]), desc(expected_pin))
        check('retained history still binds accepted parent body: ' + path, desc(expected_pin), desc(old_rows[path]))
    author = obj('author/author_delta_checks_0001/comparisons.json')
    pub = obj('author/publication_0001/publication_readback.json')
    check('completed author delta result adopted as data',
          [author['comparisons'], author['passed'], author['failed'], len(author['checks']), all(r['pass'] for r in author['checks'])],
          [340, 340, 0, 340, True])
    check('completed author publication result adopted as data',
          [pub['comparisons'], pub['passed'], pub['failed'], len(pub['checks']), all(r['pass'] for r in pub['checks'])],
          [227, 227, 0, 227, True])
    return {'main_programs': SIX, 'new_operations': operation_count,
            'new_substitutions': substitution_count, 'unchanged_python_spans': unchanged_functions,
            'delegated_programs': ['print_retained_diagnostics.py', 'owned_decoder/decode_owned_original.js'],
            'local_source_bodies': local_count, 'unfetched_exact_aliases': aliases}

def main():
    dest = ROOT / 'results/custody_and_six_derivatives_0001.json'
    if dest.exists():
        raise SystemExit('Completed result exists; no replay or overwrite')
    dest.parent.mkdir(parents=True, exist_ok=True)
    observations = {}
    try:
        observations = run()
    except Exception as exc:
        records.append({'id': 'CT1-SELECTOR-EXCEPTION', 'name': 'New comparison selector exception',
                        'status': 'FAIL', 'exception_type': type(exc).__name__, 'message': str(exc)})
    failed = [r for r in records if r['status'] != 'PASS']
    result = {'schema': 'p196-independent-cache-trace-repair1-custody-six-program-delta-v1',
              'reviewed_commit': COMMIT, 'records': records,
              'summary': {'total': len(records), 'passed': len(records)-len(failed), 'failed': len(failed)},
              'observations': observations, 'source_only': True,
              'subject_calls': 0, 'decoder_invocations': 0, 'producer_calls': 0,
              'compiler_calls': 0, 'proof_calls': 0, 'original_calls': 0,
              'old_validator_replays': 0, 'author_validator_replays': 0,
              'ref_mutations': 0, 'activation_calls': 0, 'P196': 'UNRESOLVED'}
    dest.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'result': str(dest), 'pin': pin(dest.read_bytes()),
                      'summary': result['summary'], 'failures': failed,
                      'unchanged_python_spans': len(observations.get('unchanged_python_spans', []))}))

if __name__ == '__main__':
    main()
