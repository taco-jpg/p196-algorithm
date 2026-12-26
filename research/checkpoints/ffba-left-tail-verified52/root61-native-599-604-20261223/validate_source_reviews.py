"""Data-only source/API binding for the two completed independent reviews."""
from pathlib import Path
import hashlib
import json
import re

B = Path('/workspace/library-files/.p196-ffba-runtime39-private')
D = B / 'root61'
A = B / 'accepted602_original_annex'
H = lambda x: hashlib.sha256(x).hexdigest()
assert H((A / 'core602.json').read_bytes()) == 'd5a9c071177a46ea7a1e588a397513a6dcd85229f05c7ad15d52be41e70479a6'
core = json.loads((A / 'core602.json').read_text())
origins = json.loads((A / 'accepted602_origins.json').read_text())
assert len(core['pairs']) == len(origins) == 602

CONFIGS = [
    ('review_k5', '93f619cf286e6833cf33a36c99f33d0d678da6081d31e897a1e448b81f9e5744',
     '77f8c2cf46a54c432e4a514a589ab1736794b3210c3f4a6cf14b6eaddf7132b2',
     '4ae41880eb4b6bea8c4ab1e16a8e57b0f1c6c686278d30e51c97ee1873f43945', 16, 33, 8),
    ('review_k6', 'e2dd99aed1d1d6e69e4cd8cb610fddadae1b795dff7c9b92c11c5f4c664fd5be',
     '280d2472d2c60ddac2cfcbb7150df9a2b3d99e62a00477bed19952359df98ffd',
     '23795cfa1eae8a8ea02a3b573cd32afcd6063e0f32d732e4c454c233ccb47e3d', 20, 37, 14),
]
for directory, source_sha, api_sha, binding_sha, supplier_count, api_count, body_count in CONFIGS:
    d = D / directory
    source = (d / 'source.lean').read_text()
    apis = json.loads((d / 'api_contracts.json').read_text())
    binding = json.loads((d / 'author_binding.json').read_text())
    checks, suppliers, texts = [], [], {}

    def check(name, condition):
        checks.append({'name': name, 'passed': bool(condition)})
        assert condition, name

    check('entire candidate source pin', H(source.encode()) == source_sha)
    check('entire API packet pin', H((d / 'api_contracts.json').read_bytes()) == api_sha)
    check('entire author publication binding pin', H((d / 'author_binding.json').read_bytes()) == binding_sha)
    check('author candidate agrees', binding['source']['sha256'] == source_sha)
    for row in binding['files']:
        relative = row.get('relative', row['path'])
        if not relative.startswith('support/'):
            continue
        matches = [(i, pair, origin) for i, (pair, origin) in enumerate(zip(core['pairs'], origins), 1)
                   if pair['source_sha256'] == row['sha256'] and pair['module'] == origin['module']]
        check('unique accepted source: ' + relative, len(matches) == 1)
        number, pair, origin = matches[0]
        data = Path(origin['source']).read_bytes()
        check('full accepted bytes: ' + pair['module'], H(data) == row['sha256'] and len(data) == row['bytes'])
        path = d / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        if path.exists():
            assert path.read_bytes() == data
        else:
            path.write_bytes(data)
        texts[pair['module']] = data.decode()
        suppliers.append({'accepted_number': number, 'module': pair['module'],
                          'source_sha256': row['sha256'], 'object_sha256': pair['object_sha256'],
                          'source_git_blob': row['git_blob'], 'local_source': origin['source'],
                          'review_snapshot': relative, 'bytes': len(data)})
    check('complete supplier count', len(suppliers) == supplier_count)
    check('complete API count', len(apis) == api_count)
    for api in apis:
        text = texts.get(api['module'])
        check('complete API: ' + api['module'] + '.' + api['name'],
              text is not None and api['text'] in text and H(text.encode()) == api['source_sha256'])
        check('complete API text hash: ' + api['name'], H(api['text'].encode()) == api['sha256'])
    headers = []
    for match in re.finditer(r'^(?:private )?theorem ([A-Za-z0-9_]+)', source, re.M):
        end = source.index(':= by', match.end())
        headers.append({'name': match.group(1), 'header': source[match.start():end + 2]})
    check('new theorem body count', len(headers) == body_count)
    audits = re.findall(r'^#print axioms (\S+)', source, re.M)
    check('four public endpoint audits', len(audits) == len(set(audits)) == 4)
    check('no proof escape token', re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', source) is None)
    check('fixed proof options', all(s in source for s in [
        'set_option autoImplicit false', 'set_option Elab.async false',
        'set_option maxHeartbeats 4000000']))
    if directory == 'review_k6':
        raw = (d / 'cap_raw_prefix.lean.txt').read_bytes()
        check('complete original raw prefix hash', H(raw) == 'e088e3836f1dd55f78746a39c5c7895cd3270888dc1b55e214206f473f96baab')
        check('literal original raw prefix', len(raw) == 11234 and source.encode().startswith(raw))
        check('six independently reviewed raw bodies', len(re.findall(rb'^(?:private )?theorem ', raw, re.M)) == 6)
        peer = json.loads((d / 'cap_additions_peer.json').read_text())
        check('independent additions report exact', H((d / 'cap_additions_peer.json').read_bytes()) == '2a2591962a9d7f20b67b8c8b94b62f14a09c95ebb1a3eefe438bacd8aab09b95')
        check('peer reviewed exact whole source', peer['subject']['sha256'] == source_sha)
        check('independent additions count', peer['independence']['independently_reviewed_tail_additions']['theorem_bodies'] == 8)
        check('raw authorship explicitly separate', peer['independence']['cap_authored_reused_prefix']['sha256'] == H(raw))
    result = {'status': 'PASS', 'checks': len(checks), 'all_passed': all(x['passed'] for x in checks),
              'accepted_context': 602, 'source_sha256': source_sha,
              'supplier_sources': len(suppliers), 'full_api_contracts': len(apis),
              'theorem_bodies': len(headers), 'audits': audits, 'checks_detail': checks,
              'compiler_calls': 0, 'checker_calls': 0, 'object_reads': 0,
              'accepted_replays': 0, 'scalar_enumeration_calls': 0}
    for filename, obj in [('validation.json', result), ('supplier_bindings.json', suppliers),
                          ('complete_headers.json', headers)]:
        (d / filename).write_text(json.dumps(obj, indent=2) + '\n')
    print(json.dumps({k: v for k, v in result.items() if k != 'checks_detail'}))
