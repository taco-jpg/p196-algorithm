"""Package frozen original evidence. No Lean, checker, search, or provider execution."""
from pathlib import Path
import difflib
import gzip
import hashlib
import json
import re

ROOT = Path('/workspace/scratch/p196-manager599-recovery-20261229')
OUT = Path(__file__).resolve().parent
DEST = 'research/checkpoints/manager599-u18-four-ancestor-cover'
PARENT = '97ef28b1e4a68ba0d6792b1389f2f11c39b2b98b'
STD_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
rows = []

def identity(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}

def original(path, relative=None, binary=False, raw=None):
    path = Path(path)
    data = path.read_bytes()
    relative = relative or str(path.relative_to(ROOT))
    if relative.endswith('.lean'):
        relative += '.in'
    row = {'path': DEST + '/' + relative, 'local_path': str(path), **identity(data)}
    if binary:
        row.update(binary=True, raw=raw)
    rows.append(row)
    return row

def generated(name, body):
    path = OUT / name
    path.parent.mkdir(parents=True, exist_ok=True)
    data = body.encode() if isinstance(body, str) else body
    path.write_bytes(data)
    return original(path, name)

def json_body(value):
    return json.dumps(value, indent=2, ensure_ascii=False) + '\n'

def axiom_reports(text):
    reports = {}
    marker = 'depends on axioms:'
    cursor = 0
    while True:
        pos = text.find(marker, cursor)
        if pos < 0:
            break
        line_start = text.rfind('\n', 0, pos) + 1
        name = text[line_start:pos].strip().strip("'")
        left = text.index('[', pos)
        right = text.index(']', left)
        axioms = [x.strip() for x in text[left+1:right].split(',') if x.strip()]
        if set(axioms) != STD_AXIOMS:
            raise ValueError(('unexpected accepted axiom report', name, axioms))
        reports[name] = axioms
        cursor = right + 1
    return reports

def header(text, name):
    start = text.index('theorem ' + name + ' ')
    end = text.index(':=', start)
    return text[start:end]

SPECS = [
    {'module': 'U18FourAncestorCover607', 'namespace': 'P196.Direct196Nongrowth.U18FourCover607',
     'source_sha256': 'c5d9da51ec2e1e3585fb4466d0066f47db86ff19750ac849bacc81f8227ca0ee',
     'object_sha256': '5043bd0483436237af1a19f433fcfda704fd50e606aec786e619e274bb3ac45e',
     'stages': ['fourcover03_compile', 'fourcover04_replay', 'fourcover05_audit'],
     'public_names': ['predecessor1_unique', 'predecessor2_unique', 'predecessor3_unique',
                      'predecessor4_binary', 'four_ancestor_cover'],
     'literal_inputs': [3, 3, 3, 3, 9],
     'failed_source': 'attempts/fourcover02_failed/U18FourAncestorCover607.lean'},
    {'module': 'U18ActualFourCover599', 'namespace': 'P196.Direct196Nongrowth.U18ActualFourCover599',
     'source_sha256': '8ef17c19bc5d5c4ed79197f2d9f917e3926b71a97752a1302647471f96fc6263',
     'object_sha256': 'f3f29d8b95f6485e23f8df2380e09d6c064c0ac1ec7774f3f789e0bd2009f9f5',
     'stages': ['actualcover02_compile', 'actualcover03_replay', 'actualcover04_audit'],
     'public_names': ['actual_u_age_bound', 'actual_u_four_ancestor_profile'],
     'literal_inputs': [3, 3],
     'failed_source': 'attempts/actualcover01_failed/U18ActualFourCover599.lean'}
]

def main():
    OUT.mkdir(parents=True, exist_ok=True)
    results = []
    for spec in SPECS:
        name = spec['module']
        source = ROOT / (name + '.lean')
        audit = ROOT / (name + 'Audit.lean')
        obj = ROOT / (name + '.olean')
        source_data, audit_data, object_data = source.read_bytes(), audit.read_bytes(), obj.read_bytes()
        si, ai, oi = identity(source_data), identity(audit_data), identity(object_data)
        assert si['sha256'] == spec['source_sha256'], (name, 'source')
        assert oi['sha256'] == spec['object_sha256'], (name, 'object')
        source_row, audit_row = original(source), original(audit)
        compressed = gzip.compress(object_data, compresslevel=9, mtime=0)
        assert gzip.decompress(compressed) == object_data
        gz_path = OUT / 'objects' / (name + '.olean.gz')
        gz_path.parent.mkdir(parents=True, exist_ok=True)
        gz_path.write_bytes(compressed)
        gz_row = original(gz_path, 'objects/' + gz_path.name, True, oi)
        stages = []
        for stage in spec['stages']:
            receipt_path = ROOT / 'logs' / (stage + '.json')
            receipt = json.loads(receipt_path.read_text())
            assert receipt['returncode'] == 0
            assert receipt['source_sha256'] == si['sha256']
            assert receipt['object_sha256'] == oi['sha256']
            evidence = {ext: original(ROOT / 'logs' / (stage + ext))
                        for ext in ['.started.json', '.json', '.log']}
            stages.append({'original_receipt': receipt,
                           'evidence': {ext: {k:v for k,v in row.items() if k != 'local_path'}
                                        for ext,row in evidence.items()}})
        audit_text = (ROOT / 'logs' / (spec['stages'][-1] + '.log')).read_text()
        reports = axiom_reports(audit_text)
        expected_names = {spec['namespace'] + '.' + x for x in spec['public_names']}
        assert set(reports) == expected_names, (name, set(reports), expected_names)
        failed_text = (ROOT / spec['failed_source']).read_text()
        final_text = source_data.decode()
        same_headers = {x: header(failed_text, x) == header(final_text, x) for x in spec['public_names']}
        assert all(same_headers.values())
        patch = ''.join(difflib.unified_diff(failed_text.splitlines(True), final_text.splitlines(True),
                                            fromfile=spec['failed_source'], tofile=source.name))
        generated('repairs/' + name + '.patch.txt', patch)
        results.append({'module': name, 'namespace': spec['namespace'], 'source': si, 'audit': ai,
                        'object': oi, 'object_gzip': identity(compressed),
                        'source_path': source_row['path'], 'audit_path': audit_row['path'],
                        'object_carrier_path': gz_row['path'],
                        'public_names': spec['public_names'], 'literal_inputs': spec['literal_inputs'],
                        'public_headers_byte_equal_to_failed_source': same_headers,
                        'axioms': reports, 'stages': stages})

    for directory in ['fourcover01_interrupted', 'fourcover02_failed', 'actualcover01_failed']:
        for path in sorted((ROOT / 'attempts' / directory).rglob('*')):
            if path.is_file():
                original(path)
    for ext in ['.started.json', '.json', '.log']:
        original(ROOT / 'logs' / ('actualcover01_compile' + ext),
                 'attempts/actualcover01_failed/actualcover01_compile' + ext)

    original_binding_path = ROOT / 'FOUR_COVER_PROVIDER_BINDINGS.json'
    bindings = json.loads(original_binding_path.read_text())
    assert len(bindings['providers']) == 47 and bindings['provider_native_calls'] == 0
    original(original_binding_path, 'provenance/ORIGINAL_FOUR_COVER_PROVIDER_BINDINGS.json')
    target_map = {x['module']: {'source': x['source'], 'object': x['object']} for x in results}
    manifest = {'schema': 'p196-frozen-provider-identity-manifest-v1',
                'old_provider_count': 47, 'old_providers': bindings['providers'],
                'old_bindings_record': identity(original_binding_path.read_bytes()),
                'old_bindings_target_source_note': 'Original binding record names the initial unaccepted cover draft. Provider identities are unchanged; final target identities are explicit below.',
                'final_targets': target_map,
                'direct_imports': {'U18FourAncestorCover607': ['U18WidthProof', 'U18FourInverseLanguage607', 'P196.Agent117P2641.Agent124FastPred'],
                                   'U18ActualFourCover599': ['U18FourAncestorCover607']},
                'same_packet_dependency': 'The actual attachment imports the newly checked cover object; it reuses all47 old providers transitively.',
                'provider_native_calls': 0, 'provider_object_bodies_copied': 0,
                'publisher_provider_hash_replays': 0,
                'identity_evidence': 'Existing author hash-binding record reused directly. This data-only packaging script does not reread or execute old provider objects.'}
    generated('PROVIDER_BINDINGS.json', json_body(manifest))
    unknown = json.loads((ROOT / 'attempts/fourcover01_interrupted/OBSERVATION.json').read_text())
    failed = [json.loads((ROOT / 'logs' / (n + '.json')).read_text())
              for n in ['fourcover02_recovery_compile', 'actualcover01_compile']]
    assert all(x['returncode'] == 1 and x['object_sha256'] is None for x in failed)
    result = {'schema': 'p196-two-module-cover-result-v1',
              'status': 'BOTH_NEW_MODULES_COMPILE_SAME_OBJECT_REPLAY_FULL_AUDIT_PASS',
              'modules': results, 'successful_native_calls': 6, 'failed_native_calls': 2,
              'interrupted_unknown_native_launches': 1, 'interrupted_original': unknown,
              'failed_original_receipts': failed, 'provider_count': 47, 'provider_native_calls': 0,
              'publisher_native_calls': 0, 'public_endpoints': 7,
              'compiler': {'version': '4.19.0', 'sha256': '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'},
              'checker': {'commit': 'e11f65c651edd58d68ba260015d2bfde5102cd7f', 'sha256': '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'},
              'physical_scope': 'Uniform necessary full-Word four-ancestor cover of u18 n, including original Step, all centers, growth decisions and arbitrary binary tail.',
              'actual_scope': 'Only T,n,row T=u18 n are public inputs. Derives T>=41+4*n, exact source width23+2*n, all three unique actual ancestor rows and the whole four-step ancestor form.',
              'not_claimed': ['No b=2 or b=11 elimination', 'No occurrence or total exclusion of u18 n on196', 'No realizability converse for every binary tail', 'No P196 resolution'],
              'historical_source_header': 'Final cover retains original SOURCE DRAFT/native-not-run comment verbatim. This RESULT and original terminal receipts establish the later accepted status.',
              'P196': 'UNRESOLVED'}
    generated('RESULT.json', json_body(result))
    original(ROOT / 'run_stage.py', 'original_run_stage.py')
    original(ROOT / 'PINNED_RUNTIME_RECOVERY_REFERENCE.json')
    original(Path(__file__), 'prepare_fourcover_packet630.py')
    if len({x['path'] for x in rows}) != len(rows):
        raise ValueError('Duplicate destination')
    plan = {'parent': PARENT, 'destination': DEST, 'rows': rows,
            'data_only': True, 'additional_reviews_and_readme_added_by_publisher': True}
    (OUT / 'PUBLICATION_PLAN.json').write_text(json_body(plan))
    print(json_body({'files': len(rows), 'bytes': sum(x['bytes'] for x in rows),
                     'plan': str(OUT / 'PUBLICATION_PLAN.json'),
                     'result': identity((OUT / 'RESULT.json').read_bytes()),
                     'objects': {x['module']: x['object_gzip'] for x in results}}))

if __name__ == '__main__':
    main()
