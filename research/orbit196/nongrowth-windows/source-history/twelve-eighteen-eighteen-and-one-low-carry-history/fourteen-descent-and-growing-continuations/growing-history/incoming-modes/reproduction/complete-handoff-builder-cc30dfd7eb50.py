from pathlib import Path
import base64, gzip, hashlib, json, re

B = Path(__file__).resolve().parent
P = B / 'publication'
P.mkdir(exist_ok=True)

def pin(raw):
    return {'blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
            'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw)}

def write(name, value):
    path = P / name
    raw = (json.dumps(value, indent=2) + '\n').encode()
    if path.exists():
        assert path.read_bytes() == raw
    else:
        path.write_bytes(raw)
    return pin(raw)

source = B / 'sources/P196/Actual196FourteenSourceEighteenOneGrowingModes.lean'
gate = B / 'attempt002/result.json'
r = json.loads(gate.read_text())
assert r['status'] == 'PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT'
assert pin(source.read_bytes()) == r['source']
obj = B / 'attempt002/candidate.olean'
assert pin(obj.read_bytes()) == r['object']
assert len(r['endpoints']) == 18 and r['input_modules'] == 100
assert r['strict_axioms'] == r['imported_axioms']
assert r['inputs_unchanged'] and r['same_object_unchanged']
assert all(s['status'] == 'PASS' for s in r['stages'])

closure_path = B / 'reports/import-closure.json'
closure = json.loads(closure_path.read_text())
assert len(closure['rows']) == 100
for row in closure['rows']:
    assert pin(Path(row['source_path']).read_bytes()) == row['source']
    assert pin(Path(row['object_path']).read_bytes()) == row['object']

encoded_path = P / 'new-object-gzip-base64.txt'
if not encoded_path.exists():
    encoded_path.write_text(base64.b64encode(gzip.compress(obj.read_bytes(), mtime=0)).decode() + '\n')
transport = write('new-object-transport.json', {
    'schema': 'p196.orbit.c1-growing-modes.new-object-transport.v1',
    'raw_object': r['object'], 'transport': pin(encoded_path.read_bytes()),
    'codec': 'gzip+base64+LF', 'encoded_only_new_object': True,
    'historical_member_decodes': 0,
    'source': r['source'], 'native_result': pin(gate.read_bytes())})

text = source.read_text()
starts = list(re.finditer(r'^(?:(private)\s+)?(theorem|def)\s+([A-Za-z0-9_]+)', text, re.M))
decls = []
for i, match in enumerate(starts):
    end = starts[i+1].start() if i+1 < len(starts) else text.index('\n#print axioms', match.start())
    body = text[match.start():end]
    decls.append({'name': match.group(3), 'kind': match.group(2), 'private': bool(match.group(1)),
                  'start': match.start(), 'end': end, 'whole_span': pin(body.encode()), 'text': body})
api = write('current-source-interface.json', {
    'schema': 'p196.orbit.c1-growing-modes.current-source-interface.v1',
    'source': r['source'], 'complete_current_source': text,
    'declarations': decls, 'public_endpoints': r['endpoints'],
    'inherited_full_api_reconstructed': False,
    'parent_complete_api_transport': 'a75cad01bc92aba62b4ebbf5760767b7746def09',
    'parent_complete_intake': 'b1590cf24d523074d97938f7df14073a114d948b'})

scope = write('scope.json', {
    'schema': 'p196.orbit.c1-growing-modes.scope.v1',
    'author': '/root/orbit_route',
    'native_gate': 'CLOSED_STRICT_SAME_OBJECT_REPLAY_IMPORTED_18',
    'independent_source_math_peer': 'PENDING', 'canonical_adoption': 'PENDING',
    'source': r['source'], 'object': r['object'], 'result': pin(gate.read_bytes()),
    'inputs': 100, 'input_project_edges': len(closure['project_edges']),
    'all_input_identities_unchanged': True,
    'same_witness': 'The same final row of SixteenContinuedHistory is refined, with every earlier canonical witness and pointwise map retained.',
    'surviving_families': ['direct G [11,9,3,6+z+9*r]', 'direct G [11,9,9,2+z]',
        'direct G [11,9,4,8+z+9*r]', 'NG [1,0,16,14] then G [10,9,6,8+9*r]',
        'NG [1,0,9,16] then G [10,9,9,6]'],
    'terminal_ports': 'The existential final reverse port remains constrained by the complete terminal carry equation; no extra actual whole-row port equality is claimed.',
    'width': 'The surviving two-one row and original sixteen row both have width at least eight under the stated input history.',
    'all_families_excluded': False, 'earlier_return_proved': False,
    'finite_orbit_occurrence_claimed': False, 'Decimal196Conjecture_proved': False,
    'failed_attempt001_preserved': True,
    'repair': 'Two fixed quotient/modulo normalizations and one existing let-bound carry identity; separate two-endpoint width addition entered attempt002.',
    'global_direction': 'Further local expansion is paused for the accepted first-hit/global-reduction interface audit.',
    'accepted_rebuilds': 0, 'historical_proof_replays': 0, 'historical_raw_decodes': 0})

files = {
    'current_source': source, 'current_source_interface': P/'current-source-interface.json',
    'scope': P/'scope.json', 'complete_input_closure': closure_path,
    'native_driver': B/'run_candidate.py', 'assembly': B/'make_source.py',
    'scalar_generator': B/'generate_scalars.py', 'generated_scalars': B/'scalars.lean.txt',
    'body': B/'module-body.lean.txt', 'extension': B/'module-extension.lean.txt',
    'current_endpoints': B/'reports/current-endpoints.json',
    'observed_correction': B/'reports/attempt002-correction.json',
    'input_preparation_history': B/'reports/input-preparation-correction.json',
    'input_preparation_failed_source': B/'reports/prepare-inputs-attempt001.py',
    'input_preparation_current_source': B/'prepare_inputs.py',
    'new_object_transport_manifest': P/'new-object-transport.json',
    'new_object_encoded': encoded_path}
for attempt in ('attempt001', 'attempt002'):
    for name in ('plan.json', 'result.json', 'strict.json', 'strict.log',
                 'official-replay.json', 'official-replay.log', 'imported-axioms.json',
                 'imported-axioms.log', 'ImportedAudit.lean',
                 'Actual196FourteenSourceEighteenOneGrowingModes.lean'):
        path = B/attempt/name
        if path.exists():
            files[attempt + ':' + name] = path
files['complete_handoff_builder'] = Path(__file__)
rows = [{'role': key, **pin(path.read_bytes()), 'path': str(path)} for key,path in files.items()]
index = write('index.json', {'schema': 'p196.orbit.c1-growing-modes.compact-native-index.v1',
    'scope': scope, 'artifacts': rows, 'raw_object_is_transport_only': True,
    'no_full_inherited_api_claim': True})
intake = write('intake.json', {'schema': 'p196.orbit.c1-growing-modes.compact-native-intake.v1',
    'author': '/root/orbit_route', 'status': 'NATIVE_PASS18_INDEPENDENT_REVIEW_PENDING',
    'complete_index': index, 'source': r['source'], 'object': r['object'],
    'current_source_interface': api, 'complete_input_closure': pin(closure_path.read_bytes()),
    'scope': scope, 'native_result': pin(gate.read_bytes()), 'new_object_transport': transport,
    'public_endpoints': 18, 'input_modules': 100, 'global_nonpalindromicity_claim': False})
queue = rows + [{'role': 'complete_index', **index, 'path': str(P/'index.json')},
                {'role': 'current_intake', **intake, 'path': str(P/'intake.json')}]
(P/'publication-queue.json').write_text(json.dumps(queue,indent=2)+'\n')
print(json.dumps({'intake': intake, 'index': index, 'files': len(queue),
                  'declarations': len(decls), 'public_endpoints': 18}))
