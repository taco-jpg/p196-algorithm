import base64
import gzip
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PUB = ROOT / 'publication'
PUB.mkdir(exist_ok=True)


def pin(data):
    return {'blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
            'sha256': hashlib.sha256(data).hexdigest(), 'bytes': len(data)}


def emit(path, obj):
    data = (json.dumps(obj, indent=2, ensure_ascii=False) + '\n').encode()
    if path.exists():
        assert path.read_bytes() == data, str(path)
    else:
        with path.open('xb') as stream:
            stream.write(data)
    return pin(data)


inputs = json.loads((ROOT / 'packet/full-inputs.json').read_text())
result = json.loads((ROOT / 'attempt003/result.json').read_text())
assert result['status'] == 'PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT'
assert len(result['endpoints']) == 2
raw_path = ROOT / 'attempt003/candidate.olean'
raw = raw_path.read_bytes()
assert pin(raw) == result['object'] == {k: inputs['inputs']['raw_new_object'][k] for k in ('blob', 'sha256', 'bytes')}
intent = {'schema': 'p196.orbit.head18.new-object-encoding-intent.v1',
          'module': result['module'], 'raw_object': result['object'],
          'new_object_only': True, 'old_object_decodes': 0,
          'encoding': 'base64(gzip(raw,compresslevel=9,mtime=0))+LF',
          'status': 'ONE_ENCODING_AUTHORIZED_NOT_A_PROOF_REPLAY'}
emit(PUB / 'encoding-intent.json', intent)
transport = PUB / 'new-object.gzip.base64.txt'
receipt_path = PUB / 'encoding-receipt.json'
if receipt_path.exists():
    receipt = json.loads(receipt_path.read_text())
    assert receipt['raw_object'] == result['object']
    assert pin(transport.read_bytes()) == receipt['transport']
else:
    assert not transport.exists(), 'Ambiguous encoding state; do not encode again'
    with transport.open('xb') as stream:
        stream.write(base64.b64encode(gzip.compress(raw, compresslevel=9, mtime=0)) + b'\n')
    receipt = {'schema': 'p196.orbit.head18.new-object-encoding-receipt.v1',
               'raw_object': result['object'], 'transport': pin(transport.read_bytes()),
               'intent': pin((PUB / 'encoding-intent.json').read_bytes()),
               'encoding_calls': 1, 'decoder_calls': 0, 'old_object_reads_for_encoding': 0,
               'status': 'ENCODED_ONCE_SOURCE_NATIVE_OBJECT_UNCHANGED'}
    emit(receipt_path, receipt)
assert pin(raw_path.read_bytes()) == result['object']
manifest = {'schema': 'p196.orbit.head18.new-object-transport.v1', 'module': result['module'],
            'raw_object': result['object'], 'logical_raw_blob_transport_only': True,
            'physical_transport': receipt['transport'], 'encoding': intent['encoding'],
            'source': result['source'], 'native_result': pin((ROOT / 'attempt003/result.json').read_bytes()),
            'encoding_receipt': pin(receipt_path.read_bytes()), 'peer': None, 'canonical_adoption': None}
emit(PUB / 'new-object-transport-manifest.json', manifest)

text_inputs = {}
opaque_input_pins = {}
for role, spec in inputs['inputs'].items():
    expected = {k: spec[k] for k in ('blob', 'sha256', 'bytes')}
    if role == 'raw_new_object' or role.startswith('input_object:'):
        opaque_input_pins[role] = expected
        continue
    data = Path(spec['path']).read_bytes()
    assert pin(data) == expected, role
    text_inputs[role] = {'pin': expected, 'text': data.decode('utf-8')}
emit(PUB / 'complete-text-inputs.json', {
    'schema': 'p196.orbit.head18.complete-frozen-text-inputs.v1',
    'module': result['module'], 'text_inputs': text_inputs,
    'binary_inputs_pinned_not_decoded': opaque_input_pins,
    'complete_author_input_index': pin((ROOT / 'packet/full-inputs.json').read_bytes()),
    'closed_native_stages_repeated': 0})

files = {
    'source': 'sources/P196/Actual196OneGrowthFirstHitEighteen.lean',
    'helpers': 'build_packet.py', 'driver': 'run_candidate.py',
    'native_result': 'attempt003/result.json', 'native_plan': 'attempt003/plan.json',
    'native_closure_original': 'reports/import-closure.json',
    'source_api': 'packet/source-api.json', 'complete_contract': 'packet/mathematical-contract.json',
    'author_audit': 'packet/author-audit.json', 'complete_history': 'packet/complete-history.json',
    'current_import_closure': 'packet/current-import-closure.json',
    'author_input_index': 'packet/full-inputs.json', 'author_reproduction': 'packet/reproduction.json',
    'dedup_qualification': 'reports/current-dedup-qualification.json',
    'import_metadata_correction': 'reports/complete-import-metadata-correction.json',
    'imported_audit_source': 'attempt003/ImportedAudit.lean',
    'encoding_intent': 'publication/encoding-intent.json',
    'encoding_receipt': 'publication/encoding-receipt.json',
    'object_transport': 'publication/new-object.gzip.base64.txt',
    'object_transport_manifest': 'publication/new-object-transport-manifest.json',
    'complete_text_inputs': 'publication/complete-text-inputs.json',
    'publication_preparer': 'prepare_publication.py'}
for stage in ('strict', 'official-replay', 'imported-axioms'):
    for suffix in ('json', 'log'):
        files[stage + '_' + suffix] = 'attempt003/' + stage + '.' + suffix
roles = {role: {'path': str(ROOT / name), **pin((ROOT / name).read_bytes())} for role, name in files.items()}
emit(PUB / 'prepared-physical-roles.json', roles)
print(json.dumps({'physical_roles': len(roles), 'unique_blobs': len({p['blob'] for p in roles.values()}),
                  'text_input_roles': len(text_inputs), 'new_object': result['object'],
                  'native_result': roles['native_result'], 'transport': roles['object_transport']}))
