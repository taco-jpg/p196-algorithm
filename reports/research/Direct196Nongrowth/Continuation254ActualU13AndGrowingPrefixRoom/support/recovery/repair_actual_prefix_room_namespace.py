from pathlib import Path
import hashlib, json

root = Path('/workspace/scratch/ab208c869d0b')
old = root / 'research_cache/growing_seventeen_zero_prefix_room_native_input/actual'
new = root / 'research_cache/growing_seventeen_zero_prefix_room_native_input/actual_namespace_r1'
assert not new.exists()
new.mkdir(parents=True)

def pin(data):
    b = data.encode() if isinstance(data, str) else data
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

anchor = 'open DecimalPrefixObstruction SevenColumnProjection\n'
addition = 'open DecimalZeroGap\n'
files = {}
changes = []
for name in ['SOURCE.lean.txt', 'ImportedAudit.lean.txt']:
    original = (old / name).read_text()
    assert original.count(anchor) == 1 and addition not in original
    corrected = original.replace(anchor, anchor+addition, 1)
    assert corrected.replace(addition, '', 1) == original
    files[name] = corrected
    files['history/ORIGINAL_'+name] = original
    changes.append({'path': name, 'before': pin(original), 'after': pin(corrected),
                    'inverse_exact': True, 'sole_change': 'Add lexical open DecimalZeroGap.'})

meta_raw = (old / 'ENDPOINTS.json').read_text()
meta = json.loads(meta_raw)
original_types = meta['endpoints']
meta['source'] = pin(files['SOURCE.lean.txt'])
meta['audit'] = pin(files['ImportedAudit.lean.txt'])
meta['namespace_repair'] = {'status': 'SOURCE_ONLY_PENDING_INDEPENDENT_REPAIR_REVIEW',
                          'original_compile': 'FAILED_UNKNOWN_IDENTIFIER_backCarry',
                          'public_types_unchanged': True}
assert meta['endpoints'] == original_types
files['ENDPOINTS.json'] = json.dumps(meta, indent=2, ensure_ascii=False)+'\n'
files['history/ORIGINAL_ENDPOINTS.json'] = meta_raw

failure_path = root / 'research_cache/growing_seventeen_zero_prefix_room_native/actual/attempt1/RESULT.json'
failure_raw = failure_path.read_text()
failure = json.loads(failure_raw)
assert failure['status'] == 'FAILED' and len(failure['stages']) == 1
assert failure['stages'][0]['exit_code'] == 1
files['history/ORIGINAL_RESULT.json'] = failure_raw
files['history/ORIGINAL_COMPILE.log'] = (failure_path.parent/'evidence/compile.log').read_text()
repair = {'schema': 'p196-actual-prefix-room-namespace-repair-v1',
          'status': 'SOURCE_ONLY_PENDING_INDEPENDENT_REPAIR_REVIEW',
          'module': meta['module'], 'full_endpoints': 1, 'argument_counts': [16],
          'failure_result': pin(failure_raw), 'failure_log': pin(files['history/ORIGINAL_COMPILE.log']),
          'changes': changes, 'all_endpoint_metadata_literal_unchanged': True,
          'qualification': 'Source and audit lexical namespace resolution only. Complete original16 hypotheses, conclusion and proof bodies unchanged. No new original execution.'}
files['REPAIR.json'] = json.dumps(repair, indent=2)+'\n'
packet = {'schema': 'p196-portable-source-namespace-repair-v1', 'module': meta['module'],
          'status': 'SOURCE_ONLY_PENDING_INDEPENDENT_REPAIR_REVIEW',
          'source_path': 'SOURCE.lean.txt', 'audit_path': 'ImportedAudit.lean.txt',
          'source': pin(files['SOURCE.lean.txt']), 'audit': pin(files['ImportedAudit.lean.txt']),
          'endpoints': pin(files['ENDPOINTS.json']), 'full_endpoint_count': 1,
          'endpoint_argument_counts': [16], 'original_adapter': pin((old/'SOURCE_PACKET.json').read_bytes()),
          'baseline_pair_review': '73ee9a24ce669447c0d35c33840c16fe9877e0df',
          'repair': pin(files['REPAIR.json']),
          'files': [{'path': name, **pin(text), 'content': text} for name, text in files.items()]}
files['SOURCE_PACKET.json'] = json.dumps(packet, indent=2, ensure_ascii=False)+'\n'
inventory = []
for name, text in files.items():
    path = new/name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    assert path.read_bytes() == text.encode()
    inventory.append({'path': name, **pin(text), 'content': text})
out = root / 'recovery/continuation253/ACTUAL_PREFIX_ROOM_NAMESPACE_R1_INVENTORY.json'
out.write_text(json.dumps({'files': inventory}, indent=2, ensure_ascii=False)+'\n')
print(json.dumps({'files': inventory}, ensure_ascii=False))
