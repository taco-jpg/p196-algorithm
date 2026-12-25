#!/usr/bin/env python3
"""Restore exactly fifteen immutable accepted source/object pairs; no proof process."""
from pathlib import Path, PurePosixPath
import hashlib, json, os, stat, zipfile

ROOT = Path('/workspace/scratch/41adaf5a294f')
HERE = ROOT / 'inactive_tail_canonicalization/native_witness/import_recovery'
BASE = ROOT / 'anchored_successor_normalization/native/lean'
ARCHIVE = HERE / 'P196_Canonical_All_Imports_51635801647.zip'
EXPECTED_ARCHIVE_SHA = '65b9c0f2f9bc5cd53844e8cdccab90b62ddf778013805fa5055e98824d8f3949'
EXPECTED_BUNDLE_SHA = '9888504514086269e9bc9acd783583e9390dde1856f9e4f04b0d5b909689c956'
EXPECTED_COMPILE_RECEIPT_SHA = 'c1dfdf8ceac400f35a6997131e76463b677de4ed535d1ab5dae6c023a5bd6cae'
EXPECTED_INVENTORY_SHA = '7261ca9a91d40b381f2fb8bd7e5402ae91681603d94bcab023e76e7b20763fad'

def digest(data): return hashlib.sha256(data).hexdigest()
def file_digest(path):
    with path.open('rb') as f: return hashlib.file_digest(f, 'sha256').hexdigest()
def checked_json(path, expected):
    data = path.read_bytes()
    if digest(data) != expected: raise RuntimeError('identity mismatch: ' + str(path))
    return json.loads(data)
def snapshot(pins):
    for path, expected in pins.items():
        p = Path(path)
        if not p.is_file() or file_digest(p) != expected: raise RuntimeError('protected input changed: ' + path)
    return dict(pins)

def main():
    receipt_path = HERE / 'accepted_imports_restoration.json'
    if receipt_path.exists(): raise RuntimeError('restoration receipt already exists; reuse it')
    if ARCHIVE.stat().st_size != 107088734 or file_digest(ARCHIVE) != EXPECTED_ARCHIVE_SHA:
        raise RuntimeError('original archive identity mismatch')
    inv = checked_json(HERE.parent / 'prospective_import_inventory.json', EXPECTED_INVENTORY_SHA)
    compile_receipt = checked_json(ROOT / 'inactive_tail_canonicalization/compiled_export/receipt.json', EXPECTED_COMPILE_RECEIPT_SHA)
    if compile_receipt['status'] != 'COMPILER_SUCCESS': raise RuntimeError('actual semantic prerequisite compile missing')
    prior_pins = dict(compile_receipt['protected_inputs_after'])
    prerequisite_object = BASE / 'P196/FoldedDFAMonitor/AnchoredReachableOrder/InactiveTail.olean'
    prior_pins[str(prerequisite_object)] = '0ada9f4b283c06bd0e7a469463487b87177139985141590ee27931af49281e21'
    before = snapshot(prior_pins)
    sources = json.loads((HERE / 'git_source_payloads.json').read_text())
    by_module = {x['module']: x for x in sources}
    wanted = inv['newly_required_old_modules']
    if len(wanted) != 15 or len(set(wanted)) != 15 or set(by_module) != set(wanted):
        raise RuntimeError('exact fifteen-module allowlist mismatch')
    installs = []
    with zipfile.ZipFile(ARCHIVE) as z:
        names = z.namelist()
        if len(names) != len(set(names)): raise RuntimeError('duplicate archive paths')
        for entry in z.infolist():
            p = PurePosixPath(entry.filename)
            if p.is_absolute() or '..' in p.parts or '\\' in entry.filename or stat.S_ISLNK(entry.external_attr >> 16):
                raise RuntimeError('unsafe archive path')
        if z.testzip() is not None: raise RuntimeError('original archive CRC failure')
        raw_bundle = z.read('common-import-recovery/full_import_bundle.json')
        if digest(raw_bundle) != EXPECTED_BUNDLE_SHA: raise RuntimeError('bundle metadata mismatch')
        bundle = json.loads(raw_bundle)
        bundle_rows = {x['module']: x for x in bundle['modules']}
        local_bundle = ROOT / 'anchored_successor_normalization/recovery/full_import_bundle.json'
        if local_bundle.read_bytes() != raw_bundle: raise RuntimeError('preserved manifest differs')
        for module in wanted:
            source = by_module[module]
            row = bundle_rows[module]
            body = source['content'].encode('utf-8')
            git_sha = hashlib.sha1(b'blob ' + str(len(body)).encode() + b'\0' + body).hexdigest()
            if git_sha != row['git_blob'] or digest(body) != row['source_sha256']:
                raise RuntimeError('source bytes mismatch: ' + module)
            object_row = next(x for x in row['files'] if x['cache_path'].endswith('.olean'))
            object_bytes = z.read('common-import-recovery/' + object_row['artifact_member'])
            if digest(object_bytes) != object_row['sha256'] or len(object_bytes) != object_row['bytes']:
                raise RuntimeError('object bytes mismatch: ' + module)
            if len(object_bytes) < 64 or object_bytes[:5] != b'olean': raise RuntimeError('invalid accepted object')
            prior = row.get('prior_acceptance')
            if prior is not None and object_row['sha256'] != prior['original_olean_sha256']:
                raise RuntimeError('accepted object identity differs')
            stem = BASE.joinpath(*module.split('.'))
            for kind, data, target in [('source', body, stem.with_suffix('.lean')), ('object', object_bytes, stem.with_suffix('.olean'))]:
                if target.exists():
                    if target.read_bytes() != data: raise RuntimeError('refuse overwrite: ' + str(target))
                    mode = 'EXACT_EXISTING_BYTES_REUSED'
                else:
                    target.parent.mkdir(parents=True, exist_ok=True)
                    with target.open('xb') as f: f.write(data); f.flush(); os.fsync(f.fileno())
                    mode = 'RESTORED_EXACT_IMMUTABLE_BYTES'
                if target.read_bytes() != data: raise RuntimeError('post-write readback mismatch')
                installs.append({'module': module, 'kind': kind, 'path': str(target), 'bytes': len(data), 'sha256': digest(data), 'mode': mode})
    after = snapshot(prior_pins)
    result = {'schema': 'p196-inactive-native-exact-import-restoration-v1', 'status': 'PASS_EXACT_SOURCE_OBJECT_RESTORATION',
      'archive': {'library_file_id': 'libfile_478b5f467d9c8191a799fa860c00d0e5', 'path': str(ARCHIVE), 'bytes': 107088734, 'sha256': EXPECTED_ARCHIVE_SHA, 'crc': 'PASS', 'members': len(names)},
      'bundle_sha256': EXPECTED_BUNDLE_SHA, 'prospective_inventory_sha256': EXPECTED_INVENTORY_SHA,
      'restorer_sha256': file_digest(Path(__file__)), 'modules': wanted, 'module_count': 15, 'protected_files': installs,
      'prior_protected_inputs_before': before, 'prior_protected_inputs_after': after, 'prior_protected_inputs_unchanged': before == after,
      'source_compilations': 0, 'official_replays': 0, 'accepted_proof_replays': 0, 'ledger_writes': 0, 'solver_queries': 0,
      'historical_traces_or_acceptance_keys_reassigned': False}
    receipt_path.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'status': result['status'], 'receipt': str(receipt_path), 'sha256': file_digest(receipt_path), 'restored_pairs': 15, 'prior_protected_files': len(before)}))

if __name__ == '__main__': main()
