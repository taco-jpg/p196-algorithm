from pathlib import Path
import hashlib, json, zlib

ROOT = Path('/home/agent/f86_row128_source_equivalence_0001')
BUNDLE = Path('/home/agent/f86_row129_predicate_artifact_51726897000/exact_members/round_0001/checked_source.bundle')
EXPECTED = '9e3f70e5fddbf07fe42edc93cad4e6ac3fcbb3ffaf8b931f26b2eb80868d4c8d'
TYPES = {1: 'commit', 2: 'tree', 3: 'blob', 4: 'tag'}

def oid(kind, body):
    return hashlib.sha1((kind + ' ' + str(len(body)) + '\0').encode() + body).hexdigest()

def uint(data, at):
    value = shift = 0
    while True:
        ch = data[at]; at += 1
        value |= (ch & 127) << shift
        if not ch & 128:
            return value, at
        shift += 7
        assert shift <= 63

def delta(base, instructions):
    base_size, at = uint(instructions, 0)
    result_size, at = uint(instructions, at)
    assert len(base) == base_size
    pieces = []
    while at < len(instructions):
        command = instructions[at]; at += 1
        if command & 128:
            offset = length = 0
            for bit in range(4):
                if command & (1 << bit):
                    offset |= instructions[at] << (8 * bit); at += 1
            for bit in range(3):
                if command & (1 << (4 + bit)):
                    length |= instructions[at] << (8 * bit); at += 1
            if length == 0: length = 65536
            assert offset + length <= len(base)
            pieces.append(base[offset:offset + length])
        else:
            assert command != 0 and at + command <= len(instructions)
            pieces.append(instructions[at:at + command]); at += command
    result = b''.join(pieces)
    assert len(result) == result_size
    return result

def main():
    raw = BUNDLE.read_bytes()
    assert len(raw) == 3620009 and hashlib.sha256(raw).hexdigest() == EXPECTED
    split = raw.index(b'\n\n') + 2
    header = raw[:split]
    pack = raw[split:]
    assert pack[:4] == b'PACK' and int.from_bytes(pack[4:8], 'big') in (2, 3)
    assert hashlib.sha1(pack[:-20]).digest() == pack[-20:]
    count = int.from_bytes(pack[8:12], 'big')
    assert 0 < count <= 20000
    records = []; by_offset = {}; by_oid = {}; at = 12
    for _ in range(count):
        offset = at; ch = pack[at]; at += 1
        kind = (ch >> 4) & 7; size = ch & 15; shift = 4
        while ch & 128:
            ch = pack[at]; at += 1
            size |= (ch & 127) << shift; shift += 7
        base_offset = base_oid = None
        if kind == 6:
            ch = pack[at]; at += 1; distance = ch & 127
            while ch & 128:
                ch = pack[at]; at += 1
                distance = ((distance + 1) << 7) | (ch & 127)
            base_offset = offset - distance
        elif kind == 7:
            base_oid = pack[at:at + 20].hex(); at += 20
        else:
            assert kind in TYPES
        decoder = zlib.decompressobj()
        body = decoder.decompress(pack[at:])
        assert decoder.eof and len(body) == size
        at += len(pack[at:]) - len(decoder.unused_data)
        row = {'offset': offset, 'pack_type': kind, 'encoded_size': size,
               'base_offset': base_offset, 'base_oid': base_oid, 'encoded_body': body}
        if kind in TYPES:
            row.update(type=TYPES[kind], body=body)
            row['oid'] = oid(row['type'], body); by_oid[row['oid']] = row
        records.append(row); by_offset[offset] = row
    assert at == len(pack) - 20
    progress = True
    while progress:
        progress = False
        for row in records:
            if 'body' in row: continue
            base = by_offset.get(row['base_offset']) if row['pack_type'] == 6 else by_oid.get(row['base_oid'])
            if not base or 'body' not in base: continue
            row['body'] = delta(base['body'], row['encoded_body']); row['type'] = base['type']
            row['oid'] = oid(row['type'], row['body']); by_oid[row['oid']] = row
            progress = True
    objects = ROOT / 'objects'; objects.mkdir(parents=True, exist_ok=True)
    for row in records:
        if 'body' in row:
            path = objects / (row['oid'] + '.' + row['type'])
            if path.exists(): assert path.read_bytes() == row['body']
            else: path.write_bytes(row['body'])
        else:
            path = objects / ('unresolved_' + str(row['offset']) + '.delta')
            if path.exists(): assert path.read_bytes() == row['encoded_body']
            else: path.write_bytes(row['encoded_body'])
    inventory = [{k: v for k, v in row.items() if k not in ('body', 'encoded_body')} |
                 ({'bytes': len(row['body']), 'sha256': hashlib.sha256(row['body']).hexdigest()} if 'body' in row else {})
                 for row in records]
    summary = {'schema': 1, 'status': 'ORIGINAL_GIT_BUNDLE_DECODED_METADATA_ONLY',
               'bundle_bytes': len(raw), 'bundle_sha256': EXPECTED, 'header': header.decode(),
               'pack_sha1': pack[-20:].hex(), 'pack_checksum_verified': True,
               'object_count': count, 'resolved_count': len([r for r in records if 'body' in r]),
               'unresolved_count': len([r for r in records if 'body' not in r]),
               'external_bases': sorted({r['base_oid'] for r in records if 'body' not in r and r['base_oid'] is not None and r['base_oid'] not in by_oid}),
               'original_commit': 'e24cea6cd4749c8e99ebf4713224eee6439087f4',
               'original_commit_present': 'e24cea6cd4749c8e99ebf4713224eee6439087f4' in by_oid,
               'native_proof_processes': 0, 'provider_transfers': 0, 'ref_changes': 0, 'objects': inventory}
    (ROOT / 'BUNDLE_OBJECT_INVENTORY.json').write_text(json.dumps(summary, indent=2, sort_keys=True) + '\n')
    print(json.dumps({k: v for k, v in summary.items() if k != 'objects'}))
    for key in ['e24cea6cd4749c8e99ebf4713224eee6439087f4', 'bed4d1e90468a6728f3222ae4765460c8747f1a9']:
        if key in by_oid: print(json.dumps({'commit': key, 'body': by_oid[key]['body'].decode()}))

if __name__ == '__main__':
    main()
