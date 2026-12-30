#!/usr/bin/env python3
"""Data-only decoding of four immutable new product bodies; no process launch."""
from pathlib import Path
import base64, gzip, hashlib, io, json

B = Path(__file__).resolve().parent

def ident(data):
    return dict(bytes=len(data), sha256=hashlib.sha256(data).hexdigest(),
                git_blob=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest())

original = (B/'ROOT_ACTUAL_CAPSULE.json').read_bytes()
assert len(original) == 674557
assert hashlib.sha256(original).hexdigest() == '67441f0f1442733fab260f9b295404e3cbd9967fead3cbe9417dc284c8f597d6'
assert ident(original)['git_blob'] == '1fa885f8f94864be6205da27bd9d82faa72a6685'
capsule = json.loads(original)
selected = [m for m in capsule['members'] if m['encoding'] == 'gzip_base64']
assert len(selected) == 4
assert len({m['path'] for m in selected}) == 4
assert sum(m['identity']['bytes'] for m in selected) == 249959
assert sum(m['compressed_identity']['bytes'] for m in selected) == 79677
result = []
for member in selected:
    assert 0 < member['identity']['bytes'] <= 300000
    assert 0 < member['compressed_identity']['bytes'] <= 100000
    compressed = base64.b64decode(member['body'], validate=True)
    assert base64.b64encode(compressed).decode() == member['body']
    assert ident(compressed) == member['compressed_identity']
    with gzip.GzipFile(fileobj=io.BytesIO(compressed), mode='rb') as stream:
        raw = stream.read(member['identity']['bytes']+1)
        assert stream.read(1) == b''
    assert ident(raw) == member['identity']
    assert gzip.compress(raw, mtime=0) == compressed
    local = (B/member['path']).read_bytes()
    assert raw == local
    body = base64.b64encode(raw).decode()
    assert base64.b64decode(body, validate=True) == raw
    result.append(dict(path=member['path'], identity=ident(raw), encoding='base64', body=body,
                       original_compressed_identity=ident(compressed),
                       bounded_decode=True, original_product_equal=True,
                       deterministic_original_recompression_equal=True))
record = dict(schema='manager365-allowed34-decoded-new-products-v1',
              status='DATA_ONLY_FOUR_SAVED_NEW_PRODUCTS_DECODED',
              original_capsule=ident(original), script=ident(Path(__file__).read_bytes()),
              members=result, member_count=4, total_raw_bytes=249959,
              total_compressed_bytes=79677, native_calls=0, provider_original_intakes=0,
              accepted_parent_object_reads=0, theorem_admission=False, P196='UNDECIDED')
target = B/'DECODED_FOUR_NEW_PRODUCTS.json'
assert not target.exists()
target.write_text(json.dumps(record, indent=2)+'\n')
print(json.dumps(dict(status=record['status'], identity=ident(target.read_bytes()),
                      script=record['script'], members=[dict(path=m['path'],identity=m['identity']) for m in result])))
