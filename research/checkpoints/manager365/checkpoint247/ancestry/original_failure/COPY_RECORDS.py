from pathlib import Path
import base64, hashlib, json, zlib

def identity(data):
    return dict(bytes=len(data), sha256=hashlib.sha256(data).hexdigest(),
                git_blob=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest())

root = Path('/workspace/scratch/da84c8fe8002')
source = root/'recovery246/ancestry/native/stage_custody/stages/01/COMPLETE_STAGE.json'
raw = source.read_bytes()
assert identity(raw)['git_blob'] == '6c9bbdba00d3c6cf4390f6a43dce667eab599f48'
capsule = json.loads(raw)
records = []
for name, record in capsule['records'].items():
    assert record['encoding'] == 'base64+zlib'
    data = zlib.decompress(base64.b64decode(record['body'], validate=True))
    got = identity(data)
    assert got == record['identity'], name
    body = data.decode('utf-8')
    assert body.encode('utf-8') == data
    records.append(dict(name=name, identity=got, encoding='utf-8', body=body))
assert len(records) == 15
carrier = dict(schema='p196-root832-original-zta01-utf8-custody247-v1',
    source_capsule=identity(raw), records=records, original_records_reserialized=False,
    native_calls=0, prepare_calls=0, old_run_activity=0,
    note='Exact original 15 UTF-8 bodies decoded from the existing original capsule; the outer transport is new.')
out = root/'recovery247/ORIGINAL_ZTA01_UTF8_RECORDS.json'
with out.open('xb') as f:
    f.write((json.dumps(carrier, indent=2)+'\n').encode())
print(json.dumps(dict(path=str(out), identity=identity(out.read_bytes()), record_count=len(records))))
