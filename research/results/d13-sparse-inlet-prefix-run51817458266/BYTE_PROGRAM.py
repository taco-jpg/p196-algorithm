import base64, hashlib, json, zlib
from pathlib import Path
from datetime import datetime, timezone
p=Path(__file__).resolve().parent
plan=json.loads((p/'PLAN.json').read_text())
e=plan['metadata']
sha=lambda b: hashlib.sha256(b).hexdigest()
raw=(p/'ORIGINAL.olean.gz.b64').read_bytes()
source=(p/'SOURCE.lean').read_bytes()
assert len(raw)==e['base64_bytes'] and sha(raw)==e['base64_sha256']
assert len(source)==e['source_bytes'] and sha(source)==e['source_sha256']
assert 0<e['object_bytes']<=33554432
assert not (p/'BYTE_INTAKE.json').exists()
guard={'guard':plan['guard'],'status':'CONSUMED_BEFORE_DECODE','invocations':1,'new_objects':1,'old_objects':0,'utc':datetime.now(timezone.utc).isoformat()}
with (p/'BYTE_GUARD.json').open('x') as f: f.write(json.dumps(guard,indent=2)+'\n')
try:
    zipped=base64.b64decode(b''.join(raw.splitlines()),validate=True)
    assert len(zipped)==e['gzip_bytes'] and sha(zipped)==e['gzip_sha256']
    assert zipped[:2]==b'\x1f\x8b' and zipped[4:8]==b'\0\0\0\0'
    decoder=zlib.decompressobj(31)
    obj=decoder.decompress(zipped,e['object_bytes']+1)
    assert decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail
    assert len(obj)==e['object_bytes'] and sha(obj)==e['object_sha256']
    assert e['roundtrip_bytes']==len(obj) and e['roundtrip_sha256']==sha(obj)
    with (p/'ORIGINAL.olean').open('xb') as f: f.write(obj)
    result={**plan,'status':'PASS_ORIGINAL_BYTES_ONLY','encoded_sha256':sha(raw),'encoded_bytes':len(raw),'gzip_sha256':sha(zipped),'gzip_bytes':len(zipped),'object_sha256':sha(obj),'object_bytes':len(obj),'source_sha256':sha(source),'source_bytes':len(source),'decodes':1,'old_decodes':0,'compiler_invocations':0,'checker_invocations':0,'query_invocations':0,'completed_utc':datetime.now(timezone.utc).isoformat()}
    with (p/'BYTE_INTAKE.json').open('x') as f: f.write(json.dumps(result,indent=2)+'\n')
    guard['status']='RETURNED_PASS'
    (p/'BYTE_GUARD.json').write_text(json.dumps(guard,indent=2)+'\n')
    print(json.dumps(result))
except BaseException as exc:
    guard['status']='FAILED_AFTER_GUARD'; guard['error']=repr(exc)
    (p/'BYTE_GUARD.json').write_text(json.dumps(guard,indent=2)+'\n')
    raise
