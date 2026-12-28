from pathlib import Path
import base64,gzip,hashlib,json
p=Path(__file__).resolve().parent
r=json.loads((p/'OBJECT_ENCODING.json').read_text())
b=gzip.decompress(base64.b64decode((p/r['carrier']).read_bytes().strip(),validate=True))
assert len(b)==r['object']['bytes'] and hashlib.sha256(b).hexdigest()==r['object']['sha256']
out=p/(r['object_module']+'.olean')
with out.open('xb') as f:f.write(b)
print(str(out))
