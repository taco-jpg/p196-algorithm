import base64,hashlib,json,sys,zlib
from pathlib import Path
root=Path(__file__).resolve().parent
dest=Path(sys.argv[1]) if len(sys.argv)>1 else root/'decoded'
data=json.loads((root/'OBJECTS.json').read_text())
for obj in data['objects']:
    text=''
    for part in obj['parts']:
        b=(root/part['path']).read_bytes()
        assert len(b)==part['bytes'] and hashlib.sha256(b).hexdigest()==part['sha256']
        text+=b.decode()
    raw=zlib.decompress(base64.b64decode(text))
    assert len(raw)==obj['decoded_pin']['bytes'] and hashlib.sha256(raw).hexdigest()==obj['decoded_pin']['sha256']
    out=dest/obj['decoded_path']
    assert not out.exists()
    out.parent.mkdir(parents=True,exist_ok=True)
    out.write_bytes(raw)
print('Decoded exact objects; no Lean execution.')
