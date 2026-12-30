from pathlib import Path
import argparse,base64,hashlib,json,zlib
parser=argparse.ArgumentParser()
parser.add_argument('--destination',type=Path)
args=parser.parse_args()
root=Path(__file__).resolve().parent/'raw_objects'
manifest=json.loads((root/'MANIFEST.json').read_text())
checked=[]
for rec in manifest['objects']:
    parts=[]
    for part in rec['chunks']:
        b=(root/part['path']).read_bytes()
        assert len(b)==part['bytes'] and hashlib.sha256(b).hexdigest()==part['sha256']
        parts.append(b.decode().strip())
    packed=base64.b64decode(''.join(parts),validate=True)
    assert len(packed)==rec['compressed_bytes']
    assert hashlib.sha256(packed).hexdigest()==rec['compressed_sha256']
    raw=zlib.decompress(packed)
    assert len(raw)==rec['raw_bytes'] and hashlib.sha256(raw).hexdigest()==rec['raw_sha256']
    action='CHECKED_WITHOUT_WRITING'
    if args.destination:
        p=args.destination/(rec['module'].replace('.','/')+'.olean')
        if p.exists():
            assert p.read_bytes()==raw, f'Existing different object: {p}'
            action='EXISTING_EXACT_ORIGINAL'
        else:
            p.parent.mkdir(parents=True,exist_ok=True)
            with p.open('xb') as f: f.write(raw)
            p.chmod(0o444)
            action='EXACT_ORIGINAL_RESTORED'
    checked.append({'module':rec['module'],'action':action,'raw_sha256':rec['raw_sha256']})
print(json.dumps({'compiler_invocations':0,'objects':checked},indent=2))
