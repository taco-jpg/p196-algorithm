import base64, hashlib, json, pathlib, sys, zlib
index_path = pathlib.Path(sys.argv[1])
output_root = pathlib.Path(sys.argv[2])
index = json.loads(index_path.read_text())
for item in index['objects']:
    if 'parts' in item:
        parts=[]
        for p in item['parts']:
            b=(index_path.parent/p['path']).read_bytes()
            assert len(b)==p['encoded']['bytes'] and hashlib.sha256(b).hexdigest()==p['encoded']['sha256']
            parts.append(b)
        encoded=b''.join(parts)
    else:
        encoded = (index_path.parent / item['path']).read_bytes()
    assert len(encoded) == item['encoded']['bytes']
    assert hashlib.sha256(encoded).hexdigest() == item['encoded']['sha256']
    data = zlib.decompress(base64.b64decode(encoded, validate=False))
    expected = item['decoded']
    assert len(data) == expected['bytes']
    assert hashlib.sha256(data).hexdigest() == expected['sha256']
    assert hashlib.sha1(b'blob ' + str(len(data)).encode() + bytes([0]) + data).hexdigest() == expected['git_blob']
    extension = pathlib.Path(expected['path']).suffix
    destination = output_root / (index['module'].replace('.', '/') + extension)
    destination.parent.mkdir(parents=True, exist_ok=True)
    if destination.exists():
        assert destination.read_bytes() == data
    else:
        destination.write_bytes(data)
    print(destination)
