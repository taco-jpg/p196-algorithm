"""Restore only the seven imported .olean files from the repository's original verified archive."""
import hashlib, io, json, pathlib, subprocess, sys, tarfile, zipfile
root, out = map(pathlib.Path, sys.argv[1:3])
d = root / 'research/checkpoints/494839-w20-accepted50'
packed = b''.join(p.read_bytes() for p in sorted((d/'archives/closure').glob('closure.zip.part*')))
z = zipfile.ZipFile(io.BytesIO(packed))
manifest = z.read('cache-files.json')
assert manifest == (d/'closure/cache-files.json').read_bytes()
files = json.loads(manifest)['files']
modules = ['W20ScalarT240/Spec','W20ScalarT240/Tail','W20ScalarT240/GaugeDraft',
           'W20ScalarT240/GaugeLists','PaperCarryCentralizer/Words',
           'PaperCarryCentralizer/Classification','Drafts/Agent120NeutralBandCalibration/A120Base']
data = subprocess.run(['zstd','-d','-c'],input=z.read('lake.tar.zst'),capture_output=True,check=True).stdout
archive = tarfile.open(fileobj=io.BytesIO(data),mode='r:')
def digest(b):
    return hashlib.sha256(b).hexdigest()
print('closure archive SHA256',digest(packed))
print('cache manifest SHA256',digest(manifest))
for m in modules:
    rel = 'P196/'+m
    src = (root/('lean/'+rel+'.lean')).read_bytes()
    assert src == z.read('sources/lean/'+rel+'.lean')
    name = '.lake/build/lib/lean/'+rel+'.olean'
    obj = archive.extractfile(name).read()
    assert digest(obj) == files[name]['sha256']
    dest = out/(rel+'.olean')
    dest.parent.mkdir(exist_ok=True, parents=True)
    if dest.exists():
        assert obj == dest.read_bytes()
    else:
        dest.write_bytes(obj)
    print(rel,'source',digest(src),'object',digest(obj))
