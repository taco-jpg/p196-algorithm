"""Read original accepted archives; index bytes without executing Lean."""
from pathlib import Path
import hashlib, io, json, tarfile, zipfile

ROOT = Path(__file__).resolve().parent
ARCHIVES = {
    'root38': '/tmp/p196-r25-7114-downloads/root38-original.zip',
    'rootprior2': '/tmp/p196-root10-prior-accepted/accepted-prior-products.zip',
    'rootlatest2': '/tmp/p196-root10-seven-accepted/accepted-two-products.zip',
    'rootforward2': '/tmp/p196-root10-forward4-accepted/accepted-forward-four-products.zip',
    'r94four': '/tmp/p196-r25-7114-downloads/r94-four-original.zip',
    'r89transport': '/tmp/p196-r25-7114-downloads/transport-original.zip',
    'r89nine': '/workspace/scratch/fc4a35bfbc74/p196/research/checkpoints/serotine89-prefix10176/accepted-51672763206/proof-evidence.zip',
    'r89further': '/workspace/scratch/fc4a35bfbc74/p196/research/checkpoints/serotine89-prefix10176/accepted-51673662590/proof-evidence.zip',
    'r89fourth': '/workspace/scratch/fc4a35bfbc74/p196/research/checkpoints/serotine89-prefix10176/accepted-51678482564/proof-evidence.zip',
}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def walk(data, origin, rows):
    if zipfile.is_zipfile(io.BytesIO(data)):
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            assert z.testzip() is None
            entries = [(n, z.read(n)) for n in z.namelist() if not n.endswith('/')]
    else:
        with tarfile.open(fileobj=io.BytesIO(data), mode='r:*') as t:
            entries = [(m.name, t.extractfile(m).read()) for m in t.getmembers() if m.isfile()]
    for name, body in entries:
        if name.endswith(('.zip', '.tar.gz', '.tgz')):
            walk(body, origin + [name], rows)
        if 'P196/' in name and name.endswith(('.lean', '.olean', '.ilean', '.trace')):
            relative = 'P196/' + name.split('P196/', 1)[1]
            rows.append({'origin': origin, 'member': name, 'relative': relative,
                         'bytes': len(body), 'sha256': sha(body)})

def main():
    index = {'purpose': 'Read-only byte index of original accepted artifacts; no new proof verification.', 'archives': {}, 'products': []}
    for key, path in ARCHIVES.items():
        data = Path(path).read_bytes()
        rows = []
        walk(data, [key], rows)
        index['archives'][key] = {'local_path': path, 'bytes': len(data), 'sha256': sha(data), 'product_records': len(rows)}
        index['products'].extend(rows)
    out = ROOT / 'intake/original-archive-product-index.json'
    out.write_text(json.dumps(index, indent=2) + '\n')
    print(json.dumps({'index': str(out), 'sha256': sha(out.read_bytes()), 'archives': {k: v['product_records'] for k, v in index['archives'].items()}, 'product_records': len(index['products'])}))

if __name__ == '__main__':
    main()
