"""Compute byte-identified reachable imports from original accepted sources only."""
from pathlib import Path
import hashlib, io, json, tarfile, zipfile
import lean_source

ROOT = Path(__file__).resolve().parent

def sha(data):
    return hashlib.sha256(data).hexdigest()

def read_member(data, name):
    if zipfile.is_zipfile(io.BytesIO(data)):
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            return z.read(name)
    with tarfile.open(fileobj=io.BytesIO(data), mode='r:*') as t:
        m = t.getmember(name)
        assert m.isfile()
        return t.extractfile(m).read()

def main():
    index = json.loads((ROOT/'intake/original-archive-product-index.json').read_text())
    archives = {}
    def get(row):
        origin = tuple(row['origin'])
        if origin not in archives:
            if len(origin) == 1:
                body = Path(index['archives'][origin[0]]['local_path']).read_bytes()
                assert sha(body) == index['archives'][origin[0]]['sha256']
            else:
                prefix = list(origin[:-1])
                parentrow = {'origin':prefix, 'member':origin[-1]}
                body = get(parentrow)
            archives[origin] = body
        body = read_member(archives[origin], row['member'])
        if 'sha256' in row:
            assert sha(body) == row['sha256'] and len(body) == row['bytes']
        return body
    grouped = {}
    for row in index['products']:
        grouped.setdefault(row['relative'], []).append(row)
    def select(path):
        rows = grouped.get(path, [])
        assert rows, ('missing', path)
        assert len({x['sha256'] for x in rows}) == 1, ('conflicting bytes', path, rows)
        return rows[0], rows
    target_path = ROOT.parent/'serotine25-incoming10176-7114-caller-20261224/sources/Incoming10176SevenOneFourteenFuture.lean.txt'
    target = target_path.read_bytes()
    assert sha(target) == '592c39be6f0c2b41ba94677fca68772a72d5075a3d0de87e84a10d74527cfb25'
    pending = list(lean_source.imports(target.decode()))
    roots = list(pending)
    modules = {}
    while pending:
        name = pending.pop()
        if not name.startswith('P196.') or name in modules:
            continue
        rel = name.replace('.', '/')
        sr, srall = select(rel+'.lean')
        ob, oball = select(rel+'.olean')
        source = get(sr)
        body = get(ob)
        imports = lean_source.imports(source.decode())
        modules[name] = {'module':name, 'imports':imports, 'source':sr, 'object':ob,
                         'identical_source_origins':srall, 'identical_object_origins':oball}
        for suffix, content in [('.lean', source), ('.olean', body)]:
            p = Path('/tmp/p196-r25-7114-downloads/selected-original-products')/(rel+suffix)
            p.parent.mkdir(parents=True, exist_ok=True)
            if p.exists(): assert p.read_bytes() == content
            else: p.write_bytes(content)
        pending.extend(imports)
    report = {'status':'data-only exact-source import closure; acceptance receipts bound separately',
              'target_source_sha256':sha(target), 'roots':roots, 'module_count':len(modules),
              'modules':{k:modules[k] for k in sorted(modules)}, 'native_invocations':0}
    out = ROOT/'intake/reachable-import-closure.json'
    out.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'module_count':len(modules), 'source_bytes':sum(x['source']['bytes'] for x in modules.values()),
                      'object_bytes':sum(x['object']['bytes'] for x in modules.values()), 'report_sha256':sha(out.read_bytes())}))
    for name, row in sorted(modules.items()):
        print(name+': '+', '.join(row['imports']))

if __name__ == '__main__':
    main()
