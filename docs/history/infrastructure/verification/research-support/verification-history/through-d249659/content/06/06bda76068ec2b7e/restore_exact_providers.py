import hashlib
import json
import pathlib
import stat
import sys
import zipfile

manifest = pathlib.Path(sys.argv[1])
destination = pathlib.Path(sys.argv[2]).resolve()
report_path = pathlib.Path(sys.argv[3])
archive_paths = [pathlib.Path(p) for p in sys.argv[4:]]
rows = json.loads(manifest.read_bytes())['rows']
archives = []
for path in archive_paths:
    raw = path.read_bytes()
    z = zipfile.ZipFile(path)
    names = z.namelist()
    assert len(names) == len(set(names))
    archives.append((path, z, names, {'path': str(path), 'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}))
results = []
for row in rows:
    module = row['module']
    assert all(x.isidentifier() for x in module.split('.'))
    result = {'module': module, 'files': {}}
    for kind, extension, subdir in [('source', '.lean', 'sources'), ('object', '.olean', 'lib')]:
        pin = row['selected_record'][kind]
        suffix = module.replace('.', '/') + extension
        matches = []
        for path, z, names, archive in archives:
            for name in names:
                if not (name == suffix or name.endswith('/' + suffix)):
                    continue
                info = z.getinfo(name)
                if info.file_size != pin['bytes']:
                    continue
                data = z.read(info)
                digest = hashlib.sha256(data).hexdigest()
                git = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
                if digest != pin['sha256'] or git != pin['git_blob']:
                    continue
                matches.append((data, {'archive': archive, 'member': name, 'pin': {k: pin[k] for k in ['bytes', 'sha256', 'git_blob']}}))
        if not matches:
            result['files'][kind] = {'status': 'MISSING_EXACT_BYTES'}
            continue
        assert all(x[0] == matches[0][0] for x in matches)
        data, evidence = matches[0]
        out = destination / subdir / suffix
        assert out.is_relative_to(destination)
        out.parent.mkdir(parents=True, exist_ok=True)
        assert not out.is_symlink()
        if out.exists():
            assert out.read_bytes() == data
        else:
            with out.open('xb') as stream:
                stream.write(data)
            out.chmod(0o644)
        assert out.read_bytes() == data
        assert stat.S_IMODE(out.stat().st_mode) == 0o644
        result['files'][kind] = {'status': 'EXACT_WHOLE_READBACK', 'destination': str(out), **evidence}
    result['complete'] = all(x['status'] == 'EXACT_WHOLE_READBACK' for x in result['files'].values())
    results.append(result)
for _, z, _, _ in archives:
    z.close()
report = {'schema': 'p196.root972.exact-original-provider-copy.v1', 'manifest': str(manifest), 'destination': str(destination), 'required': len(rows), 'complete': sum(x['complete'] for x in results), 'rows': results, 'native_actions': 0, 'provider_builds': 0, 'provider_replays': 0, 'qualification': 'Existing saved original bytes copied only after exact source/object byte count, SHA256 and Git blob equality to the frozen selected rows. No proof or source acceptance is added.'}
report_path.parent.mkdir(parents=True, exist_ok=True)
report_path.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'required': report['required'], 'complete': report['complete'], 'missing': [x['module'] for x in results if not x['complete']], 'report': str(report_path)}))
