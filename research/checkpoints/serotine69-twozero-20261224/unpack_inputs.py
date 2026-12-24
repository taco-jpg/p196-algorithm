#!/usr/bin/env python3
"""Validate the immutable data transport; never run Lean or overwrite a file."""
from pathlib import Path, PurePosixPath
import hashlib, json, os, tarfile, tempfile, traceback

PACKET = Path(__file__).resolve().parent
PREFIXES = ('objects/', 'receipts/', 'sources/')

def sha(path):
    digest = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1 << 20), b''):
            digest.update(block)
    return digest.hexdigest()

def destination(name):
    assert isinstance(name, str) and name and '\\' not in name
    parts = PurePosixPath(name)
    assert not parts.is_absolute() and str(parts) == name
    assert all(part not in ('.', '..', '') for part in parts.parts)
    assert name == 'dependencies.json' or name.startswith(PREFIXES)
    path = PACKET.joinpath(*parts.parts)
    assert path.resolve() == path, 'symlinked data path rejected: ' + name
    assert not path.exists() or path.is_file(), 'non-file data destination: ' + name
    return path

def unpack():
    control = json.loads((PACKET / 'control.json').read_text())
    spec = control['input_archive']
    assert spec['path'] == 'accepted-inputs.tar.gz' and spec['format'] == 'tar.gz'
    assert spec['allowed_prefixes'] == list(PREFIXES)
    assert spec['allowed_exact_files'] == ['dependencies.json']
    archive = PACKET / spec['path']
    assert archive.resolve() == archive and archive.is_file()
    assert archive.stat().st_size == spec['bytes'] and sha(archive) == spec['sha256']
    assert 0 < spec['member_count'] <= 1000 and 0 < spec['uncompressed_bytes'] <= 128 * 1024**2
    payloads = {}; total = 0
    with tarfile.open(archive, mode='r:gz') as bundle:
        for member in bundle:
            assert member.type == tarfile.REGTYPE and not member.pax_headers
            assert member.sparse is None and not member.linkname
            assert member.name not in payloads and len(payloads) < spec['member_count']
            destination(member.name)
            assert 0 <= member.size <= spec['uncompressed_bytes'] - total
            stream = bundle.extractfile(member)
            assert stream is not None
            with stream:
                data = stream.read(member.size + 1)
            assert len(data) == member.size
            digest = hashlib.sha256(data).hexdigest()
            target = destination(member.name)
            if target.exists():
                assert sha(target) == digest, 'refusing to overwrite changed data: ' + member.name
            payloads[member.name] = (data, digest)
            total += member.size
    assert len(payloads) == spec['member_count'] and total == spec['uncompressed_bytes']
    assert 'dependencies.json' in payloads
    installed = 0; existing = 0
    for name, (data, digest) in payloads.items():
        target = destination(name)
        if target.exists():
            assert sha(target) == digest
            existing += 1
            continue
        target.parent.mkdir(parents=True, exist_ok=True)
        assert destination(name) == target
        temporary = None
        try:
            with tempfile.NamedTemporaryFile(prefix=target.name + '.unpack-', dir=target.parent, delete=False) as stream:
                temporary = Path(stream.name); stream.write(data)
            assert sha(temporary) == digest
            temporary.chmod(0o444)
            os.link(temporary, target)  # Exclusive creation; never replace an existing path.
            installed += 1
        finally:
            if temporary is not None and temporary.exists():
                temporary.unlink()
    return {'status': 'INPUT_TRANSPORT_READY', 'native_proof_executions': 0,
            'archive_sha256': spec['sha256'], 'archive_bytes': spec['bytes'],
            'member_count': len(payloads), 'uncompressed_bytes': total,
            'new_data_files': installed, 'unchanged_existing_data_files': existing,
            'members_sha256': {name: digest for name, (_, digest) in payloads.items()}}

def main():
    evidence = Path(os.environ['RUNNER_TEMP']) / 'r69-twozero-evidence'
    evidence.mkdir(parents=True, exist_ok=True)
    try:
        result = unpack()
    except BaseException as error:
        result = {'status': 'INPUT_TRANSPORT_FAILED', 'native_proof_executions': 0, 'error': str(error)}
        (evidence / 'input-unpack-error.log').write_text(traceback.format_exc())
        raise
    finally:
        (evidence / 'input-unpack.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result))

if __name__ == '__main__':
    main()
