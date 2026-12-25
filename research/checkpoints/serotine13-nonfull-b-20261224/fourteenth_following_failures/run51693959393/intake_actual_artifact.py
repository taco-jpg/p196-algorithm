"""Recover genuine hosted evidence; never execute Lean or record a signed URL."""
from pathlib import Path, PurePosixPath
from datetime import datetime, timezone
import argparse
import hashlib
import json
import os
import shutil
import stat
import urllib.request
import zipfile

ap = argparse.ArgumentParser()
ap.add_argument('--directory', required=True)
ap.add_argument('--artifact', required=True, type=int)
a = ap.parse_args()
root = Path(a.directory).resolve()
artifacts = json.loads((root / 'artifact_metadata.json').read_text())
run = json.loads((root / 'run_metadata.json').read_text())
artifact = next(row for row in artifacts if row['id'] == a.artifact)
assert artifact['workflow_run']['id'] == run['id']
assert artifact['workflow_run']['head_sha'] == run['head_sha']
assert run['status'] == 'completed' and run['run_attempt'] == 1
expected = artifact['digest'].removeprefix('sha256:')
assert len(expected) == 64
archive = root / ('artifact' + str(a.artifact) + '.zip')
sha = lambda data: hashlib.sha256(data).hexdigest()
if not archive.exists():
    url = os.environ['P196_ARTIFACT_DOWNLOAD_URL']
    assert url.startswith('https://')
    temporary = archive.with_suffix('.zip.part')
    assert not temporary.exists(), 'preserve any incomplete transfer for explicit review'
    request = urllib.request.Request(url, headers={'User-Agent': 'P196-original-evidence-intake'})
    with urllib.request.urlopen(request, timeout=60) as response, temporary.open('wb') as dest:
        shutil.copyfileobj(response, dest)
    assert temporary.stat().st_size == artifact['size_in_bytes']
    assert sha(temporary.read_bytes()) == expected
    temporary.rename(archive)
assert archive.stat().st_size == artifact['size_in_bytes']
assert sha(archive.read_bytes()) == expected
evidence = root / 'evidence'
evidence.mkdir(exist_ok=True)
rows = []
with zipfile.ZipFile(archive) as incoming:
    names = [entry.filename for entry in incoming.infolist() if not entry.is_dir()]
    assert len(names) == len(set(names))
    for entry in incoming.infolist():
        if entry.is_dir():
            continue
        path = PurePosixPath(entry.filename)
        assert not path.is_absolute() and '..' not in path.parts and '\\' not in entry.filename
        assert not stat.S_ISLNK((entry.external_attr >> 16) & 0xffff)
        raw = incoming.read(entry)
        assert len(raw) == entry.file_size
        selected = entry.filename in ['receipt.json', 'pins.json', 'packet_intake.json'] or entry.filename.startswith(
            ('frozen_packet/', 'logs/', 'candidate_objects/'))
        if selected:
            target = evidence / Path(*path.parts)
            target.parent.mkdir(parents=True, exist_ok=True)
            if target.exists():
                assert target.read_bytes() == raw, 'never overwrite different original evidence'
            else:
                target.write_bytes(raw)
        rows.append({'path': entry.filename, 'bytes': len(raw), 'sha256': sha(raw), 'extracted': selected})
record = {'status': 'EXACT_ORIGINAL_ARTIFACT_RECOVERED', 'artifact_id': a.artifact,
    'original_run_id': run['id'], 'original_commit': run['head_sha'],
    'original_conclusion': run['conclusion'], 'zip_bytes': archive.stat().st_size,
    'zip_sha256': expected, 'members': rows, 'member_count': len(rows),
    'extracted_member_count': sum(row['extracted'] for row in rows),
    'recovered_at_utc': datetime.now(timezone.utc).isoformat(), 'new_native_processes': 0}
(root / 'extraction_receipt.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({key: value for key, value in record.items() if key != 'members'}))
