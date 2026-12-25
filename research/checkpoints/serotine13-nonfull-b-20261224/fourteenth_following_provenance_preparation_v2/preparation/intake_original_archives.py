"""Restore three hash-pinned original input archives; execute no native proof."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path
import hashlib, json, os, shutil, urllib.request

ROOT = Path(__file__).resolve().parents[1]
INTAKE = ROOT / 'intake'
ARCHIVES = INTAKE / 'archives'
ARCHIVES.mkdir(parents=True, exist_ok=True)
metadata = json.loads((INTAKE / 'original_artifact_metadata.json').read_text())
pins = json.loads((ROOT.parent / 'nonfull_b_fourteenth_following_release_v1/gate/pins.json').read_text())
urls = json.loads(os.environ['P196_ORIGINAL_ARCHIVE_URLS'])
sha = lambda raw: hashlib.sha256(raw).hexdigest()

def restore(label):
    pin = pins[label]
    item = next(row for row in metadata if row['id'] == pin['artifact_id'])
    assert item['workflow_run']['id'] == pin['run_id']
    assert item['workflow_run']['head_sha'] == pin['source_commit']
    assert item['digest'] == 'sha256:' + pin['zip_sha256']
    target = ARCHIVES / ('artifact' + str(pin['artifact_id']) + '.zip')
    started = datetime.now(timezone.utc).isoformat()
    if not target.exists():
        temporary = target.with_suffix('.zip.part')
        assert not temporary.exists(), 'preserve interrupted original archive intake'
        request = urllib.request.Request(urls[label], headers={'User-Agent': 'P196-original-byte-identity'})
        with urllib.request.urlopen(request, timeout=60) as source, temporary.open('wb') as output:
            shutil.copyfileobj(source, output)
        assert temporary.stat().st_size == item['size_in_bytes']
        assert sha(temporary.read_bytes()) == pin['zip_sha256']
        temporary.rename(target)
    assert target.stat().st_size == item['size_in_bytes'] and sha(target.read_bytes()) == pin['zip_sha256']
    return dict(label=label, artifact_id=pin['artifact_id'], run_id=pin['run_id'],
        bytes=target.stat().st_size, sha256=pin['zip_sha256'], file=str(target),
        started_at_utc=started, finished_at_utc=datetime.now(timezone.utc).isoformat())

with ThreadPoolExecutor(max_workers=3) as pool:
    records = list(pool.map(restore, ['accepted_A6', 'accepted_Gate5', 'accepted_Gate12']))
record = dict(status='EXACT_ORIGINAL_ARCHIVE_BYTES_RECOVERED', original_archives=records,
    new_native_processes=0, ref_mutations=0)
(INTAKE / 'original_archive_intake_receipt.json').write_text(json.dumps(record, indent=2, sort_keys=True) + '\n')
(INTAKE / 'local_inputs.json').write_text(json.dumps({r['label']: r['file'] for r in records}, indent=2) + '\n')
print(json.dumps(record))
