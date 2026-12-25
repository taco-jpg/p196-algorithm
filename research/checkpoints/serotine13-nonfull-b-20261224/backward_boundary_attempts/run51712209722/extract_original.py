"""Recover exact original hosted bytes without running a proof or modifying the ZIP."""
from pathlib import Path, PurePosixPath
from datetime import datetime, timezone
import hashlib, json, stat, zipfile

root = Path(__file__).resolve().parent
archive = root / 'artifact17820040548.zip'
digest = lambda data: hashlib.sha256(data).hexdigest()
raw = archive.read_bytes()
assert len(raw) == 8772605
assert digest(raw) == 'ff282309aea4b870c09c4a11ae60308021cb49cdda0ea43e540ab89794a13686'
out = root / 'evidence'
out.mkdir(exist_ok=True)
members, seen = [], set()
with zipfile.ZipFile(archive) as source:
    for item in source.infolist():
        if item.is_dir():
            continue
        name = item.filename
        path = PurePosixPath(name)
        assert name not in seen and not path.is_absolute()
        assert '..' not in path.parts and '\\' not in name
        assert not stat.S_ISLNK(item.external_attr >> 16)
        seen.add(name)
        data = source.read(item)
        selected = name in {'receipt.json', 'pins.json', 'packet_intake.json'} or name.startswith(('frozen_packet/', 'logs/', 'candidate_objects/'))
        if selected:
            destination = out / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            if destination.exists():
                assert destination.read_bytes() == data
            else:
                destination.write_bytes(data)
        members.append({'path': name, 'bytes': len(data), 'sha256': digest(data), 'extracted': selected})
report = {
    'status': 'EXACT_ORIGINAL_ARTIFACT_RECOVERED',
    'artifact_id': 17820040548,
    'original_run_id': 51712209722,
    'original_commit': '436036cf7ecb76f486b6ed2bd5b2d44a3453c2cb',
    'original_conclusion': 'failure',
    'zip_bytes': len(raw), 'zip_sha256': digest(raw),
    'members': members, 'member_count': len(members),
    'extracted_member_count': sum(x['extracted'] for x in members),
    'recovered_at_utc': datetime.now(timezone.utc).isoformat(),
    'new_native_processes': 0,
}
receipt = root / 'extraction_receipt.json'
assert not receipt.exists(), 'Do not replace a prior original recovery receipt.'
receipt.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({k: v for k, v in report.items() if k != 'members'}))
