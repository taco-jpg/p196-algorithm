#!/usr/bin/env python3
"""Acquire one already-created GitHub artifact; never executes proofs or queries."""
import datetime, hashlib, json, os, shutil, ssl, urllib.request
from pathlib import Path

root = Path(__file__).resolve().parent
out = Path('/home/agent/f86_sparse_pilot_artifact_51705040388')
out.mkdir(parents=True, exist_ok=True)
meta = json.loads((root / 'artifact_metadata.json').read_bytes())
private = json.loads((root / 'DOWNLOAD_PRIVATE.json').read_bytes())
assert meta['workflow_run']['id'] == 51705040388
assert meta['workflow_run']['head_sha'] == 'f49d74883cb362c5d7599e82d9c456ac17f4f7e0'
assert meta['digest'].startswith('sha256:') and len(meta['digest']) == 71
dest = out / 'P196_Original_Sparse_Pilot_51705040388_Original_Artifact.zip'
partial = dest.with_suffix('.zip.partial')
assert not dest.exists() and not partial.exists()
assert not (root / 'DOWNLOAD_RECEIPT.json').exists()
assert shutil.disk_usage(out).free > meta['size_in_bytes'] + 16 * 1024 * 1024
ca = Path('/opt/codex/browser-runtime/acs-proxy-ca-bundle.pem')
ctx = ssl.create_default_context(cafile=str(ca) if ca.exists() else None)
receipt = {
    'schema': 'p196-single-original-artifact-byte-acquisition-v1',
    'artifact_id': meta['id'], 'run_id': meta['workflow_run']['id'],
    'expected_sha256': meta['digest'][7:], 'expected_bytes': meta['size_in_bytes'],
    'destination': str(dest), 'tls_certificate_verification': True,
    'trusted_ca_bundle_sha256': hashlib.sha256(ca.read_bytes()).hexdigest() if ca.exists() else None,
    'new_Lean_or_query_execution': False, 'automatic_retry': False,
    'started_utc': datetime.datetime.now(datetime.timezone.utc).isoformat()
}
try:
    h = hashlib.sha256()
    size = 0
    with urllib.request.urlopen(private['file_uri']['download_url'], context=ctx, timeout=120) as response:
        receipt['http_status'] = response.status
        assert response.status == 200
        with partial.open('xb') as f:
            while True:
                block = response.read(1024 * 1024)
                if not block:
                    break
                f.write(block)
                h.update(block)
                size += len(block)
            f.flush()
            os.fsync(f.fileno())
    assert size == receipt['expected_bytes']
    assert h.hexdigest() == receipt['expected_sha256']
    os.link(partial, dest)
    partial.unlink()
    receipt.update(status='PASS_ORIGINAL_ARTIFACT_BYTES_AUTHENTICATED',
                   bytes=size, sha256=h.hexdigest(), exit_code=0)
except BaseException as exc:
    receipt.update(status='TRANSFER_FAILED_PARTIAL_PRESERVED',
                   error_type=type(exc).__name__,
                   partial_bytes=partial.stat().st_size if partial.exists() else 0,
                   exit_code=1)
    raise
finally:
    receipt['finished_utc'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    raw = (json.dumps(receipt, indent=2, sort_keys=True) + '\n').encode()
    for directory in [root, out]:
        with (directory / 'DOWNLOAD_RECEIPT.json').open('xb') as f:
            f.write(raw)
            f.flush()
            os.fsync(f.fileno())
    print(raw.decode(), flush=True)

