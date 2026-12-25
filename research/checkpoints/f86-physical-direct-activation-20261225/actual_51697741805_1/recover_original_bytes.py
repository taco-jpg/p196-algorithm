import datetime, hashlib, json, os, shutil, ssl, urllib.request
from pathlib import Path
root = Path('/tmp/f86_physical_actual_51697741805_attempt003')
out = Path('/home/agent/f86_physical_artifact_51697741805_attempt003')
meta = json.loads((root/'artifact_metadata.json').read_bytes())
private = json.loads((root/'DOWNLOAD_PRIVATE.json').read_bytes())
dest = out/'P196_Physical_Direct_51697741805_Original_Artifact.zip'
partial = dest.with_suffix('.zip.partial')
assert not dest.exists() and not partial.exists()
assert shutil.disk_usage(out).free > meta['size_in_bytes'] + 16*1024*1024
ca = Path('/opt/codex/browser-runtime/acs-proxy-ca-bundle.pem')
ctx = ssl.create_default_context(cafile=str(ca) if ca.exists() else None)
receipt = {'schema':'p196-post-reset-original-artifact-byte-recovery-v1',
    'artifact_id':meta['id'], 'run_id':meta['workflow_run']['id'],
    'expected_sha256':meta['digest'].removeprefix('sha256:'), 'expected_bytes':meta['size_in_bytes'],
    'destination':str(dest), 'tls_certificate_verification':True,
    'trusted_ca_bundle_sha256':hashlib.sha256(ca.read_bytes()).hexdigest() if ca.exists() else None,
    'original_session':88896, 'original_session_exit_code':0,
    'original_transfer_completed_before_reset':True, 'old_local_paths_observed_absent':True,
    'old_reference_reused':False, 'fresh_reference_after_old_HTTP_403':True, 'new_Lean_or_query_execution':False,
    'started_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
try:
    h=hashlib.sha256(); size=0
    with urllib.request.urlopen(private['file_uri']['download_url'],context=ctx,timeout=120) as response:
        receipt['http_status']=response.status; assert response.status==200
        with partial.open('xb') as f:
            while True:
                b=response.read(1024*1024)
                if not b:break
                f.write(b);h.update(b);size+=len(b)
            f.flush();os.fsync(f.fileno())
    assert size==receipt['expected_bytes'] and h.hexdigest()==receipt['expected_sha256']
    partial.rename(dest)
    receipt.update(status='PASS_POST_RESET_ORIGINAL_BYTES_RECOVERED',bytes=size,sha256=h.hexdigest(),exit_code=0)
except BaseException as e:
    receipt.update(status='POST_RESET_TRANSFER_FAILED_PARTIAL_PRESERVED',error_type=type(e).__name__,
        partial_bytes=partial.stat().st_size if partial.exists() else 0,exit_code=1)
    raise
finally:
    receipt['finished_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat()
    raw=json.dumps(receipt,indent=2)+'\n'
    (root/'DOWNLOAD_RECEIPT.json').write_text(raw)
    (out/'DOWNLOAD_RECEIPT.json').write_text(raw)
    print(raw,flush=True)
