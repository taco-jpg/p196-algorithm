#!/usr/bin/env python3
"""One data-only intake of the provider's original failed 60f export artifact."""
from pathlib import Path
import hashlib, json, subprocess, sys, time, urllib.request

HERE = Path(__file__).resolve().parent
READER = HERE.parent / 'export_intake.py'
READER_SHA = '3d4372ea9947bf4dce1c8edf87700ca1f4a4e0399e3fb6e4d19a4416335bae93'
SOURCE = '8fdc41f40e75a6599d6ca00a8b7689701599cf74'
RUN, JOB, ARTIFACT, ATTEMPT = 51685936996, 159772394888, 17809067293, 1
SIZE = 829916
DIGEST = '71048afc6fcb3f26540f6ece037a5f72c978dbcb0ff238db98ac1e0bb49f0974'

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def pin(path):
    raw = path.read_bytes()
    return {'bytes':len(raw), 'sha256':sha(raw),
            'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

def save(path, value):
    with path.open('x') as out:
        out.write(json.dumps(value, indent=2, sort_keys=True)+'\n')

def main():
    assert sha(READER.read_bytes()) == READER_SHA
    archive = HERE / 'original-export-51685936996.zip'
    output = HERE / 'observed_intake'
    assert not archive.exists() and not output.exists(), 'Do not repeat original materialization/intake'
    run = json.loads((HERE/'run_metadata.json').read_bytes())
    jobs = json.loads((HERE/'jobs_metadata.json').read_bytes())['jobs']
    artifacts = json.loads((HERE/'artifacts_metadata.json').read_bytes())['artifacts']
    job, = [x for x in jobs if x['id'] == JOB]
    artifact, = [x for x in artifacts if x['id'] == ARTIFACT]
    assert run['id'] == RUN and run['head_sha'] == SOURCE and run['run_attempt'] == ATTEMPT
    assert run['status'] == 'completed' and job['status'] == 'completed'
    assert artifact['size_in_bytes'] == SIZE and artifact['digest'] == 'sha256:'+DIGEST
    binding = json.loads((HERE.parent/'binding.pending.json').read_bytes())
    binding.update(status='ACTUAL_TERMINAL_RUN_BOUND', source_commit=SOURCE,
                   workflow_run=RUN, workflow_job=JOB, workflow_attempt=ATTEMPT,
                   run_metadata=run, job_metadata=job, artifact=artifact)
    binding['activation']['source_commit'] = SOURCE
    binding['activation']['reviewed_freeze_checkpoint'] = SOURCE
    binding['activation']['reader_sha256'] = READER_SHA
    binding['activation']['binding_authority'] = 'Root supplied the actual reviewed activation; provider run/job/artifact identities are retained verbatim.'
    save(HERE/'binding.actual.json', binding)
    private = json.loads((HERE/'private_download.json').read_bytes())
    uri = private['file_uri']
    url = uri['download_url'] if isinstance(uri, dict) else uri
    digest = hashlib.sha256(); count = 0
    started = time.time()
    with urllib.request.urlopen(url, timeout=60) as src, archive.open('xb') as dst:
        while True:
            block = src.read(1 << 20)
            if not block:
                break
            count += len(block)
            assert count <= SIZE, 'Original provider carrier exceeds pinned size'
            digest.update(block); dst.write(block)
    assert count == SIZE and digest.hexdigest() == DIGEST, 'Original provider carrier identity mismatch'
    save(HERE/'materialization_receipt.json', {
        'schema':'p196-original-artifact-materialization-v1',
        'status':'ORIGINAL_PROVIDER_CARRIER_BYTES_MATCH',
        'workflow_run':RUN,'workflow_attempt':ATTEMPT,'workflow_job':JOB,
        'source_commit':SOURCE,'artifact_id':ARTIFACT,
        'original_zip':{'path':archive.name, **pin(archive)},
        'binding':{'path':'binding.actual.json', **pin(HERE/'binding.actual.json')},
        'provider_metadata':{n:pin(HERE/n) for n in ['run_metadata.json','jobs_metadata.json','artifacts_metadata.json']},
        'private_uri_published':False,'connector_downloads_in_this_script':0,
        'original_cloud_carrier_materializations':1,'native_calls':0,
        'elapsed_seconds':round(time.time()-started,6)})
    command = [sys.executable, str(READER), '--binding', str(HERE/'binding.actual.json'),
               '--zip', str(archive), '--output', str(output)]
    begin = time.time()
    proc = subprocess.run(command, capture_output=True, text=True)
    save(HERE/'intake_execution.json', {
        'schema':'p196-data-only-intake-execution-v1','argv':command,
        'reader_sha256':READER_SHA,'exit_code':proc.returncode,
        'elapsed_seconds':round(time.time()-begin,6),
        'stdout':proc.stdout,'stderr':proc.stderr,
        'proof_tool_invocations':0,'cache_restore_calls':0,'workflow_invocations':0})
    receipt = json.loads((output/'intake_receipt.json').read_bytes())
    print(json.dumps({'materialized_original_zip':pin(archive),
                     'intake_exit_code':proc.returncode,'status':receipt['status'],
                     'historical_transport_validated':receipt['historical_transport_validated'],
                     'accepted_modules':len(receipt['accepted_modules']),
                     'original_member_count':receipt.get('original_member_count'),
                     'errors':receipt['errors']}))

if __name__ == '__main__':
    main()
