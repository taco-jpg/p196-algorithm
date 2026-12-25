from pathlib import Path
import subprocess,json,hashlib,sys,time,datetime,os
ROOT=Path('/tmp/p196_transition_image_preparation_original_51842800549_0001')
STAGE=ROOT/'input_stage'
PACKAGE=STAGE/'reproduction/actual196_direct36_transition_image_41ada'
OUTPUT=ROOT/'intake_result'
ATTEMPT=ROOT/'intake_execution/attempt_0001'
assert sys.flags.optimize==0
assert not OUTPUT.exists() and not ATTEMPT.exists()
staging=json.loads((ROOT/'staging_readback.json').read_text())
assert staging['status']=='PASS_EXACT_ORIGINAL_INTAKE_STAGING' and len(staging['files'])==1137
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
before={r['path']:sha(STAGE/r['path']) for r in staging['files']}
assert all(before[r['path']]==r['sha256'] for r in staging['files'])
reader=PACKAGE/'intake_preparation.py'
assert sha(reader)=='74623c98b8213e6128172c2814005ed8529e7de5c558b1af600b045223fc5f6b'
archive=ROOT/'original_archive/P196_Transition_Image_Preparation_51842800549_Original.zip'
assert archive.stat().st_size==248727 and sha(archive)=='14529bb4e7f291232374dd06f9ef81068d337c391b0f479a4ce441951a3c7f15'
command=[sys.executable,'-E','-B',str(reader),'--artifact',str(archive),'--artifact-id','17870152767','--artifact-sha256','14529bb4e7f291232374dd06f9ef81068d337c391b0f479a4ce441951a3c7f15','--run-metadata',str(ROOT/'original_provider_metadata.json'),'--source-commit','b442e540e72512834b27525570475f4d78a7ccde','--package',str(PACKAGE)]
for flag,name in [('proof-readback','incoming_profile_proof_readback.json'),('anchored-proof-readback','anchored_successor_proof_readback.json'),('reachable-proof-readback','reachable_cutoff_proof_readback.json'),('inactive-proof-readback','inactive_tail_proof_readback.json'),('profile-proof-readback','inactive_profile_proof_readback.json'),('reverse-proof-readback','reverse_profile_proof_readback.json')]:
    command.extend(['--'+flag,str(PACKAGE/name)])
command.extend(['--output',str(OUTPUT)])
ATTEMPT.mkdir(parents=True,exist_ok=False)
started={'schema':'p196-transition-image-original-preparation-reader-invocation-v1','status':'RUNNING','started_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'command':command,'source_commit':'b442e540e72512834b27525570475f4d78a7ccde','run_id':51842800549,'job_id':160277233950,'artifact_id':17870152767,'artifact_sha256':sha(archive),'reader_sha256':sha(reader),'staging_readback_sha256':sha(ROOT/'staging_readback.json'),'protected_before':before,'reader_invocations':1,'automatic_retry':False}
(ATTEMPT/'started.json').write_text(json.dumps(started,sort_keys=True,indent=2)+'\n')
t=time.monotonic()
error=None;code=None
with (ATTEMPT/'stdout.log').open('xb') as out,(ATTEMPT/'stderr.log').open('xb') as err:
    try:
        result=subprocess.run(command,cwd=STAGE,stdout=out,stderr=err,timeout=180,check=False)
        code=result.returncode
    except Exception as e:error={'type':type(e).__name__,'message':str(e)}
elapsed=time.monotonic()-t
after={r['path']:sha(STAGE/r['path']) for r in staging['files']}
receipt={**started,'status':'PASS' if code==0 and before==after else 'FAILURE','finished_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'exit_code':code,'error':error,'wall_seconds':elapsed,'protected_after':after,'protected_inputs_unchanged':before==after,'archive_sha256_after':sha(archive),'stdout_sha256':sha(ATTEMPT/'stdout.log'),'stderr_sha256':sha(ATTEMPT/'stderr.log'),'original_archive_acquisitions':1,'compiler_calls':0,'checker_calls':0,'proof_replays':0,'controls_replayed':0,'native_queries':0}
(ATTEMPT/'receipt.json').write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n')
print(json.dumps({'status':receipt['status'],'exit_code':code,'error':error,'wall_seconds':elapsed,'protected_inputs_unchanged':before==after,'reader_invocations':1,'receipt_sha256':sha(ATTEMPT/'receipt.json'),'stdout':(ATTEMPT/'stdout.log').read_text(),'stderr':(ATTEMPT/'stderr.log').read_text()}))
