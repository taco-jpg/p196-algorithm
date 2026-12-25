#!/usr/bin/env python3
"""Run the frozen blocking validator once, with additional peer audit guards."""
from pathlib import Path
import contextlib,datetime,hashlib,io,json,runpy,sys,time,traceback
sys.dont_write_bytecode=True
E=Path('/tmp/p196_completion28_peer_review_cf685837')
C=E/'checkout'
V=C/'research/checkpoints/ffba-left-tail-verified52/completion28-hosted-20261224/validate_static.py'
OUT=E/'positive_validator_raw_report.json'
assert not OUT.exists(),'Do not silently repeat the peer validator'
attempts=[]
def audit(event,args):
    if event in {'subprocess.Popen','os.system','os.posix_spawn','os.exec','socket.connect','socket.bind','socket.getaddrinfo'}:
        attempts.append({'event':event,'detail':str(args)[:250]})
        raise RuntimeError('Peer metadata review forbids process/network action: '+event)
    if event=='open' and args and isinstance(args[0],(str,bytes)):
        p=str(args[0])
        if p.endswith(('.olean','.ilean','.o','.a','.so','.zip','.gz')):
            attempts.append({'event':'object_or_archive_read','path':p})
            raise RuntimeError('Peer metadata review forbids object/archive access')
sys.addaudithook(audit)
raw=V.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='772dac79805e2a5107bd03b8ed89a36038fd883ae7bb22a1df38a5d4006e7e90'
started=datetime.datetime.now(datetime.timezone.utc).isoformat()
clock=time.monotonic()
stdout=io.StringIO(); stderr=io.StringIO(); exit_code=0
saved_argv=sys.argv
try:
    sys.argv=[str(V),'--checkout',str(C),'--output',str(OUT)]
    with contextlib.redirect_stdout(stdout),contextlib.redirect_stderr(stderr):
        runpy.run_path(str(V),run_name='__main__')
except BaseException:
    exit_code=1
    traceback.print_exc(file=stderr)
finally:
    sys.argv=saved_argv
(E/'positive_validator.stdout.log').write_text(stdout.getvalue())
(E/'positive_validator.stderr.log').write_text(stderr.getvalue())
report=json.loads(OUT.read_text()) if OUT.is_file() else None
result={
 'schema':'completion28-peer-native-validator-execution/v1',
 'status':'PASS' if exit_code==0 and not attempts else 'FAILED',
 'execution_context':'LOCAL_NATIVE_METADATA_ONLY',
 'script_executed':'exact frozen validate_static.py through runpy.run_path in this local native Python process',
 'validator_execution_count':1,'exit_code':exit_code,
 'started_utc_host_clock':started,'elapsed_seconds':time.monotonic()-clock,
 'validator_sha256':hashlib.sha256(raw).hexdigest(),
 'raw_report_sha256':hashlib.sha256(OUT.read_bytes()).hexdigest() if OUT.is_file() else None,
 'raw_stdout_sha256':hashlib.sha256(stdout.getvalue().encode()).hexdigest(),
 'raw_stderr_sha256':hashlib.sha256(stderr.getvalue().encode()).hexdigest(),
 'raw_status':None if report is None else report.get('status'),
 'raw_execution_kind':None if report is None else report.get('execution_kind'),
 'label_interpretation':'Inherited HOSTED labels in the unmodified raw report do not describe this local invocation; no hosted validation run is claimed.',
 'additional_audit_guards':['subprocess/process spawning','network connections and DNS','proof objects and archive reads'],
 'forbidden_attempts':attempts,
 'prepare_calls':0,'read_intake_calls':0,'accepted_rows_calls':0,
 'compiler_calls':0,'checker_calls':0,'artifact_downloads':0,'numeric_queries':0,
 'accepted_proof_reruns':0,'object_bytes_read':0,'branch_or_ref_updates':0,
 'p196_decided':False}
(E/'positive_validator_execution.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps(result,indent=2))
assert exit_code==0 and not attempts
assert report['status']=='PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE'

