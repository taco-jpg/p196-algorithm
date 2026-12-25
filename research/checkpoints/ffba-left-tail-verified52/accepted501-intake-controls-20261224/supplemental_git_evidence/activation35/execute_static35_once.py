from pathlib import Path
import hashlib,json,subprocess,sys,time
R=Path(__file__).resolve().parent
O=R/'controller35_root_review'
marker=O/'local_static_execution.json'
assert not marker.exists(),'Existing execution record: inspect it; do not replay blindly'
adopt=json.loads((O/'actual_publication_adoption.json').read_text())
assert adopt['status']=='PASS_EXACT_PUBLISHED_CHECKOUT_ASSEMBLED'
checkout=R/'controller35_static_checkout'
script=checkout/'research/checkpoints/ffba-left-tail-verified52/completion35-hosted-20261224/validate_static.py'
assert hashlib.sha256(script.read_bytes()).hexdigest()=='bd46ed438660c7504cda7bdd8f7fcf69bb1e87ec7428b3255f4c8731736a4baf'
cmd=[sys.executable,str(script),'--checkout',str(checkout),'--output',str(O/'local_static_validation.json')]
record={'schema':'p196-completion35-root-local-metadata-execution/v1','execution_location':'LOCAL_NATIVE_PYTHON','status':'STARTED','command':cmd,'validator_invocations':1,'candidate_commit':adopt['controller_commit'],'compiler_calls':0,'checker_calls':0,'archive_reads':0,'full_intake_calls':0,'p196_decided':False}
marker.write_text(json.dumps(record,indent=2)+'\n')
t=time.monotonic()
with (O/'local_static_validation.log').open('wb') as log:
 result=subprocess.run(cmd,stdout=log,stderr=subprocess.STDOUT,timeout=180,check=False)
record.update(status='PASS' if result.returncode==0 else 'FAILED',returncode=result.returncode,elapsed_seconds=time.monotonic()-t,log_sha256=hashlib.sha256((O/'local_static_validation.log').read_bytes()).hexdigest())
marker.write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record,indent=2));print((O/'local_static_validation.log').read_text())
raise SystemExit(result.returncode)
