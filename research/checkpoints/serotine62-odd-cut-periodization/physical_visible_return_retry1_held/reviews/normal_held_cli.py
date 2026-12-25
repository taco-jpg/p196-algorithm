from pathlib import Path
import subprocess,json,datetime,hashlib
root=Path('/workspace/scratch/6c01021eb5e1')
packet=root/'physical_visible_return_retry1_held'
base=root/'work/physical_retry1_normal_held_preflight_01'
assert not base.exists()
base.mkdir()
command=['python3','-B',str(packet/'controller.py'),'--pins',str(packet/'pins.json'),
         '--work',str(base/'work'),'--output',str(base/'evidence')]
start=datetime.datetime.now(datetime.timezone.utc).isoformat()
with (base/'stdout.log').open('wb') as out,(base/'stderr.log').open('wb') as err:
 result=subprocess.run(command,cwd=str(root),stdout=out,stderr=err)
finish=datetime.datetime.now(datetime.timezone.utc).isoformat()
def item(p):
 b=p.read_bytes();return {'file':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
rec={'schema':'p196-r62-physical-selective-normal-held-cli-v1','command':command,
     'started_at_utc':start,'finished_at_utc':finish,'exit_code':result.returncode,
     'controller':item(packet/'controller.py'),'pins':item(packet/'pins.json'),
     'stdout':item(base/'stdout.log'),'stderr':item(base/'stderr.log'),
     'normal_constructor_main_and_preflight_used':True,'validate_only':False,
     'host_environment_spoofed':False,'acceptance_methods_stubbed':False}
receipt=base/'evidence/receipt.json'
if receipt.exists():
 rec['receipt']=item(receipt);rec['actual_receipt']=json.loads(receipt.read_text())
(base/'invocation.json').write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(rec))
