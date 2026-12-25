#!/usr/bin/env python3
"""One actual normal held CLI; inherited environment and no stubs."""
from pathlib import Path
import argparse,datetime,hashlib,json,os,subprocess,sys,time
root=Path('/workspace/scratch/6c01021eb5e1')
p=argparse.ArgumentParser();p.add_argument('kind',choices=['growth']);args=p.parse_args()
name='growth_zero_four_hosted'
case_name='growth_zero_four_normal_held_preflight_01'
packet=root/name;case=root/'work'/case_name
pins=json.loads((packet/'pins.json').read_text())
assert pins['preparation_hold'] is True and pins['release_reference'] is None
case.mkdir(exist_ok=False)
command=[sys.executable,'-B',str(packet/'controller.py'),'--pins',str(packet/'pins.json'),
         '--work',str(case/'work'),'--output',str(case/'evidence')]
record={'command':command,'cwd':str(root),'environment_policy':'Actual inherited environment; no overrides',
    'observed_host_markers':{k:os.environ.get(k) for k in ['GITHUB_ACTIONS','GITHUB_RUN_ID','GITHUB_RUN_ATTEMPT']},
    'controller_sha256':hashlib.sha256((packet/'controller.py').read_bytes()).hexdigest(),
    'pins_sha256':hashlib.sha256((packet/'pins.json').read_bytes()).hexdigest(),
    'started_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'validate_only':False,'controller_constructor_and_main':True,'stubs_or_monkeypatches':False}
(case/'invocation.json').write_text(json.dumps(record,indent=2,sort_keys=True)+'\n')
started=time.monotonic()
result=subprocess.run(command,cwd=root,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=60,check=False)
(case/'stdout.log').write_bytes(result.stdout);(case/'stderr.log').write_bytes(result.stderr)
record.update(returncode=result.returncode,elapsed_seconds=time.monotonic()-started,
              finished_at_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
receipt=case/'evidence/receipt.json'
if receipt.exists():
    b=receipt.read_bytes();actual=json.loads(b)
    record.update(receipt_bytes=len(b),receipt_sha256=hashlib.sha256(b).hexdigest(),status=actual.get('status'),
        native_counters={k:actual.get(k) for k in ['native_processes_started','target_compilations','target_replays',
            'imported_audits','dependency_compilations','dependency_replays']},
        fresh_work_entries=[x.name for x in (case/'work').iterdir()])
(case/'invocation.json').write_text(json.dumps(record,indent=2,sort_keys=True)+'\n')
print(json.dumps(record,indent=2,sort_keys=True))
sys.exit(0 if result.returncode==2 and record.get('status')=='HELD_NO_NATIVE' and
         all(v==0 for v in record.get('native_counters',{}).values()) and record.get('fresh_work_entries')==[] else 1)
