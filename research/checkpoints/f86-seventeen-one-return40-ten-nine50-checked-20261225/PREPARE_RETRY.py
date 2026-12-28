from pathlib import Path
from decimal import Decimal
import json,hashlib,os,shutil
root=Path(__file__).resolve().parent
old=json.loads((root/'reference/BEFORE_INPUT_BINDINGS.json').read_text())
new=json.loads((root/'INPUT_BINDINGS.json').read_text())
checks=[]
def check(name,ok):
 checks.append({'name':name,'pass':bool(ok)})
 assert ok,name
def pin(p):
 p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
 return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
check('exact95-module-order',len(new['objects'])==95 and [x['module'] for x in old['objects']]==[x['module'] for x in new['objects']])
check('exact98-receipt-origins',[x['receipt_origins'] for x in old['objects']]==[x['receipt_origins'] for x in new['objects']] and sum(len(x['receipt_origins']) for x in new['objects'])==98)
check('all95-bindings-permissions-original-locators-exact',all(a['binding']==b['binding'] and a['permissions']==b['permissions'] and a['original_path']==b['original_path'] for a,b in zip(old['objects'],new['objects'])))
for a,b in zip(old['objects'],new['objects']):
 p=Path(b['path']);p.parent.mkdir(parents=True,exist_ok=True)
 assert not p.exists(),str(p)
 try:os.link(a['path'],p)
 except OSError:shutil.copyfile(a['path'],p);os.chmod(p,b['permissions'])
 assert pin(p)==b['binding'] and p.stat().st_mode&0o777==b['permissions'],str(p)
check('95-whole-physical-restorations-exact',True)
check('runtime1476-map-exact',old['runtime_and_standard']==new['runtime_and_standard'] and len(new['runtime_and_standard'])==1476)
for r in new['runtime_and_standard']:
 p=Path(r['path'])
 assert pin(p)=={k:r[k] for k in ['bytes','sha256','git_blob_sha1','mode']} and p.stat().st_mode&0o777==r['permissions'],str(p)
check('runtime1476-current-physical-identities-exact',True)
for name,r in new['sources'].items():
 p=Path(r['path']);os.chmod(p,r['permissions'])
 assert pin(p)==r['binding'] and p.stat().st_mode&0o777==r['permissions'],name
check('four-current-source-files-exact',True)
check('three-other-sources-exact',all(new['sources'][k]['binding']==old['sources'][k]['binding'] for k in ['generic_audit','source','audit']))
check('source-current-complete-locators',new['source_commit']=='b483954f9d022742edf3520f63a86ba3e0846751' and new['source_readback']=='3d4c1e75cca62fee9b1d99631c1ed6f282be2c37' and new['source_root']=='research/checkpoints/f86-ten-nine50-redundant-simp-source-20261225')
sd=json.loads((root/'repair_source/SOURCE_DELTA.json').read_text())
a=(root/'repair_source/reference/BeforeGenericSource.lean').read_text()
b=(root/'source/ThreeTwelveTenSamePredecessorReturn.lean').read_text()
op=sd['operations'][0]
check('one-current-source-forward-inverse',len(sd['operations'])==1 and a.count(op['before'])==1 and b.count(op['after'])==1 and a.replace(op['before'],op['after'])==b and b.replace(op['after'],op['before'])==a)
d=json.loads((root/'RUNNER_DELTA.json').read_text())
a=(root/'reference/BEFORE_RUNNER.py').read_text();b=(root/'verify_six_stages.py').read_text()
for op in d['operations']:
 assert a.count(op['before'])==1
 a=a.replace(op['before'],op['after'])
check('two-current-runner-operations',a==b and len(d['operations'])==2)
for op in reversed(d['operations']):
 assert a.count(op['after'])==1
 a=a.replace(op['after'],op['before'])
check('whole-runner-inverse',a==(root/'reference/BEFORE_RUNNER.py').read_text())
check('six-stage-order-and-imports-exact',new['component_order']==old['component_order'] and new['component_imports']==old['component_imports'] and new['explicit_imports']==old['explicit_imports'])
closed=json.loads((root/'history/SECOND_FAILED_LEAN_VERIFICATION.json').read_text())
check('exact-closed-second-attempt',closed['status']=='FAILED' and len(closed['stages'])==1 and closed['stages'][0]['returncode']==1 and closed['generated_objects']=={} and closed['current_charge_seconds']=='25.018492575')
history=json.loads((root/'PRIOR_ATTEMPT_HISTORY.json').read_text())
check('all-cost-preserved',history['prior_consumed_seconds']=='725.6816384649926' and Decimal(history['previous_consumed_seconds'])+Decimal(closed['current_charge_seconds'])==Decimal(history['prior_consumed_seconds']) and history['cost_reset'] is False)
check('disabled',json.loads((root/'DISABLED_AUTHORITY.json').read_text())['native_enabled'] is False)
for n in ['ACTIVATION_CONSUMED.json','LEAN_VERIFICATION.json','PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json']:
 assert not (root/n).exists(),n
for n in new['component_order']:assert not (root/'objects'/(n+'.olean')).exists(),n
check('no-retry-activation-or-result',True)
report={'schema':1,'status':'PASS_CURRENT_DISABLED_ONE_LINE_RETRY_PREPARATION','passed':len(checks),'failed':0,'checks':checks,'physical_objects':95,'receipt_origins':98,'runtime_entries':1476,'source_files':4,'runner_inverse_groups':2,'native_processes':0,'historical_author_suites_rerun':0,'accepted_parent_replays':0,'prior_consumed_seconds':'725.6816384649926'}
(root/'PREPARATION_DATA_REPORT.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='checks'}))
