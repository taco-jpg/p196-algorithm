from pathlib import Path
import json,hashlib,zipfile,re
R=Path(__file__).resolve().parent;P=R/'extracted';checks=[]
h=lambda b:hashlib.sha256(b).hexdigest()
def ck(n,v):checks.append({'check':n,'passed':bool(v)})
b=(R/'original_artifact.zip').read_bytes()
ck('exact archive',len(b)==17106777 and h(b)=='9b7eea02def1a546aaa27bee75ab8b5461d789e313137d401508838c36a30c04')
inventory=[]
with zipfile.ZipFile(R/'original_artifact.zip') as z:
 ck('60 unique members',len(z.namelist())==len(set(z.namelist()))==60)
 for n in z.namelist():
  data=z.read(n);q=Path(n);ck('original member '+n,not q.is_absolute() and '..' not in q.parts and '\\' not in n and (P/n).read_bytes()==data)
  inventory.append({'path':n,'bytes':len(data),'sha256':h(data)})
r=json.loads((P/'result.json').read_text());c=json.loads((P/'01-compile.json').read_text());m=json.loads((P/'packet-source/manifest.json').read_text())
before=json.loads((P/'before-bindings.json').read_text());after=json.loads((P/'after-bindings.json').read_text())
ck('origin',r['carrier_commit']=='89a9fe0a4afdc9456c23fd0f815fda957db192e6' and r['allocation']=='github-actions:51679592695:1')
ck('actual first compile failure',r['status']=='FAILED_OR_INCOMPLETE' and r['failure']=='RuntimeError: Actual native stage failed: 01-compile' and c['exit_code']==1 and not c['timed_out'] and c['error_class'] is None)
ck('one process and exact receipt',r['native_processes_started']==r['stages']==1 and r['stage_receipts']==[c])
ck('old execution zero',r['dependency_compilations']==r['dependency_replays']==0)
ck('strict command',c['command'][1:]==['-j1','-s65536','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true','-o','P196/K1WindowRetention/LoadedTables.olean','P196/K1WindowRetention/LoadedTables.lean'])
ck('actual resources',len(c['cpu_affinity'])==1 and c['policy']==m['policy'] and c['policy']['memory_bytes']==2147483648 and c['policy']['stage_wall_seconds']==30 and c['policy']['threads']==1)
raw=(P/'logs/01-compile.log').read_bytes();txt=raw.decode()
ck('exact raw log',h(raw)==c['log_sha256']=='d573c381a2792a2c5ef642e1fabc745db63df0c9fa72978d6cc254b1751dcb23')
ck('one precise residual',len(re.findall(r'(?m)^P196/.+: error:',txt))==1 and 'LoadedTables.lean:51:2: error: unsolved goals' in txt and '⊢ x % ↑m - ↑0 = x % ↑m' in txt)
ck('failed recovery axioms not accepted','sorryAx' in txt and r['imported_axioms'] is None)
ck('no replay audit or acceptance record',all(not(P/n).exists() for n in ['02-replay.json','03-imported-audit.json','loaded11-acceptance.json']))
ck('all before-after bindings equal',before==after and c['source_hashes']==before['sources'] and c['prior_objects']==before['objects'])
ck('seven sources six old objects',len(before['sources'])==7 and len(before['objects'])==6 and r['object_hashes']==before['objects'])
for v in m['expected_dependency_bindings']:
 stem=v['module'].replace('.','/');a=(P/'sources'/(stem+'.lean.txt')).read_bytes();o=(P/'objects'/(stem+'.olean')).read_bytes()
 ck('unchanged source '+v['module'],h(a)==v['source_sha256']==before['sources'][v['module']] and len(a)==v['source_bytes'])
 ck('unchanged object '+v['module'],h(o)==v['object_sha256']==before['objects'][v['module']] and len(o)==v['object_bytes'])
stem='P196/K1WindowRetention/LoadedTables'
ck('original target retained',h((P/'sources'/(stem+'.lean.txt')).read_bytes())==m['target']['sha256']=='01221bb6ec8633208270a7a36a4b4187db34dfa5674e6f74a3d6b0d6554598bb')
ck('no target object',not(P/'objects'/(stem+'.olean')).exists())
ck('unchanged full11 audit',h((P/'ImportedAudit.lean.txt').read_bytes())=='42a58e204bcb91c342baaf4e74a6408f6e495717499c3b4cb7e3f6332edd8cdf')
w=json.loads((P/'workflow-outcomes.json').read_text());ck('workflow outcomes',w['controls']=='success' and w['gate']=='failure' and w['carrier_commit']==r['carrier_commit'] and w['run_id']=='51679592695')
out={'schema':'p196-loaded11-original-failure-intake-v1','status':'PASS_FAILURE_EVIDENCE_INTAKE' if all(x['passed'] for x in checks) else 'FAIL_INTAKE','source_commit':r['carrier_commit'],'run_id':51679592695,'job_id':159751498194,'artifact_id':17805799774,'archive_bytes':len(b),'archive_sha256':h(b),'members':inventory,'checks':checks,'check_count':len(checks),'native_processes_in_original_run':1,'new_reviewer_native_processes':0,'accepted_new_endpoints':0,'remaining':'Resolve the one zero-subtraction proof residual without altering any declaration; retain this failed run and execute the same three-stage gate.'}
(R/'PARENT_FAILURE_REVIEW.json').write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':out['status'],'checks':len(checks),'failed':[x for x in checks if not x['passed']],'review_sha256':h((R/'PARENT_FAILURE_REVIEW.json').read_bytes())}))
if out['status']!='PASS_FAILURE_EVIDENCE_INTAKE':raise SystemExit(1)

