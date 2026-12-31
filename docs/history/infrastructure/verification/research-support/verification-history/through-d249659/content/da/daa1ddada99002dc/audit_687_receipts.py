from pathlib import Path
import hashlib,json
root=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root115-three-independent-native-v1')
checks=[]
def ck(n,b): checks.append({'name':n,'pass':bool(b)})
def pin(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
reg=json.loads((root/'stage/accepted.json').read_text())
expected={'BSixEightSevenFourthBound':('c570ae0ef4ec6dda75464a1412847f1213eab4df','309e4ae67915e23e71d983d9e8afe43e33046e8e',3,0)}
ck('one_target',{m.split('.')[-1] for m in reg}==set(expected));records=[]
for m,r in reg.items():
 n=m.split('.')[-1];s,a,f,p=expected[n];d=json.loads(Path(r['outcome']).read_text())
 ck(n+'.acceptance',d['status']=='SCOPED_RESEARCH_ACCEPTANCE' and d['module']==m)
 ck(n+'.source_audit',d['source']['git_blob']==s and d['audit']['git_blob']==a)
 ck(n+'.full_contracts',d['full_theorem_assertions']==f and len(d['definition_endpoints'])==p)
 ck(n+'.four_actions',d['all_actions']==4 and [x['name'] for x in d['actions']]==['strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit'])
 for k in ['source','audit','object','input_closure','control_manifest']:
  actual=pin(d[k]['path']);ck(n+'.'+k,all(actual[j]==d[k][j] for j in actual))
 for x in d['actions']:
  ck(n+'.'+x['name']+'.pass',x['status']=='passed' and x['exit_code']==0 and not x['wall_timeout'])
  ck(n+'.'+x['name']+'.limits',x['cpu_affinity']==[7] and x['cpu_limit_seconds']==1200 and x['wall_limit_seconds']==1200 and x['address_space_limit_bytes']==8589934592 and x['LEAN_NUM_THREADS']=='1')
  ck(n+'.'+x['name']+'.log',pin(x['log'])['sha256']==x['log_sha256'])
 ck(n+'.compiled_source',pin(d['actions'][0]['command'][-1])['git_blob']==s)
 ck(n+'.full_audit',pin(d['actions'][-1]['command'][-1])['git_blob']==a)
 ck(n+'.registry',r['source']==d['source'] and r['object']==d['object'])
 ck(n+'.axioms',set(d['axioms'])==set(d['endpoints']) and all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in d['axioms'].values()))
 ck(n+'.compiler',pin(d['actions'][0]['command'][0])['sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023')
 ck(n+'.checker',pin(d['actions'][1]['command'][0])['sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9')
 records.append({'module':m,'outcome':pin(r['outcome']),'object':d['object'],'actions':d['actions']})
report={'schema':'p196.root116.corrected687-admission.v1','reviewer':'/root','checks':checks,'passed':sum(c['pass'] for c in checks),'failed':sum(not c['pass'] for c in checks),'original_records':records,'accepted_before':[37,87,43,148],'accepted_after':[38,90,43,152],'count_order':['modules','full_theorems','expanded_predicate_bodies','successful_required_actions'],'reviewer_native_actions':0,'accepted_provider_rebuilds':0,'accepted_provider_replays':0,'original8810':'HOST_LOSS_UNKNOWN','p196':'UNRESOLVED'}
report['status']='ROOT_ADMITTED' if not report['failed'] else 'ROOT_RECEIPT_FINDING'
Path('/workspace/scratch/5c8c105226cc/root115/BOUND687_ROOT_ADMISSION.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'passed':report['passed'],'failed':report['failed'],'findings':[c for c in checks if not c['pass']]}))
