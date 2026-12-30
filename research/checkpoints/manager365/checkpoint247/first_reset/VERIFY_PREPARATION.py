from pathlib import Path
import json,hashlib,os,stat,datetime,sys
b=Path(sys.argv[1]).resolve();P=json.loads((b/'NATIVE_PLAN.json').read_text());I=json.loads((b/'INPUT.json').read_text())
def ident(p):
 p=Path(p);d=p.read_bytes();s=p.stat();return {'path':str(p),'bytes':len(d),'sha256':hashlib.sha256(d).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest(),'mode':stat.S_IMODE(s.st_mode),'device':s.st_dev,'inode':s.st_ino}
def match(p,w):
 x=ident(p);assert all(x[k]==w[k] for k in ('bytes','sha256','git_blob'));return x
support=[]
for r in P['support']:
 x=match(r['origin']['path'],r['origin']);y=match(r['destination']['path'],r['destination']);assert x['inode']==y['inode'] and x['device']==y['device'];support.append({'module':r['module'],'extension':r['extension'],'origin':x,'destination':y})
run=[match(r['path'],r) for r in P['runtime']]
source=match(P['source']['path'],P['source']);audit=match(P['audit']['path'],P['audit'])
absent=['attempts','NATIVE_RESULT.json','ACTIVATION.json','stage_authorizations','stage_acknowledgements']
for n in absent:assert not (b/n).exists()
for j in P['jobs']:
 for p in j['outputs']:assert not Path(p).exists()
assert I['source']==Path(P['source']['path']).read_text() and I['audit']==Path(P['audit']['path']).read_text()
assert [j['kind'] for j in P['jobs']]==['compile','official_default_replay','full_imported_audit']
assert P['jobs'][1]['argv']==[str(b.parent/'runtime36/checker/.lake/build/bin/lean4checker'),I['module']]
assert len(P['support'])==I['support_files']
assert P['task']==I['claim']['task'] and P['task']['agentNumber']==832
assert I['charged_active_before']==0 and I['charged_cleanup_before']==0
assert P['prior_native_history']==I['prior_native_history']
history=I['prior_native_history']
assert history==[] or (isinstance(history,dict) and history.get('Root_selected_native_calls')==0 and history.get('selected_source',{}).get('git_blob')==I['selected']['source'])
assert I['module']=='P196.Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetCore'
assert I['selected']['source']=='d9df36da756607ce578540e4859018862a5fd0b8'
assert I['selected']['audit']=='a00d319c14446ac829c329309fb228e37b19584c'
assert len(P['support'])==13 and P['source_nodes']==6 and P['source_edges']==6
assert I['combined_audit_examples']==3 and I['total_audit_arguments']==52
parent_path=Path('/workspace/scratch/da84c8fe8002/recovery247/ancestry_repair/native/NATIVE_RESULT.json')
parent_identity=match(parent_path,history['provider_family_history_preserved'])
parent=json.loads(parent_path.read_text())
assert parent['status']=='PASS' and parent['native_calls']==3
assert history['provider_family_active_seconds']==parent['cumulative_scope_active_seconds']
assert history['provider_family_cleanup_seconds']==parent['cumulative_scope_cleanup_seconds']
assert history['provider_calls_not_recharged_to_new_module'] is True
assert {x['git_blob'] for x in parent['retained_products'][:2]} <= {r['destination']['git_blob'] for r in P['support']}
assert os.statvfs(b).f_bavail * os.statvfs(b).f_frsize >= 128*1024*1024
result={'schema':'p196-root832-first-reset-physical-review247-v1','observed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'PASS_DATA_ONLY','source':source,'audit':audit,'support':support,'runtime':run,'input':ident(b/'INPUT.json'),'plan':ident(b/'NATIVE_PLAN.json'),'runner':ident(b/'RUN_NATIVE.py'),'capture':ident(b/'STANDALONE_STAGE_CAPTURE.py'),'filesystem_device':b.stat().st_dev,'missing_native_paths':absent,'module':I['module'],'full_examples':I['combined_audit_examples'],'full_arguments':I['total_audit_arguments'],'source_query_order':I['compile_expected'],'audit_query_order':I['expected'],'bounds':P['bounds'],'source_nodes':P['source_nodes'],'source_edges':P['source_edges'],'provider_native_calls':0,'native_calls':0,'current_PREPARE_calls':1,'independent_source_peer':I['peer_review_blob'],'reviewer':'Root832','independent_preparation_review':False}
print(json.dumps(result,indent=2))
