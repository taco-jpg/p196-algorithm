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
assert P['prior_native_history']==I['prior_native_history']
history=I['prior_native_history'];prior_path=Path(sys.argv[2]);prior=json.loads(prior_path.read_text())
match(prior_path,history['original_failed_aggregate'])
assert prior['status']=='FAILED_OR_INCOMPLETE' and prior['native_calls']==1
assert prior['source']['git_blob']==history['original_source']['git_blob']
assert history['selected_source']['git_blob']==I['selected']['source']
assert I['charged_active_before']==P['charged_active_before']==prior['cumulative_scope_active_seconds']
assert I['charged_cleanup_before']==P['charged_cleanup_before']==prior['cumulative_scope_cleanup_seconds']
assert history['Root_observed_repaired_source_native_calls']==0 and history['no_rejected_partial_product_reused'] is True
result={'schema':'p196-root832-repaired-target-preparation-physical-review247-v1','observed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'PASS_DATA_ONLY','source':source,'audit':audit,'support':support,'runtime':run,'input':ident(b/'INPUT.json'),'plan':ident(b/'NATIVE_PLAN.json'),'runner':ident(b/'RUN_NATIVE.py'),'capture':ident(b/'STANDALONE_STAGE_CAPTURE.py'),'filesystem_device':b.stat().st_dev,'missing_native_paths':absent,'module':I['module'],'full_examples':I['combined_audit_examples'],'full_arguments':I['total_audit_arguments'],'source_query_order':I['compile_expected'],'audit_query_order':I['expected'],'bounds':P['bounds'],'source_nodes':P['source_nodes'],'source_edges':P['source_edges'],'provider_native_calls':0,'native_calls':0,'current_PREPARE_calls':1,'independent_source_peer':I['peer_review_blob'],'reviewer':'Root832','independent_preparation_review':False}
print(json.dumps(result,indent=2))
