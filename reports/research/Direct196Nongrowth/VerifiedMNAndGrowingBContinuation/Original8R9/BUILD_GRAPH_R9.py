import copy,hashlib,json,re
from pathlib import Path
out=Path(__file__).parent
base=out.parent.parent
prior=base/'closure-updates/after-fifth-fast-membership/CLOSURE_R8.json'
def pin(p):
 n=p.stat().st_size;h=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b);g.update(b)
 return {'path':str(p),'bytes':n,'sha256':h.hexdigest(),'git_blob':g.hexdigest()}
old=json.loads(prior.read_text());assert pin(prior)['git_blob']=='24989cc48809789e519784db9bc49aaf0e38e186'
(out/'R8.exact.json').open('x').write(prior.read_text())
history={'status':'METADATA_ASSERTION_FAILURE_PRESERVED','observed_failure':'AssertionError at transient script line 8 before any output graph was written','incorrect_expectation':'SOURCE_INDEX FourEarlierSecondIFiniteCertificate raw body was expected to be ffbe8853eae1332fba66d2d156756a090ac144c0','actual_held_selection':'3abf33756097360b7550dd334108ceb28c53fd87','scope':'The held SOURCE_INDEX was already corrected; R8 still named the historical source.','exact_transient_script_saved':False,'failure_record_source':'retained session execution history','native_calls':0,'source_edits':0,'mathematical_comparisons':0}
(out/'HISTORY.metadata-assertion.json').open('x').write(json.dumps(history,indent=2)+'\n')
g=copy.deepcopy(old);g['parent_r8']=pin(prior)
newcuts=[]
for short in ['GrowingPreviousNineOneBackInlet','FourGrowingPredecessors']:
 root=base/'modules'/short/'attempt-0001';rp=root/'RESULT.json';r=json.loads(rp.read_text())
 assert r['status']=='THREEPASS_EXACT_SELECTED_TARGET' and len(r['stages'])==3 and all(x['status']=='PASS' for x in r['stages'])
 op=pin(Path(r['outputs']['olean']['path']));assert op['sha256']==r['outputs']['olean']['sha256']
 newcuts.append({'module':r['module'],'authority':{'module':r['module'],'source':r['selected']['source'],'audit':r['selected']['audit'],'object':op,'authority':pin(rp),'status':r['status'],'active_seconds':r['active_seconds'],'cleanup_seconds':r['cleanup_seconds'],'native_attempts':1,'native_stages':3,'bounded_history_qualification':'UNKNOWN_NOT_RESET; no global zero-history claim','complete_native_capsule':'4ddb2169210d7c4ed4fd0116c2a0e7e1f09c00af'}})
rp=base/'recovered/neighbor-five-rank-accepted/RECOVERY.json';rr=json.loads(rp.read_text())
assert rr['new_native_calls']==0 and rr['inverse_or_certificate_replay']==0
assert pin(Path(rr['object']['path']))['sha256']==rr['object']['sha256']
newcuts.append({'module':rr['module'],'authority':{'module':rr['module'],'source':rr['source'],'audit':rr['audit'],'object':rr['object'],'authority':rr['authority_result'],'recovery':pin(rp),'status':'EXACT_EXISTING_ACCEPTED_SOURCE_OBJECT_RECOVERED','new_native_calls':0,'historical_active_seconds':rr['historical_active_seconds'],'current_runtime_execution':0,'complete_recovery_capsule':'4ddb2169210d7c4ed4fd0116c2a0e7e1f09c00af'}})
removed={x['module'] for x in newcuts};oldnodes=g['unaccepted_source_nodes_in_dependency_order'];removed_rows=[{'index':i,'row':x} for i,x in enumerate(oldnodes) if x['module'] in removed]
assert len(removed_rows)==3 and not removed.intersection(x['module'] for x in g['verified_cut_boundaries'])
g['unaccepted_source_nodes_in_dependency_order']=[x for x in oldnodes if x['module'] not in removed]
g['verified_cut_boundaries']+=newcuts
idx=json.loads((base/'SOURCE_INDEX.json').read_text());name='P196.Direct196Nongrowth.FourEarlierSecondIFiniteCertificate';selected=idx[name];raw=selected['raw'].encode();git=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
assert git==selected['pin']['git_blob']=='3abf33756097360b7550dd334108ceb28c53fd87'
node=next(x for x in g['unaccepted_source_nodes_in_dependency_order'] if x['module']==name);oldpin=copy.deepcopy(node['source']);assert oldpin['git_blob']=='ffbe8853eae1332fba66d2d156756a090ac144c0'
assert re.findall(r'^import\s+(\S+)',selected['raw'],re.M)==node['imports']
node['source']=copy.deepcopy(selected['pin']);node['selected_source_history']={'historical':oldpin,'status':'ALREADY_SELECTED_SOURCE_RECOVERED_FROM_HELD_INDEX_NO_NEW_PROOF','existing_peer_binding':'bcadc5053991dbbe6cc7b030d6e99dc7ba837c21','new_source_changes':0,'native_calls':0}
(out/'FourEarlierSecondIFiniteCertificate.selected.lean').open('x').write(selected['raw'])
verified={x['module'] for x in g['verified_cut_boundaries']};nodes=g['unaccepted_source_nodes_in_dependency_order']
g['immediate_frontier']=[copy.deepcopy(x) for x in nodes if all(y in verified for y in x['imports'])]
g['counts']={'known_unaccepted':len(nodes),'verified_cut_boundaries':len(verified),'missing_exact_source_names':len(g['missing_exact_source_names'])}
assert g['counts']=={'known_unaccepted':58,'verified_cut_boundaries':27,'missing_exact_source_names':3}
g['delta_summary']={'removed_unaccepted_nodes':sorted(removed),'new_exact_threepass_targets':2,'existing_accepted_rank_recovery':1,'new_graph_native_calls':0,'source_index_metadata_correction':name,'no_source_or_public_type_changes':True,'prior_failure_preserved':'HISTORY.metadata-assertion.json'}
g['graph_update_native_calls']=0
(out/'CLOSURE_R9.json').open('x').write(json.dumps(g,indent=2)+'\n')
delta={'parent':pin(prior),'successor':pin(out/'CLOSURE_R9.json'),'removed_rows':removed_rows,'appended_cut_boundaries':newcuts,'source_metadata_replacement':{'module':name,'before':oldpin,'after':selected['pin']},'exact_inverse':'The full unchanged R8.exact.json is included; source and object proof bodies are not edited.','native_comparisons':0,'replayed_old_proofs':0}
(out/'DELTA_R8_R9.json').open('x').write(json.dumps(delta,indent=2)+'\n')
print(json.dumps({'graph':pin(out/'CLOSURE_R9.json'),'counts':g['counts'],'frontier':[x['module'] for x in g['immediate_frontier']],'new_graph_native_calls':0}))
