import hashlib,json,pathlib,re

W=pathlib.Path('/workspace/scratch/494839441414')
F=W/'semantic_terminal79_finite_preparation/generated_attempt01'
R=W/'semantic_terminal79_consequences_review'
O=W/'semantic_terminal79_combined129_projection'
O.mkdir(parents=True,exist_ok=True)
NS='W20ScalarT240.Terminal65FourPrefixThrough79'
def read(p):return json.loads(p.read_text())
def pin(p):
 b=p.read_bytes();return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def write(n,v):
 p=O/n;p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n');return pin(p)
def flat(p):return pin(p)
source_index=read(F/'SOURCE_INDEX.json');old_graph=read(F/'COMPLETE_IMPORT_GRAPH.json')
rows=[]
for name in ['Guards','CertificateConsumer']:
 module='P196.W20ScalarT240.Terminal65FourPrefixThrough79'+name
 p=F/('dependencies/source/'+module.replace('.','/')+'.lean.txt');t=p.read_text()
 prints=re.findall(r'(?m)^#print axioms (\S+)',t)
 rows.append({'module':module,'source':pin(p),'stored_source':'source/'+module.replace('.','/')+'.lean.txt','namespace':NS,'imports':re.findall(r'(?m)^import (\S+)',t),'prior_status':'NOT_INVOKED','source_print_commands':['#print axioms '+x for x in prints],'printed_declarations':[NS+'.'+x for x in prints],'source_reviews':[flat(F/'prior/source_control/SOURCE_REVIEW.json')],'source_peer_status':'PASS_SOURCE_MATH_API_NATIVE_NOT_INVOKED'})
by_module={x['module']:x for x in source_index['files']}
for module in source_index['build_order']:
 x=by_module[module]
 rows.append({'module':module,'source':{k:x[k] for k in ['git_blob','bytes','sha256']},'stored_source':x['path'],'namespace':NS,'imports':x['imports'],'prior_status':'NOT_INVOKED','source_print_commands':x['print_commands'],'printed_declarations':x['printed_declarations'],'source_reviews':[flat(F/'peer/finite/REVIEW.json')],'source_peer_status':'PASS_SOURCE_MATH_API_NATIVE_NOT_INVOKED'})
module='P196.W20ScalarT240.Terminal65FourPrefixThrough79Consequences';p=R/('source/'+module.replace('.','/')+'.lean.txt');t=p.read_text();names=re.findall(r'(?m)^#print axioms (\S+)',t)
rows.append({'module':module,'source':pin(p),'stored_source':'source/'+module.replace('.','/')+'.lean.txt','namespace':NS,'imports':re.findall(r'(?m)^import (\S+)',t),'prior_status':'NOT_INVOKED','source_print_commands':['#print axioms '+x for x in names],'printed_declarations':[NS+'.'+x for x in names],'source_reviews':[flat(R/'REVIEW.json')],'source_peer_status':'PASS_SOURCE_MATH_API_NATIVE_NOT_INVOKED'})
assert len(rows)==129 and len({r['module'] for r in rows})==129
assert sum(len(r['printed_declarations']) for r in rows)==1029
assert all(r['namespace']==NS and r['prior_status']=='NOT_INVOKED' for r in rows)
for r in rows:r['axiom_commands']=r['printed_declarations'];r['planned_fully_qualified_print_commands']=['#print axioms '+x for x in r['printed_declarations']]
imports={**old_graph['imports'],module:rows[-1]['imports']}
assert len(imports)==185
selected={r['module'] for r in rows};earlier=set(imports)-selected
for r in rows:
 assert r['imports']==imports[r['module']]
 assert all(x in earlier or x in old_graph['external'] for x in r['imports'])
 earlier.add(r['module'])
visited=set();active=set()
def visit(m):
 if m in old_graph['external']:return
 assert m in imports and m not in active
 if m in visited:return
 active.add(m)
 for n in imports[m]:visit(n)
 active.remove(m);visited.add(m)
visit(module);assert visited==set(imports)
originals=old_graph['exact55_original_records'];assert len(originals)==55
late=old_graph['LateForward_source'];assert set(imports)-selected=={r['module'] for r in originals}|{late['module']}
prereq={'module':late['module'],'source':late['source'],'status':'NATIVE65_ACTIVATED_INDIVIDUAL_OUTCOME_UNOBSERVED','inherited_native103_status':'UNKNOWN','original_invocation_status':'NOT_ESTABLISHED_FROM_NATIVE103_CUSTODY','required_before_original_reuse':['Exact Native65 source success observed by Runtime','Original object custody and full bounded verification supplied by Runtime'],'historical_descriptor':late,'historical_outcome_record':old_graph['LateForward_original_history'],'no_retry_or_acceptance_inferred':True}
counts={'selected_new_sources':129,'retained_original_records':55,'unresolved_current_native65_source_prerequisites':1,'full_graph_nodes':185,'selected_prints':1029,'all_selected_prior_status':'NOT_INVOKED'}
projection=write('SOURCE_PROJECTION.json',{'schema':'p196-terminal79-129-source-only-projection-v1','status':'SOURCE_PEER_CLOSED_DEPENDENCY_CUSTODY_PENDING_NO_NATIVE_FREEZE','counts':counts,'subjects':rows,'build_order':[r['module'] for r in rows],'namespace':NS,'source_origin':'Exact final finite126 packet plus two original conditional suppliers and independently reviewed root consequences.','source_packets':{'finite126_index':flat(F/'INDEX.json'),'finite126_handoff':flat(F/'HANDOFF.json'),'finite126_publication':flat(F/'PUBLICATION.json'),'consequences_index':flat(R/'INDEX.json'),'consequences_handoff':flat(R/'HANDOFF.json'),'consequences_publication':flat(R/'PUBLICATION.json')},'dependency_prerequisite':prereq,'qualifications':['No controller, restoration or native scope is frozen by this metadata projection.','No Native65 success, object custody, Native103 invocation or Native195 outcome is inferred.','The 129 selected sources exclude LateForward; it is a separately observed dependency prerequisite.','Physical module names differ from the shared theorem namespace. All1029 printed declaration names are explicit.'],'actions':{'source_generation':0,'source_re_review':0,'queries':0,'Lean_invocations':0,'original_acquisitions':0,'ref_actions':0}})
graph=write('COMPLETE_IMPORT_GRAPH.json',{'schema':'p196-terminal79-129-complete-import-graph-v1','status':'SOURCE_ONLY_DEPENDENCY_CUSTODY_PENDING','nodes':185,'root_module':module,'imports':imports,'external':old_graph['external'],'exact55_original_records':originals,'source_prerequisite':prereq,'selected129_sources':rows,'source_projection':projection,'inherited_exact_graph':flat(F/'COMPLETE_IMPORT_GRAPH.json'),'qualification':'The previous184-node graph is retained exactly; only the single consequences module and its exact Actual import are appended. No original status was changed.'})
manifest=write('MANIFEST.json',{'schema':'p196-terminal79-129-source-ready-manifest-v1','status':'SOURCE_PEER_CLOSED_DEPENDENCY_CUSTODY_PENDING_NO_NATIVE_FREEZE','source_projection':projection,'graph':graph,'counts':counts,'source_peers':{'conditional':flat(F/'prior/source_control/SOURCE_REVIEW.json'),'finite126':flat(F/'peer/finite/REVIEW.json'),'consequences':flat(R/'REVIEW.json')},'data_peer':flat(F/'prior/data_review/REVIEW.json'),'original_census':read(F/'SOURCE_GENERATION_RECEIPT.json')['provenance'],'dependency_prerequisite':prereq,'actions':{'source_mutations':0,'queries':0,'Lean_invocations':0,'native_scope_changes':0}})
physical=[{'path':r['stored_source'],**r['source'],'custody':'EXACT_SOURCE_FULL_REMOTE_READBACK_ALIAS'} for r in rows]
for root,prefix in [(F,'packets/finite126'),(R,'packets/consequences')]:
 idx=read(root/'INDEX.json')
 for x in idx['files']:
  physical.append({'path':prefix+'/'+x['path'],**{k:x[k] for k in ['git_blob','bytes','sha256']},'custody':'COMPLETE_CLOSED_PACKET_ALIAS'})
 for n in ['INDEX.json','HANDOFF.json','PUBLICATION.json']:physical.append({'path':prefix+'/'+n,**pin(root/n),'custody':'COMPLETE_CLOSED_PACKET_DESCRIPTOR_ALIAS'})
local=[{'path':n,**pin(O/n)} for n in ['build_projection.py','SOURCE_PROJECTION.json','COMPLETE_IMPORT_GRAPH.json','MANIFEST.json']]
physical+=local
assert len({x['path'] for x in physical})==len(physical)
index=write('INDEX.json',{'schema':'p196-terminal79-129-physical-source-packet-index-v1','files':physical,'count':len(physical),'large_logical_metadata':'Resolve unchanged finite126 transport descriptors; no raw logical Git ID is inserted as a physical file.'})
handoff=write('HANDOFF.json',{'schema':'p196-terminal79-129-source-only-handoff-v1','status':'SOURCE_PEER_CLOSED_DEPENDENCY_CUSTODY_PENDING_NO_NATIVE_FREEZE','manifest':manifest,'index':index,'source_projection':projection,'complete_import_graph':graph,'counts':counts,'independent_consequence_peer':flat(R/'REVIEW.json'),'independent_finite_peer':flat(F/'peer/finite/REVIEW.json'),'local_root':str(O),'required_runtime_next_step':'Observe LateForward exact original source outcome and custody without changing its historical UNKNOWN record, then decide the separate native route. This packet authorizes no invocation.','native_actions':0,'source_changes':0})
write('LOCAL_PINS.json',{'root':str(O),'files':local+[{'path':'INDEX.json',**index},{'path':'HANDOFF.json',**handoff}],'aliases':[x for x in physical if x.get('custody')],'manifest':manifest,'index':index,'handoff':handoff,'source_projection':projection,'graph':graph})
print(json.dumps({'counts':counts,'physical_files':len(physical),'manifest':manifest,'index':index,'handoff':handoff,'projection':projection,'graph':graph}))
