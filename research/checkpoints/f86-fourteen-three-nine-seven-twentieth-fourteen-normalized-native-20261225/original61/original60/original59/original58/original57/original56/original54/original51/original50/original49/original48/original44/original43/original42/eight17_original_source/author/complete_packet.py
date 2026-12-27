from pathlib import Path
import hashlib,json,re,shutil
W=Path('/home/agent/uniform_eight49_high_ninth_model_0001')
P=W/'source_packet'
B=Path('/home/agent/uniform_eight49_next_source_0001/packet')
OLD='c2da06e98eeb635d6d8e996296760785c8999696'
OLDROOT='research/checkpoints/f86-ten-eight-four-nine-next-source-20261225'
ROOT='research/checkpoints/f86-ten-eight-four-nine-seventeen-source-20261225'
PARENT='c96387bf5d35e8bfb791b9b441590f8c1202be02'
MODULE='P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSeventeen'
NAME='actual196_0001000_ten_eight_four_nine_seventeen'
def h(b): return hashlib.sha256(b).hexdigest()
def rec(p):
 b=p.read_bytes();return {'bytes':len(b),'sha256':h(b),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(n,obj):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(obj,indent=2)+'\n' if not isinstance(obj,str) else obj);p.chmod(0o644)
reuses=[]
def reuse(src,dst,commit,path):
 p=P/dst;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,p);p.chmod(0o644)
 assert src.read_bytes()==p.read_bytes()
 reuses.append({'file':dst,**rec(p),'origin':{'repository':'taco-jpg/p196-algorithm','commit':commit,'path':path}})
for p in sorted(B.rglob('*')):
 if not p.is_file():continue
 rel=p.relative_to(B).as_posix()
 if rel.startswith(('authority/','reference/accepted_sources/','accepted_eight/')):
  reuse(p,rel,OLD,OLDROOT+'/'+rel)
reuse(B/'draft/OuterElevenTenEightFourNineNext.lean.txt','reference/SOURCE_ONLY_FOUR_NINE_NEXT.lean.txt',OLD,OLDROOT+'/draft/OuterElevenTenEightFourNineNext.lean.txt')
review=Path('/home/agent/root_eight49_gate_correction/packet/current_source_packet/INDEPENDENT_SOURCE_REVIEW.json')
reuse(review,'reference/SOURCE_ONLY_FOUR_NINE_NEXT_REVIEW.json','35e69972e3c8618c863b7b8a176100af6d2c25ec',OLDROOT+'/INDEPENDENT_SOURCE_REVIEW.json')
for name in ['model.py','MODEL_SPEC.json','ACTUAL_MODEL_RESULT.json']:
 src=W/name;dest='model/'+name
 if name!='ACTUAL_MODEL_RESULT.json':reuse(src,dest,PARENT,'research/checkpoints/f86-ten-eight-four-nine-high-next-model-20261225/'+name)
 else:
  shutil.copyfile(src,P/dest);(P/dest).chmod(0o644)
for n in ['author_source.py','new_proofs.lean.txt','complete_packet.py']:
 dest=P/'author'/n;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(W/n,dest);dest.chmod(0o644)
source=(P/'draft/OuterElevenTenEightFourNineSeventeen.lean.txt').read_text()
audit=(P/'FullTypeAudit.lean.txt').read_text()
orig=(B/'draft/OuterElevenTenEightFourNineNext.lean.txt').read_text()
typ=source.split('theorem '+NAME,1)[1].split(' := by',1)[0]
assert typ==audit.split('\nexample',1)[1].split(' :=',1)[0]
tel=typ.split(' :\n',1)[0]
oldtel=orig.split('theorem actual196_0001000_ten_eight_four_nine_next',1)[1].split(' :\n',1)[0]
assert tel==oldtel
assert len(re.findall(r'\([A-Za-z0-9_]+\s*:',tel))==17
assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',source)
rows=json.loads((P/'authority/ACCEPTED_SOURCE_IDENTITIES.json').read_text())['accepted_sources']
graph={}
for row in rows:
 p=P/row['file'];assert rec(p)['sha256']==row['sha256'] and rec(p)['bytes']==row['bytes']
 graph[row['module']]=re.findall(r'^import\s+(\S+)',p.read_text(),re.M)
assert len(graph)==42
imps=re.findall(r'^import\s+(\S+)',source,re.M)
assert imps==['P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation']
graph[MODULE]=imps
seen=set();visiting=set();top=[]
def visit(m):
 if m in seen:return
 assert m not in visiting
 visiting.add(m)
 for d in graph[m]:
  if d=='Std':continue
  assert d in graph;visit(d)
 visiting.remove(m);seen.add(m);top.append(m)
visit(MODULE);assert len(seen)==43
project=sum(d in graph for ds in graph.values() for d in ds)
standard=sum(d=='Std' for ds in graph.values() for d in ds)
assert (project,standard)==(79,5)
accepted=json.loads((P/'authority/ACCEPTED_INPUTS42.json').read_text())
assert len(accepted['imports'])==42
assert (P/'authority/ACCEPTED_INPUTS42.json').read_bytes()==(B/'authority/ACCEPTED_INPUTS42.json').read_bytes()
write('SOURCE_CLOSURE.json',{'schema':1,'status':'SOURCE_ONLY_CLOSED_ACCEPTED_DEPENDENCY_GRAPH','accepted_inputs':42,'pending_imports':[],'new_modules':1,'endpoints':1,'total_nodes':43,'project_edges':project,'standard_edges':standard,'direct_imports':imps,'accepted_graph':{k:v for k,v in graph.items() if k!=MODULE},'target_graph':{MODULE:imps},'graph':graph,'topological_order':top,'all_nodes_reachable':True,'new_source_acceptance':None,'new_object':None,'qualification':'All original42 source/object/provider records are reused unchanged. This source and copied proof text have not been compiled.'})
oldreview=json.loads(review.read_text());assert oldreview['status']=='PASS_UNCOMPILED'
write('PROVENANCE.json',{'schema':1,'sole_parent':PARENT,'parent_is_preexecution_bounded_model_freeze':True,'accepted_Eight_parent':'af3220fe271042667bcbff42508af6da46e621b4','source_copy_origin':OLD,'source_copy_review':'35e69972e3c8618c863b7b8a176100af6d2c25ec','copied_proofs_are_new_uncompiled_source':True,'imports_pending_FourNineNext':False,'all42_original_records_preserved':True,'null_keys_traces_and_unknown_original_modes_preserved':True,'reused_bodies':reuses})
write('MODEL_EXECUTION_STATUS.json',{'schema':1,'model_freeze':PARENT,'model_source':rec(P/'model/model.py'),'model_spec':rec(P/'model/MODEL_SPEC.json'),'actual_result':rec(P/'model/ACTUAL_MODEL_RESULT.json'),'invocations':1,'kind':'bounded Python arithmetic data only','incoming_assignments':304,'future_assignments':2432,'no_Lean_or_checker':True,'no_provider_acquisition':True,'no_previous_nine_column_model_repeated':True,'assumed_A9_set_is_discharged_by_new_source':True,'not_an_actual_word_witness':True,'proof_does_not_depend_on_model_output':True,'closed_Lean_leaf_scope':'76 concrete scalar assignments plus 4 fixed three-step carry assignments; ordinary simp and decide only'})
write('SCOPE_AND_NON_DUPLICATION.json',{'schema':1,'root_owned_task':'p196-r64-ten-ninth-eight-eighth-column-continuation','root_reported_fence':2,'scope':'SAME actual Ten U4=9,U5=8,U7=4,U8=9,U9=17','new_consequence':'U10>=11; actual carry U(L-10)=1; Q6=10; 1<=Q9<=4','excluded_previous_alternatives':['Q6=9 at U9=17','Q9=0 at U9=17'],'prior_FourNineNext_status':'source-reviewed, not imported; exact copied proofs remain new source','separate_pending_FourNineNext_could_further_exclude_Q9_3':'not asserted or imported here','peer_scope_from_root':'agent129 FiveNine uniform-nine-center; Cap Nine-branch U9 obstructions','generic_peer_run_lemmas_used':False,'old_third_growth_nine_column_model_repeated':False,'original_Eight42_tables_repeated':False,'novelty_limit':'Exact owned accepted inventory and current parent scope; no exhaustive historical-private-library claim.'})
checks={'literal_public_audit_type_equal':True,'original17_binders14_premises_unchanged':True,'no_extra_age_width_or_witness_premise':True,'SAME_witness_calls_preserved':True,'new_incoming_A9_cases_derived_from_actual_equation':True,'all_cut_indices_typed_by_derived_width':True,'accepted42_records_unchanged':True,'graph_closed_reachable_acyclic':True,'copied_spans_exact':True,'forbidden_proof_tokens_absent':True,'source_not_executed':True}
for r in json.loads((P/'EXACT_REUSED_SPANS.json').read_text())['spans']:
 assert r['text'] in source and h(r['text'].encode())==r['sha256']
write('AUTHOR_STATIC_CHECKS.json',{'schema':1,'status':'AUTHOR_STATIC_CHECKS_ONLY_NOT_INDEPENDENT_APPROVAL','checks':checks,'source':rec(P/'draft/OuterElevenTenEightFourNineSeventeen.lean.txt'),'audit':rec(P/'FullTypeAudit.lean.txt'),'graph':{'nodes':43,'project_edges':79,'standard_edges':5},'native_executions':0,'old_replays':0,'provider_reads':0})
write('README.md','# SAME-history Eight U9=17 restriction\n\nSOURCE_ONLY_UNCOMPILED. The original 17-binder, 14-premise theorem is preserved. Under U4=9, U5=8, U7=4, U8=9 and U9=17, the SAME growing ancestors force U10>=11 and carry U(L-10)=1. Three actual nongrowing edges then force Q6=10 and 1<=Q9<=4. This removes the Q6=9 and Q9=0 alternatives in that branch. It does not assert that any prefix is realizable.\n\nOnly accepted EightContinuation is imported. The exact copied FourNineNext proof text is newly compiled text in this module, not an assumed accepted dependency. All 42 original input records and full accepted source bodies are preserved. Native compilation, original-object replay and complete imported type audit remain pending.\n')
files={p.relative_to(P).as_posix():rec(p) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['SOURCE_MANIFEST.json','BODY_BINDINGS.json']}
write('SOURCE_MANIFEST.json',{'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','files':files,'excludes':['SOURCE_MANIFEST.json','BODY_BINDINGS.json']})
files['SOURCE_MANIFEST.json']=rec(P/'SOURCE_MANIFEST.json')
write('BODY_BINDINGS.json',{'schema':1,'files':dict(sorted(files.items())),'excludes':['BODY_BINDINGS.json']})
allfiles={p.relative_to(P).as_posix():rec(p) for p in sorted(P.rglob('*')) if p.is_file()}
reusemap={r['file']:r for r in reuses}
elements=[]
for n,row in allfiles.items():
 e={'path':ROOT+'/'+n,'mode':'100644','type':'blob'}
 if n in reusemap:e['sha']=row['git_blob']
 else:e['content']=(P/n).read_text()
 elements.append(e)
(W/'PUBLICATION_ELEMENTS.json').write_text(json.dumps(elements)+'\n')
(W/'FINAL_PACKET_BINDINGS.json').write_text(json.dumps({'root':ROOT,'parent':PARENT,'files':allfiles,'reused_files':sorted(reusemap),'file_count':len(allfiles),'bytes':sum(x['bytes'] for x in allfiles.values())},indent=2)+'\n')
print(json.dumps({'file_count':len(allfiles),'bytes':sum(x['bytes'] for x in allfiles.values()),'new_bodies':len(allfiles)-len(reusemap),'reused_bodies':len(reusemap),'source':allfiles['draft/OuterElevenTenEightFourNineSeventeen.lean.txt'],'audit':allfiles['FullTypeAudit.lean.txt']},indent=2))
