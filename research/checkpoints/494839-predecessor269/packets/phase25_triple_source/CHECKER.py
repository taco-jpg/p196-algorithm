from pathlib import Path
import copy,json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase25_forward';P=D/'triple_packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
PRE='P196.W20ScalarT240.';checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(p,s):
 q=P/p;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(s);return pin(s)
def save(p,x):return txt(p,json.dumps(x,ensure_ascii=False,indent=2)+'\n')
old=json.loads((D/'pair_repair/COMPLETE_API.json').read_text())
native=json.loads((D/'pair_repair/NATIVE_PROJECTION.json').read_text())
sources={}
for a in old['whole_sources']:
 s=copy.deepcopy(a);s['role']='reference';s['path']='reference/'+s['module'].replace('.','/')+'.lean.txt';sources[s['module']]=s
primary={'Terminal25TripleFutureAlgebra':'a4fbf8957717cf7137dec20516bf7100c63d0fe4','Terminal25TripleFutureActual':'2c80d237c5497f10db2f387914acd8b9d1c7dac0'}
for n,sha in primary.items():
 p=D/'source/P196/W20ScalarT240'/(n+'.lean');s=p.read_text();ck(n+' exact source',pin(s)['git_blob']==sha)
 sources[PRE+n]={'module':PRE+n,'namespace':'W20ScalarT240.Terminal25TripleFuture','role':'primary','path':'source/'+(PRE+n).replace('.','/')+'.lean.txt','local_source':str(p),'pin':pin(s),'source_text':s,'imports':re.findall(r'^import (\S+)$',s,re.M)}
whole=list(sources.values());own=[];called=[];prints=[]
for n in primary:
 s=sources[PRE+n];own.extend(parse(s['source_text'],s['module'],s['path'])[1]);prints.extend({'module':s['module'],'command':m.group(),'qualified_name':s['namespace']+'.'+m.group(1)} for m in re.finditer(r'^#print axioms (\S+)$',s['source_text'],re.M))
calls={'Spec':['capsB','edgeB','scalarCarry','norm'],'ThirdGraph':['caps_width_three'],'ColumnNormalization':['highCarryAt','highCarryAt_eq','edge_ports'],'ActualPrefixForward':['caps_forward_prefix'],'Terminal76BoundaryAlgebra':['step'],'ExceptionalPrefix':['partialRaw'],'Terminal21RigidFutureActual':['caps_phase25_forward_rigid'],'Terminal29PairFutureActual':['caps_phase29_forward_profile']}
for n,names in calls.items():
 s=sources[PRE+n];ordinary=[x for x in names if not(n=='Spec' and x=='norm')];called.extend(parse(s['source_text'],s['module'],s['path'],ordinary)[1])
 if n=='Spec':
  q=copy.deepcopy(next(r for r in old['called_declarations'] if r['module']==PRE+n and r['name']=='norm'));q['source_file']=s['path'];called.append(q)
for s in whole:
 txt(s['path'],s['source_text']);ck(s['module']+' whole identity',pin(s['source_text'])==s['pin'])
 if s['role']=='primary':
  ck(s['module']+' direct imports complete',all(i in sources for i in s['imports']));ck(s['module']+' no holes',not re.search(r'\b(?:sorry|admit)\b|^\s*axiom\s',s['source_text'],re.M));ck(s['module']+' no native evaluator',not re.search(r'\bnative_decide\b|^#(?:eval|reduce)',s['source_text'],re.M))
for r in own+called:
 s=sources[r['module']]['source_text'];sp=r['span'];k=r['source_scoped_id'];ck(k+' char span',s[sp['char_start']:sp['char_end']]==r['full']);ck(k+' byte span',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(k+' split',r['type']+r['separator']+r['body']==r['full'])
 for f in ['full','type','body']:ck(k+' '+f+' identity',pin(r[f])==r[f+'_pin'])
A=sources[PRE+'Terminal25TripleFutureAlgebra']['source_text'];B=sources[PRE+'Terminal25TripleFutureActual']['source_text']
def rec(n):return next(r for r in own if r['name']==n)
for n in ['caps_phase25_triple_profile','caps_phase25_third_cut29_profile','caps_phase25_third_cover']:
 t=rec(n)['type'];ck(n+' original caller only',all(x in t for x in ['(hc : capsB width rows=true)','(hb : base=0 ∨ base=80 ∨ base=160)']) and all(x not in t for x in ['(hw','(hentry','Selection']))
ck('six correlated entry cases',rec('Entry')['body'].count(' ∨')==5 and all(x in rec('Entry')['body'] for x in ['(r=10 ∧ a=0 ∧ v=11 ∧ u=1)','(r=11 ∧ a=0 ∧ v=16 ∧ u=0)','(r=11 ∧ a=1 ∧ v=16 ∧ u=0)','(r=14 ∧ a=1 ∧ v=11 ∧ u=1)','(r=15 ∧ a=1 ∧ v=16 ∧ u=0)','(r=16 ∧ a=0 ∧ v=16 ∧ u=0)']))
ck('new finite gate608 inputs','∀ r : Fin 19, ∀ a b c d u : Fin 2' in rec('certificate')['type'])
ck('new finite gate fixed actual25 and27 cuts','(r.val+a.val)/10=1 →' in rec('Gate')['body'] and '((row27 r a b).getD 2 0+c.val)/10=0 →' in rec('Gate')['body'])
ck('actual29 is exact shared endpoint','(q29.symm.trans good29)' in B and 'Terminal29PairFuture.caps_phase29_forward_profile width rows hc base hb' in B)
ck('four actual prefix edges',B.count('caps_forward_prefix width rows hc base hb')==4)
for t,d,k,letter in [(25,3,3,'a'),(26,3,3,'b'),(27,3,3,'c'),(28,3,2,'d')]:
 ck('physical depth'+str(t),f'{t} (by decide) {d} (by decide) hw {k} (by decide)' in B)
 ck('typed exact suffix'+str(t),f'have {letter}cut : {letter}.val=highCarryAt (rows.getD (base+{t}) [])' in B)
ck('same actual H25cut2 and H27cut2 used','rec25.symm.trans rigid.1' in B and 'rec27.symm.trans rigid.2.1' in B)
ck('width internally derived','have hw : 3≤width := caps_width_three width rows hc' in B)
ck('no cross-base identification',all(x not in B for x in ['base+80','base + 80','rows =','Construction']))
ck('six exact audits',len(prints)==6)
saved=R/'root_pending/checkpoint268/research/phase25_triple_result.json';saved_text=saved.read_text();saved_data=json.loads(saved_text)
expected=[[10,0,11,1],[11,0,16,0],[11,1,16,0],[14,1,11,1],[15,1,16,0],[16,0,16,0]]
ck('saved query retained not rerun',saved_data['evaluated']==4864 and saved_data['survivor_count']==80 and saved_data['cover_r25_a25_q29second_a29']==expected)
savedpin=txt('saved/phase25_triple_result.json',saved_text);scriptpin=txt('saved/phase25_triple_once.py',(saved.parent/'phase25_triple_once.py').read_text())
ck('saved exact script identity',scriptpin['sha256']==saved_data['script_sha256'])
savedbinding=save('SAVED_QUERY_BINDING.json',{'result':savedpin,'script':scriptpin,'evaluated':4864,'saved_survivors':80,'retained_cover':expected,'operation':'READ_ONLY_CUSTODY_AND_PROJECTION_REUSE','query_reruns':0,'predicate_evaluations':0,'new_lean_statement':'608 parameter inputs with the accepted phase29 endpoint factored as an actual supplier'})
accepted={r['module']:copy.deepcopy(r) for r in native['accepted_rows']};im=copy.deepcopy(native['complete_import_map'])
for s in whole:im[s['module']]=s['imports']
pending=copy.deepcopy(native['subjects']);pending[0]['role']='PENDING_ROOT_CHANGED_SOURCE_ORIGINAL';pending[0]['status']='NOT_CREDITED_ACCEPTED_IN_THIS_AUTHOR_SNAPSHOT'
order=[];active=set()
def visit(m):
 if m=='Std' or m in order:return
 ck(m+' graph acyclic',m not in active);active.add(m)
 for x in im[m]:visit(x)
 active.remove(m);order.append(m)
for n in primary:visit(PRE+n)
objects=Path(native['objects_root']);selected={};pending_modules={r['module'] for r in pending}
for m in order:
 if m in {PRE+n for n in primary}|pending_modules:continue
 r=copy.deepcopy(accepted[m]);p=objects/(m.replace('.','/')+'.olean');ck(m+' restored raw exists',p.is_file());ck(m+' accepted raw exact',pin(p.read_bytes())==r['object']);r['path']=str(p);r['restoration_only']=True;selected[m]=r
subjects=[{'module':PRE+n,'source':sources[PRE+n]['pin'],'path':sources[PRE+n]['local_source'],'status':'NOT_INVOKED'} for n in primary]
full={'schema':'P196_PHASE25_TRIPLE_NATIVE_PROJECTION_V1','status':'SOURCE_ONLY_NOT_INVOKED','scope':{'subjects':2,'pending_imports':len(pending),'accepted_originals':len(selected),'modules':len(order),'audits':len(prints)},'subjects':subjects,'pending_dependencies':pending,'accepted_rows':[selected[m] for m in order if m in selected],'dependency_order':order,'complete_import_map':{m:im[m] for m in order},'prints':prints,'limits':native['limits'],'objects_root':str(objects),'native_owner':'Root','author_native_calls':0,'accepted_source_replays':0,'query_calls':0}
fullpin=save('NATIVE_PROJECTION.json',full)
order=[];visit(PRE+'Terminal25TripleFutureAlgebra');pure=copy.deepcopy(full);pure['subjects']=subjects[:1];pure['pending_dependencies']=[];pure['accepted_rows']=[selected[m] for m in order if m in selected];pure['dependency_order']=order;pure['complete_import_map']={m:im[m] for m in order};pure['prints']=[p for p in prints if p['module']==PRE+'Terminal25TripleFutureAlgebra'];pure['scope']={'subjects':1,'pending_imports':0,'accepted_originals':len(pure['accepted_rows']),'modules':len(order),'audits':len(pure['prints'])};purepin=save('PURE_NATIVE_PROJECTION.json',pure)
counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)}
ap=save('COMPLETE_API.json',{'schema':'P196_PHASE25_TRIPLE_COMPLETE_API_V1','status':'SOURCE_ONLY_NOT_INVOKED','own_declarations':own,'called_declarations':called,'whole_sources':whole,'prints':prints,'counts':counts,'qualification':'Complete own/direct caller records and whole source texts; accepted and pending import identities are separately distinguished in the native projection.'})
si=save('SOURCE_INDEX.json',{'schema':'P196_PHASE25_TRIPLE_SOURCE_INDEX_V1','sources':[{k:v for k,v in s.items() if k!='source_text'} for s in whole]})
contract=save('CONTRACT.json',{'schema':'P196_PHASE25_TRIPLE_CONTRACT_V1','status':'SOURCE_ONLY_NATIVE_PENDING','same_caps_rows_base':True,'bases':[0,80,160],'extra_caller_premises':False,'width3':'derived from accepted ThirdGraph','entry_columns':['Q25third','H25cut3','Q29second','H29cut2'],'six_cases':expected,'additional_actual_cuts':'The full RowsProfile retains H27cut3 and H28cut3 correlations; H26cut3 remains its independently supplied actual bit.','actual_edges':[25,26,27,28],'prefix_depths':[3,3,3,2],'saved_query_binding':savedbinding,'generic29_predecessor_correction':'The18 branch is retained generically and excluded only by the SAME actual28 bound.','native_owner':'Root','native_calls':0,'query_calls':0})
review=save('REVIEW.json',{'schema':'P196_PHASE25_TRIPLE_AUTHOR_REVIEW_V1','status':'SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','subjects':subjects,'counts':counts,'checks':{'passed':len(checks),'failed':0},'semantic_findings':['Every actual suffix is obtained separately from the identical caps/base rows.','The H25cut2one and H27cut2zero recurrence equations are discharged internally by the accepted Rigid supplier.','The Q29 endpoint is joined by exact equality of the same actual prefix, not by independent prefix choices.','The six correlated cases refine the retained saved result without rerunning its evaluator.'],'native_scope':full['scope'],'native_owner':'Root','native_calls':0,'query_calls':0})
comp=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0,'native_calls':0,'query_calls':0})
generator='from pathlib import Path\nR=Path(__file__).resolve().parent\n'
for n in primary:generator+='p=R/'+repr('source/'+(PRE+n).replace('.','/')+'.lean')+'\np.parent.mkdir(parents=True,exist_ok=True)\np.write_text('+repr(sources[PRE+n]['source_text'])+')\n'
txt('REPRODUCE_SOURCES.py',generator);txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']}
idx=save('INDEX.json',{'schema':'P196_PHASE25_TRIPLE_INDEX_V1','files':files})
h=save('HANDOFF.json',{'schema':'P196_PHASE25_TRIPLE_HANDOFF_V1','status':'SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','subjects':subjects,'api':ap,'source_index':si,'contract':contract,'review':review,'comparison':comp,'native_projection':fullpin,'pure_native_projection':purepin,'saved_query_binding':savedbinding,'index':idx,'counts':dict(counts,files=len(files)),'checks':{'passed':len(checks),'failed':0},'native_scope':full['scope'],'native_owner':'Root','native_calls':0,'query_calls':0})
print(json.dumps({'handoff':h,'index':idx,'api':ap,'counts':dict(counts,files=len(files)),'checks':len(checks),'scope':full['scope'],'pure_scope':pure['scope']}))
