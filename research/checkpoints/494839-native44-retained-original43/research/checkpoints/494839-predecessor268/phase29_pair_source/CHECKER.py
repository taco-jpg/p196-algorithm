from pathlib import Path
import copy,json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase25_forward';P=D/'pair_packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
PRE='P196.W20ScalarT240.';checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)})
 assert v,n
def txt(p,s):
 q=P/p;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(s);return pin(s)
def save(p,x):return txt(p,json.dumps(x,ensure_ascii=False,indent=2)+'\n')
old=json.loads((R/'semantic_pending/phase17_backward/packet/COMPLETE_API.json').read_text())
native=json.loads((R/'semantic_pending/phase17_backward/packet/NATIVE_PROJECTION.json').read_text())
sources={}
for a in old['whole_sources']:
 if a['module'].startswith(PRE+'Terminal17Backward'):continue
 s=copy.deepcopy(a);s['role']='reference';s['path']='reference/'+s['module'].replace('.','/')+'.lean.txt';sources[s['module']]=s
n='Terminal21RigidFutureActual';p=R/'root_pending/checkpoint268/source/P196/W20ScalarT240'/(n+'.lean');s=p.read_text()
ck('Rigid source exact',pin(s)['git_blob']=='d4da62f3fa7fc4cbcc7b10fcc24fafdc40a6daba')
sources[PRE+n]={'module':PRE+n,'namespace':'W20ScalarT240.Terminal21RigidFuture','role':'reference','path':'reference/'+(PRE+n).replace('.','/')+'.lean.txt','local_source':str(p),'pin':pin(s),'source_text':s,'imports':re.findall(r'^import (\S+)$',s,re.M)}
primary={'Terminal29PairFutureAlgebra':'9e4693ea5fdfe70a983d05cf4ad05b7054888f13','Terminal29PairFutureActual':'b1e9b5d8b1359c2bfa56b094f0d119ab3d1e2e9d'}
for n,sha in primary.items():
 p=D/'source/P196/W20ScalarT240'/(n+'.lean');s=p.read_text();ck(n+' exact source',pin(s)['git_blob']==sha)
 sources[PRE+n]={'module':PRE+n,'namespace':'W20ScalarT240.Terminal29PairFuture','role':'primary','path':'source/'+(PRE+n).replace('.','/')+'.lean.txt','local_source':str(p),'pin':pin(s),'source_text':s,'imports':re.findall(r'^import (\S+)$',s,re.M)}
whole=list(sources.values());own=[];called=[];prints=[]
for n in primary:
 s=sources[PRE+n];own.extend(parse(s['source_text'],s['module'],s['path'])[1]);prints.extend({'module':s['module'],'command':m.group(),'qualified_name':s['namespace']+'.'+m.group(1)} for m in re.finditer(r'^#print axioms (\S+)$',s['source_text'],re.M))
calls={'Spec':['capsB','edgeB','scalarCarry','norm','leftRow','cut'],'OuterHead':['headDigit'],'ExceptionalHead':['caps_head_bulk_except45','caps_width_two'],'ThirdGraph':['caps_width_three'],'ColumnNormalization':['highCarryAt','edge_ports'],'ActualPrefixForward':['caps_forward_prefix'],'Terminal76BoundaryAlgebra':['step'],'ExceptionalPrefix':['partialRaw'],'Terminal21RigidFutureActual':['caps_phase25_forward_rigid']}
for n,names in calls.items():
 s=sources[PRE+n];ordinary=[x for x in names if not(n=='Spec' and x=='norm')];called.extend(parse(s['source_text'],s['module'],s['path'],ordinary)[1])
 if n=='Spec':
  q=copy.deepcopy(next(r for r in old['called_declarations'] if r['module']==PRE+n and r['name']=='norm'));q['source_file']=s['path'];called.append(q)
for s in whole:
 txt(s['path'],s['source_text']);ck(s['module']+' whole identity',pin(s['source_text'])==s['pin'])
 if s['role']=='primary':
  ck(s['module']+' direct import texts complete',all(i in sources for i in s['imports']));ck(s['module']+' no holes',not re.search(r'\b(?:sorry|admit)\b|^\s*axiom\s',s['source_text'],re.M));ck(s['module']+' no native evaluation',not re.search(r'\bnative_decide\b|^#(?:eval|reduce)',s['source_text'],re.M))
for r in own+called:
 s=sources[r['module']]['source_text'];sp=r['span'];k=r['source_scoped_id'];ck(k+' char span',s[sp['char_start']:sp['char_end']]==r['full']);ck(k+' byte span',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(k+' complete split',r['type']+r['separator']+r['body']==r['full'])
 for f in ['full','type','body']:ck(k+' '+f+' identity',pin(r[f])==r[f+'_pin'])
A=sources[PRE+'Terminal29PairFutureAlgebra']['source_text'];B=sources[PRE+'Terminal29PairFutureActual']['source_text']
def rec(n):return next(r for r in own if r['name']==n)
ck('generic profile preserves actual18 counterexample','(v=18 ∧ a=1 ∧ c=0)' in rec('PairProfile')['body'] and 'row30 18 1=[15,18]' in rec('narrow_gate_counterexample')['type'])
ck('generic profile does not assume H31one','c.val=1 →' not in rec('Gate')['type']+rec('Gate')['body'])
ck('generic certificate304 inputs','∀ v : Fin 19, ∀ a b c d : Fin 2' in rec('certificate')['type'])
ck('step28 exact formula','x%10+7+(x+d)/10' in rec('step28_prefix')['type'] and 'x%10+7+(x+d)/10≤17' in rec('step28_second_bound')['type'])
for n in ['caps_phase29_pair_profile','caps_phase29_second_le_seventeen','caps_phase29_two_pair_cover','caps_phase29_forward_profile']:
 t=rec(n)['type'];ck(n+' original caller only',all(x in t for x in ['(hc : capsB width rows=true)','(hb : base=0 ∨ base=80 ∨ base=160)']) and all(x not in t for x in ['(hw','(hentry','(hpair','Selection']))
ck('actual18 removed only after upstream bound','caps_phase29_second_le_seventeen width rows hc base hb' in rec('caps_phase29_two_pair_cover')['body'])
ck('upstream width3 internally derived','caps_width_three width rows hc' in rec('caps_phase29_second_le_seventeen')['body'])
ck('upstream uses same Q28pair','rigid.2.2.2.2.2' in B and 'Terminal21RigidFuture.caps_phase25_forward_rigid width rows hc base hb' in B)
ck('exact five physical prefix edges',B.count('caps_forward_prefix width rows hc base hb')==5)
for t,d,k in [(28,3,2),(29,2,2),(30,2,2),(31,2,2),(32,2,1)]:ck('physical depth'+str(t),f'{t} (by decide) {d} (by decide) hw {k} (by decide)' in B)
ck('same actual29 and31 cut identities','a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2' in B and 'c.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 2' in B)
ck('head33 is genuine cropped head','32 (by decide) 2 (by decide) hw 1 (by decide)' in B)
ck('no cross-base word identification',all(x not in B for x in ['base+80','base + 80','rows =','Construction']))
ck('ten exact audits',len(prints)==10)
inv=json.loads((D/'NARROW_GATE_INVERSE.json').read_text())
ck('uninvoked predecessors preserved',inv['status']=='BOTH_PREDECESSORS_NOT_INVOKED' and inv['finite_query_calls']==0 and inv['native_calls']==0)
for x in inv['whole_source_inverse']:
 ck(x['module']+' complete before',pin(x['before_text'])==x['before']);ck(x['module']+' complete after',pin(x['after_text'])==x['after']);ck(x['module']+' current inverse binding',sources[x['module']]['pin']==x['after'])
inverse=txt('NARROW_GATE_INVERSE.json',(D/'NARROW_GATE_INVERSE.json').read_text())
for p in sorted((D/'history/uninvoked_narrow').iterdir()):
 if p.is_file():txt('history/uninvoked_narrow/'+p.name,p.read_text())
txt('BUILD_SOURCE.py',(D/'build_pair_corrected.py').read_text())
accepted={r['module']:copy.deepcopy(r) for r in native['accepted_rows']};im=copy.deepcopy(native['complete_import_map'])
for s in whole:im[s['module']]=s['imports']
d=R/'root_pending/checkpoint268/native/phase21_rigid_actual_first';j=json.loads((d/'RECEIPT.json').read_text());n=PRE+'Terminal21RigidFutureActual';s=sources[n];raw=pin(Path(j['object']).read_bytes());out=(d/'STDOUT.txt').read_text()
ck('Rigid accepted original exact',j['status']=='PASS' and j['exit_code']==0 and j['source_git_blob']==s['pin']['git_blob'] and j['source_sha256']==s['pin']['sha256']);ck('Rigid accepted raw',raw['sha256']==j['object_sha256'] and raw['bytes']==j['object_bytes']);ck('Rigid two clean audits',len(re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)",out))==2 and 'sorryAx' not in out and 'Lean.ofReduceBool' not in out)
accepted[n]={'module':n,'source':s['pin'],'object':raw,'path':j['object'],'original_result':pin((d/'RECEIPT.json').read_bytes()),'qualification':'ROOT_ACCEPTED_FIRST_ORIGINAL','restoration_only':True,'audit_selectors':2}
for f in ['RECEIPT.json','STDOUT.txt','STDERR.txt']:txt('prior/phase21_rigid_actual_first/'+f,(d/f).read_text())
order=[];active=set()
def visit(m):
 if m=='Std' or m in order:return
 ck(m+' graph acyclic',m not in active);active.add(m)
 for x in im[m]:visit(x)
 active.remove(m);order.append(m)
for n in primary:visit(PRE+n)
objects=Path(native['objects_root']);selected={}
for m in order:
 if m in {PRE+n for n in primary}:continue
 r=copy.deepcopy(accepted[m]);p=objects/(m.replace('.','/')+'.olean');ck(m+' raw exists',p.is_file());ck(m+' accepted raw exact',pin(p.read_bytes())==r['object']);r['path']=str(p);r['restoration_only']=True;selected[m]=r
subjects=[{'module':PRE+n,'source':sources[PRE+n]['pin'],'path':sources[PRE+n]['local_source'],'status':'NOT_INVOKED'} for n in primary]
full={'schema':'P196_PHASE29_PAIR_NATIVE_PROJECTION_V1','status':'SOURCE_ONLY_NOT_INVOKED','scope':{'subjects':2,'pending_imports':0,'accepted_originals':len(selected),'modules':len(order),'audits':len(prints)},'subjects':subjects,'accepted_rows':[selected[m] for m in order if m in selected],'dependency_order':order,'complete_import_map':{m:im[m] for m in order},'prints':prints,'limits':native['limits'],'objects_root':str(objects),'native_owner':'Root','author_native_calls':0,'accepted_source_replays':0,'query_calls':0}
fullpin=save('NATIVE_PROJECTION.json',full)
order=[];visit(PRE+'Terminal29PairFutureAlgebra');pure=copy.deepcopy(full);pure['subjects']=subjects[:1];pure['accepted_rows']=[selected[m] for m in order if m in selected];pure['dependency_order']=order;pure['complete_import_map']={m:im[m] for m in order};pure['prints']=[p for p in prints if p['module']==PRE+'Terminal29PairFutureAlgebra'];pure['scope']={'subjects':1,'pending_imports':0,'accepted_originals':len(pure['accepted_rows']),'modules':len(order),'audits':len(pure['prints'])};purepin=save('PURE_NATIVE_PROJECTION.json',pure)
counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)}
api=save('COMPLETE_API.json',{'schema':'P196_PHASE29_PAIR_COMPLETE_API_V1','status':'SOURCE_ONLY_NOT_INVOKED','own_declarations':own,'called_declarations':called,'whole_sources':whole,'prints':prints,'counts':counts,'qualification':'Exact own and direct caller contracts plus complete whole source texts. Transitive native imports are separately bound to accepted originals.'})
si=save('SOURCE_INDEX.json',{'schema':'P196_PHASE29_PAIR_SOURCE_INDEX_V1','sources':[{k:v for k,v in s.items() if k!='source_text'} for s in whole]})
contract=save('CONTRACT.json',{'schema':'P196_PHASE29_PAIR_CONTRACT_V1','status':'SOURCE_ONLY_NATIVE_PENDING','same_caps_rows_base':True,'bases':[0,80,160],'generic_cases':[[11,1,1],[16,0,1],[18,1,0]],'generic_columns':['Q29second','H29cut2','H31cut2'],'actual_case_elimination':'The accepted SAME Q28 pair[9,7] and one actual phase28 edge imply Q29second<=17.','actual_remaining':[[11,1,1],[16,0,1]],'actual_future':{'Q30take2':'[15,13-9*H29cut2]','Q31take2':[8,10],'Q32take2':[18,1],'H31cut2':1},'caller_extra_width_prefix_selection_inlet':False,'width3':'derived internally from accepted ThirdGraph','new_finite_statement':'304 inputs for the new phase29 head gate; source proof not yet invoked','counterexample':'Exact[17,18] generic branch preserved in a separate closed Lean proposition','saved_phase25_query_replay':False,'native_owner':'Root','native_calls':0,'query_calls':0})
review=save('REVIEW.json',{'schema':'P196_PHASE29_PAIR_AUTHOR_REVIEW_V1','status':'SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','subjects':subjects,'counts':counts,'checks':{'passed':len(checks),'failed':0},'semantic_findings':['The generic head gate explicitly retains the18 branch and its distinct H31cut2zero.','The actual bound comes from the same Q28 word with a genuinely supplied H28cut3.','The five actual prefix edges retain distinct suffixes, with phase32 cropped to the required single head.','The final profile has only the original caps/base caller and derives width internally.'],'historical_uninvoked_correction':inverse,'native_scope':full['scope'],'native_owner':'Root','native_calls':0,'query_calls':0})
comp=save('COMPARISON.json',{'schema':'P196_PHASE29_PAIR_COMPARISON_V1','checks':checks,'passed':len(checks),'failed':0,'native_calls':0,'query_calls':0})
txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']}
idx=save('INDEX.json',{'schema':'P196_PHASE29_PAIR_INDEX_V1','files':files})
h=save('HANDOFF.json',{'schema':'P196_PHASE29_PAIR_HANDOFF_V1','status':'SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','subjects':subjects,'api':api,'source_index':si,'contract':contract,'review':review,'comparison':comp,'inverse':inverse,'native_projection':fullpin,'pure_native_projection':purepin,'index':idx,'counts':dict(counts,files=len(files)),'checks':{'passed':len(checks),'failed':0},'native_scope':full['scope'],'native_owner':'Root','native_calls':0,'query_calls':0})
print(json.dumps({'handoff':h,'index':idx,'api':api,'counts':dict(counts,files=len(files)),'checks':len(checks),'scope':full['scope'],'pure_scope':pure['scope']}))
