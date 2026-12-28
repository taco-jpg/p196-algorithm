from pathlib import Path
import copy,json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase17_two_future';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
PRE='P196.W20ScalarT240.';checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(p,s):
 q=P/p;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(s);return pin(s)
def save(p,x):return txt(p,json.dumps(x,ensure_ascii=False,indent=2)+'\n')
previous=json.loads((R/'semantic_pending/phase17_remaining_future/packet/COMPLETE_API.json').read_text())
projection=json.loads((R/'semantic_pending/phase17_remaining_future/packet/NATIVE_PROJECTION.json').read_text())
peer=json.loads((R/'semantic_pending/root_cp266_future_peer/packet/COMPLETE_API.json').read_text())
primary={'Terminal17TwoFutureAlgebra':'94efc6101f723074b4a1dcc437ffa70439f8fb90','Terminal17TwoFutureActual':'390d7af0b4c23430b0e834f8926ad72661c662c2'}
whole=[copy.deepcopy(s) for s in previous['whole_sources'] if s['role']!='primary']
for n in ['Terminal21PairFutureAlgebra','Terminal21PairFutureActual']:
 s=copy.deepcopy(next(s for s in peer['whole_sources'] if s['module']==PRE+n));s['role']='reference';s['path']='reference/'+s['module'].replace('.','/')+'.lean.txt';whole.append(s)
for n,sha in primary.items():
 p=D/'source/P196/W20ScalarT240'/(n+'.lean');s=p.read_text();ck(n+' frozen source',pin(s)['git_blob']==sha)
 whole.append({'module':PRE+n,'namespace':re.search(r'^namespace (\S+)',s,re.M).group(1),'role':'primary','path':'source/'+(PRE+n).replace('.','/')+'.lean.txt','local_source':str(p),'pin':pin(s),'source_text':s,'imports':re.findall(r'^import (\S+)$',s,re.M)})
sources={s['module']:s for s in whole};own=[];called=[];prints=[]
for n in primary:
 s=sources[PRE+n];own.extend(parse(s['source_text'],s['module'],s['path'])[1]);prints.extend({'module':s['module'],'command':m.group(),'qualified_name':s['namespace']+'.'+m.group(1)} for m in re.finditer(r'^#print axioms (\S+)$',s['source_text'],re.M))
calls={'Spec':['capsB','edgeB','scalarCarry','norm'],'ExceptionalPrefix':['partialRaw'],'Terminal76BoundaryAlgebra':['step'],'Terminal17ThreeFutureAlgebra':['row18','row19','row20','row21','TripleProfile','SevenProfile'],'Terminal17ThreeFutureActual':['caps_phase17_triple_profile'],'Terminal21PairFutureActual':['caps_phase21_pair_profile'],'ActualPrefixForward':['caps_forward_prefix'],'ColumnNormalization':['highCarryAt','edge_ports']}
for n,names in calls.items():
 s=sources[PRE+n];ordinary=[v for v in names if not(n=='Spec' and v=='norm')]
 called.extend(parse(s['source_text'],s['module'],s['path'],ordinary)[1])
 if n=='Spec':
  r=copy.deepcopy(next(r for r in previous['called_declarations'] if r['module']==PRE+'Spec' and r['name']=='norm'));r['source_file']=s['path'];called.append(r)
for s in whole:
 txt(s['path'],s['source_text']);ck(s['module']+' whole identity',pin(s['source_text'])==s['pin'])
 if s['role']=='primary':
  ck(s['module']+' direct imports complete',all(i in sources for i in s['imports']))
  ck(s['module']+' no holes',not re.search(r'\b(?:sorry|admit)\b|^\s*axiom\s',s['source_text'],re.M))
  ck(s['module']+' no native evaluator',not re.search(r'\bnative_decide\b|^#(?:eval|reduce)',s['source_text'],re.M))
for r in own+called:
 s=sources[r['module']]['source_text'];sp=r['span'];key=r['source_scoped_id']
 ck(key+' char span',s[sp['char_start']:sp['char_end']]==r['full'])
 ck(key+' byte span',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full'])
 ck(key+' full split',r['type']+r['separator']+r['body']==r['full'])
 for f in ['full','type','body']:ck(key+' '+f+' pin',pin(r[f])==r[f+'_pin'])
A=sources[PRE+'Terminal17TwoFutureAlgebra']['source_text'];B=sources[PRE+'Terminal17TwoFutureActual']['source_text']
main=next(r for r in own if r['name']=='caps_phase17_two_future')
ck('same rows caps base width3',all(v in main['type'] for v in ['(rows : List (List Nat))','(hc : capsB width rows=true)','(hb : base=0 ∨ base=80 ∨ base=160)','(hw : 3≤width)','[10,2,r]']))
ck('no extra caller selection/head/port',not any(v in main['type'] for v in ['Selection','headDigit','highCarryAt','TripleProfile']))
ck('accepted TripleProfile reused','have prior := caps_phase17_triple_profile width rows hc base hb hw 2 r hentry' in B)
ck('accepted global21 reused','Terminal21PairFuture.caps_phase21_pair_profile width rows hc base hb' in B)
ck('four exact actual edges',B.count('caps_forward_prefix width rows hc base hb')==4)
for phase,td,bit in [(17,3,'a'),(18,3,'b'),(19,3,'c'),(20,2,'d')]:
 ck('distinct actual suffix '+str(phase),'obtain ⟨'+bit+','+bit+'a,e'+str(phase)+'⟩' in B)
 ck('exact crop '+str(phase),re.search(r'\b'+str(phase)+r' \(by decide\) 3 \(by decide\) hw '+str(td)+r' \(by decide\)',B) is not None)
ck('same actual row21 join','q21.symm.trans actual21' in B)
ck('actual port17 folded alias','rw [acut] at prior' in B)
ck('actual port21 and23 exact aliases','ucut : highCarryAt (rows.getD (base+21) [])' in B and 'vcut : highCarryAt (rows.getD (base+23) [])' in B)
ck('later head gate not replayed','row25' not in A+B and 'caps_head_bulk_except45' not in B)
ck('no word identity across bases',not any(v in B for v in ['base+80','base + 80','rows =','Construction']))
ck('computable finite instances','noncomputable instance' not in A and A.count('private instance')==3)
ck('two new finite implications',A.count('decide +kernel')==2)
ck('five audits',len(prints)==5)
accepted={r['module']:copy.deepcopy(r) for r in projection['accepted_rows']};im=copy.deepcopy(projection['complete_import_map'])
for s in whole:im[s['module']]=s['imports']
for n,folder in [('Terminal21PairFutureAlgebra','phase21_pair_algebra_first'),('Terminal21PairFutureActual','phase21_pair_actual_first')]:
 nd=R/'root_pending/checkpoint266/native'/folder;receipt=json.loads((nd/'RECEIPT.json').read_text());raw=pin(Path(receipt['object']).read_bytes())
 ck(n+' accepted original PASS',receipt['status']=='PASS' and receipt['exit_code']==0 and receipt['source_git_blob']==sources[PRE+n]['pin']['git_blob'])
 ck(n+' exact accepted raw',raw['bytes']==receipt['object_bytes'] and raw['sha256']==receipt['object_sha256'])
 accepted[PRE+n]={'module':PRE+n,'source':sources[PRE+n]['pin'],'object':raw,'path':receipt['object'],'original_result':pin((nd/'RECEIPT.json').read_bytes()),'qualification':'ROOT_ACCEPTED_FIRST_ORIGINAL','restoration_only':True,'audit_note':'The exact empty-axiom stdout is one audit; original receipt counts0.' if n.endswith('Algebra') else 'Three standard clean audits.'}
 for f in ['RECEIPT.json','STDOUT.txt']:txt('prior/'+folder+'/'+f,(nd/f).read_text())
order=[];visiting=set()
def visit(m):
 if m=='Std' or m in order:return
 ck(m+' acyclic',m not in visiting);visiting.add(m)
 for dep in im[m]:visit(dep)
 visiting.remove(m);order.append(m)
for n in primary:visit(PRE+n)
selected={m:accepted[m] for m in order if m not in {PRE+n for n in primary}}
objects=R/'root_pending/checkpoint235/native/objects'
for m,r in selected.items():
 p=objects/(m.replace('.','/')+'.olean');ck(m+' accepted raw exists',p.is_file());ck(m+' exact retained raw',pin(p.read_bytes())==r['object']);r['path']=str(p);r['restoration_only']=True
subjects=[{'module':PRE+n,'source':sources[PRE+n]['pin'],'path':sources[PRE+n]['local_source'],'status':'NOT_INVOKED'} for n in primary]
full={'schema':'P196_PHASE17_TWO_NATIVE_PROJECTION_V1','status':'SOURCE_ONLY_NOT_INVOKED','scope':{'subjects':2,'pending_imports':0,'accepted_originals':len(selected),'modules':len(order),'audits':len(prints)},'subjects':subjects,'accepted_rows':[selected[m] for m in order if m in selected],'dependency_order':order,'complete_import_map':{m:im[m] for m in order},'prints':prints,'limits':projection['limits'],'objects_root':str(objects),'native_owner':'Root','author_native_calls':0,'accepted_source_replays':0,'query_calls':0}
full_pin=save('NATIVE_PROJECTION.json',full)
order=[];visit(PRE+'Terminal17TwoFutureAlgebra');pure=copy.deepcopy(full);pure['subjects']=subjects[:1];pure['accepted_rows']=[selected[m] for m in order if m in selected];pure['dependency_order']=order;pure['complete_import_map']={m:im[m] for m in order};pure['prints']=[p for p in prints if p['module']==PRE+'Terminal17TwoFutureAlgebra'];pure['scope']={'subjects':1,'pending_imports':0,'accepted_originals':len(pure['accepted_rows']),'modules':len(order),'audits':len(pure['prints'])}
ck('pure1/8/9/3',pure['scope']=={'subjects':1,'pending_imports':0,'accepted_originals':8,'modules':9,'audits':3})
ck('full2/32/34/5',full['scope']=={'subjects':2,'pending_imports':0,'accepted_originals':32,'modules':34,'audits':5})
pure_pin=save('PURE_NATIVE_PROJECTION.json',pure)
counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)}
api=save('COMPLETE_API.json',{'schema':'P196_PHASE17_TWO_COMPLETE_API_V1','status':'SOURCE_ONLY_NOT_INVOKED','own_declarations':own,'called_declarations':called,'whole_sources':whole,'prints':prints,'counts':counts,'qualification':'Exact own and direct called contracts, with complete supplier texts and a separate complete transitive native import projection. No finite predicate or native evaluation is performed by this checker.'})
source_index=save('SOURCE_INDEX.json',{'schema':'P196_PHASE17_TWO_SOURCE_INDEX_V1','sources':[{k:v for k,v in s.items() if k!='source_text'} for s in whole]})
contract=save('CONTRACT.json',{'schema':'P196_PHASE17_TWO_CONTRACT_V1','status':'SOURCE_ONLY_NATIVE_PENDING','same_rows_caps_base':True,'minimum_width':3,'bases':[0,80,160],'entry':'Q17.take3=[10,2,r]','caller_extra_selection':False,'caller_extra_port':False,'accepted_suppliers':['Terminal17ThreeFuture.caps_phase17_triple_profile','Terminal21PairFuture.caps_phase21_pair_profile'],'actual_source_phases':[17,18,19,20],'source_depths':[3,3,3,3],'target_depths':[3,3,3,2],'join':'The four-edge actual Q21.take2 equals the global actual Q21.take2 on the identical rows/base/caps.','conclusion':'actual H21cut2=1','correlated_branches':[{'Q19third':[9,14],'H19cut3':1,'H20cut3':0,'H23cut2':0,'Q20':[12,15,9],'Q21':[9,5]},{'Q19third':[10],'H19cut3':1,'H20cut3':'actual binary, unrestricted','H23cut2':1,'Q20':[12,15,1],'Q21':[9,7]},{'Q19third':[15],'H19cut3':0,'H20cut3':'actual binary, unrestricted','H23cut2':1,'Q20':[12,15,10],'Q21':[9,7]}],'excluded_intermediate':'Q19third16 cannot satisfy the accepted global phase21 formula.','head25_proof':'Reused only through accepted global21; no new head25 classification or proof.','native_owner':'Root','native_projection':full_pin,'pure_native_projection':pure_pin,'query_calls':0})
review=save('REVIEW.json',{'schema':'P196_PHASE17_TWO_AUTHOR_REVIEW_V1','status':'SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','checks':{'passed':len(checks),'failed':0},'counts':counts,'sources':subjects,'native_scope':full['scope'],'qualification':'The two new short finite implications are specified in Lean and remain uninvoked. Existing TripleProfile and the global phase21 theorem are called as accepted suppliers. No saved physical query or accepted finite proof is replayed.','actual_binding':'a,b,c,d are actual omitted suffixes at phases17..20; u,v are actual H21cut2/H23cut2 from the SAME caps global provider. Typed folded-carry aliases bind every used port.','width':'The sole public entry width is>=3; moving20 shrinks prefix depth3 to2, with unchanged actual row width.','scope_limit':'This is an upstream conditional k2 consequence; it does not assert a complete P196 or caps exclusion. Root owns the four-k composition.','native_owner':'Root','author_native_calls':0,'query_calls':0})
comparison=save('COMPARISON.json',{'schema':'P196_PHASE17_TWO_COMPARISON_V1','checks':checks,'passed':len(checks),'failed':0,'native_calls':0,'query_calls':0})
txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'schema':'P196_PHASE17_TWO_INDEX_V1','files':files})
handoff=save('HANDOFF.json',{'schema':'P196_PHASE17_TWO_HANDOFF_V1','status':'SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','subjects':subjects,'api':api,'source_index':source_index,'contract':contract,'review':review,'comparison':comparison,'index':index,'native_projection':full_pin,'pure_native_projection':pure_pin,'counts':dict(counts,files=len(files)),'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','author_native_calls':0,'query_calls':0})
print(json.dumps({'handoff':handoff,'index':index,'api':api,'native_projection':full_pin,'pure_native_projection':pure_pin,'counts':dict(counts,files=len(files)),'scope':full['scope'],'checks':len(checks),'failures':0}))
