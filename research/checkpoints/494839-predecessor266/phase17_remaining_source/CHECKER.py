from pathlib import Path
import copy, json, re, sys
R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/phase17_remaining_future'
P=D/'packet'; P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
PRE='P196.W20ScalarT240.'
BASE=R/'semantic_pending/phase17_six_zero_future/coalesced/packet'
prior=json.loads((BASE/'COMPLETE_API.json').read_text())
oldproj=json.loads((BASE/'NATIVE_PROJECTION.json').read_text())
checks=[]
def ck(n,v):
    checks.append({'name':n,'pass':bool(v)}); assert v,n
def txt(path,s):
    q=P/path;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(s);return pin(s)
def save(path,obj):return txt(path,json.dumps(obj,ensure_ascii=False,indent=2)+'\n')
primary={'Terminal17RemainingFutureAlgebra':'10b93307f1125f84505705a4fa3252061d60aa4d','Terminal17RemainingFutureActual':'de455677599b3575b35e7091f4d507e24896b74a'}
needed={'Spec','ExceptionalPrefix','OuterHead','HeadDomains','Terminal76BoundaryAlgebra','Terminal17PairProfileAlgebra','Terminal17PairProfileActual','Terminal17ThreeFutureAlgebra','ActualPrefixForward','ColumnNormalization'}
whole=[]
for s in prior['whole_sources']:
    if s['module'].split('.')[-1] in needed:
        s=copy.deepcopy(s);s['role']='reference';whole.append(s)
for name in list(primary)+['Terminal17ThreeFutureActual','ExceptionalHead']:
    if name in primary: local=D/'source/P196/W20ScalarT240'/(name+'.lean')
    elif name=='ExceptionalHead':local=D/'inputs/ExceptionalHead.lean.txt'
    else:local=R/'root_pending/checkpoint264/source/P196/W20ScalarT240'/(name+'.lean')
    s=local.read_text()
    whole.append({'module':PRE+name,'namespace':re.search(r'^namespace (\S+)',s,re.M).group(1),'role':'primary' if name in primary else 'reference','path':('source' if name in primary else 'reference')+'/P196/W20ScalarT240/'+name+'.lean.txt','local_source':str(local),'pin':pin(s),'source_text':s,'imports':re.findall(r'^import (\S+)$',s,re.M)})
sources={s['module']:s for s in whole}
own=[];prints=[]
for name,sha in primary.items():
    s=sources[PRE+name];ck(name+' exact frozen source',s['pin']['git_blob']==sha)
    own.extend(parse(s['source_text'],s['module'],s['path'])[1])
    prints.extend({'module':s['module'],'command':m.group(),'qualified_name':s['namespace']+'.'+m.group(1)} for m in re.finditer(r'^#print axioms (\S+)$',s['source_text'],re.M))
ck('accepted ExceptionalHead exact source',sources[PRE+'ExceptionalHead']['pin']['git_blob']=='9c07ed078e039705f7fd78a085483f68b21d28d3')
ck('accepted fe12 exact source',sources[PRE+'Terminal17ThreeFutureActual']['pin']['git_blob']=='fe12d68fcf22442b0f2ab67a2b58607b9737a791')
calls={'Spec':['capsB','scalarCarry','leftRow','cut','norm'], 'ExceptionalPrefix':['partialRaw'], 'OuterHead':['headDigit'], 'Terminal76BoundaryAlgebra':['step'], 'Terminal17ThreeFutureAlgebra':['row18','row19','row20','row21','row22','row23','row24','row25','SevenProfile'], 'Terminal17ThreeFutureActual':['caps_phase17_seven_third_profile'], 'ExceptionalHead':['caps_head_bulk_except45'], 'ActualPrefixForward':['caps_forward_prefix'], 'ColumnNormalization':['highCarryAt']}
called=[]
for name,names in calls.items():
    s=sources[PRE+name]
    ordinary=[n for n in names if not(name=='Spec' and n=='norm')]
    called.extend(parse(s['source_text'],s['module'],s['path'],ordinary)[1])
    if name=='Spec':
        r=copy.deepcopy(next(r for r in prior['called_declarations'] if r['module']==PRE+'Spec' and r['name']=='norm'))
        r['source_file']=s['path'];called.append(r)
for s in whole:
    txt(s['path'],s['source_text']);ck(s['module']+' whole pin',pin(s['source_text'])==s['pin'])
    if s['role']=='primary':
        ck(s['module']+' no proof holes',not re.search(r'\b(?:sorry|admit)\b|^\s*axiom\s',s['source_text'],re.M))
        ck(s['module']+' no native evaluator',not re.search(r'\bnative_decide\b|^#(?:eval|reduce)',s['source_text'],re.M))
        ck(s['module']+' direct imports fully retained',all(i in sources for i in s['imports']))
for r in own+called:
    s=sources[r['module']]['source_text'];sp=r['span'];key=r['source_scoped_id']
    ck(key+' character span',s[sp['char_start']:sp['char_end']]==r['full'])
    ck(key+' byte span',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full'])
    ck(key+' type/body split',r['type']+r['separator']+r['body']==r['full'])
    for f in ['full','type','body']:ck(key+' '+f+' pin',pin(r[f])==r[f+'_pin'])
A=sources[PRE+'Terminal17RemainingFutureAlgebra']['source_text'];B=sources[PRE+'Terminal17RemainingFutureActual']['source_text']
main=next(r for r in own if r['name']=='caps_phase17_remaining_future')
ck('same caps rows base width3',all(v in main['type'] for v in ['(rows : List (List Nat))','(hc : capsB width rows=true)','(hb : base=0 ∨ base=80 ∨ base=160)','(hw : 3≤width)']))
ck('only exact actual entry alternatives',all(v in main['type'] for v in ['(r=2 ∧ highCarryAt','(r=6 ∧ highCarryAt','(r=9 ∧ highCarryAt']))
ck('no extra head/Selection caller premise',not any(v in main['type'] for v in ['Selection','PairProfile','headDigit','headDomain']))
ck('established head supplier called once',B.count('caps_head_bulk_except45 width rows hc')==1)
ck('true head25 eight derived internally','bulk.trans rooted' in B and 'eq25.symm.trans actual25' in B)
ck('eight separate same-row edges',B.count('caps_forward_prefix width rows hc base hb')==8)
for phase,sd,td,bit in [(17,3,3,'a'),(18,3,3,'b'),(19,3,3,'c'),(20,3,2,'d'),(21,2,2,'e'),(22,2,2,'f'),(23,2,2,'g'),(24,2,1,'h')]:
    ck('distinct actual suffix '+str(phase),'obtain ⟨'+bit+','+bit+'a,e'+str(phase)+'⟩' in B)
    ck('exact crop/depth '+str(phase),re.search(r'\b'+str(phase)+r' \(by decide\) '+str(sd)+r' \(by decide\) \w+ '+str(td)+r' \(by decide\)',B) is not None)
ck('r2/r9 inlet internally derived',B.count('have prior := caps_phase17_seven_third_profile')==2)
ck('no inter-base row equation',not any(v in B for v in ['base+80','base + 80','rows =','Construction']))
ck('three fixed finite cases',all('private theorem remaining_'+v in A for v in ['two','six','nine']))
ck('computable profile instance', 'private instance' in A and 'noncomputable instance' not in A)
ck('seven audit selectors',len(prints)==7)
accepted={r['module']:copy.deepcopy(r) for r in oldproj['accepted_rows']}
im=copy.deepcopy(oldproj['complete_import_map'])
fe_dir=R/'root_pending/checkpoint264/native/phase17_three_actual_first'
fe=json.loads((fe_dir/'RECEIPT.json').read_text())
fe_obj=pin(Path(fe['object']).read_bytes())
ck('fe12 original is accepted',fe['status']=='PASS' and fe['source_git_blob']=='fe12d68fcf22442b0f2ab67a2b58607b9737a791' and fe['axiom_prints']==3)
ck('fe12 exact accepted raw',fe_obj['bytes']==fe['object_bytes'] and fe_obj['sha256']==fe['object_sha256'])
accepted[PRE+'Terminal17ThreeFutureActual']={'module':PRE+'Terminal17ThreeFutureActual','source':sources[PRE+'Terminal17ThreeFutureActual']['pin'],'object':fe_obj,'path':fe['object'],'original_result':pin((fe_dir/'RECEIPT.json').read_bytes()),'qualification':'ROOT_ACCEPTED_FIRST_ORIGINAL','restoration_only':True}
for s in whole: im[s['module']]=s['imports']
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
    p=objects/(m.replace('.','/')+'.olean');ck(m+' existing accepted path',p.is_file())
    ck(m+' exact raw original',pin(p.read_bytes())==r['object'])
    r['path']=str(p);r['restoration_only']=True
subjects=[{'module':PRE+n,'source':sources[PRE+n]['pin'],'path':sources[PRE+n]['local_source'],'status':'NOT_INVOKED'} for n in primary]
full={'schema':'P196_PHASE17_REMAINING_NATIVE_PROJECTION_V1','status':'SOURCE_ONLY_NOT_INVOKED','scope':{'subjects':2,'pending_imports':0,'accepted_originals':len(selected),'modules':len(order),'audits':len(prints)},'subjects':subjects,'accepted_rows':[selected[m] for m in order if m in selected],'dependency_order':order,'complete_import_map':{m:im[m] for m in order},'prints':prints,'limits':oldproj['limits'],'objects_root':str(objects),'native_owner':'Root','author_native_calls':0,'accepted_source_replays':0,'query_calls':0}
full_pin=save('NATIVE_PROJECTION.json',full)
full_order=order[:];order=[];visit(PRE+'Terminal17RemainingFutureAlgebra')
pure=copy.deepcopy(full);pure['subjects']=subjects[:1]
pure['accepted_rows']=[selected[m] for m in order if m in selected]
pure['dependency_order']=order;pure['complete_import_map']={m:im[m] for m in order}
pure['prints']=[r for r in prints if r['module']==PRE+'Terminal17RemainingFutureAlgebra']
pure['scope']={'subjects':1,'pending_imports':0,'accepted_originals':len(pure['accepted_rows']),'modules':len(order),'audits':len(pure['prints'])}
ck('pure minimal 1/8/9/3',pure['scope']=={'subjects':1,'pending_imports':0,'accepted_originals':8,'modules':9,'audits':3})
pure_pin=save('PURE_NATIVE_PROJECTION.json',pure)
txt('prior/FE12_ORIGINAL_RECEIPT.json',(fe_dir/'RECEIPT.json').read_text())
old_start=A.index('theorem remaining_future_head_eight')
old_end=A.index('#print axioms RemainingProfile')
historical=A[:old_start]+A[old_end:]
historical=historical.replace('#print axioms remaining_future_head_eight\n','')
oldpin=txt('history/LOCAL_UNINVOKED_DOMAIN_ONLY_ALGEBRA.lean.txt',historical)
ck('retained domain-only predecessor exact',oldpin['git_blob']=='c3d59b8ff1f5dae56da6e6dc93b2165fc0008ea0')
history=save('HISTORY.json',{'schema':'P196_PHASE17_REMAINING_HISTORY_V1','predecessor':oldpin,'predecessor_status':'LOCAL_DRAFT_NOT_INVOKED','current':sources[PRE+'Terminal17RemainingFutureAlgebra']['pin'],'change':'Add explicit head-eight specialization to the domain-only pure profile, and consume already-accepted ExceptionalHead in the actual bridge. No measured source failure and no native or query replay.'})
counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)}
api=save('COMPLETE_API.json',{'schema':'P196_PHASE17_REMAINING_COMPLETE_API_V1','status':'SOURCE_ONLY_NOT_INVOKED','own_declarations':own,'called_declarations':called,'whole_sources':whole,'prints':prints,'counts':counts,'qualification':'Full own and direct called declarations with whole supplier texts. Native graph is transitive and accepted raw objects are read-only. This checker performs no finite predicate, physical query or Lean invocation.'})
source_index=save('SOURCE_INDEX.json',{'schema':'P196_PHASE17_REMAINING_SOURCE_INDEX_V1','sources':[{k:v for k,v in s.items() if k!='source_text'} for s in whole]})
contract=save('CONTRACT.json',{'schema':'P196_PHASE17_REMAINING_CONTRACT_V1','status':'SOURCE_ONLY_NATIVE_PENDING','same_rows_caps_base':True,'minimum_width':3,'bases':[0,80,160],'entry':'Q17.take3=[10,7,r]','actual_entry_alternatives':[[2,0],[6,1],[9,0]],'entry_port':'actual highCarryAt Q17 scalarCarry(base+17) 3','actual_edge_phases':list(range(17,25)),'source_depths':[3,3,3,3,2,2,2,2],'target_depths':[3,3,3,2,2,2,2,1],'global_head_supplier':{'module':PRE+'ExceptionalHead','theorem':'W20ScalarT240.caps_head_bulk_except45','source':sources[PRE+'ExceptionalHead']['pin'],'specialization':'t=base+25; t<240 and t%80!=45 by allowed bases; root digit=8'},'conclusion':{'H19cut3':'0 for r9; 1 for r2/r6','H21cut2':1,'H23cut2':1,'Q18':'[1,15,4/13/18] for r2/r6/r9','Q19':'[6,7,10] for r2/r6; [6,7,15] for r9','Q20':'[12,15,1] for r2/r6; [12,15,10] for r9','Q21':[9,7],'Q22':[18,15],'Q23':[16,15],'Q24':[14,12],'Q25':[8]},'r2_and_r9_inlets':'Derived internally from accepted SevenProfile; only r6 wrapper retains its actual inlet-one hypothesis.','no_extra_caller_selection':True,'no_other_base_word_equality':True,'head25_six':'No new conditional head-six consumer is authored; accepted ExceptionalHead already excludes that head.','native_owner':'Root','native_projection':full_pin,'pure_native_projection':pure_pin,'finite_or_physical_query_calls':0})
txt('SOURCE_GENERATOR.py',(D/'build_source.py').read_text())
txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
review=save('REVIEW.json',{'schema':'P196_PHASE17_REMAINING_AUTHOR_REVIEW_V1','status':'SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','checks':{'passed':len(checks),'failed':0},'counts':counts,'sources':subjects,'native_scope':full['scope'],'actual_carry_alignment':'a,b,c,d at source depth3; e,f,g,h at depth2. Moving20 reduces to2 and moving24 reduces to1. All ports are actual omitted suffixes of the identical row sequence.','head_binding':'Existing caps_head_bulk_except45 in namespace W20ScalarT240 supplies head25=8; no head/carry premise is added.','source_proof_qualification':'Finite certificates are specified in Lean and have not been invoked. No old query or accepted proof is replayed.','native_owner':'Root','author_native_calls':0,'query_calls':0})
comparison=save('COMPARISON.json',{'schema':'P196_PHASE17_REMAINING_COMPARISON_V1','checks':checks,'passed':len(checks),'failed':0,'native_calls':0,'query_calls':0})
txt('CHECKER.py',Path(__file__).read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'schema':'P196_PHASE17_REMAINING_INDEX_V1','files':files})
handoff=save('HANDOFF.json',{'schema':'P196_PHASE17_REMAINING_HANDOFF_V1','status':'SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','subjects':subjects,'api':api,'source_index':source_index,'contract':contract,'review':review,'comparison':comparison,'history':history,'index':index,'native_projection':full_pin,'pure_native_projection':pure_pin,'counts':dict(counts,files=len(files)),'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','author_native_calls':0,'query_calls':0})
print(json.dumps({'handoff':handoff,'index':index,'api':api,'native_projection':full_pin,'pure_native_projection':pure_pin,'counts':dict(counts,files=len(files)),'scope':full['scope'],'checks':len(checks),'failures':0}))
