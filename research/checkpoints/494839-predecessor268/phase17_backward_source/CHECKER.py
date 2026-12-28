from pathlib import Path
import copy,json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase17_backward';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
PRE='P196.W20ScalarT240.';checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(p,s):
 q=P/p;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(s);return pin(s)
def save(p,x):return txt(p,json.dumps(x,ensure_ascii=False,indent=2)+'\n')
old=json.loads((R/'semantic_pending/phase21_global_carry/packet/COMPLETE_API.json').read_text())
native=json.loads((R/'semantic_pending/phase21_global_carry/packet/NATIVE_PROJECTION.json').read_text())
sources={}
for a in old['whole_sources']:
 s=copy.deepcopy(a);s['role']='reference';s['path']='reference/'+s['module'].replace('.','/')+'.lean.txt';sources[s['module']]=s
new_root={'Terminal25PairFutureAlgebra':('bb1df6f74c08aa2160f7eebe39aeb5112abde6c7','phase25_pair_algebra_first'),'Terminal25PairFutureActual':('2f3d8ad78ba55fffa1f1c55ccd4779aece68121d','phase25_pair_actual_first'),'Terminal21TripleFutureAlgebra':('c57f5767a76cd06e4c8b9b7337bf634e102bea85','phase21_triple_algebra_first'),'Terminal21TripleFutureActual':('11e3c7f134ef8b045121ea6009caec57131fdf3c','phase21_triple_actual_first')}
primary={'Terminal17BackwardAlgebra':'503fd1bd58f2c2ba2c5857b3b36af37b489ad4db','Terminal17BackwardActual':'da77014b30b87c702432050c8c9df226e897f928'}
for n,(sha,folder) in new_root.items():
 p=R/'root_pending/checkpoint267/source/P196/W20ScalarT240'/(n+'.lean');s=p.read_text();ck(n+' accepted source pin',pin(s)['git_blob']==sha)
 sources[PRE+n]={'module':PRE+n,'namespace':re.search(r'^namespace (\S+)',s,re.M).group(1),'role':'reference','path':'reference/'+(PRE+n).replace('.','/')+'.lean.txt','local_source':str(p),'pin':pin(s),'source_text':s,'imports':re.findall(r'^import (\S+)$',s,re.M)}
for n,sha in primary.items():
 p=D/'source/P196/W20ScalarT240'/(n+'.lean');s=p.read_text();ck(n+' exact uninvoked source',pin(s)['git_blob']==sha)
 sources[PRE+n]={'module':PRE+n,'namespace':'W20ScalarT240.Terminal17Backward','role':'primary','path':'source/'+(PRE+n).replace('.','/')+'.lean.txt','local_source':str(p),'pin':pin(s),'source_text':s,'imports':re.findall(r'^import (\S+)$',s,re.M)}
whole=list(sources.values());own=[];called=[];prints=[]
for n in primary:
 s=sources[PRE+n];own.extend(parse(s['source_text'],s['module'],s['path'])[1]);prints.extend({'module':s['module'],'command':m.group(),'qualified_name':s['namespace']+'.'+m.group(1)} for m in re.finditer(r'^#print axioms (\S+)$',s['source_text'],re.M))
calls={'Spec':['capsB','edgeB','scalarCarry','norm','leftRow','cut'],'OuterHead':['headDigit','HeadData','caps_head_data'],'ExceptionalHead':['caps_head_bulk_except45'],'ThirdGraph':['caps_width_three'],'ColumnNormalization':['highCarryAt','edge_ports'],'ActualPrefixForward':['caps_forward_prefix'],'Terminal76BoundaryAlgebra':['step'],'ExceptionalPrefix':['partialRaw'],'Terminal17ThreeFutureAlgebra':['TripleProfile','SevenProfile','row18','row19'],'Terminal17ThreeFutureActual':['caps_phase17_triple_profile','caps_phase17_seven_third_profile'],'Terminal17ZeroFiveFutureAlgebra':['ZeroFiveRowsProfile'],'Terminal17ZeroFiveFutureActual':['ActualZeroFiveProfile','caps_phase17_zero_five_future'],'Terminal17TwoFutureAlgebra':['TwoRowsProfile'],'Terminal17TwoFutureActual':['ActualTwoProfile','caps_phase17_two_future'],'Terminal17OneFourFutureActual':['ActualOneFourProfile','caps_phase17_one_four_future'],'Terminal17SixZeroFutureActual':['ActualCoalescedProfile','caps_phase17_coalesced_future'],'Terminal17RemainingFutureActual':['ActualRemainingProfile','caps_phase17_remaining_future'],'Terminal21TripleFutureActual':['caps_phase23_cut2_zero']}
for n,names in calls.items():
 s=sources[PRE+n];ordinary=[x for x in names if not(n=='Spec' and x=='norm')];called.extend(parse(s['source_text'],s['module'],s['path'],ordinary)[1])
 if n=='Spec':
  r=copy.deepcopy(next(r for r in old['called_declarations'] if r['module']==PRE+n and r['name']=='norm'));r['source_file']=s['path'];called.append(r)
for s in whole:
 txt(s['path'],s['source_text']);ck(s['module']+' whole identity',pin(s['source_text'])==s['pin'])
 if s['role']=='primary':
  ck(s['module']+' direct imports complete',all(i in sources for i in s['imports']));ck(s['module']+' no holes',not re.search(r'\b(?:sorry|admit)\b|^\s*axiom\s',s['source_text'],re.M));ck(s['module']+' no native evaluator',not re.search(r'\bnative_decide\b|^#(?:eval|reduce)',s['source_text'],re.M))
for r in own+called:
 s=sources[r['module']]['source_text'];sp=r['span'];key=r['source_scoped_id'];ck(key+' char span',s[sp['char_start']:sp['char_end']]==r['full']);ck(key+' byte span',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(key+' split',r['type']+r['separator']+r['body']==r['full'])
 for f in ['full','type','body']:ck(key+' '+f+' pin',pin(r[f])==r[f+'_pin'])
A=sources[PRE+'Terminal17BackwardAlgebra']['source_text'];B=sources[PRE+'Terminal17BackwardActual']['source_text']
def rec(n):return next(r for r in own if r['name']==n)
global_type=rec('caps_phase17_refined_triple')['type']
ck('global only original caps/base',all(x in global_type for x in ['(hc : capsB width rows=true)','(hb : base=0 ∨ base=80 ∨ base=160)']) and all(x not in global_type for x in ['(hw','(hentry','(hcases','Selection']))
ck('actual width internally derived',B.count('caps_width_three width rows hc')>=6)
ck('fixed zero23 internally reused',B.count('Terminal21TripleFuture.caps_phase23_cut2_zero width rows hc base hb')==3)
ck('zero/five preserves actual H23', 'p.2.1' in rec('caps_phase17_zero_five_excluded')['body'] and 'zero.symm.trans one' in rec('caps_phase17_zero_five_excluded')['body'])
ck('remaining7 preserves actual H23','p.2.2.1' in rec('caps_phase17_remaining_excluded')['body'])
ck('two common excludes exactly C23one arms',rec('caps_phase17_two_common')['body'].count('zero.symm.trans bad.2.2.1')==2)
ck('complete seven profile branches retained','rcases hr with h2 | h4 | h6 | h9' in B and 'rcases hr with h1r | h6 | h8' in B)
ck('two selected new finite scope76','∀ r : Fin 19, ∀ a b : Fin 2,' in A and A.count('decide +kernel')==1)
ck('new gate imports existing TripleProfile','def TripleProfile' not in A and 'TripleProfile 2 r.val a.val' in A)
ck('no query/candidate evaluator',all(x not in A+B for x in ['#eval','#reduce','native_decide']))
ck('two exact actual edges only',B.count('caps_forward_prefix width rows hc base hb')==2)
for t,b in [(17,'a'),(18,'b')]:
 ck('distinct actual suffix'+str(t),'obtain ⟨'+b+','+b+'a,e'+str(t)+'⟩' in B);ck('preserved prefix width'+str(t),f'{t} (by decide) 3 (by decide) hw 3 (by decide)' in B)
ck('folded actual cut17 bound','rw [acut] at prior' in B and 'simpa only [acut] using result' in B)
ck('same Q19 image joined','simpa only [q19] using common.2.2.1' in B)
ck('all k choices exhausted','rcases prior with ⟨h0,_⟩ | ⟨h2,_⟩ | ⟨h5,_⟩ | ⟨h7,_⟩' in B)
ck('no cross-base word identity',all(x not in B for x in ['base+80','base + 80','rows =','Construction']))
ck('nine exact audits',len(prints)==9)
accepted={r['module']:copy.deepcopy(r) for r in native['accepted_rows']};im=copy.deepcopy(native['complete_import_map'])
for s in whole:im[s['module']]=s['imports']
root_receipts=dict(new_root);root_receipts['Terminal21CarryOneActual']=('c11cff492ea9574d92483ce7300a6e157bb913e0','phase21_global_actual_first')
bindings=[]
for n,(sha,folder) in root_receipts.items():
 d=R/'root_pending/checkpoint267/native'/folder;j=json.loads((d/'RECEIPT.json').read_text());raw=pin(Path(j['object']).read_bytes());s=sources[PRE+n];out=(d/'STDOUT.txt').read_text();selectors=re.findall(r'^#print axioms (\S+)$',s['source_text'],re.M)
 audits=re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)",out)
 ck(n+' exact Root original PASS',j['status']=='PASS' and j['exit_code']==0 and j['source_git_blob']==sha and j['source_sha256']==s['pin']['sha256']);ck(n+' raw original',raw['bytes']==j['object_bytes'] and raw['sha256']==j['object_sha256']);ck(n+' all audit selectors',audits==[s['namespace']+'.'+x for x in selectors]);ck(n+' no rejected audit','sorryAx' not in out and 'Lean.ofReduceBool' not in out)
 row={'module':PRE+n,'source':s['pin'],'object':raw,'path':j['object'],'original_result':pin((d/'RECEIPT.json').read_bytes()),'qualification':'ROOT_ACCEPTED_FIRST_ORIGINAL','restoration_only':True,'audit_selectors':len(selectors),'historical_driver_audit_count':j['axiom_prints'],'empty_axiom_format_preserved':True}
 accepted[PRE+n]=row;bindings.append(row)
 for f in ['RECEIPT.json','STDOUT.txt','STDERR.txt']:txt('prior/'+folder+'/'+f,(d/f).read_text())
order=[];active=set()
def visit(m):
 if m=='Std' or m in order:return
 ck(m+' graph acyclic',m not in active);active.add(m)
 for x in im[m]:visit(x)
 active.remove(m);order.append(m)
for n in primary:visit(PRE+n)
objects=R/'root_pending/checkpoint235/native/objects';selected={}
for m in order:
 if m in {PRE+n for n in primary}:continue
 r=copy.deepcopy(accepted[m]);p=objects/(m.replace('.','/')+'.olean');ck(m+' restored raw exists',p.is_file());ck(m+' restored raw identity',pin(p.read_bytes())==r['object']);r['path']=str(p);r['restoration_only']=True;selected[m]=r
subjects=[{'module':PRE+n,'source':sources[PRE+n]['pin'],'path':sources[PRE+n]['local_source'],'status':'NOT_INVOKED'} for n in primary]
full={'schema':'P196_PHASE17_BACKWARD_NATIVE_PROJECTION_V1','status':'SOURCE_ONLY_NOT_INVOKED','scope':{'subjects':2,'pending_imports':0,'accepted_originals':len(selected),'modules':len(order),'audits':len(prints)},'subjects':subjects,'accepted_rows':[selected[m] for m in order if m in selected],'dependency_order':order,'complete_import_map':{m:im[m] for m in order},'prints':prints,'limits':native['limits'],'objects_root':str(objects),'native_owner':'Root','author_native_calls':0,'accepted_source_replays':0,'query_calls':0}
ck('complete2/61/63/9',full['scope']=={'subjects':2,'pending_imports':0,'accepted_originals':61,'modules':63,'audits':9});full_pin=save('NATIVE_PROJECTION.json',full)
order=[];visit(PRE+'Terminal17BackwardAlgebra');pure=copy.deepcopy(full);pure['subjects']=subjects[:1];pure['accepted_rows']=[selected[m] for m in order if m in selected];pure['dependency_order']=order;pure['complete_import_map']={m:im[m] for m in order};pure['prints']=[p for p in prints if p['module']==PRE+'Terminal17BackwardAlgebra'];pure['scope']={'subjects':1,'pending_imports':0,'accepted_originals':len(pure['accepted_rows']),'modules':len(order),'audits':len(pure['prints'])};ck('pure1/9/10/1',pure['scope']=={'subjects':1,'pending_imports':0,'accepted_originals':9,'modules':10,'audits':1});pure_pin=save('PURE_NATIVE_PROJECTION.json',pure)
native_bindings=save('NATIVE_BINDINGS.json',{'schema':'P196_PHASE17_BACKWARD_NATIVE_BINDINGS_V1','new_root_originals':bindings,'global_author_handoff':'d44a739cd50786a398f035456a9efd92405f8c2f','global_author_projection':'cea857cded0f0ea2c26c788f4ab16f57feb1f447','original_resource_and_failure_history':'All complete prior accepted rows are preserved in the projection; no original counts are reset.','native_calls':0})
counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)}
api=save('COMPLETE_API.json',{'schema':'P196_PHASE17_BACKWARD_COMPLETE_API_V1','status':'SOURCE_ONLY_NOT_INVOKED','own_declarations':own,'called_declarations':called,'whole_sources':whole,'prints':prints,'counts':counts,'qualification':'Exact own and complete direct caller contracts plus whole sources. Accepted future contracts are reused, not independently reproved. Complete transitive native cone is separately bound.'})
si=save('SOURCE_INDEX.json',{'schema':'P196_PHASE17_BACKWARD_SOURCE_INDEX_V1','sources':[{k:v for k,v in s.items() if k!='source_text'} for s in whole]})
contract=save('CONTRACT.json',{'schema':'P196_PHASE17_BACKWARD_CONTRACT_V1','status':'SOURCE_ONLY_NATIVE_PENDING','same_caps_rows_base':True,'bases':[0,80,160],'global_caller_extra_width_prefix_selection_inlet':False,'width3':'derived from accepted ThirdGraph','new_global_supplier':'Terminal21TripleFuture.caps_phase23_cut2_zero','survivors':{'k2_H17cut3zero':[14,16],'k2_H17cut3one':[11,18],'k7_H17cut3zero':[4,6],'k7_H17cut3one':[1,8]},'common_future':{'H19cut3':1,'H20cut3':0,'Q19take3':[[6,7,9],[6,7,14]],'Q20take3':[12,15,9]},'excluded':'k0 and k5; k7 (r2,a0),(r6,a1),(r9,a0); k2 C23=1 branches','new_finite_statement':'76 cases r:Fin19,a,b:Fin2 select only the accepted phase17/18 row19 image; no accepted future classifier is replayed.','actual_new_prefix_edges':[17,18],'prefix_depths':[3,3],'actual_ports':'Separate H17cut3 and H18cut3, both supplied by the same actual caps rows.','native_owner':'Root','author_native_calls':0,'query_calls':0})
review=save('REVIEW.json',{'schema':'P196_PHASE17_BACKWARD_AUTHOR_REVIEW_V1','status':'SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','subjects':subjects,'counts':counts,'checks':{'passed':len(checks),'failed':0},'semantic_findings':['All zero/five and remaining-seven exclusions compare the identical actual H23cut2 with the accepted zero theorem.','The two-family common theorem drops only the two branches with H23cut2=1, retaining the exact H19/H20 cuts and row19/20 prefixes.','The new small selection theorem retains both actual phase17 and phase18 omitted carries and feeds only the selected row19 image.','Global cover derives width, head17 and the actual triple internally; no other base is identified.'],'limitations':['The two new sources are uninvoked.','No complete caps/P196 exclusion is asserted.'],'native_scope':full['scope'],'native_owner':'Root','author_native_calls':0,'query_calls':0})
comp=save('COMPARISON.json',{'schema':'P196_PHASE17_BACKWARD_COMPARISON_V1','checks':checks,'passed':len(checks),'failed':0,'native_calls':0,'query_calls':0})
txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'schema':'P196_PHASE17_BACKWARD_INDEX_V1','files':files})
handoff=save('HANDOFF.json',{'schema':'P196_PHASE17_BACKWARD_HANDOFF_V1','status':'SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','subjects':subjects,'api':api,'source_index':si,'contract':contract,'review':review,'comparison':comp,'native_projection':full_pin,'pure_native_projection':pure_pin,'native_bindings':native_bindings,'index':index,'counts':dict(counts,files=len(files)),'checks':{'passed':len(checks),'failed':0},'native_scope':full['scope'],'native_owner':'Root','author_native_calls':0,'query_calls':0})
print(json.dumps({'handoff':handoff,'index':index,'api':api,'counts':dict(counts,files=len(files)),'checks':len(checks),'scope':full['scope'],'pure_scope':pure['scope']}))
