from pathlib import Path
import copy,json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase21_global_carry';P=D/'packet'
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
PRE='P196.W20ScalarT240.';checks=[];peer_checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)});assert v,n
def pk(n,v):
 peer_checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(p,s):
 q=P/p;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(s);return pin(s)
def save(p,x):return txt(p,json.dumps(x,ensure_ascii=False,indent=2)+'\n')
apis=[json.loads((R/p).read_text()) for p in ['semantic_pending/phase17_two_future/packet/COMPLETE_API.json','semantic_pending/root_cp266_future_peer/packet/COMPLETE_API.json','semantic_pending/phase17_remaining_future/packet/COMPLETE_API.json']]
sources={}
for api in apis:
 for old in api['whole_sources']:
  s=copy.deepcopy(old);s['role']='reference';s['path']='reference/'+s['module'].replace('.','/')+'.lean.txt'
  if s['module'] in sources:ck(s['module']+' shared whole source',s['pin']==sources[s['module']]['pin'])
  sources[s['module']]=s
def add(name,path,sha,role):
 s=path.read_text();ck(name+' exact source',pin(s)['git_blob']==sha)
 sources[PRE+name]={'module':PRE+name,'namespace':re.search(r'^namespace (\S+)',s,re.M).group(1),'role':role,'path':('source/' if role=='primary' else 'reference/')+(PRE+name).replace('.','/')+'.lean.txt','local_source':str(path),'pin':pin(s),'source_text':s,'imports':re.findall(r'^import (\S+)$',s,re.M)}
for n,h in [('Terminal17ZeroFiveFutureAlgebra','b7d4e855acbe4341ff0d98325ad458e823a1044a'),('Terminal17ZeroFiveFutureActual','86fbd910c1b2fd728e1d9b4a1cfeae28a5ed0755')]:
 add(n,R/'root_pending/checkpoint267/source/P196/W20ScalarT240'/(n+'.lean'),h,'independent_review_subject')
add('ThirdGraph',D/'inputs/ThirdGraph.lean.txt','eea35d900a104453faf7257fb0b3559e50265236','reference')
add('Terminal21CarryOneActual',D/'source/P196/W20ScalarT240/Terminal21CarryOneActual.lean','c11cff492ea9574d92483ce7300a6e157bb913e0','primary')
whole=list(sources.values());primary=sources[PRE+'Terminal21CarryOneActual'];own=parse(primary['source_text'],primary['module'],primary['path'])[1]
zero_own=[]
for n in ['Terminal17ZeroFiveFutureAlgebra','Terminal17ZeroFiveFutureActual']:
 s=sources[PRE+n];zero_own.extend(parse(s['source_text'],s['module'],s['path'])[1])
calls={'Spec':['capsB','edgeB','scalarCarry','norm','headDigit','leftRow','cut'],'ExceptionalPrefix':['partialRaw'],'OuterHead':['HeadData','caps_head_data'],'ExceptionalHead':['caps_head_bulk_except45'],'ThirdGraph':['caps_width_three'],'ColumnNormalization':['highCarryAt','edge_ports'],'ActualPrefixForward':['caps_forward_prefix'],'Terminal76BoundaryAlgebra':['step'],'Terminal17ThreeFutureAlgebra':['TripleProfile','SevenProfile','row18','row19','row20','row21'],'Terminal17ThreeFutureActual':['caps_phase17_triple_profile','caps_phase17_seven_third_profile'],'Terminal17ZeroFiveFutureActual':['caps_phase17_zero_five_cut21_one'],'Terminal17TwoFutureActual':['caps_phase17_two_cut21_one'],'Terminal17OneFourFutureActual':['ActualOneFourProfile','caps_phase17_one_four_future'],'Terminal17SixZeroFutureActual':['ActualCoalescedProfile','caps_phase17_coalesced_future'],'Terminal17RemainingFutureActual':['ActualRemainingProfile','caps_phase17_remaining_future'],'Terminal21PairFutureActual':['caps_phase21_pair_profile']}
calls['Spec'].remove('headDigit');calls['OuterHead'].append('headDigit')
called=[];prints=[];zero_prints=[]
for n,names in calls.items():
 s=sources[PRE+n];ordinary=[x for x in names if not(n=='Spec' and x=='norm')];called.extend(parse(s['source_text'],s['module'],s['path'],ordinary)[1])
 if n=='Spec':
  r=copy.deepcopy(next(r for r in apis[0]['called_declarations'] if r['module']==PRE+'Spec' and r['name']=='norm'));r['source_file']=s['path'];called.append(r)
for s in whole:
 txt(s['path'],s['source_text']);ck(s['module']+' whole identity',pin(s['source_text'])==s['pin'])
 if s['role'] in ['primary','independent_review_subject']:
  ck(s['module']+' direct imports complete',all(i in sources for i in s['imports']))
  ck(s['module']+' no holes',not re.search(r'\b(?:sorry|admit)\b|^\s*axiom\s',s['source_text'],re.M))
  ck(s['module']+' no native evaluation',not re.search(r'\bnative_decide\b|^#(?:eval|reduce)',s['source_text'],re.M))
  dest=prints if s['role']=='primary' else zero_prints
  dest.extend({'module':s['module'],'command':m.group(),'qualified_name':s['namespace']+'.'+m.group(1)} for m in re.finditer(r'^#print axioms (\S+)$',s['source_text'],re.M))
for r in own+called+zero_own:
 s=sources[r['module']]['source_text'];sp=r['span'];k=r['source_scoped_id']
 ck(k+' char span',s[sp['char_start']:sp['char_end']]==r['full']);ck(k+' byte span',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(k+' split',r['type']+r['separator']+r['body']==r['full'])
 for f in ['full','type','body']:ck(k+' '+f+' identity',pin(r[f])==r[f+'_pin'])
def decl(rs,n):return next(r for r in rs if r['name']==n)
G=primary['source_text'];gt=decl(own,'caps_phase21_cut2_one')['type'];pt=decl(own,'caps_phase21_one_pair_profile')['type']
ck('only global caps/base caller',all(x in gt for x in ['(hc : capsB width rows=true)','(hb : base=0 ∨ base=80 ∨ base=160)']) and all(x not in gt for x in ['(hw','(hentry','(r :','(k :','Selection','TripleProfile']))
for label,needle in [('width internally accepted','have hw : 3≤width := caps_width_three width rows hc'),('head17 accepted','caps_head_bulk_except45 width rows hc (base+17) ht not45'),('length17 actual','(caps_head_data width rows hc (base+17) ht).source_length'),('actual prefix','take_three (rows.getD (base+17) []) hw17'),('complete four k cover','rcases profile with ⟨h0,_⟩ | ⟨h2,_⟩ | ⟨h5,_⟩ | ⟨h7,_⟩'),('seven low4','rcases hr with h2 | h4 | h6 | h9'),('seven high3','rcases hr with h1r | h6 | h8'),('same actual pair substitution','uc.trans (caps_phase21_cut2_one width rows hc base hb)')]:ck(label,needle in G)
for label,needle,count in [('zero/five','Terminal17ZeroFiveFuture.caps_phase17_zero_five_cut21_one',2),('two','Terminal17TwoFuture.caps_phase17_two_cut21_one',1),('remaining','Terminal17RemainingFuture.caps_phase17_remaining_future',3),('one/four','Terminal17OneFourFuture.caps_phase17_one_four_future',2),('coalesced','Terminal17SixZeroFuture.caps_phase17_coalesced_future',2),('remaining second conjunct','exact p.2.1',3),('other third conjunct','exact p.2.2.1',4)]:ck(label+' exact calls',G.count(needle)==count)
ck('no new finite calculation or cross-base identity',all(x not in G for x in ['decide +kernel','native_decide','#eval','#reduce','base+80','base + 80','rows =','Construction']))
ck('four declarations/three audits',len(own)==4 and len(prints)==3)
ck('actual c23 retained','c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 2' in pt)
for t,row in [(21,'[9,5+2*c.val]'),(22,'[18,11+4*c.val]'),(23,'[16,11+4*c.val]'),(24,'[14,3+9*c.val]')]:ck('correlated row'+str(t),f'(rows.getD (base+{t}) []).take 2={row}' in pt)
A=sources[PRE+'Terminal17ZeroFiveFutureAlgebra']['source_text'];B=sources[PRE+'Terminal17ZeroFiveFutureActual']['source_text']
for r in zero_own:pk(r['source_scoped_id']+' complete type/body',r['type']+r['separator']+r['body']==r['full'])
for label,needle in [('zero76 image','TripleProfile 0 r.val a.val → row19 0 r a b=[6,3,5]'),('five76 image','TripleProfile 5 r.val a.val → row19 5 r a b=[6,3,5]'),('middle16 scope','theorem middle_future : ∀ c d u v : Fin 2,'),('exact future equality','middle21 c d=[9,1+4*u.val+2*v.val]'),('exact selected carries','u=1 ∧ v=1 ∧ c=0 ∧ q19=[6,3,5] ∧ q20=[12,6,10] ∧ q21=[9,7]'),('accepted short image reused','have q19 := zero_five_row19 k r a b hk entry')]:pk(label,needle in A)
zt=decl(zero_own,'caps_phase17_zero_five_future')['type']
pk('zero/five same caps/base/width3/prefix',all(x in zt for x in ['(hc : capsB width rows=true)','(hb : base=0 ∨ base=80 ∨ base=160)','(hw : 3≤width)','(hk : k=0 ∨ k=5)','[10,k,r]']))
pk('zero/five no future or carry caller',all(x not in zt for x in ['Selection','headDigit','highCarryAt','TripleProfile']))
pk('four actual edges',B.count('caps_forward_prefix width rows hc base hb')==4)
for t,d,b in [(17,3,'a'),(18,3,'b'),(19,3,'c'),(20,2,'d')]:
 pk('actual suffix'+str(t),'obtain ⟨'+b+','+b+'a,e'+str(t)+'⟩' in B);pk('actual crop'+str(t),re.search(r'\b'+str(t)+r' \(by decide\) 3 \(by decide\) hw '+str(d)+r' \(by decide\)',B) is not None)
for label,needle in [('actual17 bound','rw [acut] at prior'),('same row21 join','q21.symm.trans actual21'),('global future internally supplied','Terminal21PairFuture.caps_phase21_pair_profile width rows hc base hb'),('actual21 cut','ua.symm'),('actual23 cut','va.symm')]:pk(label,needle in B)
pk('zero/five no row periodicity',all(x not in B for x in ['base+80','base + 80','rows =','Construction']))
pk('seven complete zero/five selectors',len(zero_prints)==7)
N=json.loads((P/'NATIVE_PROJECTION.json').read_text());NC=json.loads((P/'NATIVE_COMPARISON.json').read_text())
ck('native import279/0',NC['passed']==279 and NC['failed']==0);ck('native current subject',N['subjects'][0]['source']==primary['pin']);ck('native1/56/57/3',N['scope']=={'subjects':1,'pending_imports':0,'accepted_originals':56,'modules':57,'audits':3})
counts={'own':len(own),'called':len(called),'zero_five_review_declarations':len(zero_own),'whole_sources':len(whole),'prints':len(prints),'zero_five_prints':len(zero_prints)}
api=save('COMPLETE_API.json',{'schema':'P196_GLOBAL_PHASE21_COMPLETE_API_V1','status':'SOURCE_ONLY_NOT_INVOKED','own_declarations':own,'called_declarations':called,'independent_zero_five_subject_declarations':zero_own,'whole_sources':whole,'prints':prints,'independent_zero_five_prints':zero_prints,'counts':counts,'qualification':'Author global composition and independent Root zero/five review are separate. Accepted source texts are exact. Full transitive native projection is bound separately; no finite/native/query evaluation here.'})
si=save('SOURCE_INDEX.json',{'schema':'P196_GLOBAL_PHASE21_SOURCE_INDEX_V1','sources':[{k:v for k,v in s.items() if k!='source_text'} for s in whole]})
contract=save('CONTRACT.json',{'schema':'P196_GLOBAL_PHASE21_CONTRACT_V1','source':primary['pin'],'caller':{'caps':'capsB width rows=true','rows':'same actual rows','base':[0,80,160],'width':'arbitrary Nat'},'derived_width':'accepted ThirdGraph.caps_width_three','actual_entry':'Q17.take3=[10,k,r] from actual length and accepted head17','complete_cases':{'0':'ZeroFive','2':'TwoFuture','5':'ZeroFive','7':'all seven accepted low/high ThirdProfile cases'},'conclusion':'actual H21cut2=1','correlated_pairs':{'c':'actual H23cut2:Fin2','Q21':[9,'5+2c'],'Q22':[18,'11+4c'],'Q23':[16,'11+4c'],'Q24':[14,'3+9c']},'new_caller_prefix_selection_or_inlet':False,'cross_base_row_identity':False,'native_owner':'Root','author_native_calls':0,'query_calls':0})
peer=save('ZERO_FIVE_PEER.json',{'schema':'P196_ROOT_ZERO_FIVE_INDEPENDENT_PEER_V1','status':'CLOSED_NO_SOURCE_DEFECT','subjects':[sources[PRE+n]['pin'] for n in ['Terminal17ZeroFiveFutureAlgebra','Terminal17ZeroFiveFutureActual']],'checks':peer_checks,'passed':len(peer_checks),'failed':0,'semantic_findings':['Two new76-case images reuse accepted TripleProfile and yield the identical row19=[6,3,5].','The new16-case connection joins the same actual Q21 to its accepted global formula, forcing H19cut3=0 and H21cut2=H23cut2=1.','Four actual suffix carries at17..20 remain separate; exact target depths3,3,3,2 retain the moving20 crop.','All future and triple premises are internally discharged from the original caps/rows/base; caller assumptions are unchanged.'],'native_qualification':'Root accepted originals are retained. Algebra has five clean stdout audits; its historical driver count4 omits one empty-axiom selector and is preserved.','native_calls':0,'finite_evaluations':0,'query_calls':0})
review=save('REVIEW.json',{'schema':'P196_GLOBAL_PHASE21_AUTHOR_REVIEW_V1','status':'SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','source':primary['pin'],'counts':counts,'checks':{'passed':len(checks),'failed':0},'native_import_checks':{'passed':NC['passed'],'failed':0},'independent_zero_five_peer':peer,'result':'All four k families return the same actual H21cut2=1. No width, prefix, selection or carry premise is added to the global theorem.','limitations':['New source uninvoked.','No complete P196/caps contradiction.','No accepted finite proof, physical query or native source replay.'],'native_owner':'Root','native_scope':N['scope']})
comp=save('COMPARISON.json',{'schema':'P196_GLOBAL_PHASE21_COMPARISON_V1','checks':checks,'passed':len(checks),'failed':0,'native_calls':0,'query_calls':0})
txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']}
idx=save('INDEX.json',{'schema':'P196_GLOBAL_PHASE21_INDEX_V1','files':files})
handoff=save('HANDOFF.json',{'schema':'P196_GLOBAL_PHASE21_HANDOFF_V1','status':'SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','source':primary['pin'],'source_path':primary['local_source'],'api':api,'source_index':si,'contract':contract,'review':review,'comparison':comp,'independent_zero_five_peer':peer,'native_projection':pin((P/'NATIVE_PROJECTION.json').read_bytes()),'native_bindings':pin((P/'NATIVE_BINDINGS.json').read_bytes()),'index':idx,'counts':dict(counts,files=len(files)),'checks':{'author':len(checks),'native_imports':NC['passed'],'independent_zero_five':len(peer_checks),'failed':0},'native_scope':N['scope'],'native_owner':'Root','author_native_calls':0,'query_calls':0})
print(json.dumps({'handoff':handoff,'index':idx,'api':api,'source':primary['pin'],'zero_five_peer':peer,'counts':dict(counts,files=len(files)),'checks':{'author':len(checks),'native_imports':NC['passed'],'independent_zero_five':len(peer_checks),'failed':0},'native_scope':N['scope']}))
