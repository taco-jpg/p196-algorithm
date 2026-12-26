from pathlib import Path
import contextlib,io,json,re,hashlib,runpy
P=Path(__file__).resolve().parent
checks=[]
def read(n):return(P/n).read_text()
def pin(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def check(label,test,evidence=None):
 checks.append({'label':label,'pass':bool(test),'evidence':evidence})
 if not test:raise AssertionError(label)
def eq(label,a,b):check(label,a==b,{'actual':pin(a) if isinstance(a,str) else a,'expected':pin(b) if isinstance(b,str) else b})
def decl(s,n):
 m=re.search(r'(?m)^(?:private )?theorem '+re.escape(n)+r'\b',s);assert m,n
 tail=s[m.start():];end=re.search(r'\n(?=(?:private theorem|theorem|def|end)\b)',tail)
 return(tail[:end.start()] if end else tail).rstrip('\n')+'\n\n'
def balanced(s):
 stack=[];pairs={')':'(',']':'[','}':'{'}
 for ch in s:
  if ch in '([{':stack.append(ch)
  if ch in ')]}':
   if not stack or stack.pop()!=pairs[ch]:return False
 return not stack

generated=['OneLowTwoBackSevenAdvance.lean.txt','ImportedAudit.lean.txt','CONSTRUCTION.json','ENDPOINTS.json','POINT_ADAPTERS.json','PublicPoint.lean.inc','PublicSmall.lean.inc','PublicSelected.lean.inc']
before={n:read(n) for n in generated}
with contextlib.redirect_stdout(io.StringIO()):tools=runpy.run_path(str(P/'build_source.py'))
for n,raw in before.items():eq('exact regenerated '+n,read(n),raw)
s=read('OneLowTwoBackSevenAdvance.lean.txt');audit=read('ImportedAudit.lean.txt')
meta=json.loads(read('ENDPOINTS.json'));c=json.loads(read('CONSTRUCTION.json'))
parent=read('context/ParentSource.lean.txt');three=read('context/ThreeAdvance.lean.txt');foundation=read('context/LychrelDigitSums.lean.txt')
for label,raw,sha in [('source',s,'a463f148c851368aa749b9594f5678c0f292e06bad7c651026f6119651aff1d9'),('audit',audit,'bd91161e21098e1bdcdf38f4e3712aca30c69d6ea6fb36f22a79aeb571cde699'),('parent',parent,'d9fb188a453d385117b1c7739a65a4998b61eaa7f094db3fa63beea5072e6621'),('ThreeAdvanceV2',three,'5ee857eac4f50364847a25f5fb3b3afd7f267f969577cf0c1946ef275168cf6b'),('Foundation',foundation,'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57')]:eq(label+' exact SHA256',pin(raw)['sha256'],sha)
eq('sole literal import',re.findall(r'(?m)^import .+$',s),['import P196.Direct196Nongrowth.OneLowTwoBackThreeFourNine'])
eq('unchanged source options',re.findall(r'(?m)^set_option .+$',s),re.findall(r'(?m)^set_option .+$',parent))
for label,raw in [('source',s),('audit',audit)]:
 check(label+' balanced delimiters',balanced(raw));check(label+' terminal LF',raw.endswith('\n'))
 check(label+' no proof escape',not re.search(r'\b(?:sorry|admit|axiom|unsafe|extern|implemented_by|native_decide)\b',raw))
check('no enumeration tactic',not re.search(r'\b(?:interval_cases|fin_cases|simp_all)\b',s))
eq('four public endpoints',len(re.findall(r'(?m)^theorem ',s)),4)
eq('four full examples',len(re.findall(r'(?m)^example\b',audit)),4)
eq('four axiom requests',len(re.findall(r'(?m)^#print axioms ',audit)),4)
eq('exact argument counts',[e['argument_count'] for e in meta['endpoints']],[15,14,26,32])
eq('all public names',[e['name'] for e in meta['endpoints']],['actual_low_zero_one_one_back_zero_one_zero','actual_low_zero_one_zero_back_one_one_small','physical_seven_advance','selected_eight_three_seven_advance'])
for e in meta['endpoints']:
 actual=decl(s,e['name']).split(e['name'],1)[1].split(':= by',1)[0].rstrip()
 eq(e['name']+' complete literal type',actual,e['source_type'])
 eq(e['name']+' binder names',tools['binders'](tools['split_type'](actual)[0]),e['argument_names'])
 check(e['name']+' exact full audit example',e['complete_audit_example'] in audit)
 check(e['name']+' full audit call',e['fully_qualified_name']+' '+' '.join(e['argument_names']) in audit)
 for n in c['own_definitions']|c['external_definitions']:check(e['name']+' expanded '+n,re.search(r'\b'+n+r'\b',e['expanded_type']) is None)
pm=json.loads(read('context/ParentEndpoints.json'))
eq('complete inherited32 argument body',tools['split_type'](meta['endpoints'][3]['source_type'])[0].strip('\n'),tools['split_type'](pm['endpoints'][2]['source_type'])[0].strip('\n'))
eq('seven literal helpers',len(c['copied_helpers']),7)
for n,body in c['copied_helpers'].items():eq('literal parent helper '+n,body,decl(parent,n));eq('literal assembled helper '+n,body,decl(s,n))
adapters=json.loads(read('POINT_ADAPTERS.json'))
eq('two exact point adapters',len(adapters),2)
eq('point edit counts',[len(a['edits']) for a in adapters],[7,13])
for a,context,original in [(adapters[0],three,'actual_low_zero_zero_one_back_zero_one_zero'),(adapters[1],parent,'actual_low_zero_zero_one_back_one_one_zero')]:
 eq(a['name']+' exact original body',a['original'],decl(context,original))
 eq(a['name']+' exact current body',a['current'],decl(s,a['name']))
 v=a['original']
 for i,(old,new) in enumerate(a['edits']):eq(a['name']+' forward unique '+str(i),v.count(old),1);v=v.replace(old,new,1)
 eq(a['name']+' full forward',v,a['current'])
 for i,(old,new) in enumerate(reversed(a['edits'])):
  if new: eq(a['name']+' inverse unique '+str(i),v.count(new),1);v=v.replace(new,old,1)
  else:
   # Deletions are reconstructed by replaying the exact prior forward prefix.
   index=len(a['edits'])-1-i;prefix=a['original']
   for before_edit,after_edit in a['edits'][:index]:prefix=prefix.replace(before_edit,after_edit,1)
   eq(a['name']+' deletion inverse binding '+str(i),prefix.replace(old,new,1),v);v=prefix
 eq(a['name']+' full inverse',v,a['original'])

rows=[(5,11,4,9,1,1,0),(7,14,9,9,0,0,0),(5,11,4,10,1,1,1),(6,12,5,11,0,0,0),(6,12,6,14,0,1,1)]
parsed=[]
for row in c['own_definitions']['SevenNextRows']['body'].split(' ∨\n'):
 values=re.findall(r'\b(?:x|y|z|q|eta|theta|phi)=(\d+)\b',row);parsed.append(tuple(map(int,values)))
eq('five exact supplied rows',parsed,rows)
for index,(x,y,z,q,eta,theta,phi) in enumerate(rows):
 for name,actual,expected in [('U reflected',(x+eta)//10,0),('T reflected',(y+theta)//10,1),('R reflected',(z+phi)//10,0),('T emission',x%10+(x+eta)%10,y),('R emission',(y+1)%10+(y+theta)%10,z),('Q emission',(z+1)%10+(z+phi)%10,q)]:eq('row'+str(index+1)+' '+name,actual,expected)
 check('row'+str(index+1)+' actual bits',all(0<=v<=1 for v in [eta,theta,phi]))
 eq('row'+str(index+1)+' U linear',2*x+eta,y)
 eq('row'+str(index+1)+' R linear',2*y+1+theta,z+20)
 check('row'+str(index+1)+' new E offset in copied range',1<=x-4<=3)
 eq('row'+str(index+1)+' outgoing tuple',(x//10,(y+1)//10,(z+1)//10),[(0,1,0),(0,1,1),(0,1,0),(0,1,0),(0,1,0)][index])
eq('exact strict supplied rows',[r for r in rows if r[3]==9],rows[:2])
exit_parsed=[tuple(map(int,re.findall(r'\b(?:x|y|z|q|eta|theta|phi)=(\d+)\b',r))) for r in c['own_definitions']['SevenExitRows']['body'].split(' ∨\n')]
eq('all three equality rows literal',exit_parsed,rows[2:])
eq('U5 E family',(5-4,5-4+9),(1,10));eq('U7 E family',(7-4,7-4+9),(3,12));eq('U6 E family',(6-4,6-4+9),(2,11))
eq('strict U5 following ports',(rows[0][4:],(5//10,12//10,5//10)),((1,1,0),(0,1,0)))
eq('strict U7 following ports',(rows[1][4:],(7//10,15//10,10//10)),((0,0,0),(0,1,1)))
eq('new Q-small exact emission',(9%10+10%10,10%10+10%10),(9,0))
check('Q-small maximum output',0+1<=1)
check('upper11 tail contradiction',2*11+1-20<9)
check('E1 growth upper bound',9+1+1==11)

point=decl(s,'actual_low_zero_one_one_back_zero_one_zero');small=decl(s,'actual_low_zero_one_zero_back_one_one_small');physical=decl(s,'physical_seven_advance');selected=decl(s,'selected_eight_three_seven_advance');scalar=decl(s,'seven_scalar');follow=decl(s,'one_ten_zero_one_zero_q_small')
for text in ['have hXRange : x+eta≤9','have hYLinear : y=2*x+eta','have hYRange : 9≤y ∧ y≤18','by_cases hYNine : y=9','have hZ0 : z=0','have hQSmall : q≤2','have hZLinear : z+20=2*y+1+theta','by_cases hZNine : z=9','have hQLinear : q=2*z+1+phi','rcases hCover with h9 | h10 | h11 | h14']:
 check('deductive scalar stage '+text,text in scalar)
for text in ['hEta hTheta hPhi hUBEq hTBEq hRBEq hTF hRF hQF hCover','rw [hIndex,hTL] at hRF','carry T (i+1)=(T i+1)/10','rw [hIndex,hRL] at hQF']:
 check('actual point transport '+text,text in point)
for text in ['(hUpper : u i ≤ 11)','(hTLow : carry (nextColumns u L) i = 1)','(hRLow : carry (nextColumns (nextColumns u L) L) i = 0)','have hTLe : T i≤3','have hRZero : R i=0','have hQEqual : Q i=phi','exact ⟨hUNine,hTNine,hRZero,hQSmall⟩']:
 check('Q-small exact proof '+text,text in small)
check('Q-small no unneeded R-back premise','hRBack' not in small)
for text in ['(hj : j<E) (hFirst : u 0=1)','three_seven_fields (u j)','actual_low_zero_one_one_back_zero_one_zero u L k hu hkL','room_from_first_and_lower u E L k hu hEL hkLe hkL hFirst hRange.1','matched_e_step e E k 4 (u k-4)','hUBK,hTBK,hRBK,hRows,hNextE.1,hNextE.2,hNextU,hNextT,hNextR']:
 check('physical complete step '+text,text in physical)
room=decl(s,'room_from_first_and_lower')
for text in ['(hk : k≤E) (hkL : k<L)','(hFirst : u 0=1) (hLower : 5≤u k)','have hIndex : L-1-k=0','hu.2.2.2.1 k hkL','rw [hIndex,hFirst] at hReflection']:
 check('reflection room exact '+text,text in room)
for text in ['room_from_zero_low_one_back u L ell hu hNextL hU0 hUL hUB','have hEllE : ell<E','growth_identity e E ell he heg (Nat.zero_lt_succ k) hEllE','rw [heu ell hNextL,hPred,hECurrent] at hGrowth','one_growth_upper (u ell)','actual_low_zero_one_zero_back_one_one_small u L ell hu hNextL']:
 check('U5 actual following obstruction '+text,text in follow)
body=c['own_definitions']['SevenAdvanceProfile']['body']
eq('profile has19 top-level fields',body.count(' ∧'),18)
for text in ['u j=7 ∧ T j=14 ∧ R j=9 ∧ Q j=9 ∧ k<E','carry u k=0 ∧ carry T k=1 ∧ carry R k=1','carry u (L-k)=0 ∧ carry T (L-k)=1 ∧ carry R (L-k)=0','e k=(u k-4)+9*carry e (E-k)','carry e (k+1)=carry e (E-k)','carry T (k+1)=(T k+1)/10']:
 check('profile retained field '+text,text in body)
body=c['own_definitions']['SevenSelectedProgress']['body']
for text in ['ThreeFourNineSelectedProgress e u E L start i selected ∧','i+2<selected → u (i+2)=7 →','SevenAdvanceProfile e u E L j ∧ k≤selected ∧ selected-k<selected-j','k<selected ∧ u k=7 ∧ T k=14 ∧ R k=9 ∧ Q k=9','carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=0','e k=3+9*carry e (E-k)','k=selected ∧ SevenExitRows']:
 check('selected complete retained field '+text,text in body)
for text in ['selected_eight_three_four_nine e u E L start i selected','refine ⟨hParent,?_⟩','have hSevenAt : u j=7 := hSeven','(hParent.1.2 hpBefore).1','have hAtE : e j=(u j-3)+9*carry e (E-j) := hEJ','have hNextLe : k+1≤selected','Nat.lt_of_le_of_lt hNextLe hSelectedL','by_cases hNextEqual : k+1=selected','small_not_cover (Q (k+1)) hSmall hNextCover']:
 check('selected same history proof '+text,text in selected)
check('no witness replacement','∃' not in selected and 'Classical.choose' not in selected)
check('only strict U5 eliminated',selected.index('by_cases hEqual : k=selected')<selected.index('rcases hStrict with hFive | hSevenK'))
check('all three equality outcomes returned','seven_selected (u k)' in selected)
check('current Q cover always includes equality','Or.inr (by simpa only [hEqual] using hExit)' in selected)
check('following Q cover always includes equality','Or.inr (by simpa only [hNextEqual] using hExit)' in selected)
check('no strengthened original premise','hSecond' not in tools['split_type'](meta['endpoints'][3]['source_type'])[0])
check('changed outgoing frame is explicit', 'back000' in read('PROOF.md'))

findings=[
 'The full4 public interface has15/14/26/32 arguments and imports only the complete current ThreeFourNine R1 source.',
 'The final32-argument header is identical to its parent. The whole parent is returned first, preserving all earlier strict and selected-equality conclusions.',
 'The bounded supplier comparison found no exact held public low011/back010 point; no neighboring low/back vector was substituted.',
 'Seven literal helper bodies and both complete point-adapter inverses are bound to exact source contexts; source-only reuse is not labeled accepted.',
 'The first point obtains actual carry bounds, reflected equations, and nongrowing emissions at one physical index and applies the new deductive scalar proof.',
 'The scalar proof separates y=9 and z=9 explicitly, normalizes the remaining remainders, and derives five rows from the supplied four-value Q cover without a census.',
 'All30 reflected/emission equations on the five supplied rows are checked. Both strict rows and all three equality rows remain correlated with their actual inward bits.',
 'The strict initial U7 uses the original ThreeAdvance row, yielding following low011/back010 and SAME E4/13 with matched E carries.',
 'The first following index is initially only <=E. Its new U>=5 bound and the retained original u0=1 exclude equality with E by actual admissibility reflection.',
 'The existing matched_e_step at base4 transports to E1/10, E2/11, or E3/12 according to the actual U value, with matching outgoing E low/back.',
 'No E alias is silently selected. The nineteen-field physical result returns every current coefficient, incoming cut, five-row outcome, and outgoing carry equation.',
 'The second public point weakens the prior upper11 point to the needed low010, reflected U/T11 interface. No reflected-R hypothesis is assumed.',
 'At that point U10/11 would give T<=3, contradicting T-back1. U9 gives eta1/T9/theta1, then T-low1 forces R0 and R-low0 gives Q<=1.',
 'Only when the first successor is strict does the SAME selected certificate supply the following Q cover, including the following equality case.',
 'The U5 row supplies E1/10. Actual U-low0/back1 derives the following E room, and the actual growing E equation bounds its U by11.',
 'Consequently strict U5 contradicts the following Q cover. Selected U5/Q10 and both selected U6 rows are preserved without a next-column premise.',
 'The surviving strict U7 has actual inward000, outgoing low011, E3/12, and matching outgoing E carry; every field is returned at the same index.',
 'The selected witness remains unchanged and the distance selected-k strictly decreases from selected-j by one.',
 'The changed low011/back000 E3/12 state is not an asserted recurrence. The complete old history remains available for a later exact API match.',
 'All local and inherited research predicates are expanded in the full audit; every endpoint has its complete explicit call and axiom query.',
 'No compiler, native checker, provider-original acquisition, ref/main mutation, assignment search, or actual196 admission is performed or claimed.'
]
report={'schema':'p196-source-author-review-v1','module':meta['module'],'status':'PASS_SOURCE_CHECKS_ONLY','checks_passed':len(checks),'checks_failed':0,'findings_count':len(findings),'source':pin(s),'audit':pin(audit),'checks':checks,'findings':[{'id':'F'+str(i+1).zfill(2),'finding':v} for i,v in enumerate(findings)],'supplied_rows':rows,'complete_endpoints':meta['endpoints'],'qualification':{'lean_execution':False,'native_acceptance':False,'provider_original_acquisition':False,'ref_mutation':False,'assignment_search':False,'whole_parent_retained':True},'reproduction':'Run python check_source.py in the exact extracted packet; only source generation and data validation run.'}
(P/'AUTHOR_CHECKS.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'findings':len(findings),'source':pin(s),'audit':pin(audit),'report':pin((P/'AUTHOR_CHECKS.json').read_text())}))
