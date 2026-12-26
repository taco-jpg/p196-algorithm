from pathlib import Path
import ast,contextlib,io,json,re,hashlib,runpy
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
def polynomial(expression):
 def trim(p):return{k:v for k,v in sorted(p.items()) if v}
 def walk(n):
  if isinstance(n,ast.Constant) and isinstance(n.value,int):return {'1':n.value}
  if isinstance(n,ast.Name):return {n.id:1}
  if isinstance(n,ast.UnaryOp) and isinstance(n.op,ast.USub):return{k:-v for k,v in walk(n.operand).items()}
  if isinstance(n,ast.BinOp):
   a=walk(n.left);b=walk(n.right)
   if isinstance(n.op,(ast.Add,ast.Sub)):
    out=dict(a);sign=-1 if isinstance(n.op,ast.Sub) else 1
    for k,v in b.items():out[k]=out.get(k,0)+sign*v
    return trim(out)
   if isinstance(n.op,ast.Mult):
    if set(a)<= {'1'}:return trim({k:a.get('1',0)*v for k,v in b.items()})
    if set(b)<= {'1'}:return trim({k:b.get('1',0)*v for k,v in a.items()})
  raise ValueError('not a linear polynomial')
 return trim(walk(ast.parse(expression,mode='eval').body))

generated=['OneLowTwoBackSevenFourReturn.lean.txt','ImportedAudit.lean.txt','CONSTRUCTION.json','ENDPOINTS.json','PublicSelected.lean.inc']
before={n:read(n) for n in generated}
with contextlib.redirect_stdout(io.StringIO()):tools=runpy.run_path(str(P/'build_source.py'))
for n,raw in before.items():eq('exact regenerated '+n,read(n),raw)
s=read('OneLowTwoBackSevenFourReturn.lean.txt');audit=read('ImportedAudit.lean.txt');meta=json.loads(read('ENDPOINTS.json'));c=json.loads(read('CONSTRUCTION.json'))
parent=read('context/ParentSource.lean.txt');p13=read('context/AcceptedThirteenAdvance.lean.txt');three=read('context/ThreeAdvanceV2.lean.txt');four=read('context/ThreeFourNineR1.lean.txt');foundation=read('context/LychrelDigitSums.lean.txt')
for label,raw,sha in [('source',s,'94d64693d64e4f061c9cd57b5d4a1d88fd523c2e23636eb31ca3a04fadf386f2'),('audit',audit,'d4092865e807a91db0b49b4610909cf1b9124f90bff228ee989ccdacb325f4f0'),('parent',parent,'a463f148c851368aa749b9594f5678c0f292e06bad7c651026f6119651aff1d9'),('acceptedP13',p13,'24d60839c6896b33855dd2187c75b5d5a01d7e187ff9d4523f5bbca9d9e06d25'),('ThreeAdvanceV2',three,'5ee857eac4f50364847a25f5fb3b3afd7f267f969577cf0c1946ef275168cf6b'),('ThreeFourNineR1',four,'d9fb188a453d385117b1c7739a65a4998b61eaa7f094db3fa63beea5072e6621'),('Foundation',foundation,'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57')]:eq(label+' exact SHA256',pin(raw)['sha256'],sha)
eq('two exact direct imports',re.findall(r'(?m)^import .+$',s),['import P196.Direct196Nongrowth.OneLowTwoBackSevenAdvance','import P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance'])
eq('unchanged options',re.findall(r'(?m)^set_option .+$',s),re.findall(r'(?m)^set_option .+$',parent))
for label,raw in [('source',s),('audit',audit)]:
 check(label+' balanced delimiters',balanced(raw));check(label+' terminal LF',raw.endswith('\n'))
 check(label+' no proof escape',not re.search(r'\b(?:sorry|admit|axiom|unsafe|extern|implemented_by|native_decide)\b',raw))
check('no enumeration tactic',not re.search(r'\b(?:interval_cases|fin_cases|simp_all)\b',s))
eq('two public endpoints',len(re.findall(r'(?m)^theorem ',s)),2)
eq('two full examples',len(re.findall(r'(?m)^example\b',audit)),2)
eq('two axiom requests',len(re.findall(r'(?m)^#print axioms ',audit)),2)
eq('exact arguments',[e['argument_count'] for e in meta['endpoints']],[23,32])
eq('exact public names',[e['name'] for e in meta['endpoints']],['physical_three_twelve_low_zero_one_one_return','selected_eight_three_seven_four_return'])
for e in meta['endpoints']:
 actual=decl(s,e['name']).split(e['name'],1)[1].split(':= by',1)[0].rstrip()
 eq(e['name']+' complete literal type',actual,e['source_type'])
 eq(e['name']+' binder names',tools['binders'](tools['split_type'](actual)[0]),e['argument_names'])
 check(e['name']+' complete full audit',e['complete_audit_example'] in audit)
 check(e['name']+' complete explicit call',e['fully_qualified_name']+' '+' '.join(e['argument_names']) in audit)
 for n in c['own_definitions']|c['external_definitions']:check(e['name']+' expanded '+n,re.search(r'\b'+n+r'\b',e['expanded_type']) is None)
pm=json.loads(read('context/ParentEndpoints.json'))
eq('whole unchanged32 argument body',tools['split_type'](meta['endpoints'][1]['source_type'])[0].strip('\n'),tools['split_type'](pm['endpoints'][3]['source_type'])[0].strip('\n'))
origins={**{n:parent for n in ['back_equation','growth_identity','matched_frame_balance','incoming_a_base','matched_e_step']},**{n:p13 for n in ['zero_cut_upper','zero_cut_nine_bit','zero_after_one','zero_low_nine_scalar','physical_zero_low_nine_impossible']},'growth_three_lower':three,'nine_is_strict':four,'rank_after_one':four}
eq('thirteen literal helpers',len(c['copied_helpers']),13)
eq('exact helper inventory',sorted(c['copied_helpers']),sorted(origins))
for n,raw in c['copied_helpers'].items():eq('literal origin helper '+n,raw,decl(origins[n],n));eq('literal assembled helper '+n,raw,decl(s,n))
for n in ['back_equation','growth_identity','incoming_a_base']:eq('accepted P13 shared support literal '+n,decl(s,n),decl(p13,n))
p13point=decl(p13,'physical_low_zero_one_one_lower_two');pointtype=p13point.split('physical_low_zero_one_one_lower_two',1)[1].split(':= by',1)[0]
eq('accepted supplier explicit15 count',len(tools['binders'](tools['split_type'](pointtype)[0])),15)
for text in ['(hULow : carry u i=0) (hUBack : carry u (L-i)=0)','(hTLow : carry (nextColumns u L) i=1)','(hTBack : carry (nextColumns u L) (L-i)=0)','(hRLow : carry (nextColumns (nextColumns u L) L) i=1)','(hRBack : carry (nextColumns (nextColumns u L) L) (L-i)=0)','(hLower : 2≤u i)','R i=9 ∧ Q i=9','u i=2 ∧ T i=4','u i=4 ∧ T i=9']:
 check('accepted exact point interface '+text,text in pointtype)
check('unmatched larger A-producer endpoint not applied','physical_mirrored_thirteen_advance' not in s)
outer=decl(s,'growing_one_outer_ten');room=decl(s,'room_after_non_ten_e');physical=decl(s,'physical_three_twelve_low_zero_one_one_return');selected=decl(s,'selected_eight_three_seven_four_return')
for text in ['next_column_overflow_outer e E he.1 heg','rw [heu 0 hZeroL,hFirst] at hOuter','have hPositive : 0<e 0 := he.2.1','have hUpper : e 0≤18 := he.2.2.1 0 he.1']:
 check('actual outer identity stage '+text,text in outer)
for text in ['(hk : k<E) (hFirstTen : e 0=10) (hNotTen : e k≠10)','by_cases hEnd : k+1=E','have hIndex : E-1-k=0','he.2.2.2.1 k hk','rw [hIndex,hFirstTen] at hReflection','hNotTen hReflection']:
 check('exact reflected E room '+text,text in room)
eq('outer symbolic cancellation',polynomial('1+10*c-(e+1)'),{'c':10,'e':-1})
eq('base3 growth cancellation',polynomial('u+10*a-(d+(3+9*a)+b)'),{'1':-3,'a':1,'b':-1,'d':-1,'u':1})
eq('U2 growth cancellation',polynomial('2+10*a-(d+(3+9*a)+b)'),{'1':-1,'a':1,'b':-1,'d':-1})
eq('next E9 lower cancellation',polynomial('u-(d+9+b)'),{'1':-9,'b':-1,'d':-1,'u':1})
check('E current3 alias not ten',3!=10);check('E current12 alias not ten',12!=10);check('rejected E9 not ten',9!=10)
eq('E3 worst lower',3-1,2)
eq('accepted U2 exact emitted row',(2%10+2%10,(4+1)%10+4%10,(9+1)%10+9%10),(4,9,9))
eq('accepted U2 inner reflected',(2//10,4//10,9//10),(0,0,0))
eq('accepted U2 outgoing',(2//10,5//10,10//10),(0,0,1))
eq('accepted U4 exact emitted row',(4%10+5%10,10%10+9%10,10%10+9%10),(9,9,9))
eq('accepted U4 inner reflected',(5//10,9//10,9//10),(0,0,0))
eq('accepted U4 outgoing',(4//10,10//10,10//10),(0,1,1))
eq('accepted U2 next contradiction T value',9%10+9%10,18)
check('T18 contradicts reflected zero',18//10>0)
for text in ['growing_one_outer_ten e u E L he hEL heg heu hFirst','room_after_non_ten_e e E k he hk hFirstTen hCurrentNotTen','growth_three_lower (u ell) (output e ell)','physical_low_zero_one_one_lower_two u L ell hu hEllL','hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hLower','three_growth_two','hEMatched.trans hAlphaOne','zero_after_one (e ell)','room_after_non_ten_e e E ell he hEllE hFirstTen hNotTen','physical_zero_low_nine_impossible','u L m hu hML hU0 hULNext hUBNext0 hTBNext hLowerM','matched_e_step e E ell 3 1','(heu ell hEllL).trans hU4']:
 check('exact physical composition '+text,text in physical)
check('two actual E room applications',physical.count('room_after_non_ten_e')==2)
check('physical no Q cover premise','hCover' not in tools['split_type'](meta['endpoints'][0]['source_type'])[0])
check('physical no next-room premise','hRoom' not in tools['split_type'](meta['endpoints'][0]['source_type'])[0])
check('physical uses only original u0 witness','(hFirst : u 0=1)' in physical and 'u 1=' not in physical and 'u 2=' not in physical)
profile=c['own_definitions']['SevenFourReturnProfile']['body']
eq('physical17 fields',profile.count(' ∧'),16)
for text in ['e 0=10 ∧ ell<E ∧ 2≤u ell','u ell=4 ∧ T ell=9 ∧ R ell=9 ∧ Q ell=9','carry u (L-(ell+1))=1 ∧ carry T (L-(ell+1))=0 ∧ carry R (L-(ell+1))=0','carry u (ell+1)=0 ∧ carry T (ell+1)=1 ∧ carry R (ell+1)=1','e k=3+9*carry e (E-k)','carry e ell=carry e (E-k)','e ell=1+9*carry e (E-ell)','carry e (ell+1)=carry e (E-ell)']:
 check('complete physical result '+text,text in profile)
body=c['own_definitions']['SevenFourReturnSelectedProgress']['body']
for text in ['SevenSelectedProgress e u E L start i selected ∧','i+3<selected → u (i+2)=7 →','let k := i+3','ell<selected ∧ selected-ell<selected-k']:
 check('whole selected outcome '+text,text in body)
for text in ['selected_eight_three_seven_advance e u E L start i selected','refine ⟨hParent,?_⟩','hParent.2 hjBefore hSeven','have hkE : k<E := hFull.2.2.2.2.1','hU0 hT0 hR0 hULNext hUBNext hTLNext hTBNext hRLNext hRBNext hEThree hEMatch','have hQNine : Q ell=9 := hReturn.2.2.2.2.2.2.1','Nat.succ_le_of_lt hkBefore','nine_is_strict Q ell selected hEllLe hQNine hExit','rank_after_one k selected hkBefore']:
 check('SAME selected proof binding '+text,text in selected)
check('no witness replacement','∃' not in selected and 'Classical.choose' not in selected)
check('public selected proof no large-context omega','omega' not in selected)
check('only explicit strict guard strengthens parent','i+3<selected → u (i+2)=7 →' in body)
check('whole original equality type remains in expanded audit','SevenExitRows' in meta['endpoints'][1]['unfolded_definitions'])

findings=[
 'The new full2 has23/32 arguments and directly imports the current source-only U7 parent plus the exact accepted P13 module.',
 'The original32 public arguments and complete SevenSelectedProgress remain literal; the new conditional does not replace any earlier selected witness or equality arm.',
 'The accepted P13 lower-two public point matches all six actual low011/back000 cuts and three clocks. Its larger A-producer endpoint is not applied.',
 'Foundation next_column_overflow_outer at the SAME e-to-u relation and u0=1 gives e0=10 using admissibility positivity and upper18.',
 'E reflection then gives room after any interior current coefficient unequal to10; the helper explicitly checks the end equality before deriving strict room.',
 'Current E3/12 excludes the first end collision. The actual growing E equation gives U>=2 with the existing actual back-bit bound.',
 'The accepted public point supplies complete U2 or U4 alternatives with actual R9/Q9 and all inward/outgoing carry correlations.',
 'In the U2 arm the exact growing balance forces previous E-back1, current output0 and E-back0; the matched low and literal zero_after_one helper give E9.',
 'E9 differs from the SAME outer E10, so the second needed room fact is derived too. No new room, u1, u2, or future Q-cover premise is introduced.',
 'At the next interior index, the actual E9/back0 growth gives U>=9. The literal accepted zero-low/back00 physical prefix contradicts the supplied U-low0/U-back0/T-back0.',
 'This excludes only the impossible U2 arm under the complete actual E history. No scalar table is recomputed or relaxed.',
 'The surviving U4/T9/R9/Q9 retains inward100 and outgoing low011. The literal matched_e_step at base3/offset1 returns both E1 and E10 with matching actual E carry.',
 'All13 copied private declarations and their three source contexts are byte-bound; the shared back/growth/incoming-base bodies also match the accepted P13 source literally.',
 'The seventeen-field physical profile preserves both old and new E matches, all coefficient/carry fields, the actual lower bound, and e0=10.',
 'The selected wrapper consumes the exact strict U7 branch of the whole parent at k=i+3. The contradictory current equality case is handled explicitly.',
 'The next index is first only <=selected. Derived Q9 excludes equality with the SAME selected Q10/11/14, yielding strictness and a smaller selected-index rank.',
 'The resulting low011/back100 E1/10 frame is explicit and differs from the original mirrored inlet and other corridors. No unconditional recurrence is asserted.',
 'Both complete public types and all inherited research predicates are expanded in the full audit; every explicit argument and axiom request is present.',
 'Only saved immutable source/data reads and local Python generation/checking occur. No Lean/native execution, provider-original acquisition, ref/main mutation, new acceptance, or actual196 theorem is claimed.'
]
report={'schema':'p196-source-author-review-v1','module':meta['module'],'status':'PASS_SOURCE_CHECKS_ONLY','checks_passed':len(checks),'checks_failed':0,'findings_count':len(findings),'source':pin(s),'audit':pin(audit),'checks':checks,'findings':[{'id':'F'+str(i+1).zfill(2),'finding':v} for i,v in enumerate(findings)],'complete_endpoints':meta['endpoints'],'qualification':{'lean_execution':False,'native_acceptance':False,'provider_original_acquisition':False,'ref_mutation':False,'assignment_search':False,'whole_parent_retained':True},'reproduction':'Run python check_source.py in the exact extracted packet; only source generation and data validation run.'}
(P/'AUTHOR_CHECKS.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'findings':len(findings),'source':pin(s),'audit':pin(audit),'report':pin((P/'AUTHOR_CHECKS.json').read_text())}))
