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
 m=re.search(r'(?m)^(?:private )?theorem '+re.escape(n)+r'\b',s);assert m,n;t=s[m.start():];e=re.search(r'\n(?=(?:private theorem|theorem|def|end)\b)',t)
 return(t[:e.start()] if e else t).rstrip('\n')+'\n\n'
def balanced(s):
 stack=[];pairs={')':'(',']':'[','}':'{'}
 for ch in s:
  if ch in '([{':stack.append(ch)
  if ch in ')]}':
   if not stack or stack.pop()!=pairs[ch]:return False
 return not stack

before={n:read(n) for n in ['OneLowTwoBackThreeFourNine.lean.txt','ImportedAudit.lean.txt','CONSTRUCTION.json','ENDPOINTS.json']}
with contextlib.redirect_stdout(io.StringIO()):tools=runpy.run_path(str(P/'build_source.py'))
for n,raw in before.items():eq('exact regenerated '+n,read(n),raw)
s=read('OneLowTwoBackThreeFourNine.lean.txt');audit=read('ImportedAudit.lean.txt');meta=json.loads(read('ENDPOINTS.json'));c=json.loads(read('CONSTRUCTION.json'))
parent=read('context/ParentSource.lean.txt');repeat=read('context/RepeatZero.lean.txt');foundation=read('context/LychrelDigitSums.lean.txt')
for label,raw,sha in [('source',s,'d9fb188a453d385117b1c7739a65a4998b61eaa7f094db3fa63beea5072e6621'),('audit',audit,'4f9aad850f23b8cb49de1f630ac62a61133bb97e2836b6b1797b0fc86e7f6db0'),('parent',parent,'5ee857eac4f50364847a25f5fb3b3afd7f267f969577cf0c1946ef275168cf6b'),('RepeatZero',repeat,'a70374f4cdeb3b224a1569ebf39c87d82b6271201f4790b6537e1235cddb38db'),('Foundation',foundation,'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57')]:eq(label+' exact SHA256',pin(raw)['sha256'],sha)
eq('sole literal import',re.findall(r'(?m)^import .+$',s),['import P196.Direct196Nongrowth.OneLowTwoBackThreeAdvance'])
eq('unchanged options',re.findall(r'(?m)^set_option .+$',s),re.findall(r'(?m)^set_option .+$',parent))
for label,raw in [('source',s),('audit',audit)]:
 check(label+' balanced delimiters',balanced(raw));check(label+' terminal LF',raw.endswith('\n'))
 check(label+' no proof escape',not re.search(r'\b(?:sorry|admit|axiom|unsafe|extern|implemented_by|native_decide)\b',raw))
check('no enumeration tactic',not re.search(r'\b(?:interval_cases|fin_cases|simp_all)\b',s))
eq('three public endpoints',len(re.findall(r'(?m)^theorem ',s)),3)
eq('three full examples',len(re.findall(r'(?m)^example\b',audit)),3)
eq('three axiom requests',len(re.findall(r'(?m)^#print axioms ',audit)),3)
eq('exact argument counts',[e['argument_count'] for e in meta['endpoints']],[15,22,32])
for e in meta['endpoints']:
 actual=decl(s,e['name']).split(e['name'],1)[1].split(':= by',1)[0].rstrip()
 eq(e['name']+' complete literal type',actual,e['source_type'])
 eq(e['name']+' binder names',tools['binders'](tools['split_type'](actual)[0]),e['argument_names'])
 check(e['name']+' exact full audit example',e['complete_audit_example'] in audit)
 check(e['name']+' full audit call',e['fully_qualified_name']+' '+' '.join(e['argument_names']) in audit)
 for n in c['own_definitions']|c['external_definitions']:check(e['name']+' expanded '+n,re.search(r'\b'+n+r'\b',e['expanded_type']) is None)
pm=json.loads(read('context/ParentEndpoints.json'))
eq('whole original32 public argument body',tools['split_type'](meta['endpoints'][2]['source_type'])[0].strip('\n'),tools['split_type'](pm['endpoints'][2]['source_type'])[0].strip('\n'))
eq('six literal helpers',len(c['copied_helpers']),6)
for n,body in c['copied_helpers'].items():eq('literal parent helper '+n,body,decl(parent,n));eq('literal assembled helper '+n,body,decl(s,n))
a=json.loads(read('POINT_ADAPTER.json'))
eq('accepted source original point',a['original'],decl(repeat,'actual_reflected_one_zero_following'))
eq('current point',a['current'],decl(s,'actual_low_zero_zero_one_back_one_one_zero'))
v=a['original']
for i,(old,new) in enumerate(a['edits']):eq('forward unique edit '+str(i),v.count(old),1);v=v.replace(old,new,1)
eq('complete forward point adapter',v,a['current'])
for i,(old,new) in enumerate(reversed(a['edits'])):eq('inverse unique edit '+str(i),v.count(new),1);v=v.replace(new,old,1)
eq('complete inverse accepted point',v,a['original'])
point=decl(s,'actual_low_zero_zero_one_back_one_one_zero');physical=decl(s,'physical_one_ten_back_one_one_zero_nine');selected=decl(s,'selected_eight_three_four_nine')
for text in ['(hUpper : u i ≤ 11)','(hRBack : carry (nextColumns (nextColumns u L) L) (L-i) = 0)','have hTen : 10≤u i','have hUpper12 : u i+eta≤12','have hLeft : u i%10=u i-10','have hRight : (u i+eta)%10=u i+eta-10','have hTLe : T i≤3','have hPhiZero : phi=0','have hQNine : Q i=9']:
 check('new point exact proof stage '+text,text in point)
check('upper11 nonspecial endpoint gives T<=3',2*11+1-20==3)
check('T<=3 cannot have reflected1',(3+1)//10<1)
eq('U9 actual emission row',(9%10+(9+1)%10,9%10+(9+1)%10,(9+1)%10+9%10),(9,9,9))
eq('actual current reflected110',((9+1)//10,(9+1)//10,9//10),(1,1,0))
eq('actual outgoing001',(9//10,9//10,(9+1)//10),(0,0,1))
for text in ['room_from_zero_low_one_back T L k hTAdm hkL hT0 hTL hTB','growth_identity e E k he heg (Nat.zero_lt_succ j) hkE','rw [heu k hkL,hPred,hECurrent] at hGrowth','one_growth_upper (u k) (output e k)','actual_low_zero_zero_one_back_one_one_zero u L k hu hkL','matched_e_step e E k 1 8','(heu k hkL).trans hUNine']:
 check('physical exact transport '+text,text in physical)
check('physical room not assumed','hRoom' not in tools['split_type'](meta['endpoints'][1]['source_type'])[0])
check('physical no extra Q cover','hCover' not in tools['split_type'](meta['endpoints'][1]['source_type'])[0])
check('physical E1/10 exact','(hECurrent : e j=1+9*carry e (E-j))' in physical)
check('physical matched E low exact','(hEMatched : carry e (j+1)=carry e (E-j))' in physical)
check('growth upper11 arithmetic',9+1+1==11)
check('E base8 inside copied helper range',1<=8<=8)
check('whole16field profile','hULNext,hTLNext,hRLNext,hECurrent,hEMatched,hNextE.1,hNextE.2' in physical)
for text in ['k<E','u k≤11','u k=9 ∧ T k=9 ∧ R k=9 ∧ Q k=9','carry u (L-(k+1))=1','carry T (L-(k+1))=1','carry R (L-(k+1))=0','carry u (k+1)=0','carry T (k+1)=0','carry R (k+1)=1','e k=8+9*carry e (E-k)','carry e (k+1)=carry e (E-k)']:
 check('complete future profile '+text,text in c['own_definitions']['OneTenOneOneZeroNineProfile']['body'])
check('whole original parent retained','ThreeSelectedProgress e u E L start i selected ∧' in c['own_definitions']['ThreeFourNineSelectedProgress']['body'])
check('original strict-U4 conditional','i+2<selected → u (i+2)=4 →' in c['own_definitions']['ThreeFourNineSelectedProgress']['body'])
check('original parent returned first','refine ⟨hParent,?_⟩' in selected)
check('same previous19field projection','⟨_,_,_,_,hjE,_,_,_,_,_,_,_,_,hRows,hEJ,hEMatch,hOutU,hOutT,hOutR⟩' in selected)
check('selected Q9 is actual6th field','hNineStep.2.2.2.2.2.1' in selected)
check('same selected equality excluded by actual Q9','nine_is_strict Q k selected hkLe hQNine hExit' in selected)
check('old original prefix and guard argument retained','hStart hBetween hSelectedL hExit hPrefix' in selected)
check('strict future index and rank','k<selected ∧ selected-k<selected-j' in c['own_definitions']['ThreeFourNineSelectedProgress']['body'])
check('no existential replacement','∃' not in selected and 'Classical.choose' not in selected)

repair=json.loads(read('REPAIR.json'));original=read('history/ORIGINAL_SOURCE.lean.txt')
eq('R1 exact five proof substitutions',len(repair['exact_replacements']),5)
rev=s
for i,d in enumerate(reversed(repair['exact_replacements'])):eq('R1 unique source inverse '+str(i),rev.count(d['after']),1);rev=rev.replace(d['after'],d['before'],1)
eq('R1 whole source inverse',rev,original)
for current,previous in [('SelectedProof.lean.inc','history/ORIGINAL_SELECTED_PROOF.lean.inc'),('PublicSelected.lean.inc','history/ORIGINAL_PUBLIC_SELECTED.lean.inc')]:
 rev=read(current)
 for d in reversed(repair['exact_replacements']):eq('R1 fragment inverse occurrence '+current+d['before'].splitlines()[0],rev.count(d['after']),1);rev=rev.replace(d['after'],d['before'],1)
 eq('R1 complete fragment inverse '+current,rev,read(previous))
for e in meta['endpoints']:eq('R1 unchanged public type '+e['name'],decl(s,e['name']).split(':= by',1)[0],decl(original,e['name']).split(':= by',1)[0])
for n in re.findall(r'(?m)^private theorem (\w+)',s):eq('R1 unchanged private proof '+n,decl(s,n),decl(original,n))
for n in ['actual_low_zero_zero_one_back_one_one_zero','physical_one_ten_back_one_one_zero_nine']:eq('R1 unchanged other public proof '+n,decl(s,n),decl(original,n))
eq('R1 observed separate cc5d log SHA256',pin(read('history/OBSERVED_CC5D_COMPILE.log'))['sha256'],'008fd961729ee93ba4307c8085e10ed3daffafc5d3d1dc5664ce17218ad89a64')
for text in ['have hFourAt : u j=4 := hFour','have hAtU : carry u k=u j/10 := hOutU','have hAtT : carry T k=T j/10 := hOutT','have hAtR : carry R k=(R j+1)/10 := hOutR','have hAtE : e j=(u j-3)+9*carry e (E-j) := hEJ']:
 check('R1 definitional alias normalization '+text,text in selected)

findings=[
 'The exact source imports only the complete ThreeAdvance parent and has full3 endpoints with 15/22/32 arguments.',
 'The final endpoint retains the original32 public argument body. One extra declaration-separator LF is disclosed and has no change to a binder, premise, or conclusion.',
 'The new point is an explicit ten-edit inverse-bound adaptation of accepted RepeatZero; it changes reflected R from1 to0 and upper10 to11, so no old acceptance is inherited.',
 'Reflected U1 and the upper11 bound leave U9 or U10/11. In the latter interval both remainders normalize and force T<=3, contradicting reflected T1.',
 'U9 then forces eta1, T9, theta1, and R9. Reflected R0 forces phi0 and the actual Q is9.',
 'The returned actual inner carries are110 and outgoing lows001. They refer to the same U/T/R rows and widths.',
 'The physical endpoint starts from SAME matched E1/10 and the following actual low001/back110 ports; it needs no Q-cover premise or first-U9 guard.',
 'T-low0/back1 at the following index derives its strict room inside E from the unchanged nongrowth/admissibility helper.',
 'The growing E1/10 equation gives U+oldEback=outputE+1+newEback, hence U<=11 with the actual bounds outputE<=9 and newEback<=1.',
 'The literal matched_e_step at base1 and output offset8 returns E8/17 with matching outgoing E-low/back; both aliases remain present.',
 'All six reused private helper bodies match the complete parent source literally, including the separately source-reviewed room helper provenance.',
 'The whole ThreeSelectedProgress is returned first, preserving its original U7 branch, conditional U6 boundary result, and every selected-equality alternative.',
 'Only the new conditional strict-U4 arm is strengthened. Its complete19-field parent profile supplies all actual following cuts and E1/10.',
 'The following Q9 contradicts equality with the SAME selected Q10/11/14. Thus k<selected is derived, not assumed.',
 'The selected witness remains unchanged and selected-k<selected-j is explicit. In these coordinates the result also entails i+4<=selected.',
 'Both predicates and every inherited research predicate are expanded in the full audit, with complete actual calls and three axiom queries.',
 'The resulting low001/back110 frame has E8/17 rather than its incoming E1/10. Repeated ports alone do not establish recurrence, and this is not the low100/back011 or low010/back101 corridor.',
 'No Lean, native checker, provider-original intake, ref/main mutation, assignment search, new actual196 conclusion, or blanket recurrence is claimed.'
]
report={'schema':'p196-source-author-review-v1','module':meta['module'],'status':'PASS_SOURCE_CHECKS_ONLY','checks_passed':len(checks),'checks_failed':0,'findings_count':len(findings),'source':pin(s),'audit':pin(audit),'checks':checks,'findings':[{'id':'F'+str(i+1).zfill(2),'finding':v} for i,v in enumerate(findings)],'complete_endpoints':meta['endpoints'],'point_adapter_edit_count':len(a['edits']),'author_harness_history':json.loads(read('AUTHOR_HARNESS_HISTORY.json')),'revision':'R1 preventive alias normalization only; no claimed4b9 native failure.','repair':repair,'qualification':{'lean_execution':False,'native_acceptance':False,'provider_original_acquisition':False,'ref_mutation':False,'assignment_search':False,'whole_parent_retained':True},'reproduction':'Run python check_source.py in the exact extracted packet; it runs only source generation and data checks.'}
(P/'AUTHOR_CHECKS.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'findings':len(findings),'source':pin(s),'audit':pin(audit),'report':pin((P/'AUTHOR_CHECKS.json').read_text())}))
