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
 t=s[m.start():];z=re.search(r'\n(?=(?:private theorem|theorem|def|end|#print)\b)',t)
 return(t[:z.start()] if z else t).rstrip('\n')+'\n\n'
def words(s):return re.sub(r'\s+','',s)
def balanced(s):
 stack=[];pairs={')':'(',']':'[','}':'{'}
 for ch in s:
  if ch in '([{':stack.append(ch)
  if ch in ')]}':
   if not stack or stack.pop()!=pairs[ch]:return False
 return not stack
def linear(expr):
 def trim(d):return {k:v for k,v in sorted(d.items()) if v}
 def walk(t):
  if isinstance(t,ast.Constant) and isinstance(t.value,int):return {'1':t.value}
  if isinstance(t,ast.Name):return {t.id:1}
  if isinstance(t,ast.UnaryOp) and isinstance(t.op,ast.USub):return {k:-v for k,v in walk(t.operand).items()}
  if isinstance(t,ast.BinOp):
   a,b=walk(t.left),walk(t.right)
   if isinstance(t.op,(ast.Add,ast.Sub)):
    out=dict(a);sgn=-1 if isinstance(t.op,ast.Sub) else 1
    for k,v in b.items():out[k]=out.get(k,0)+sgn*v
    return trim(out)
   if isinstance(t.op,ast.Mult):
    if set(a)<={'1'}:return trim({k:a.get('1',0)*v for k,v in b.items()})
    if set(b)<={'1'}:return trim({k:b.get('1',0)*v for k,v in a.items()})
  raise ValueError('not a linear expression')
 return trim(walk(ast.parse(expr,mode='eval').body))

output_names=['OneLowTwoBackSevenNineTenReturn.lean.txt','ImportedAudit.lean.txt','PublicSelected.lean.inc','SupplierDefinitions.lean.inc','SUPPLIER_TYPES.json','ENDPOINTS.json','CONSTRUCTION.json']
before={n:read(n) for n in output_names}
with contextlib.redirect_stdout(io.StringIO()):
 runpy.run_path(str(P/'prepare_definitions.py'));b=runpy.run_path(str(P/'build_source.py'))
for n,t in before.items():eq('exact regeneration '+n,read(n),t)
s=read('OneLowTwoBackSevenNineTenReturn.lean.txt');audit=read('ImportedAudit.lean.txt');c=json.loads(read('CONSTRUCTION.json'));meta=json.loads(read('ENDPOINTS.json'));types=json.loads(read('SUPPLIER_TYPES.json'))
parent=read('context/ParentSource.lean.txt');ten=read('context/TenLink.lean.txt');complete=read('context/CompleteR1.lean.txt');following=read('context/ThirteenFollowing.lean.txt');foundation=read('context/LychrelDigitSums.lean.txt')
expected={'source':(s,'cdccd90a6c3b15d979d96a298c794524ce02286dedf1a402036ad6f40b14bf14'),'audit':(audit,'deb7a2ae5429783f23504f74dde473a9359c23a3b8e0768c4a96fe135d178b27'),'parent':(parent,'94d64693d64e4f061c9cd57b5d4a1d88fd523c2e23636eb31ca3a04fadf386f2'),'TenLink':(ten,'4f7561c6b7b384f58d2bb46f149b26f9945ea68b0e5689979b39885fe4dee6f1'),'CompleteR1':(complete,'63ade336c3aca3edb00bb6442e5c1ae538caa138ca95965f0bdfa4e78c6ec31e'),'Following':(following,'2ccef84de71ecc4e684723c0d1c086e7900a2f9e7a189640e2daaa0fa021abd2'),'Foundation':(foundation,'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57')}
for n,(raw,sha) in expected.items():eq(n+' exact SHA256',pin(raw)['sha256'],sha)
for n,p in json.loads(read('context/INPUT_PINS.json')).items():eq('full input identity '+n,pin(read('context/'+n)),p)
for label,raw in [('source',s),('audit',audit)]:
 check(label+' delimiters',balanced(raw));check(label+' final LF',raw.endswith('\n'))
 check(label+' no proof escapes',not re.search(r'\b(?:sorry|admit|axiom|unsafe|extern|implemented_by|native_decide)\b',raw))
eq('exact direct imports',re.findall(r'(?m)^import .+$',s),['import P196.Direct196Nongrowth.OneLowTwoBackSevenFourReturn','import P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneComplete'])
check('historical TenLink not imported','import P196.Direct196Nongrowth.ElevenFiveFourMirroredOneTenZeroTenLink' not in s)
eq('unchanged compiler options',re.findall(r'(?m)^set_option .+$',s),re.findall(r'(?m)^set_option .+$',parent))
eq('full4 public names',re.findall(r'(?m)^theorem (\w+)\b',s),['original_prefix_two_carry_guards','actual_strict_one_zero_zero_fifteen','physical_seven_four_nine_ten_links','selected_eight_three_seven_nine_ten_links'])
eq('all four exact argument counts',[e['argument_count'] for e in meta['endpoints']],[7,15,23,32])
eq('all four full audit examples',len(re.findall(r'(?m)^example\b',audit)),4)
eq('all four axiom queries',len(re.findall(r'(?m)^#print axioms ',audit)),4)
for e in meta['endpoints']:
 actual=decl(s,e['name']).split(e['name'],1)[1].split(':= by',1)[0].rstrip()
 eq(e['name']+' exact public type',actual,e['source_type'])
 eq(e['name']+' exact explicit binder inventory',b['binders'](b['split_type'](actual)[0]),e['argument_names'])
 check(e['name']+' entire audit example',e['complete_audit_example'] in audit)
 check(e['name']+' full explicit call',e['fully_qualified_name']+' '+' '.join(e['argument_names']) in audit)
 for name in c['own_definitions']|c['external_definitions']:
  check(e['name']+' expanded '+name,re.search(r'\b'+name+r'\b',e['expanded_type']) is None)
pm=json.loads(read('context/ParentEndpoints.json'))
eq('unchanged original32 premise list',b['split_type'](meta['endpoints'][3]['source_type'])[0].strip('\n'),b['split_type'](pm['endpoints'][1]['source_type'])[0].strip('\n'))
origins=json.loads(read('HELPER_ORIGINS.json'))
eq('nineteen exact helper copies',len(c['copied_helpers']),19)
for name,raw in c['copied_helpers'].items():
 original=decl(read(origins['sources'][name]),name)
 if name=='initial_low_two_zero':original='private '+original
 eq('literal origin '+name,raw,original);eq('assembled literal '+name,decl(s,name),original)
eq('physical fifteen export exact visibility inverse','private '+decl(s,'actual_strict_one_zero_zero_fifteen'),decl(ten,'actual_strict_one_zero_zero_fifteen'))
eq('strict fifteen scalar exact body',decl(s,'strict_one_zero_zero_fifteen'),decl(ten,'strict_one_zero_zero_fifteen'))
eq('original successor text supplied by Root',decl(s,'initial_successor_low_two').rstrip(),read('context/RootSuppliedInitialSuccessor.lean.inc').rstrip())
point_type=decl(following,'physical_low_zero_one_one_back_one_zero_zero').split('physical_low_zero_one_one_back_one_zero_zero',1)[1].split(':= by',1)[0].rstrip()
complete_type=decl(complete,'physical_eight_seventeen_zero_one_one_selected').split('physical_eight_seventeen_zero_one_one_selected',1)[1].split(':= by',1)[0].rstrip()
eq('bound exact point17 type',types['point17'],point_type)
eq('bound exact Complete29 type',types['complete29'],complete_type)
eq('point17 argument count',len(b['binders'](b['split_type'](point_type)[0])),17)
eq('Complete29 argument count',len(b['binders'](b['split_type'](complete_type)[0])),29)
eq('whole five-row point return',words(c['own_definitions']['SevenFourNextRows']['body']),words(b['split_type'](point_type)[1]))
eq('whole selected Complete result',words(c['own_definitions']['SevenKnownNineContinuation']['body']),words(b['split_type'](complete_type)[1]))
check('larger unmatched Thirteen producer not used','physical_mirrored_thirteen_following' not in s)
check('unmatched TenLink public history not used','physical_one_ten_zero_strict_ten_link' not in s and 'OneTenZeroNextRows' not in s.split('namespace ',1)[1])
for name in ['physical_seven_four_nine_ten_links','selected_eight_three_seven_nine_ten_links']:
 check(name+' no public large-context omega','omega' not in decl(s,name))
check('no scalar enumeration tactics',not re.search(r'\b(?:simp_all|interval_cases|fin_cases)\b',s))
physical=decl(s,'physical_seven_four_nine_ten_links');selected=decl(s,'selected_eight_three_seven_nine_ten_links')
for text in ['have hUB : carry u (L-m)=1 := rawUB','have hTB : carry T (L-m)=0 := rawTB','have hRB : carry R (L-m)=0 := rawRB','have hUL : carry u m=0 := rawUL','have hTL : carry T m=1 := rawTL','have hRL : carry R m=1 := rawRL','have hEPrevious : e ell=1+9*carry e (E-ell) := rawEPrevious','have hELow : carry e m=carry e (E-ell) := rawELow','have hPredS : s-1=m := previous_successor m']:
 check('explicit current-coordinate alias '+text,text in physical)
for text in ['room_from_zero_low_one_back u L m','one_growth_upper (u m)','hLower hUpper hCover','same_selected_cover Q start m selected','one_back_lower (u m)','original_prefix_two_carry_guards u L hu hSix hU0 hFirst hSecond','matched_e_step e E m 1 8','matched_e_step_nine_limit e E m 1 9','matched_e_step e E s 9 6','one_back_room_from_first u E L s','room_after_non_ten_e e E s he hSE hEZero hNotTen','next_room_from_t_zero T E L (s+1) hEL hRoom hTheta hTTwo']:
 check('physical obligation '+text,text in physical)
point_call='ElevenFiveFourMirroredThirteenFollowing.physical_low_zero_one_one_back_one_zero_zero u L m hu hML hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hLower hUpper hCover'
complete_call='ElevenFiveFourMirroredZeroOneOneComplete.physical_eight_seventeen_zero_one_one_selected e u E L s selected he hu hEL heg heu hS0 hSE hSPrevious hSLow hU0 hT0 hR0 hULS hUBS hTLS hTBS hRLS hRBS hTTwo hSLe hSelectedL hExit hShiftedPrefix'
check('exact17 supplier application',words(point_call) in words(physical));check('exact29 supplier application',words(complete_call) in words(physical))
check('same prefix shifted by verified order','Nat.le_trans hSStart hsj' in physical)
check('current selected equality retained','by_cases hEqual : m=selected' in physical)
check('following selected equality retained','by_cases hSEqual : s=selected' in physical)
check('strict fifteen requires same selected prefix','hPrefix s hSStart hSStrict' in physical)
for text in ['SevenFourReturnSelectedProgress e u E L start i selected ∧','i+3<selected → u (i+2)=7 →','SevenFourReturnProfile e u E L (i+3) ∧','SevenNineTenLinks e u E L (i+3) selected']:
 check('whole original selected result '+text,text in c['own_definitions']['SevenNineTenSelectedProgress']['body'])
check('selected proof retains parent first','refine ⟨hParent,?_⟩' in selected)
check('selected caller adds no witnesses','∃' not in selected and 'Classical.choose' not in selected)
check('same original32 call','hStart hBetween hSelectedL hExit hPrefix' in selected)
check('both existing strict guards supplied','hParent.2 hkBefore hSeven' in selected)
for text in ['carry T 2=1 → SevenKnownNineContinuation','u 1=7 → SevenKnownNineContinuation']:
 check('separate nine guard '+text,text in c['own_definitions']['SevenNineBranch']['body'])
for text in ['((s+1=E ∧ carry u 2=1) ∨ s+1<E)','s+1<E ∧','carry T 2=1 → s+2<E','u 1=7 → carry u 2=0 ∧ carry T 2=1 ∧ s+2<E']:
 check('exact fifteen room/guard '+text,text in c['own_definitions']['SevenStrictFifteenProfile']['body'])
# Evaluate the five supplied supplier rows only. This is not an assignment search.
supplied=[(9,9,9,9,1,0,0,0,1,1),(10,1,4,9,1,1,0,1,0,0),(10,1,4,10,1,1,1,1,0,0),(11,2,5,11,0,0,0,1,0,0),(11,2,6,14,0,1,1,1,0,0)]
for k,(x,t,r,q,eta,theta,phi,ul,tl,rl) in enumerate(supplied):
 eq('supplied row '+str(k)+' U emission',x%10+(x+eta)%10,t)
 eq('supplied row '+str(k)+' T emission',(t+1)%10+(t+theta)%10,r)
 eq('supplied row '+str(k)+' R emission',(r+1)%10+(r+phi)%10,q)
 eq('supplied row '+str(k)+' reflected cuts',((x+eta)//10,(t+theta)//10,(r+phi)//10),(1,0,0))
 eq('supplied row '+str(k)+' outgoing cuts',(x//10,(t+1)//10,(r+1)//10),(ul,tl,rl))
eq('strict row values',[x for x,t,r,q,*rest in supplied if q==9],[9,10])
eq('all selected equality pairs',[(x,q) for x,t,r,q,*rest in supplied if q!=9],[(10,10),(11,11),(11,14)])
eq('existing strict15 emissions',((15+1)%10+(15+1)%10,12%10+12%10,4%10+5%10),(12,4,9))
eq('existing strict15 reflected cuts',(16//10,12//10,5//10),(1,1,0))
eq('existing strict15 outgoing cuts',(16//10,12//10,4//10),(1,1,0))
eq('base1 matched growth polynomial',linear('u+10*a-(d+(1+9*a)+b)'),{'1':-1,'a':1,'b':-1,'d':-1,'u':1})
eq('base1 and column cancellation',linear('(u+a-d-1-b)+(d+10*l-e-a)'),{'1':-1,'b':-1,'e':-1,'l':10,'u':1})
for u,offset in [(9,8),(10,9)]:eq('existing offset '+str(offset),u-1,offset)
eq('base9 strict15 offset',15-9,6)
for base in [8,9,6]:
 for back in [0,1]:eq('retained E alias '+str(base)+'/'+str(back),base+9*back+back,base+10*back)
check('E6 is not E outer10',6!=10);check('E15 is not E outer10',15!=10)
eq('original U low one',1//10,0);eq('original U low two',7//10,0)
eq('T1 lowest carry quotient',14//10,1);eq('T1 largest carry quotient',16//10,1)
eq('relative coordinate m',(3+1)+1,5);eq('relative coordinate s',((3+1)+1)+1,6)
check('no originalPrefix implication reversed','↔' not in decl(s,'original_prefix_two_carry_guards'))
pr=json.loads(read('PROVENANCE.json'))
check('source-only status explicit',pr['status']=='SOURCE_ONLY_NATIVE_PENDING')
check('no native/provider/ref actions',pr['actions']=={'new_native':0,'old_native':0,'provider_original':0,'ref_main':0,'source_acceptance_claim':False})
check('Complete original admission not silently made','ROOT_ADMISSION_REQUIRED' in pr['complete_status'])
check('source-only TenLink status explicit','Historical SOURCE_ONLY' in pr['ten_link_status'])
findings=[
 'Four complete endpoints have7/15/23/32 explicit arguments; the selected caller retains the entire original32 list and whole prior conclusion.',
 'The public15 export changes only visibility of the exact historical private strict-fifteen physical wrapper; its scalar and support bodies are literal copies with no new table credit.',
 'The historical public TenLink endpoint is not used because its full preceding OneTenZeroNextRows history is absent.',
 'Actual low011/back100, reflected U>=9, and SAME matched E1/10 upper11 discharge the existing17-argument point.',
 'All five supplied rows are preserved, including three selected equality rows. Only these supplied rows were numerically checked; no assignment search was run.',
 'The current U9 row is strictly before SAME selected and gives matched E8/17. Its next low/back remains011/100.',
 'The current Complete R1 selected29 result is returned whole under the exact T-low2 guard, including its own selected equality alternative.',
 'The stronger original-prefix implication is conclusion-side: u1=7 together with unchanged u0=1 supplies both carry guards.',
 'The source does not assert equivalence between U-low2=0 and T-low2=1.',
 'The U10 branch preserves current Q10 equality and following selected equality before using any following Q9 point.',
 'Under following strictness, the literal existing point gives U15/T12/R4/Q9 with inward101 and outgoing110.',
 'Existing matched E transport gives E9/18 at U10 and E6/15 at its strict U15 successor; both aliases are retained.',
 'The previous complete return already supplies actual e0=10. E reflection therefore excludes the U15 s+1=E collision using E6/15.',
 'The historical U-low2 collision alternative remains recorded alongside its discharge by the stronger current ancestor.',
 'The second U15 room step uses the actual outgoing T-back zero and explicit T-low2=1; it is not presumed from Q cover alone.',
 'Selected index distances decrease through the actual successors, without substituting or inventing a selected witness.',
 'The current next110/101 frame is not equated to original010/101; no unconditional recurrence or A-base descent is claimed.',
 'The physical and selected public proof bodies contain no omega calls; new arithmetic obligations are isolated in small explicit private helpers.',
 'Current-coordinate carry/E aliases are explicitly typed before rewrites, and all complete endpoint premises/conclusions are expanded in the audit.',
 'Source construction and two reproducible Python data checks do not constitute Lean compilation or theorem admission; pending dependencies remain explicit.'
]
report={'schema':'p196-seven-nine-ten-author-checks-v1','status':'PASS_SOURCE_DATA_ONLY_NATIVE_PENDING','source':pin(s),'audit':pin(audit),'checks_passed':len(checks),'checks':checks,'findings_count':len(findings),'findings':findings,'supplied_rows_checked':supplied,'new_assignment_search':False,'native':0,'provider_original':0,'ref_main':0}
(P/'AUTHOR_CHECKS.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'checks':len(checks),'findings':len(findings),'source':pin(s),'audit':pin(audit),'report':pin(read('AUTHOR_CHECKS.json'))}))
