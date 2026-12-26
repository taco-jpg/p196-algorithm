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
before={n:read(n) for n in ['OneLowTwoBackThreeAdvance.lean.txt','ImportedAudit.lean.txt','CONSTRUCTION.json','ENDPOINTS.json']}
with contextlib.redirect_stdout(io.StringIO()):tools=runpy.run_path(str(P/'build_source.py'))
for n,raw in before.items():eq('exact regenerated '+n,read(n),raw)
s=read('OneLowTwoBackThreeAdvance.lean.txt');audit=read('ImportedAudit.lean.txt');meta=json.loads(read('ENDPOINTS.json'));c=json.loads(read('CONSTRUCTION.json'))
parent=read('context/OneLowTwoBackEightDeparture.lean.txt');boundary=read('context/OneLowTwoBackBoundary.lean.txt');odd=read('context/OneLowTwoBackOddDeparture.lean.txt');cc=read('context/OneTenZeroElevenAdvance.lean.txt');foundation=read('context/LychrelDigitSums.lean.txt')
for n,raw,sha in [
 ('source',s,'5ee857eac4f50364847a25f5fb3b3afd7f267f969577cf0c1946ef275168cf6b'),
 ('audit',audit,'4a4e5559c50f62df6ed0710703dd40c204df36a175e4453b5fd134be75fa83df'),
 ('parent',parent,'c9590baed0414597a356ae509a680a6191cf4e802dfd5efabd4bcc2e828e122b'),
 ('boundary',boundary,'296eb0bc699a74268615efed62b6e11f384d8645a07e0125d96b5cf4b0ec17fb'),
 ('odd',odd,'62be61099e22724fe76857978a4769a7ca0b27ecc2bbe4a789aa4c9067ec92f7'),
 ('cc808',cc,'b7783e2c844b81d32a47a9e225e57a2dbda95cb8b3e92c7a6264bb9a0239ff7c'),
 ('Foundation',foundation,'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57')]:eq(n+' exact SHA256',pin(raw)['sha256'],sha)
eq('sole literal import',re.findall(r'(?m)^import .+$',s),['import P196.Direct196Nongrowth.OneLowTwoBackEightDeparture'])
eq('unchanged options',re.findall(r'(?m)^set_option .+$',s),re.findall(r'(?m)^set_option .+$',parent))
for label,text in [('source',s),('audit',audit)]:
 check(label+' balanced delimiters',balanced(text));check(label+' terminal LF',text.endswith('\n'))
 check(label+' no proof escape',not re.search(r'\b(?:sorry|admit|axiom|unsafe|extern|implemented_by|native_decide)\b',text))
check('no unbounded simp_all',not re.search(r'\bsimp_all\b',s))
check('no census tactics',not re.search(r'\b(?:interval_cases|fin_cases)\b',s))
eq('three public endpoints',len(re.findall(r'(?m)^theorem ',s)),3)
eq('three full audit examples',len(re.findall(r'(?m)^example\b',audit)),3)
eq('three axiom requests',len(re.findall(r'(?m)^#print axioms ',audit)),3)
eq('endpoint argument counts',[e['argument_count'] for e in meta['endpoints']],[15,24,32])
for e in meta['endpoints']:
 d=decl(s,e['name']);actual=d.split(e['name'],1)[1].split(':= by',1)[0].rstrip()
 eq(e['name']+' complete source type',actual,e['source_type'])
 check(e['name']+' complete literal audit example',e['complete_audit_example'] in audit)
 eq(e['name']+' binder parse',tools['binders'](tools['split_type'](actual)[0]),e['argument_names'])
 check(e['name']+' exact full audit call',e['fully_qualified_name']+' '+' '.join(e['argument_names']) in audit)
 check(e['name']+' qualified axiom query','#print axioms '+e['fully_qualified_name']+'\n' in audit)
 for n in c['own_definitions']|c['external_definitions']:check(e['name']+' expanded '+n,re.search(r'\b'+n+r'\b',e['expanded_type']) is None)
parent_c=json.loads(read('context/ParentConstruction.json'))
eq('exact inherited32 public arguments',tools['split_type'](meta['endpoints'][2]['source_type'])[0].strip(),parent_c['endpoints'][2]['args'].strip())
eq('seven exact copied helpers',len(c['copied_helpers']),7)
for n,body in c['copied_helpers'].items():
 ctx=odd if n=='room_from_zero_low_one_back' else parent
 eq('literal helper origin '+n,body,decl(ctx,n));eq('literal helper assembled '+n,decl(s,n),body)
adapter=json.loads(read('POINT_ADAPTER.json'))
eq('point adapter original Root body',adapter['original'],decl(boundary,'actual_boundary_rows'))
eq('point adapter current body',adapter['current'],decl(s,'actual_low_zero_zero_one_back_zero_one_zero'))
v=adapter['original']
for i,(a,b) in enumerate(adapter['edits']):eq('adapter unique source '+str(i),v.count(a),1);v=v.replace(a,b,1)
eq('exact forward12 point adapter',v,adapter['current'])
for i,(a,b) in enumerate(reversed(adapter['edits'])):eq('adapter unique inverse '+str(i),v.count(b),1);v=v.replace(b,a,1)
eq('exact inverse point adapter',v,adapter['original'])

rows=[(4,9,9,9,1,1,0),(6,12,4,9,0,0,0),(7,14,9,9,0,1,0),(6,12,4,10,0,0,1),(6,12,5,11,0,1,0),(6,13,6,14,1,0,1)]
for i,(x,y,z,q,eta,theta,phi) in enumerate(rows):
 t='supplied row '+str(i+1)+' '
 check(t+'U equation',y==x%10+(x+eta)%10);check(t+'T equation',z==y%10+(y+theta)%10);check(t+'R equation',q==(z+1)%10+(z+phi)%10)
 check(t+'U back0',(x+eta)//10==0);check(t+'T back1',(y+theta)//10==1);check(t+'R back0',(z+phi)//10==0)
 check(t+'all inner bits',all(b in (0,1) for b in (eta,theta,phi)));check(t+'Q cover',q in (9,10,11,14))
 eq(t+'E offset',x-3,[1,3,4,3,3,3][i]);check(t+'offset supplier bound',1<=x-3<=8)
 eq(t+'outgoing lows',(x//10,y//10,(z+1)//10),[(0,0,1),(0,1,0),(0,1,1),(0,1,0),(0,1,0),(0,1,0)][i])
 literal=f'(x={x} ∧ y={y} ∧ z={z} ∧ q={q} ∧ eta={eta} ∧ theta={theta} ∧ phi={phi})'
 check(t+'complete source row',literal in c['own_definitions']['ThreeNextRows']['body'])
eq('strict U alternatives',[r[0] for r in rows if r[3]==9],[4,6,7]);eq('all equality Q alternatives',[r[3] for r in rows if r[3]!=9],[10,11,14])
scalar=decl(s,'three_scalar')
for text in ['by_cases hYNine : y=9','by_cases hZNine : z=9','have hZLinear : z+20=2*y+theta','have hQLinear : q=2*z+1+phi','rcases hCover with h9 | h10 | h11 | h14']:check('deductive scalar split '+text,text in scalar)
small=decl(s,'zero_back_small')
for text in ['by_cases hYNine : y=9','by_cases hZNine : z=9','have hQ18 : q=18','have hZLinear : z=2*y+1+theta']:check('zero-back upper1 stage '+text,text in small)
check('zero-back wrap Q18',9%10+(9+0)%10==18)
check('boundary row1/2/5/10 equations',2==1%10+1%10 and 5==(2+1)%10+2%10 and 10==5%10+5%10)
physical=decl(s,'physical_three_advance');selected=decl(s,'selected_eight_three_advance');tail=decl(s,'six_tail_boundary');exclude=decl(s,'six_end_excluded_by_second')
for text in ['actual_low_zero_one_one_back_zero_zero_one u L p','departure_strict (u p) (T p) (R p) (Q p)','room_from_zero_low_one_back T L j hTAdm hjL hT0 hTLJ hTBJ','matched_e_step e E j 3 (u j-3)','have hPred : j-1=p']:
 check('physical exact reuse '+text,text in physical)
check('physical new room not assumed','hNextRoom' not in tools['split_type'](meta['endpoints'][1]['source_type'])[0])
check('physical current E3/12 retained','(hECurrent : e p=3+9*carry e (E-p))' in physical)
check('physical current matched cut retained','(hEMatched : carry e (p+1)=carry e (E-p))' in physical)
check('physical next cover explicit','(hNextCover' in physical)
check('full physical profile19 fields','hUBJ,hTBJ,hRBJ,hNextRows,hNextE.1,hNextE.2,hNextU,hNextT,hNextR' in physical)
for text in ['actual_zero_back_small u L (j+1)','by_cases hInterior : j+1<E','growth_three_lower (u (j+1))','have hSelectedEnd : selected=E','have hZeroIndex : L-((j+1)+1)=0','hSmall.2 hZeros']:
 check('strict-six boundary stage '+text,text in tail)
check('actual small point exact low010','(hTL : carry (nextColumns u L) i=1)' in decl(s,'actual_zero_back_small'))
for text in ['(hUB : carry u (L-i)=0)','(hTB : carry (nextColumns u L) (L-i)=0)','(hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0)']:
 check('actual small point exact back000 '+text,text in decl(s,'actual_zero_back_small'))
check('boundary keeps exact selected equality','j+1=selected ∧ selected=E' in tail)
check('boundary retains U1/T2/R5/Q10','u (j+1)=1 ∧ T (j+1)=2 ∧ R (j+1)=5 ∧ Q (j+1)=10' in tail)
check('second coefficient uses actual Admissible reflection','have hMirror := hu.2.2.2.1 j hjL' in exclude)
check('second coefficient actual index1','have hIndex : L-1-j=1' in exclude)
check('Foundation exact symmetry projection','(∀ i, i < L → q i = q (L - 1 - i))' in foundation)
check('second coefficient contradiction typed','(by decide : (6 : Nat)≠7) (hSix.symm.trans hMirror)' in exclude)
check('original cc808 already retains u1=7','u 0=1 → u 1=7 →' in cc)
check('original u0=1 public premise retained','(hFirst : u 0=1)' in meta['endpoints'][2]['source_type'])
check('no new u1 premise', 'hSecond' not in tools['split_type'](meta['endpoints'][2]['source_type'])[0])
check('whole original parent retained','EightSelectedProgress e u E L start i selected ∧' in c['own_definitions']['ThreeSelectedProgress']['body'])
check('same parent result returned first','refine ⟨hParent,?_⟩' in selected)
check('exact inherited32-argument supplier call','hStart hBetween hSelectedL hExit hPrefix' in selected)
check('parent eight-field projection exact','⟨_,_,_,_,_,_,_,hCases⟩' in selected)
check('parent20-field E/carry projection exact','⟨_,_,_,_,hUBP,hTBP,hRBP,hULP,hTLP,hRLP,_,_,_,_,_,_,hEP,hEMatch,_,_⟩' in selected)
check('new19-field row projection exact','⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hRows,hEJ,_hEJMatched,hOutU,hOutT,hOutR⟩' in selected)
for text in ['i+1<selected','j≤selected','selected-j<selected-p','j<selected ∧ Q j=9','j=selected ∧ ThreeExitRows','u 1=7 → u j≠6']:
 check('complete selected result '+text,text in c['own_definitions']['ThreeSelectedProgress']['body'])
check('following cover from original prefix','hPrefix (j+1) hNextStart (by omega)' in selected)
check('following equality cover from original exit','simpa only [hNextEqual] using hExit' in selected)
check('whole physical result retained','hFull,hjLe,hRank' in selected)
check('generic equality bound retained before second coefficient exclusion','have hBoundary := hShort hSix' in selected)
check('no replacement existential witness','∃' not in selected and 'Classical.choose' not in selected)

repair=json.loads(read('REPAIR.json'));original=read('history/ORIGINAL_SOURCE.lean.txt')
eq('V2 exactly four proof substitutions',len(repair['exact_replacements']),4)
rev=s
for i,d in enumerate(reversed(repair['exact_replacements'])):
 eq('V2 unique source inverse '+str(i),rev.count(d['after']),1);rev=rev.replace(d['after'],d['before'],1)
eq('V2 complete original-source inverse',rev,original)
for current,prior in [('SelectedProof.lean.inc','history/ORIGINAL_SELECTED_PROOF.lean.inc'),('PublicSelected.lean.inc','history/ORIGINAL_PUBLIC_SELECTED.lean.inc')]:
 rev=read(current)
 for d in reversed(repair['exact_replacements']):eq('V2 fragment unique inverse '+current+d['after'].splitlines()[0],rev.count(d['after']),1);rev=rev.replace(d['after'],d['before'],1)
 eq('V2 exact fragment inverse '+current,rev,read(prior))
for e in meta['endpoints']:
 eq('V2 unchanged complete public type '+e['name'],decl(s,e['name']).split(':= by',1)[0],decl(original,e['name']).split(':= by',1)[0])
for n in re.findall(r'(?m)^private theorem (\w+)',s):eq('V2 unchanged private declaration '+n,decl(s,n),decl(original,n))
for n in ['actual_low_zero_zero_one_back_zero_one_zero','physical_three_advance']:eq('V2 unchanged other complete public proof '+n,decl(s,n),decl(original,n))
log=read('history/compile.log');receipt=json.loads(read('history/compile.json'))
eq('V2 actual failure log SHA256',pin(log)['sha256'],'008fd961729ee93ba4307c8085e10ed3daffafc5d3d1dc5664ce17218ad89a64')
eq('V2 exactly four actual diagnostics',log.count('error: type mismatch, term'),4)
for n in ['hOutU','hOutT','hOutR','hEJ']:check('V2 actual diagnostic '+n,'\n  '+n+'\n' in log)
eq('V2 original compile source bound',receipt['source_sha256'],pin(original)['sha256'])
eq('V2 original compile audit bound',receipt['audit_source_sha256'],pin(audit)['sha256'])
eq('V2 observed original exit1',receipt['exit_code'],1)
eq('V2 unchanged 8GiB/1200s original profile',receipt['limits'],{'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200})
for text in ['have hAtU : carry u (j+1)=u j/10 := hOutU','have hAtT : carry T (j+1)=T j/10 := hOutT','have hAtR : carry R (j+1)=(R j+1)/10 := hOutR','have hAtE : e j=(u j-3)+9*carry e (E-j) := hEJ']:
 check('V2 explicit definitional alias normalization '+text,text in selected)

findings=[
 {'id':'F01','finding':'The only imported module is the exact EightDeparture parent. The source adds three endpoints with 15, 24, and the original 32 public arguments.'},
 {'id':'F02','finding':'The low001/back010 scalar split is deductive: U-back0 normalizes T=2U+eta; T-back1 separates T=9 from T>=10.'},
 {'id':'F03','finding':'The T=9 branch gives the complete correlated tuple (U,T,R,Q,eta,theta,phi)=(4,9,9,9,1,1,0).'},
 {'id':'F04','finding':'In the T>=10 branch, R+20=2T+theta; R=9 gives the complete tuple (7,14,9,9,0,1,0).'},
 {'id':'F05','finding':'For R<=8, Q=2R+1+phi. The original Q cover gives the remaining four supplied rows with U=6; no assignment search is used.'},
 {'id':'F06','finding':'All six supplied rows satisfy the three emission equations, three reflected equations, bit bounds, and outgoing low cuts.'},
 {'id':'F07','finding':'The public point transports actual carries of the SAME U/T/R rows, using admissibility and nongrowth rather than independent bit variables.'},
 {'id':'F08','finding':'The physical advance reuses the exact EightDeparture low011/back001 point; Q_p=9 selects U_p3/T_p6/R_p14 and the following low001/back010 ports.'},
 {'id':'F09','finding':'The following T-low0/back1 contradiction at the last index derives j+1<L and hence j<E. No extra following-room premise is introduced.'},
 {'id':'F10','finding':'The room helper is copied literally from the separately source-reviewed OddDeparture packet; this copy is not an added import or a claim of native acceptance.'},
 {'id':'F11','finding':'The SAME matched E3/12 frame is transported by the exact matched_e_step helper, with offset U_j-3 in 1..4.'},
 {'id':'F12','finding':'The strict U4, U6, and U7 rows retain E_j1/10, E_j3/12, and E_j4/13 respectively, with matched outgoing E-low/back.'},
 {'id':'F13','finding':'All selected-equality Q10/Q11/Q14 rows retain U_j6 and both E_j3/12 aliases; no selected equality is dropped.'},
 {'id':'F14','finding':'The selected endpoint returns the whole EightSelectedProgress first and preserves start, i, selected and every original public argument.'},
 {'id':'F15','finding':'The next Q cover comes from the SAME selected prefix for strict indices and the SAME selected exit at equality.'},
 {'id':'F16','finding':'The new position j=i+2 obeys j<=selected with selected-j<selected-(i+1), while every earlier parent position alternative remains present.'},
 {'id':'F17','finding':'Strict U_j6 has exact outgoing low010/back000, with all three next reflected inner carries zero in the U6 row.'},
 {'id':'F18','finding':'The low010/back000 following point gives U<=1 under the original four-value Q cover. Both possible digit-nine wraps are retained and excluded by Q=18.'},
 {'id':'F19','finding':'If the following index lies inside E, SAME E_j3/12 growth gives U>=2, contradicting the point upper1.'},
 {'id':'F20','finding':'The unconditional strict-U6 result therefore retains the genuine boundary j+1=selected=E and the exact boundary tuple U1/T2/R5/Q10.'},
 {'id':'F21','finding':'At that boundary, actual admissibility reflects u_j onto u_1. The original u_1=7 then excludes the strict U_j6 case.'},
 {'id':'F22','finding':'The u_1=7 exclusion is conclusion-side, not a new public premise. The exact held cc808 branch already supplies u_0=1 and u_1=7.'},
 {'id':'F23','finding':'The full3 audit expands all five new predicates and every inherited predicate, with literal complete theorem types, complete calls and three axiom queries.'},
 {'id':'F24','finding':'The remaining original-history strict states are U4 with next low001/back110 and E1/10, or U7 with next low011/back010 and E4/13. No recurrence, selected-distance upper bound for these arms, or actual196 conclusion is claimed.'}
]
report={
 'schema':'p196-source-author-review-v1',
 'module':meta['module'],
 'status':'PASS_SOURCE_CHECKS_ONLY',
 'checks_passed':len(checks),'checks_failed':0,'findings_count':len(findings),
 'source':pin(s),'audit':pin(audit),
 'endpoints':[{'name':e['fully_qualified_name'],'argument_count':e['argument_count'],'source_type':e['source_type'],'expanded_type':e['expanded_type']} for e in meta['endpoints']],
 'checks':checks,'findings':findings,
 'qualification':{'lean_execution':False,'native_acceptance':False,'provider_original_acquisition':False,'assignment_search':False,'ref_mutation':False,'whole_original_parent_retained':True,'new_u1_premise':False},
 'revision':'V2: four actual alias-error proof repairs only; original failed source/history retained.',
 'repair':repair,
 'reproduction':'Run python check_source.py in an extracted complete packet. This executes only source generation, literal comparisons and checks of the six supplied rows.'
}
(P/'AUTHOR_CHECKS.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'findings':len(findings),'source':pin(s),'audit':pin(audit),'report':pin((P/'AUTHOR_CHECKS.json').read_text())}))
