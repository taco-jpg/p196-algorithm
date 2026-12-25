from pathlib import Path
import ast,hashlib,json,re
R=Path('/workspace/scratch/ab208c869d0b/research_cache/after_four_center_gap')
raw=(R/'SOURCE_PACKET.json').read_text();p=json.loads(raw);rows=p['files'];f={x['path']:x['content'] for x in rows};checks=[]
def pin(s):
 b=s.encode() if isinstance(s,str) else s
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def check(name,ok):
 checks.append({'check':name,'status':'PASS' if ok else 'FAIL'})
 if not ok:raise AssertionError(name)
check('immutable packet',pin(raw)=={'bytes':142345,'sha256':'6e582ff3bc4bbd566314556c6298f2edbb22b1653b31c426beb04588a78d92e3','git_blob':'58e527c9ce792ed5f4d12ad87e1d6ef2e2e6f98c'})
check('unique sixteen files',len(f)==len(rows)==16)
for x in rows:check('exact file '+x['path'],pin(x['content'])=={k:x[k] for k in ['bytes','sha256','git_blob']})
MOD=p['module'];NAME='same_rows_first_four_center_gap';PN='same_rows_after_first_four_with_ordinary_cover'
source=f['ElevenSixFourteenAfterFirstFourCenterGap.lean.txt'];audit=f['ImportedAudit.lean.txt'];meta=json.loads(f['ENDPOINTS.json']);c=json.loads(f['CONSTRUCTION.json'])
parent=f['context/ElevenSixFourteenAfterFirstFour.lean.txt'];pm=json.loads(f['context/ENDPOINTS.json']);hi=json.loads(f['context/HELPER_INPUTS.json'])
check('frozen source',pin(source)==meta['source'] and pin(source)['sha256']=='8d0d892849def20a3e9a63683b462aa95cd18809bc18e4cc4e890a740e570838')
check('frozen full1 audit',pin(audit)==meta['audit'] and pin(audit)['sha256']=='349f0e24f844dd06336072386d84744cbcd14718a6aa3fa2b171f1f702fd7f58')
check('reviewed parent identity',pin(parent)['bytes']==24960 and pin(parent)['sha256']=='5f6c2678bee2d50483bb71b7298109587eb9bc8e8619097fa3c6144d8550142c')
for n in ['ElevenSixFourteenAfterFirstFour.lean.txt','ImportedAudit.lean.txt','ENDPOINTS.json','HELPER_INPUTS.json']:
 check('held exact parent '+n,f['context/'+n]==(R.parent/'after_first_four/final'/n).read_text())
pd=parent.split('theorem '+PN+'\n',1)[1].split(' := by\n',1)[0];params,goal=pd.split(' :\n',1)
pad=pm['type_examples'][0].removeprefix('example\n').split(' := by\n',1)[0];ap,ag=pad.split(' :\n',1)
sd=source.split('theorem '+NAME+'\n',1)[1].split(' := by\n',1)[0];np,ng=sd.split(' :\n',1)
old='    (hFour : u (i+1) = 4)\n';new=old+'    (hhalf : i+1<A/2)\n'
check('only additional half premise',params.count(old)==1 and np==params.replace(old,new))
check('whole parent conclusion retained',ng=='    (\n'+goal+'\n    ) ∧ (i+1)+1<A/2')
for k,v in [('original_params',params),('original_expanded_params',ap),('new_params',np),('new_expanded_params',ap.replace(old,new)),('parent_conclusion',goal),('expanded_parent_conclusion',ag),('conclusion',ng)]:check('construction '+k,c[k]==v)
eg='    (\n'+ag+'\n    ) ∧ (i+1)+1<A/2'
check('whole expanded parent retained',c['expanded_conclusion']==eg)
example='example\n'+ap.replace(old,new)+' :\n'+eg+' := by\n  exact '+MOD+'.'+NAME+' a e u A E L i k ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hroom hstate hFour hhalf hNextRoom hNextQ\n'
check('full1 type independently reconstructed',meta['type_examples']==[example] and meta['endpoints']==[MOD+'.'+NAME])
check('all six profiles expanded',not re.search(r'\b(?:NineRunState|OutgoingNineProfile|FirstFourPhaseProfile|AfterFourOutgoingProfile|AfterFourEProfile|AfterFourAProfile)\b',example))
check('native audit renderer',meta['audit_header']+'\n'.join(meta['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in meta['endpoints'])==audit)
check('canonical audit renderer',meta['audit_header']+example.rstrip()+'\n\n#print axioms '+MOD+'.'+NAME+'\n'==audit)
check('batched layout',meta['audit_layout']=='batched')
helpers=f['HELPERS.lean.txt'];body=f['PUBLIC_PROOF.lean.txt'];header=source[:source.index('private theorem ')];footer='\n#print axioms '+NAME+'\n\nend '+MOD+'\n'
check('exact source reconstruction',source==header+helpers+'\ntheorem '+NAME+'\n'+np+' :\n'+ng+' := by\n'+body+footer)
check('three private and one public endpoint',len(re.findall(r'^private theorem ',source,re.M))==3 and len(re.findall(r'^theorem ',source,re.M))==1)
check('unchanged parent call','same_rows_after_first_four_with_ordinary_cover a e u A E L i k\n    ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hroom hstate hFour\n    hNextRoom hNextQ' in body)
check('whole parent returned','refine ⟨hParent,?_⟩' in body)
check('center equality and both parities','have hCenter : (i+1)+1=A/2 := by omega' in body and 'have hParity : A=2*((i+1)+1) ∨ A=2*((i+1)+1)+1 := by omega' in body)
def unwrap(s):
 s=s.strip()
 while s.startswith('('):
  d=0;end=None
  for i,ch in enumerate(s):
   if ch=='(':d+=1
   elif ch==')':
    d-=1
    if d==0:end=i;break
  if end!=len(s)-1:break
  s=s[1:-1].strip()
 return s
def and_split(s):
 s=unwrap(s);d=0
 for i,ch in enumerate(s):
  if ch=='(':d+=1
  elif ch==')':d-=1
  elif ch=='∧' and d==0:return s[:i].strip(),s[i+1:].strip()
 raise ValueError('no conjunction: '+s[:80])
walk=goal
for selector in [1,2,2,2,1]:
 if unwrap(walk)=='FirstFourPhaseProfile a e A E i k':walk=hi['parentDefs']['first'].split(' : Prop :=',1)[1].strip()
 walk=and_split(walk)[selector-1]
check('exact hParent.1.2.2.2.1 projection',walk=='carry e ((i+1)+1) = 1')
check('same E-low supplied to odd helper','hParent.1.2.2.2.1 hParent.2.1\n      hParent.2.2.1' in body)
foundation=(R.parent/'r5_review_dependencies/LychrelDigitSums.lean.txt').read_text()
check('accepted Foundation identity',pin(foundation)['bytes']==218799 and pin(foundation)['sha256']=='ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57')
api={}
for name,expected in [('even_center_overflow','theorem even_center_overflow (q : Nat → Nat) (k : Nat)\n    (hc : carry q (2 * k) = 1) :\n    nextColumns q (2 * k) k = 2 * extended q (2 * k) k'),('odd_center_no_overflow','theorem odd_center_no_overflow (q : Nat → Nat) (k : Nat)\n    (hc : carry q (2 * k + 1) = 0) :\n    nextColumns q (2 * k + 1) k = 2 * ((q k + carry q k) % 10)')]:
 actual='theorem '+name+foundation.split('theorem '+name,1)[1].split(' := by',1)[0];check('exact accepted API '+name,actual==expected);api[name]=actual
check('admissible symmetry API','(∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧' in foundation)
check('carry successor definition','def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10' in foundation)
check('extended and output definitions','if i < L then output q i else carry q L' in foundation and '(q i + carry q i) % 10' in foundation)
check('E admissible reflection index','he.2.2.2.1 (z+1) hwE' in helpers and 'have hRefIndex : E-1-(z+1)=z := by omega' in helpers)
check('E successor explicitly normalized','change (e z+carry e z)/10=(e z+1)/10' in helpers)
check('same E-to-U agreement','rw [heu (z+1) hwL,hExt] at hCenter' in helpers)
check('odd reflected index','have hIndex : L-(z+1)=(z+1)+1 := by omega' in helpers)
check('actual U successor used','change (u (z+1)+carry u (z+1))/10=0' in helpers)
check('both actual T successor contradictions','change (T (z+1)+carry T (z+1))/10=0' in helpers and 'change (T (z+1)+carry T (z+1))/10=1' in helpers)
# Evaluate only these seven supplied parent tuples, without an assignment search.
tuples=[(4,9,9,9,1,1,1,0,0),(7,14,9,9,0,1,1,1,0),(7,15,10,0,1,0,0,1,1),(7,15,10,1,1,0,1,1,1),(7,15,11,2,1,1,0,1,1),(8,16,12,4,0,0,0,1,1),(8,17,14,9,1,0,1,1,1)]
case_records=[];cases=json.loads(f['CENTER_CASES.json'])
check('all supplied tuple records exact',[tuple(x['tuple']) for x in cases['even_width']]==tuples and [tuple(x['tuple']) for x in cases['odd_width']]==tuples)
for i,(u,t,r,q,eta,theta,phi,tl,rl) in enumerate(tuples):
 ec={'U':eta!=0,'T':theta!=tl,'R':phi!=rl};check('even center supplied tuple '+str(i),any(ec.values()))
 uw={4:0,7:4,8:6}[u];en=uw//10;tw=2*(uw%10);tn=(tw+tl)//10
 check('odd center supplied tuple '+str(i),eta!=en or theta!=tn)
 case_records.append({'tuple':list(tuples[i]),'even_conflicts':ec,'odd_U_center':uw,'odd_eta':en,'odd_T_center':tw,'odd_theta':tn,'odd_conflict':'U' if eta!=en else 'T'})
for e,v in [(9,0),(2,4),(11,4),(3,6),(12,6)]:check('retained E alias '+str(e),2*((e+(e+1)//10)%10)==v)
guard={};exec(compile(f['lean_source.py'],'unchanged_source_guard.py','exec'),guard)
check('exact protected guard',pin(f['lean_source.py'])['sha256']=='95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764')
for n,s in [('source',source),('audit',audit)]:
 clean=guard['strip'](s);check('protected lexical guard '+n,not list(guard['banned_matches'](clean)) and not list(guard['meta_matches'](clean)))
check('sole direct parent import',guard['imports'](source)==['P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour'])
check('audit sole target import',guard['imports'](audit)==[MOD])
for n in ['build_source.py','build_packet.py']:ast.parse(f[n]);check('text generator AST only '+n,True)
findings=[
 'The whole prior AfterFirstFour conclusion and every original parameter are retained. The only new premise is i+1<A/2; the added conclusion is (i+1)+1<A/2.',
 'With j=i+1 and z=j+1, the old strict bound and failure of the new bound force z=floor(A/2), leaving exactly A=2z or A=2z+1.',
 'For A=2z, the genuine width equalities give L=2(z+1). Every reflected carry index L-(z+1) is the identical next-low index z+1.',
 'Every one of the seven outgoing tuples conflicts in even width. The U7/T14 arm needs its R-bit conflict; the U8/T16 arm needs its T-bit conflict. No alternative is discarded.',
 'For A=2z+1, E=2(z+1) and L=2(z+1)+1. E admissibility gives e(z+1)=e(z) at an index strictly within E.',
 'Independent conjunction traversal confirms hParent.1.2.2.2.1 is carry e((i+1)+1)=1, exactly the required carry e z=1.',
 'The actual E recurrence and accepted even_center_overflow formula give u(z+1)=2*((e(z)+(e(z)+1)/10)%10), using the SAME E-to-U agreement.',
 'All incoming aliases are retained: E9 gives U-center0; E2/11 give4; E3/12 give6. These are fixed evaluations of supplied cases, not new enumeration.',
 'The parent supplies U-low(z+1)=0. Its actual successor at the reflected index z+2 is0 because the U-center is at most6; five outgoing arms require the contradictory eta1.',
 'The remaining U7/T14 arm gives U-center4, T-center8 and T-low1. The actual next T carry is0, contradicting theta1.',
 'The remaining U8/T16 arm gives U-center6, T-center12 and T-low1. The actual next T carry is1, contradicting theta0.',
 'Both center APIs, Admissible symmetry, extended/output, and the carry recurrence match the exact accepted Foundation source. No new parity or palindrome API is assumed.',
 'The public proof calls the unchanged parent once and uses its actual outgoing/E profiles in the parity split. All rows, widths, phase, and prior Q cover remain unchanged.',
 'The full imported type retains all expanded parent predicates and adds only the explicit half-width premise and gap result. Both audit renderers reproduce all6444 bytes.',
 'The result is a conditional generic gap theorem. It does not select an actual orbit, establish global nontermination, or infer native acceptance of pending parents.',
 'All packet/source/audit pins, protected guards, and construction identities pass. No source edit, Lean/compiler/native process, ref mutation, or new census was performed.'
]
report={'schema':'p196-independent-static-source-review-v1','reviewer':'support_witness_lean','verdict':'PASS_STATIC_SOURCE_API_FULL1_NATIVE_PENDING','module':MOD,'endpoint':NAME,'packet':pin(raw),'source':pin(source),'audit':pin(audit),'metadata':pin(f['ENDPOINTS.json']),'parent_source':pin(parent),'parent_audit':pin(f['context/ImportedAudit.lean.txt']),'foundation_source':pin(foundation),'accepted_API_signatures':api,'exact_low_E_projection':walk,'full_expanded_type_example':example,'fixed_supplied_cases':case_records,'checks':checks,'check_count':len(checks),'findings':findings,'finding_count':len(findings),'validation':{'static_python_executed':True,'lexical_guard_executed':True,'fixed_supplied_tuples':7,'fixed_E_aliases':5,'new_assignment_search':False,'new_census':False,'native_executions':0,'source_or_audit_changed':False,'refs_modified':False}}
out=json.dumps(report,ensure_ascii=False,indent=2)+'\n';(R/'support_source_review.json').write_text(out)
summary={'verdict':report['verdict'],'checks':len(checks),'findings':len(findings),'report':pin(out),'source':pin(source),'audit':pin(audit)}
(R/'SUPPORT_REVIEW_PIN.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary,indent=2))
