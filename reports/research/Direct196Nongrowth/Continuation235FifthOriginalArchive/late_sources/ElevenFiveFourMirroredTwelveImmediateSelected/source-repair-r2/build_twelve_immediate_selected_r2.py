from pathlib import Path
import argparse, hashlib, json, re
ROOT = Path('/workspace/scratch/ab208c869d0b')
parser = argparse.ArgumentParser()
parser.add_argument('--directory', type=Path, default=ROOT/'research_cache/twelve_immediate_selected_r2')
D = parser.parse_args().directory
D.mkdir(parents=True, exist_ok=True)
(D/'inputs').mkdir(exist_ok=True)
def pin(b):
    if isinstance(b, str): b = b.encode()
    return dict(bytes=len(b), sha256=hashlib.sha256(b).hexdigest(), git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def save(name, value):
    b = value.encode() if isinstance(value, str) else value
    (D/name).write_bytes(b)
    return pin(b)
def J(x): return json.dumps(x, ensure_ascii=False, indent=2)+'\n'
origin_path = ROOT/'research_cache/root_ancestor_following/MirroredNext.lean.txt'
origin_input = D/'inputs/MirroredNext.lean.txt'
if not origin_input.exists(): origin_input.write_bytes(origin_path.read_bytes())
origin = origin_input.read_text()
assert pin(origin)['git_blob'] == 'c3b01771ef0a47189a484f114bd6bc43ff78f507'
helpers = []
provenance = []
for name in ['nongrowth_equation', 'growth_equation', 'growth_digit_equation', 'reflected_carry']:
    start = origin.index('private theorem '+name+' ')
    end = origin.index('\nprivate theorem ', start+1)
    body = origin[start:end].strip()+'\n'
    helpers.append(body)
    provenance.append(dict(name=name, source=pin(origin), body=pin(body), status='literal accepted supplier helper'))
module = 'P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveImmediateSelected'
row_definition = '''def TwelveSuccessorRows (x t r z eta theta phi : Nat) : Prop :=
  (x=1 ∧ t=4 ∧ r=9 ∧ z=9 ∧ eta=1 ∧ theta=1 ∧ phi=1) ∨
  (x=3 ∧ t=7 ∧ r=14 ∧ z=9 ∧ eta=0 ∧ theta=0 ∧ phi=1) ∨
  (x=3 ∧ t=7 ∧ r=15 ∧ z=10 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
  (x=3 ∧ t=7 ∧ r=15 ∧ z=11 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
  (x=3 ∧ t=8 ∧ r=17 ∧ z=14 ∧ eta=1 ∧ theta=1 ∧ phi=0)

def AfterTwelvePoint (u : Nat → Nat) (L q : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  TwelveSuccessorRows (u q) (T q) (R q) (Q q)
    (carry u (L-(q+1))) (carry T (L-(q+1))) (carry R (L-(q+1))) ∧
  carry u (q+1)=0 ∧ carry T (q+1)=0 ∧ carry R (q+1)=R q/10

def TwelveSelectedRows (t r z eta theta phi : Nat) : Prop :=
  (t=7 ∧ r=15 ∧ z=10 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
  (t=7 ∧ r=15 ∧ z=11 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
  (t=8 ∧ r=17 ∧ z=14 ∧ eta=1 ∧ theta=1 ∧ phi=0)
'''
new_proofs = '''
private theorem bounded_after_twelve_covered
    (x t r z eta theta phi : Nat)
    (hx : x≤18) (ht : t≤18) (hr : r≤18)
    (heta : eta≤1) (htheta : theta≤1) (hphi : phi≤1)
    (hub : 0=(x+eta)/10) (htb : 0=(t+theta)/10)
    (hrb : 1=(r+phi)/10)
    (htEq : t+10*((x+1)/10)=2*x+1+eta)
    (hrEq : r+10*(t/10)=2*t+theta)
    (hzEq : z+10*(r/10+1)=2*r+phi)
    (hz : z=9 ∨ z=10 ∨ z=11 ∨ z=14) :
    TwelveSuccessorRows x t r z eta theta phi := by
  have hEta : eta=0 ∨ eta=1 := by omega
  have hTheta : theta=0 ∨ theta=1 := by omega
  have hPhi : phi=0 ∨ phi=1 := by omega
  dsimp only [TwelveSuccessorRows]
  rcases hEta with hEta | hEta <;>
    rcases hTheta with hTheta | hTheta <;>
    rcases hPhi with hPhi | hPhi <;>
    rcases hz with hz | hz | hz | hz <;> omega

theorem physical_after_twelve_covered_point
    (u : Nat → Nat) (L q : Nat) (hu : Admissible L u) (hq : q<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u q=1) (hUB : carry u (L-q)=0)
    (hTL : carry (nextColumns u L) q=0)
    (hTB : carry (nextColumns u L) (L-q)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) q=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-q)=1)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L q=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L q=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L q=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L q=14) :
    AfterTwelvePoint u L q := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(q+1))
  let theta := carry T (L-(q+1))
  let phi := carry R (L-(q+1))
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change carry T q=0 at hTL
  change carry T (L-q)=0 at hTB
  change carry R q=0 at hRL
  change carry R (L-q)=1 at hRB
  change Q q=9 ∨ Q q=10 ∨ Q q=11 ∨ Q q=14 at hCover
  have wU : nextWidth u L=L := by simp [nextWidth,hU0]
  have adT : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have wT : nextWidth T L=L := by simp [nextWidth,hT0]
  have adR : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L adT
  have he : eta≤1 := carry_bounded u L hu.2.2.1 (L-(q+1)) (Nat.sub_le _ _)
  have ht : theta≤1 := carry_bounded T L adT.2.2.1 (L-(q+1)) (Nat.sub_le _ _)
  have hf : phi≤1 := carry_bounded R L adR.2.2.1 (L-(q+1)) (Nat.sub_le _ _)
  have uBack := reflected_carry u L q hu hq
  have tBack := reflected_carry T L q adT hq
  have rBack := reflected_carry R L q adR hq
  rw [hUB] at uBack
  rw [hTB] at tBack
  rw [hRB] at rBack
  have uLow : carry u (q+1)=(u q+1)/10 := by
    change (u q+carry u q)/10=(u q+1)/10
    rw [hUL]
  have tLow : carry T (q+1)=T q/10 := by
    change (T q+carry T q)/10=T q/10
    rw [hTL,Nat.add_zero]
  have rLow : carry R (q+1)=R q/10 := by
    change (R q+carry R q)/10=R q/10
    rw [hRL,Nat.add_zero]
  have uEq := nongrowth_equation u L q hu hq hU0
  have tEq := nongrowth_equation T L q adT hq hT0
  have rEq := nongrowth_equation R L q adR hq hR0
  rw [hUB,hUL,uLow,Nat.add_zero] at uEq
  rw [hTB,hTL,tLow,Nat.add_zero] at tEq
  rw [hRB,hRL,rLow,Nat.add_zero] at rEq
  have rows := bounded_after_twelve_covered (u q) (T q) (R q) (Q q) eta theta phi
    (hu.2.2.1 q hq) (adT.2.2.1 q hq) (adR.2.2.1 q hq)
    he ht hf uBack tBack rBack uEq tEq rEq hCover
  have uSmall : u q≤3 := by
    rcases rows with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  have tSmall : T q≤8 := by
    rcases rows with ⟨_,h,_⟩ | ⟨_,h,_⟩ | ⟨_,h,_⟩ | ⟨_,h,_⟩ | ⟨_,h,_⟩ <;> omega
  change TwelveSuccessorRows (u q) (T q) (R q) (Q q) eta theta phi ∧
    carry u (q+1)=0 ∧ carry T (q+1)=0 ∧ carry R (q+1)=R q/10
  exact ⟨rows,by omega,by omega,rLow⟩

theorem physical_twelve_alias_selected_exit
    (e u : Nat → Nat) (E L p selected : Nat)
    (he : Admissible E e) (hu : Admissible L u) (hEL : L=E+1)
    (heg : carry e E=1)
    (heu : ∀ r, r<L → nextColumns e E r=u r)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : p+2<E)
    (hEAliases : (e p=4 ∧ carry e (E-p)=0) ∨
      (e p=13 ∧ carry e (E-p)=1))
    (hUL : carry u (p+1)=1) (hUB : carry u (L-(p+1))=0)
    (hTL : carry (nextColumns u L) (p+1)=0)
    (hTB : carry (nextColumns u L) (L-(p+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (p+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(p+1))=1)
    (hBefore : p<selected)
    (hNine : ∀ r, p<r → r<selected →
      nextColumns (nextColumns (nextColumns u L) L) L r=9)
    (hExit : nextColumns (nextColumns (nextColumns u L) L) L selected=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=14) :
    let q := p+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    selected=q ∧ e p=13 ∧ carry e (E-p)=1 ∧ carry e q=1 ∧
    u q=3 ∧ e q=9 ∧ carry e (E-q)=0 ∧ carry e (q+1)=1 ∧
    output e q=0 ∧ carry e (E-(q+1))=0 ∧ AfterTwelvePoint u L q ∧
    TwelveSelectedRows (T q) (R q) (Q q)
      (carry u (L-(q+1))) (carry T (L-(q+1))) (carry R (L-(q+1))) := by
  let q := p+1
  let r := q+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hqE : q<E := by dsimp [q]; omega
  have hqL : q<L := by omega
  have hrE : r<E := by dsimp [r,q]; omega
  have hrL : r<L := by omega
  have hqBefore : q≤selected := by dsimp [q]; omega
  have hq0 : 0<q := Nat.zero_lt_succ p
  have hr0 : 0<r := Nat.zero_lt_succ q
  have indexQ : q-1=p := Nat.add_sub_cancel p 1
  have indexR : r-1=q := Nat.add_sub_cancel q 1
  change Q selected=10 ∨ Q selected=11 ∨ Q selected=14 at hExit
  have hCover : Q q=9 ∨ Q q=10 ∨ Q q=11 ∨ Q q=14 := by
    by_cases h : q<selected
    · exact Or.inl (hNine q (by dsimp [q]; omega) h)
    · have hEq : q=selected := by omega
      rw [hEq]
      exact Or.inr hExit
  have point := physical_after_twelve_covered_point u L q hu hqL hU0 hT0 hR0
    hUL hUB hTL hTB hRL hRB hCover
  have pointCopy := point
  change TwelveSuccessorRows (u q) (T q) (R q) (Q q)
      (carry u (L-(q+1))) (carry T (L-(q+1))) (carry R (L-(q+1))) ∧
    carry u (q+1)=0 ∧ carry T (q+1)=0 ∧ carry R (q+1)=R q/10 at pointCopy
  obtain ⟨rows,hULr,hTLr,hRLr⟩ := pointCopy
  have hUSmall : u q≤3 := by
    rcases rows with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  have hGrowQ := growth_digit_equation e E q he hq0 hqE heg
  rw [indexQ,heu q hqL] at hGrowQ
  have hEThirteen : e p=13 ∧ carry e (E-p)=1 := by
    rcases hEAliases with h4 | h13
    · rw [h4.1,h4.2] at hGrowQ
      omega
    · exact h13
  rw [hEThirteen.1,hEThirteen.2] at hGrowQ
  have hUThree : u q=3 := by omega
  have hOutput : output e q=0 := by omega
  have hEBack : carry e (E-q)=0 := by omega
  have hELowQ : carry e q=1 := by
    have hLowBit := carry_bounded e E he.2.2.1 p (by omega)
    change (e p+carry e p)/10=1
    rw [hEThirteen.1]
    omega
  have hMod : (e q+1)%10=0 := by
    have h := hOutput
    change (e q+carry e q)%10=0 at h
    simpa only [hELowQ] using h
  have hEBound := he.2.2.1 q hqE
  have hENine : e q=9 := by omega
  have hENext : carry e (q+1)=1 := by
    change (e q+carry e q)/10=1
    rw [hENine,hELowQ]
    decide
  have hEInnerEq := reflected_carry e E q he hqE
  rw [hEBack,hENine] at hEInnerEq
  have hEInnerBit := carry_bounded e E he.2.2.1 (E-(q+1)) (Nat.sub_le _ _)
  have hEInner : carry e (E-(q+1))=0 := by omega
  have hSelected : selected=q := by
    apply Classical.byContradiction
    intro hDifferent
    have hStrict : q<selected := by omega
    have hQNine : Q q=9 := hNine q (by dsimp [q]; omega) hStrict
    have hNextBack : carry u (L-r)=0 ∧ carry T (L-r)=0 := by
      dsimp only [r]
      rcases rows with ⟨hx,ht,hr,hz,he,htheta,hphi⟩ |
        ⟨hx,ht,hr,hz,he,htheta,hphi⟩ | ⟨hx,ht,hr,hz,he,htheta,hphi⟩ |
        ⟨hx,ht,hr,hz,he,htheta,hphi⟩ | ⟨hx,ht,hr,hz,he,htheta,hphi⟩ <;> omega
    have wU : nextWidth u L=L := by simp [nextWidth,hU0]
    have adT : Admissible L T := by
      simpa only [wU] using NormalizationBridge.admissible_next u L hu
    have uBack := reflected_carry u L r hu hrL
    have tBack := reflected_carry T L r adT hrL
    rw [hNextBack.1] at uBack
    rw [hNextBack.2] at tBack
    have hUrSmall : u r≤9 := by omega
    have hULowR : carry u r=0 := hULr
    have hULowNext : carry u (r+1)=0 := by
      change (u r+carry u r)/10=0
      rw [hULowR,Nat.add_zero]
      omega
    have hEmission := nongrowth_equation u L r hu hrL hU0
    rw [hNextBack.1,hULowR,hULowNext] at hEmission
    change T r+10*(0+0)=2*u r+0+carry u (L-(r+1)) at hEmission
    have hUrFour : u r≤4 := by omega
    have hGrowR := growth_digit_equation e E r he hr0 hrE heg
    rw [indexR,heu r hrL,hENine,hEBack] at hGrowR
    omega
  have hSelectedRows : TwelveSelectedRows (T q) (R q) (Q q)
      (carry u (L-(q+1))) (carry T (L-(q+1))) (carry R (L-(q+1))) := by
    have hExitQ : Q q=10 ∨ Q q=11 ∨ Q q=14 := by
      simpa only [hSelected] using hExit
    dsimp only [TwelveSelectedRows]
    rcases rows with ⟨hx,ht,hr,hz,he,htheta,hphi⟩ |
      ⟨hx,ht,hr,hz,he,htheta,hphi⟩ | ⟨hx,ht,hr,hz,he,htheta,hphi⟩ |
      ⟨hx,ht,hr,hz,he,htheta,hphi⟩ | ⟨hx,ht,hr,hz,he,htheta,hphi⟩ <;> omega
  exact ⟨hSelected,hEThirteen.1,hEThirteen.2,hELowQ,hUThree,hENine,hEBack,
    hENext,hOutput,hEInner,point,hSelectedRows⟩
'''
header = 'import P196.Foundations.LychrelDigitSums\n\n/-! The E4/E13 aliases and the covered next column force the SAME selected exit. -/\nnamespace '+module+'\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n'
names = ['physical_after_twelve_covered_point', 'physical_twelve_alias_selected_exit']
source = header+row_definition+'\n'+'\n'.join(helpers)+new_proofs+'\n'+''.join('#print axioms '+n+'\n' for n in names)+'\nend '+module+'\n'
arguments = [
 ['u','L','q','hu','hq','hU0','hT0','hR0','hUL','hUB','hTL','hTB','hRL','hRB','hCover'],
 ['e','u','E','L','p','selected','he','hu','hEL','heg','heu','hU0','hT0','hR0','hRoom','hEAliases','hUL','hUB','hTL','hTB','hRL','hRB','hBefore','hNine','hExit']
]
body_rows = row_definition.split(' : Prop :=\n',1)[1].split('\n\ndef AfterTwelvePoint',1)[0].strip()
body_point = row_definition.split('def AfterTwelvePoint',1)[1].split(' : Prop :=\n',1)[1].split('\n\ndef TwelveSelectedRows',1)[0].strip()
body_selected = row_definition.split('def TwelveSelectedRows',1)[1].split(' : Prop :=\n',1)[1].strip()
rows_call = 'TwelveSuccessorRows (u q) (T q) (R q) (Q q)\n    (carry u (L-(q+1))) (carry T (L-(q+1))) (carry R (L-(q+1)))'
selected_call = 'TwelveSelectedRows (T q) (R q) (Q q)\n      (carry u (L-(q+1))) (carry T (L-(q+1))) (carry R (L-(q+1)))'
sub_rows = {'x':'(u q)','t':'(T q)','r':'(R q)','z':'(Q q)','eta':'(carry u (L-(q+1)))','theta':'(carry T (L-(q+1)))','phi':'(carry R (L-(q+1)))'}
expanded_rows = re.sub(r'\b(x|t|r|z|eta|theta|phi)\b',lambda m:sub_rows[m[0]],body_rows)
expanded_point = body_point.replace(rows_call,'('+expanded_rows+')')
expanded_selected = re.sub(r'\b(t|r|z|eta|theta|phi)\b',lambda m:sub_rows[m[0]],body_selected)
audit = 'import '+module+'\n\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nopen '+module+'\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n'
endpoints=[]
for name,args in zip(names,arguments):
    start=source.index('theorem '+name+'\n')
    end=source.index(' := by\n',start)
    head=source[start:end]
    example=head.replace('theorem '+name,'example',1).replace('AfterTwelvePoint u L q','('+expanded_point+')').replace(selected_call,'('+expanded_selected+')')
    example+=' := by\n  exact '+name+' '+' '.join(args)+'\n'
    audit+=example+'\n#print axioms '+module+'.'+name+'\n\n'
    endpoints.append(dict(name=name,fully_qualified_name=module+'.'+name,argument_count=len(args),argument_names=args,source_type=head.split(name,1)[1].strip(),audit_example=example,full_expanded_type=example))
assert not any(x in audit for x in ['AfterTwelvePoint','TwelveSuccessorRows','TwelveSelectedRows'])
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', source+'\n'+audit)
sp=save(module.split('.')[-1]+'.lean.txt',source)
ap=save('ImportedAudit.lean.txt',audit)
save('ENDPOINTS.json',J(dict(schema='p196-twelve-immediate-selected-v1',module=module,status='SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW_AND_ORIGINAL',source=sp,audit=ap,imports=['P196.Foundations.LychrelDigitSums'],full_endpoint_count=2,endpoints=endpoints)))
save('LITERAL_HELPER_PROVENANCE.json',J(provenance))
save('PROOF.md','''# Immediate selected exit after the twelve branch

Status: source-only, not yet Lean verified.

The covered incoming cut at q=p+1 is low100/back001. The exact scalar equations give five rows: (U,T,R,Q,eta,theta,phi) = (1,4,9,9,1,1,1), (3,7,14,9,0,0,1), (3,7,15,10,0,1,0), (3,7,15,11,0,1,1), or (3,8,17,14,1,1,0). These are conditional on the actual admissible nongrowing U/T/R columns and Q in the same selected cover.

The actual growing E->U equation is U_q+10*Eback_p=output(E,q)+E_p+Eback_q. The E_p=4/back0 alternative contradicts U_q<=3. E_p=13/back1 forces U_q=3, output(E,q)=0, Eback_q=0. Admissibility bounds E-low_p by1, so E-low_q=1; the bounded digit sum then forces E_q=9, E-low_(q+1)=1, and the next inner E carry0.

If q were before the SAME selected exit, Q_q=9 forces the second row. At r=q+1 both U and T reflected carries are0 and U-low_r=0. Actual nongrowth bounds U_r<=4, while the actual E growth equation from E_q=9/back0 gives U_r>=9. Strong room p+2<E makes both equations valid. Thus selected=q and only the three selected Q10/11/14 rows survive. No new selected witness, parity restriction, or whole-orbit assertion is introduced.

The 25-premise alias theorem is a local interface: it takes the six already supplied next-column cuts, not a new assumption on the entire actual196 branch. Its eventual actual13 application must derive those ports from the retained twelve row, keep all parent witnesses, and retain the selected exit cover. The four foundational carry-equation helpers are literal accepted MirroredNext copies; the covered scalar extension and immediate-exit proof are new.
''')
save('build_source.py',Path(__file__).read_bytes())
checks=[]
def C(name,test):
    assert test,name
    checks.append(dict(name=name,passed=True))
C('accepted original helper source identity',pin(origin)['git_blob']=='c3b01771ef0a47189a484f114bd6bc43ff78f507')
for x in provenance:
    C('literal helper '+x['name'],helpers[[z['name'] for z in provenance].index(x['name'])] in origin)
C('only foundation import',re.findall(r'^import (.+)$',source,re.M)==['P196.Foundations.LychrelDigitSums'])
C('two complete public endpoints',len(endpoints)==2)
C('explicit arities15 and25',[len(x) for x in arguments]==[15,25])
C('all added predicates expanded in audit',not any(x in audit for x in ['AfterTwelvePoint','TwelveSuccessorRows','TwelveSelectedRows']))
C('same selected supplied without choice','(hBefore : p<selected)' in source and 'have hSelected : selected=q' in source and 'Classical.choose' not in source)
C('strong room retained','(hRoom : p+2<E)' in source)
C('full selected exit cover retained',all('L selected='+str(n) in source for n in [10,11,14]))
C('no proof bypass',not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',source+'\n'+audit))
save('AUTHOR_CHECKS.json',J(dict(schema='p196-twelve-immediate-selected-source-data-v1',status='PASS_SOURCE_DATA_ONLY',checks=checks,check_count=len(checks),source=sp,audit=ap,full_endpoints=2,argument_counts=[15,25],new_native=0,old_native=0)))
packet=dict(schema='p196-complete-source-packet-v1',status='SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW_AND_NATIVE',module=module,source_path=module.split('.')[-1]+'.lean.txt',audit_path='ImportedAudit.lean.txt',source=sp,audit=ap,full_endpoint_count=2,endpoint_argument_counts=[15,25],files={})
for f in sorted(D.rglob('*')):
    if f.is_file() and f.name not in {'SOURCE_PACKET.json','PUBLICATION_RECEIPTS.json','REPRODUCTION.json'}:
        b=f.read_bytes();packet['files'][str(f.relative_to(D))]=dict(pin(b),content=b.decode())
pp=save('SOURCE_PACKET.json',J(packet))
print(J(dict(directory=str(D),module=module,source=sp,audit=ap,packet=pp,files=len(packet['files']),checks=len(checks),native=0)))
