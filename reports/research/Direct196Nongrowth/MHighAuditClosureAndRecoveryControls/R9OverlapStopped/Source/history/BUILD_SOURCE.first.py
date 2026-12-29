from pathlib import Path
import json, hashlib, re
root=Path(__file__).resolve().parent
module='P196.Direct196Nongrowth.NineZeroNineTenFourZeroParents'
prior=Path('/workspace/scratch/p196-387-ten-nine-eleven-high-native-v115/attempt3-correct-unused-labels/sources/P196/Direct196Nongrowth/TenNineElevenZeroHighParents.lean').read_text()
fringe=prior[prior.index('private theorem fringe_carry_equations'):prior.index('private theorem column_ten_zero_zero')]
parts=['''import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! Six-column SAME-row necessary condition. All later columns remain arbitrary.
Verification and failed attempts are recorded separately in this checkpoint. -/
namespace P196.Direct196Nongrowth.NineZeroNineTenFourZeroParents
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

''',fringe,'''
private theorem growing_nine_zero_contradiction (x y c d b : Nat)
    (_hx : x ≤ 18) (_hb : b ≤ 1)
    (_head : 9+10*c=x+1) (_back : 1=(x+b)/10)
    (_low : d=(y+c)/10) (_second : 10*(d+1)=y+x+c+b) : False := by omega

theorem nine_zero_output_nongrowing (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 2 ≤ N)
    (h0 : nextColumns q N 0=9) (h1 : nextColumns q N 1=0) :
    carry q N=0 := by
  have hTerminal := carry_bounded q N hq.2.2.1 N (Nat.le_refl N)
  by_cases hZero : carry q N=0
  · exact hZero
  · have hGrow : carry q N=1 := by omega
    have hHead := next_column_overflow_outer q N hq.1 hGrow
    rw [h0] at hHead
    have hBack0 : backCarry q N 0=1 := by
      simpa only [backCarry,Nat.sub_zero] using hGrow
    have hBack := (fringe_carry_equations q N 0 hq (by omega)).2
    rw [hBack0] at hBack
    have hLow := (fringe_carry_equations q N 1 hq (by omega)).1
    have hEq := next_column_overflow_interior q N 1 (by decide) (by omega)
      hq.2.2.2.1 hGrow
    have hIndex : N-1+1=N := by omega
    have hSecond : 10*(carry q 2+1)=q 1+q 0+carry q 1+backCarry q N 1 := by
      simpa only [h1,Nat.zero_add,Nat.sub_self,hIndex,hGrow,backCarry] using hEq
    exact False.elim (growing_nine_zero_contradiction (q 0) (q 1)
      (carry q 1) (carry q 2) (backCarry q N 1)
      (hq.2.2.1 0 (by omega))
      (carry_bounded q N hq.2.2.1 (N-1) (Nat.sub_le N 1))
      hHead hBack hLow hSecond)

''']
scalars=[
 ('nine_00',0,0,'9+10*a','2*x+b','x=4 ∧ a=0 ∧ b=1'),
 ('zero_01',0,1,'10*(a+1)','2*x+b','x=10 ∧ a=1 ∧ b=0'),
 ('nine_10',1,0,'9+10*a','2*x+1+b','(x=4 ∧ a=0 ∧ b=0) ∨ (x=9 ∧ a=1 ∧ b=0)'),
 ('ten_00',0,0,'10+10*a','2*x+b','x=5 ∧ a=0 ∧ b=0'),
 ('ten_10',1,0,'10+10*a','2*x+1+b','x=4 ∧ a=0 ∧ b=1'),
 ('four_00',0,0,'4+10*a','2*x+b','x=2 ∧ a=0 ∧ b=0'),
 ('four_01',0,1,'4+10*(a+1)','2*x+b','x=12 ∧ a=1 ∧ b=0'),
 ('zero_00',0,0,'10*a','2*x+b','x=0 ∧ a=0 ∧ b=0'),
 ('zero_10_impossible',1,0,'10*a','2*x+1+b','False')]
for name,low,back,lhs,rhs,conclusion in scalars:
 lowexpr='x/10' if low==0 else '(x+1)/10'
 parts.append(f'''private theorem scalar_{name} (x a b : Nat)
    (_hb : b ≤ 1) (_hl : a={lowexpr}) (_hr : {back}=(x+b)/10)
    (_he : {lhs}={rhs}) : {conclusion} := by omega

''')
parts.append('''theorem nine_zero_nine_ten_four_zero_profile (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 6 ≤ N)
    (hWord : nextColumns q N 0=9 ∧ nextColumns q N 1=0 ∧
      nextColumns q N 2=9 ∧ nextColumns q N 3=10 ∧
      nextColumns q N 4=4 ∧ nextColumns q N 5=0) :
    carry q N=0 ∧
      q 0=4 ∧ q 1=10 ∧ q 2=4 ∧ q 3=5 ∧ q 4=2 ∧ q 5=0 ∧
      carry q 1=0 ∧ carry q 2=1 ∧ carry q 3=0 ∧
      carry q 4=0 ∧ carry q 5=0 ∧ carry q 6=0 ∧
      backCarry q N 1=1 ∧ backCarry q N 2=0 ∧ backCarry q N 3=0 ∧
      backCarry q N 4=0 ∧ backCarry q N 5=0 ∧ backCarry q N 6=0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hWord
  have hNG := nine_zero_output_nongrowing q N hq (by omega) h0 h1
  have hIndex (i : Nat) (hi : i<6) : i<N := Nat.lt_of_lt_of_le hi hN
  have hBit (i : Nat) : backCarry q N i ≤ 1 :=
    carry_bounded q N hq.2.2.1 (N-i) (Nat.sub_le N i)
  have hLow0 : carry q 0=0 := rfl
  have hBack0 : backCarry q N 0=0 := by
    simpa only [backCarry,Nat.sub_zero] using hNG
''')
for i in range(6):
 parts.append(f'''  obtain ⟨hL{i},hB{i}⟩ := fringe_carry_equations q N {i} hq (hIndex {i} (by decide))
  have hE{i} := fringe_nongrowing_equation q N {i} hq (hIndex {i} (by decide)) hNG
''')
def scalar_apply(i,name,indent='  ',unused=False):
 qn=('_hQ' if unused else 'hQ')+str(i)
 return f'''{indent}obtain ⟨{qn},hLow{i+1},hBack{i+1}⟩ := scalar_{name}
{indent}  (q {i}) (carry q {i+1}) (backCarry q N {i+1}) (hBit {i+1})
{indent}  (by simpa only [hLow{i},Nat.add_zero] using hL{i})
{indent}  (by simpa only [hBack{i}] using hB{i})
{indent}  (by simpa only [h{i},hLow{i},hBack{i},Nat.add_zero,Nat.zero_add] using hE{i})
'''
parts += [scalar_apply(0,'nine_00'),scalar_apply(1,'zero_01'),'''  have hSplit := scalar_nine_10 (q 2) (carry q 3) (backCarry q N 3) (hBit 3)
    (by simpa only [hLow2] using hL2)
    (by simpa only [hBack2] using hB2)
    (by simpa only [h2,hLow2,hBack2,Nat.add_zero] using hE2)
  rcases hSplit with ⟨hQ2,hLow3,hBack3⟩ | ⟨_hQ2,hLow3,hBack3⟩
  ·
''',scalar_apply(3,'ten_00','    '),scalar_apply(4,'four_00','    '),scalar_apply(5,'zero_00','    '),'''    exact ⟨hNG,hQ0,hQ1,hQ2,hQ3,hQ4,hQ5,hLow1,hLow2,hLow3,hLow4,hLow5,hLow6,
      hBack1,hBack2,hBack3,hBack4,hBack5,hBack6⟩
  ·
''',scalar_apply(3,'ten_10','    ',True),scalar_apply(4,'four_01','    ',True),'''    exact False.elim (scalar_zero_10_impossible (q 5) (carry q 6)
      (backCarry q N 6) (hBit 6)
      (by simpa only [hLow5] using hL5)
      (by simpa only [hBack5] using hB5)
      (by simpa only [h5,hLow5,hBack5,Nat.add_zero,Nat.zero_add] using hE5))

''']
provider=Path('/workspace/scratch/p196-387-ten-nine-eleven-high-native-v115/attempt3-correct-unused-labels/sources/P196/Direct196Nongrowth/TenZeroNineThirdGrowingBound.lean').read_text()
parts.append(provider[provider.index('private theorem canonical_next_map'):provider.index('private theorem one_step_clock')])
parts.append('''private theorem six_prefix_min_width (q : Nat → Nat) (R : Nat)
    (hq : Admissible R q) (hR : 6 ≤ R)
    (hWord : q 0=9 ∧ q 1=0 ∧ q 2=9 ∧ q 3=10 ∧ q 4=4 ∧ q 5=0) : 11 ≤ R := by
  obtain ⟨h0,_h1,h2,h3,h4,h5⟩ := hWord
  by_contra hBad
  have hCases : R=6 ∨ R=7 ∨ R=8 ∨ R=9 ∨ R=10 := by omega
  rcases hCases with h6 | h7 | h8 | h9 | h10
''')
for i,j in [(0,5),(2,4),(2,5),(3,5),(4,5)]:
 parts.append(f'''  · have hs := hq.2.2.2.1 {i} (by omega)
    have hi : R-1-{i}={j} := by omega
    rw [hi] at hs
    omega
''')
parts.append('''
theorem canonical_nine_zero_nine_ten_four_zero_parents
    (n t : Nat) (hn : 0<n) (ht : 1≤t)
    (s r : Nat → Nat) (S R : Nat)
    (hs : Canonical (orbit n (t-1)) s S)
    (hr : Canonical (orbit n t) r R) (hR : 6≤R)
    (hWord : columnSum r R 0=9 ∧ columnSum r R 1=0 ∧
      columnSum r R 2=9 ∧ columnSum r R 3=10 ∧
      columnSum r R 4=4 ∧ columnSum r R 5=0) :
    11≤R ∧ 11≤S ∧ carry (columnSum s S) S=0 ∧ S=R ∧
      nextWidth (columnSum s S) S=R ∧
      (∀ i, i<R → nextColumns (columnSum s S) S i=columnSum r R i) ∧
      columnSum s S 0=4 ∧ columnSum s S 1=10 ∧ columnSum s S 2=4 ∧
      columnSum s S 3=5 ∧ columnSum s S 4=2 ∧ columnSum s S 5=0 ∧
      carry (columnSum s S) 1=0 ∧ carry (columnSum s S) 2=1 ∧
      carry (columnSum s S) 3=0 ∧ carry (columnSum s S) 4=0 ∧
      carry (columnSum s S) 5=0 ∧ carry (columnSum s S) 6=0 ∧
      backCarry (columnSum s S) S 1=1 ∧ backCarry (columnSum s S) S 2=0 ∧
      backCarry (columnSum s S) S 3=0 ∧ backCarry (columnSum s S) S 4=0 ∧
      backCarry (columnSum s S) S 5=0 ∧ backCarry (columnSum s S) S 6=0 := by
  have _positiveSeed : 0<n := hn
  have hrA := NormalizationBridge.canonical_admissible (orbit n t) r R hr
  have hR11 := six_prefix_min_width (columnSum r R) R hrA hR hWord
  have hClock : (t-1)+1=t := by omega
  have hrNext : Canonical (orbit n ((t-1)+1)) r R := by rw [hClock]; exact hr
  obtain ⟨hWidth,hMap⟩ := canonical_next_map n (t-1) s r S R hs hrNext
  have hsA := NormalizationBridge.canonical_admissible (orbit n (t-1)) s S hs
  have hS2 : 2≤S := by
    unfold nextWidth at hWidth
    split at hWidth <;> omega
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hWord
  have hNG := nine_zero_output_nongrowing (columnSum s S) S hsA hS2
    ((hMap 0 (by omega)).trans h0) ((hMap 1 (by omega)).trans h1)
  have hSR : S=R := by simpa only [nextWidth,hNG,if_pos] using hWidth
  have hS11 : 11≤S := by omega
  have hOut : nextColumns (columnSum s S) S 0=9 ∧
      nextColumns (columnSum s S) S 1=0 ∧ nextColumns (columnSum s S) S 2=9 ∧
      nextColumns (columnSum s S) S 3=10 ∧ nextColumns (columnSum s S) S 4=4 ∧
      nextColumns (columnSum s S) S 5=0 :=
    ⟨(hMap 0 (by omega)).trans h0,(hMap 1 (by omega)).trans h1,
      (hMap 2 (by omega)).trans h2,(hMap 3 (by omega)).trans h3,
      (hMap 4 (by omega)).trans h4,(hMap 5 (by omega)).trans h5⟩
  have hProfile := nine_zero_nine_ten_four_zero_profile (columnSum s S) S hsA (by omega) hOut
  exact ⟨hR11,hS11,hNG,hSR,hWidth,hMap,hProfile.2⟩

''')
endpoints=['nine_zero_output_nongrowing','nine_zero_nine_ten_four_zero_profile','canonical_nine_zero_nine_ten_four_zero_parents']
for name in endpoints: parts.append('#print axioms '+name+'\n')
parts.append('end '+module+'\n')
source=''.join(parts)
path=root/'sources/P196/Direct196Nongrowth/NineZeroNineTenFourZeroParents.lean'
path.write_text(source)
audit='import '+module+'\nopen DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization\nopen '+module+'\nset_option autoImplicit false\nset_option Elab.async false\n\n'
args=[['q','N','hq','hN','h0','h1'],['q','N','hq','hN','hWord'],['n','t','hn','ht','s','r','S','R','hs','hr','hR','hWord']]
for name,binders in zip(endpoints,args):
 start=source.index('theorem '+name+' ')
 stop=source.index(' := by',start)
 statement=source[start+len('theorem '+name):stop]
 audit+='example'+statement+' :=\n  '+name+' '+' '.join(binders)+'\n\n'
for name in endpoints:audit+='#print axioms '+module+'.'+name+'\n'
(root/'audit/ImportedAudit.lean').write_text(audit)
def pin(p):
 b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
record={'source':pin(path),'audit':pin(root/'audit/ImportedAudit.lean'),'builder':pin(Path(__file__)),'public_arities':[6,5,12],'status':'SOURCE_ONLY_UNCOMPILED','accepted_dependency_rebuilds':0,'native_calls':0,'novel_scope':'SAME R[9,0,9,10,4,0] forces SAME S[4,10,4,5,2,0], all tails unrestricted','reused_private_wrapper_bodies':['0ac3c40bdd331b2a86d12375f40dc36e986323cf fringe equations','adda35fd0bf8c807a19bd9816bad661dc184857f canonical_next_map']}
(root/'FIRST_SOURCE.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record))
