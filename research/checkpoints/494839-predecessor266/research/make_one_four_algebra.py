from pathlib import Path
import hashlib,json
ROOT=Path('root_pending/checkpoint266')
S=ROOT/'source/P196/W20ScalarT240'
S.mkdir(parents=True,exist_ok=True)
header='''import P196.W20ScalarT240.Terminal17SixZeroFutureAlgebra

namespace W20ScalarT240.Terminal17OneFourFuture
open ExceptionalPrefix Terminal76Boundary Terminal17PairProfile Terminal17ThreeFuture
open Terminal17SixZeroFuture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def OneFourProfile (r : Fin 19) (a b c d e f g h : Fin 2) : Prop :=
  c.val=1 ∧ d.val=0 ∧ g.val=0 ∧
  row18 7 r a=[1,15,if r.val=1 then 3 else 8] ∧
  row19 7 r a b=[6,7,if r.val=1 then 9 else 14] ∧
  row20 7 r a b c=[12,15,9] ∧
  row21 7 r a b c d=[9,5] ∧
  row22 7 r a b c d e=[18,10+e.val] ∧
  row23 7 r a b c d e f=[16,10+e.val] ∧
  row24 7 r a b c d e f g=[14,1+2*e.val] ∧
  row25 7 r a b c d e f g h=[6+2*e.val]

private theorem one_as_six : ∀ b : Fin 2,
    row19 7 1 1 b=row19 7 6 0 b := by decide +kernel

private theorem four_as_eight : ∀ b : Fin 2,
    row19 7 4 0 b=row19 7 8 1 b := by decide +kernel

theorem one_four_future : ∀ r : Fin 19, ∀ a b c d e f g h : Fin 2,
    ((r.val=1 ∧ a.val=1) ∨ (r.val=4 ∧ a.val=0)) →
    PairProfile 7 ((r.val+a.val)/10)
      (((row19 7 r a b).getD 2 0+c.val)/10) →
    headDigit (row22 7 r a b c d e)=18 →
    headDigit (row24 7 r a b c d e f g)=14 →
    headDigit (row25 7 r a b c d e f g h) ∈ [6,8] →
    OneFourProfile r a b c d e f g h := by
  intro r a b c d e f g h entry pair h22 h24 h25
  rcases entry with ⟨hr,ha⟩ | ⟨hr,ha⟩
'''
parts=[header]
for r,a,R,A,lemma,arm in [(1,1,6,0,'one_as_six','inl'),(4,0,8,1,'four_as_eight','inr')]:
 parts.append(f'''  · have er : r=({r} : Fin 19) := Fin.ext hr
    have ea : a=({a} : Fin 2) := Fin.ext ha
    subst r
    subst a
    have eq19 := {lemma} b
    have pair' : PairProfile 7 (({R}+{A})/10)
        (((row19 7 {R} {A} b).getD 2 0+c.val)/10) := by
      simpa only [eq19] using pair
    have h22' : headDigit (row22 7 {R} {A} b c d e)=18 := by
      simpa only [row22,row21,row20,eq19] using h22
    have h24' : headDigit (row24 7 {R} {A} b c d e f g)=14 := by
      simpa only [row24,row23,row22,row21,row20,eq19] using h24
    have h25' : headDigit (row25 7 {R} {A} b c d e f g h) ∈ [6,8] := by
      simpa only [row25,row24,row23,row22,row21,row20,eq19] using h25
    obtain ⟨c1,d0,g0,_p18,p19,p20,p21,p22,p23,p24,p25⟩ :=
      coalesced_future {R} {A} b c d e f g h (Or.{arm} ⟨rfl,rfl⟩)
        pair' h22' h24' h25'
    unfold OneFourProfile
    refine ⟨c1,d0,g0,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rfl
    · simpa only [eq19,↓reduceIte] using p19
    · simpa only [row20,eq19] using p20
    · simpa only [row21,row20,eq19] using p21
    · simpa only [row22,row21,row20,eq19] using p22
    · simpa only [row23,row22,row21,row20,eq19] using p23
    · simpa only [row24,row23,row22,row21,row20,eq19] using p24
    · simpa only [row25,row24,row23,row22,row21,row20,eq19] using p25
''')
parts.append('\n#print axioms one_four_future\nend W20ScalarT240.Terminal17OneFourFuture\n')
p=S/'Terminal17OneFourFutureAlgebra.lean'
assert not p.exists()
p.write_text(''.join(parts))
b=p.read_bytes()
print(json.dumps({'name':p.name,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}))

