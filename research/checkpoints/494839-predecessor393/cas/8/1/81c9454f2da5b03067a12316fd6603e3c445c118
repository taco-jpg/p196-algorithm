import P196.W20ScalarT240.Terminal17SixZeroFutureAlgebra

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
  · have er : r=(1 : Fin 19) := Fin.ext hr
    have ea : a=(1 : Fin 2) := Fin.ext ha
    subst r
    subst a
    have eq19 := one_as_six b
    have pair' : PairProfile 7 ((6+0)/10)
        (((row19 7 6 0 b).getD 2 0+c.val)/10) := by
      simpa only [eq19] using pair
    have h22' : headDigit (row22 7 6 0 b c d e)=18 := by
      simpa only [row22,row21,row20,eq19] using h22
    have h24' : headDigit (row24 7 6 0 b c d e f g)=14 := by
      simpa only [row24,row23,row22,row21,row20,eq19] using h24
    have h25' : headDigit (row25 7 6 0 b c d e f g h) ∈ [6,8] := by
      simpa only [row25,row24,row23,row22,row21,row20,eq19] using h25
    obtain ⟨c1,d0,g0,_p18,p19,p20,p21,p22,p23,p24,p25⟩ :=
      coalesced_future 6 0 b c d e f g h (Or.inl ⟨rfl,rfl⟩)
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
  · have er : r=(4 : Fin 19) := Fin.ext hr
    have ea : a=(0 : Fin 2) := Fin.ext ha
    subst r
    subst a
    have eq19 := four_as_eight b
    have pair' : PairProfile 7 ((8+1)/10)
        (((row19 7 8 1 b).getD 2 0+c.val)/10) := by
      simpa only [eq19] using pair
    have h22' : headDigit (row22 7 8 1 b c d e)=18 := by
      simpa only [row22,row21,row20,eq19] using h22
    have h24' : headDigit (row24 7 8 1 b c d e f g)=14 := by
      simpa only [row24,row23,row22,row21,row20,eq19] using h24
    have h25' : headDigit (row25 7 8 1 b c d e f g h) ∈ [6,8] := by
      simpa only [row25,row24,row23,row22,row21,row20,eq19] using h25
    obtain ⟨c1,d0,g0,_p18,p19,p20,p21,p22,p23,p24,p25⟩ :=
      coalesced_future 8 1 b c d e f g h (Or.inr ⟨rfl,rfl⟩)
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

#print axioms one_four_future
end W20ScalarT240.Terminal17OneFourFuture
