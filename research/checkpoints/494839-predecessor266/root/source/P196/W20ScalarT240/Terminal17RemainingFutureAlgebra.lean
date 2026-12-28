import P196.W20ScalarT240.Terminal17ThreeFutureAlgebra

/-! The complementary phase17 branches retain the actual phase25 domain [6,8].
No fixed phase25 head or independent inlet is selected. -/
namespace W20ScalarT240.Terminal17RemainingFuture
open ExceptionalPrefix Terminal76Boundary Terminal17ThreeFuture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def RemainingProfile (r : Fin 19) (a b c d e f g h : Fin 2) : Prop :=
  c.val=(if r.val=9 then 0 else 1) ∧ g.val=1 ∧
  row18 7 r a=[1,15,if r.val=2 then 4 else if r.val=6 then 13 else 18] ∧
  row19 7 r a b=[6,7,if r.val=9 then 15 else 10] ∧
  row20 7 r a b c=[12,15,if r.val=9 then 10 else 1] ∧
  row21 7 r a b c d=[9,7] ∧
  row22 7 r a b c d e=[18,14+e.val] ∧
  row23 7 r a b c d e f=[16,14+e.val] ∧
  row24 7 r a b c d e f g=[14,10+2*e.val] ∧
  row25 7 r a b c d e f g h=[6+2*e.val]

private instance (r : Fin 19) (a b c d e f g h : Fin 2) :
    Decidable (RemainingProfile r a b c d e f g h) := by
  unfold RemainingProfile
  infer_instance

private theorem remaining_two : ∀ b c d e f g h : Fin 2,
    headDigit (row25 7 2 0 b c d e f g h) ∈ [6,8] →
    RemainingProfile 2 0 b c d e f g h := by
  decide +kernel

private theorem remaining_six : ∀ b c d e f g h : Fin 2,
    headDigit (row25 7 6 1 b c d e f g h) ∈ [6,8] →
    RemainingProfile 6 1 b c d e f g h := by
  decide +kernel

private theorem remaining_nine : ∀ b c d e f g h : Fin 2,
    headDigit (row25 7 9 0 b c d e f g h) ∈ [6,8] →
    RemainingProfile 9 0 b c d e f g h := by
  decide +kernel

theorem remaining_future : ∀ r : Fin 19, ∀ a b c d e f g h : Fin 2,
    ((r.val=2 ∧ a.val=0) ∨ (r.val=6 ∧ a.val=1) ∨ (r.val=9 ∧ a.val=0)) →
    headDigit (row25 7 r a b c d e f g h) ∈ [6,8] →
    RemainingProfile r a b c d e f g h := by
  intro r a b c d e f g h entry
  rcases entry with ⟨hr,ha⟩ | ⟨hr,ha⟩ | ⟨hr,ha⟩
  · have er : r=(2 : Fin 19) := Fin.ext hr
    have ea : a=(0 : Fin 2) := Fin.ext ha
    subst r
    subst a
    exact remaining_two b c d e f g h
  · have er : r=(6 : Fin 19) := Fin.ext hr
    have ea : a=(1 : Fin 2) := Fin.ext ha
    subst r
    subst a
    exact remaining_six b c d e f g h
  · have er : r=(9 : Fin 19) := Fin.ext hr
    have ea : a=(0 : Fin 2) := Fin.ext ha
    subst r
    subst a
    exact remaining_nine b c d e f g h

theorem remaining_future_head_eight (r : Fin 19) (a b c d e f g h : Fin 2)
    (entry : (r.val=2 ∧ a.val=0) ∨ (r.val=6 ∧ a.val=1) ∨ (r.val=9 ∧ a.val=0))
    (h25 : headDigit (row25 7 r a b c d e f g h)=8) :
    RemainingProfile r a b c d e f g h ∧ e.val=1 := by
  have member : headDigit (row25 7 r a b c d e f g h) ∈ [6,8] := by
    rw [h25]
    decide
  have profile := remaining_future r a b c d e f g h entry member
  have last : row25 7 r a b c d e f g h=[6+2*e.val] := by
    rcases profile with ⟨_c,_g,_p18,_p19,_p20,_p21,_p22,_p23,_p24,p25⟩
    exact p25
  have relation : headDigit (row25 7 r a b c d e f g h)=6+2*e.val :=
    congrArg headDigit last
  exact ⟨profile,by omega⟩

#print axioms RemainingProfile
#print axioms remaining_future
#print axioms remaining_future_head_eight
end W20ScalarT240.Terminal17RemainingFuture
