import P196.W20ScalarT240.Terminal17ThreeFutureAlgebra

/-! The corrected phase17 branches (third6,inlet0) and (third8,inlet1)
coalesce at actual phase20. The finite statement retains the full accepted
phase25 head domain [6,8]; its actual moving-dual attachment selects8. -/
namespace W20ScalarT240.Terminal17SixZeroFuture
open ExceptionalPrefix Terminal76Boundary Terminal17PairProfile Terminal17ThreeFuture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def CoalescedProfile (r : Fin 19) (a b c d e f g h : Fin 2) : Prop :=
  c.val=1 ∧ d.val=0 ∧ g.val=0 ∧
  row18 7 r a=[1,15,if r.val=6 then 12 else 17] ∧
  row19 7 r a b=[6,7,if r.val=6 then 9 else 14] ∧
  row20 7 r a b c=[12,15,9] ∧
  row21 7 r a b c d=[9,5] ∧
  row22 7 r a b c d e=[18,10+e.val] ∧
  row23 7 r a b c d e f=[16,10+e.val] ∧
  row24 7 r a b c d e f g=[14,1+2*e.val] ∧
  row25 7 r a b c d e f g h=[6+2*e.val]

private instance (k a c : Nat) : Decidable (PairProfile k a c) := by
  unfold PairProfile
  infer_instance

private instance (r : Fin 19) (a b c d e f g h : Fin 2) :
    Decidable (CoalescedProfile r a b c d e f g h) := by
  unfold CoalescedProfile
  infer_instance

private theorem coalesced_six : ∀ b c d e f g h : Fin 2,
    PairProfile 7 ((6+0)/10)
      (((row19 7 6 0 b).getD 2 0+c.val)/10) →
    headDigit (row22 7 6 0 b c d e)=18 →
    headDigit (row24 7 6 0 b c d e f g)=14 →
    headDigit (row25 7 6 0 b c d e f g h) ∈ [6,8] →
    CoalescedProfile 6 0 b c d e f g h := by
  decide +kernel

private theorem coalesced_eight : ∀ b c d e f g h : Fin 2,
    PairProfile 7 ((8+1)/10)
      (((row19 7 8 1 b).getD 2 0+c.val)/10) →
    headDigit (row22 7 8 1 b c d e)=18 →
    headDigit (row24 7 8 1 b c d e f g)=14 →
    headDigit (row25 7 8 1 b c d e f g h) ∈ [6,8] →
    CoalescedProfile 8 1 b c d e f g h := by
  decide +kernel

theorem coalesced_future : ∀ r : Fin 19, ∀ a b c d e f g h : Fin 2,
    ((r.val=6 ∧ a.val=0) ∨ (r.val=8 ∧ a.val=1)) →
    PairProfile 7 ((r.val+a.val)/10)
      (((row19 7 r a b).getD 2 0+c.val)/10) →
    headDigit (row22 7 r a b c d e)=18 →
    headDigit (row24 7 r a b c d e f g)=14 →
    headDigit (row25 7 r a b c d e f g h) ∈ [6,8] →
    CoalescedProfile r a b c d e f g h := by
  intro r a b c d e f g h entry
  rcases entry with ⟨hr,ha⟩ | ⟨hr,ha⟩
  · have er : r=(6 : Fin 19) := Fin.ext hr
    have ea : a=(0 : Fin 2) := Fin.ext ha
    subst r
    subst a
    exact coalesced_six b c d e f g h
  · have er : r=(8 : Fin 19) := Fin.ext hr
    have ea : a=(1 : Fin 2) := Fin.ext ha
    subst r
    subst a
    exact coalesced_eight b c d e f g h

#print axioms CoalescedProfile
#print axioms coalesced_future
end W20ScalarT240.Terminal17SixZeroFuture
