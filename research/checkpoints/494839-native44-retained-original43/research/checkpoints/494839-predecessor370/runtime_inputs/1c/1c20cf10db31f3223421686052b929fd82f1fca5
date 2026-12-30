import P196.W20ScalarT240.Terminal61SixFourSevenFifthAlgebra
import P196.W20ScalarT240.Terminal56SixFifteenEightHighFutureAlgebra

namespace W20ScalarT240.Terminal56SixFifteenEightHighClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row64 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 63 (Terminal61SixFourSevenFifth.row63 x a b) c.val).take 5
def row65 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 64 (row64 x a b c) d.val).take 4

private def Gate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (x.val+a.val)/10=1 →
  ((Terminal61SixFourSevenFifth.row63 x a b).getD 4 0+c.val)/10=1 →
  (row65 x a b c d).take 3=[5,13,4] ∧ 1≤(row65 x a b c d).getD 3 0
private noncomputable instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate x a b c d) := by
  unfold Gate
  infer_instance

private theorem eleven_checked : ∀ a b c d : Fin 2, Gate 11 a b c d := by
  decide +kernel
private theorem twelve_checked : ∀ a b c d : Fin 2, Gate 12 a b c d := by
  decide +kernel

/-- Two new16-cell implications extend the accepted61 fifth profile.
Both source values have strictly positive actual65 fourth coefficient. -/
theorem certificate (x : Fin 19) (a b c d : Fin 2)
    (small : x.val=11 ∨ x.val=12)
    (first : (x.val+a.val)/10=1)
    (last : ((Terminal61SixFourSevenFifth.row63 x a b).getD 4 0+c.val)/10=1) :
    (row65 x a b c d).take 3=[5,13,4] ∧ 1≤(row65 x a b c d).getD 3 0 := by
  rcases small with hx | hx
  · have he : x=(11 : Fin 19) := Fin.ext hx
    subst x
    exact eleven_checked a b c d first last
  · have he : x=(12 : Fin 19) := Fin.ext hx
    subst x
    exact twelve_checked a b c d first last

theorem selected_small (t a c v x : Nat)
    (h : Terminal56SixFifteenEightHighFuture.Selection t a c v x) : x=11 ∨ x=12 := by
  simp only [Terminal56SixFifteenEightHighFuture.Selection,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at h
  omega

theorem low_values (t a b c B C : Nat)
    (h : Terminal56SixFifteenEightSeventh.LateProfile t a b c B C)
    (zero : B=0) :
    t∈[9,10,11,12,13,14] ∧ (t=14 → a=0 ∧ b=0 ∧ c=1) := by
  change (t=9 ∧ a=1 ∧ B=0 ∧ C=1) ∨
    ((t=10 ∨ t=11 ∨ t=12 ∨ t=13) ∧ B=0 ∧ C=1) ∨
    (t=14 ∧ a=0 ∧ b=0 ∧ c=1 ∧ B=0 ∧ C=1) ∨
    (t=14 ∧ (a=1 ∨ b=1) ∧ B=1 ∧ C=0) ∨
    ((t=15 ∨ t=16 ∨ t=17) ∧ B=1 ∧ C=0) ∨
    (t=18 ∧ (a=0 ∨ c=0) ∧ B=1 ∧ C=0) at h
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

#print axioms certificate
#print axioms selected_small
#print axioms low_values
end W20ScalarT240.Terminal56SixFifteenEightHighClosed
