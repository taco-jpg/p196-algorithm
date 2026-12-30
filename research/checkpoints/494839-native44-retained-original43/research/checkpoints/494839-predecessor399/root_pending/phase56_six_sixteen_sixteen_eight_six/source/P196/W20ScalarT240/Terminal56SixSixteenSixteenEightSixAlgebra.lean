import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightNineAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenEightSix
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem source54_high_eighth (t m B A : Nat)
    (source : Terminal56SixSixteenSixteenEightBackward.Source54 t m B A) :
    (m+A)%10≤1 := by
  unfold Terminal56SixSixteenSixteenEightBackward.Source54 at source
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at source
  rcases source with h | h | h | h | h <;>
    rcases h with ⟨rfl,rfl,rfl,rfl⟩ <;> decide

theorem ninth55_choice (x a : Nat) (hx : x≤10) (ha : a≤1)
    (link : 1=(x+a)/10) : (x=9 ∧ a=1) ∨ x=10 := by omega

def row55 (j : Fin 2) : List Nat := [7,6,3,5,8,8,8,5,9+j.val]
def row56 (j a : Fin 2) : List Nat := (step 55 (row55 j) a.val).take 9
def row57 (j a b : Fin 2) : List Nat := (step 56 (row56 j a) b.val).take 8
def row58 (j a b c : Fin 2) : List Nat :=
  (step 57 (row57 j a b) c.val).take 8
def row59 (j a b c d : Fin 2) : List Nat :=
  (step 58 (row58 j a b c) d.val).take 8
def row60 (j a b c d e : Fin 2) : List Nat :=
  (step 59 (row59 j a b c d) e.val).take 8
def row61 (j a b c d e f : Fin 2) : List Nat :=
  (step 60 (row60 j a b c d e) f.val).take 7

theorem row56_tail : ∀ j a : Fin 2,
    (j.val=0 → a.val=1) →
    row56 j a=[14,12,6,10,16,16,16,11,if j.val=0 then 9 else a.val] := by
  decide +kernel

theorem row60_tail : ∀ j a b c d e : Fin 2,
    (j.val=0 → a.val=1) →
    row60 j a b c d e=[11,14,10,7,15,9,9,
      if j.val=0 then 6+4*b.val+2*c.val+e.val
      else 10+4*a.val+2*c.val+e.val] := by
  decide +kernel

theorem later_seventh_bound : ∀ j a b c d e f : Fin 2,
    (j.val=0 → a.val=1) →
    1=((row60 j a b c d e).getD 7 0+f.val)/10 →
    (row61 j a b c d e f).getD 6 0≤8 := by
  decide +kernel

#print axioms source54_high_eighth
#print axioms ninth55_choice
#print axioms row56_tail
#print axioms row60_tail
#print axioms later_seventh_bound
end W20ScalarT240.Terminal56SixSixteenSixteenEightSix
