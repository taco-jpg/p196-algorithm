import P196.W20ScalarT240.Terminal55SevenFifthAlgebra
import P196.W20ScalarT240.Terminal57FiveHighAlgebra
import P196.W20ScalarT240.Terminal57FiveHighFifthAlgebra

namespace W20ScalarT240.Terminal57FiveTenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Direct projection of the accepted five-high selection. -/
theorem selected_ten_cuts (a c v z : Nat)
    (prior : Terminal57FiveHigh.Selection 10 a c v z) :
    a=1 ∧ c=1 := by
  have selected := prior.2
  change Terminal57NineOne.Selection 0 a c v z at selected
  simp only [Terminal57NineOne.Selection,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at selected
  omega

def incoming57 (u : Fin 19) (d : Fin 2) : List Nat :=
  (step 56 [14,12,15,9,0,u.val] d.val).take 5

theorem incoming_fifth_upper (u : Fin 19) (d : Fin 2) :
    (incoming57 u d).getD 4 0≤10 := by
  change u.val%10+(0+(u.val+d.val)/10)%10≤10
  have ub := u.isLt
  have db := d.isLt
  have quotient : (u.val+d.val)/10<10 := by omega
  simp only [Nat.zero_add]
  rw [Nat.mod_eq_of_lt quotient]
  have residue := Nat.mod_lt u.val (by decide : 0<10)
  omega

theorem ten_source_cases (x a : Nat) (upper : x≤10) (bit : a≤1)
    (source : (x+a)/10=1) :
    (x=9 ∧ a=1) ∨ (x=10 ∧ a=0) ∨ (x=10 ∧ a=1) := by
  omega

/-- Six new closed row checks after the source quotient, using the accepted
row58/59 definitions without invoking their previous finite classifiers. -/
theorem fifth59_small (x : Fin 19) (a b : Fin 2)
    (upper : x.val≤10) (source : (x.val+a.val)/10=1) :
    (Terminal57FiveHighFifth.row59 10 x a b).getD 4 0≤3 := by
  rcases x with ⟨x,hx⟩
  rcases a with ⟨a,ha⟩
  rcases b with ⟨b,hb⟩
  change x≤10 at upper
  change (x+a)/10=1 at source
  have cases := ten_source_cases x a upper (Nat.le_of_lt_succ ha) source
  have bcases : b=0 ∨ b=1 := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases bcases with rfl | rfl <;> decide +kernel +revert

#print axioms selected_ten_cuts
#print axioms incoming_fifth_upper
#print axioms ten_source_cases
#print axioms fifth59_small
end W20ScalarT240.Terminal57FiveTenClosed
