import P196.W20ScalarT240.Terminal57FiveHighAlgebra

namespace W20ScalarT240.Terminal57FiveFifteenLowClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Projection of the accepted selection, with its model coordinates retained. -/
theorem selected_fifteen_low (w a c v z : Nat)
    (prior : Terminal57FiveHigh.Selection w a c v z)
    (hw : w=15) (ha : a=0) : c=1 ∧ v=8 ∧ z=11 := by
  rw [hw] at prior
  have selected := prior.2
  change Terminal57NineOne.Selection 5 a c v z at selected
  simp only [Terminal57NineOne.Selection,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at selected
  omega

theorem old_row58 :
    Terminal57FiveHigh.row58 15 (0 : Fin 2)=[16,18,11,10] := by
  rfl

theorem old_row59 (b : Fin 2) :
    Terminal57FiveHigh.row59 15 (0 : Fin 2) b=[15,16,11,3] := by
  rcases b with ⟨b,hb⟩
  have cases : b=0 ∨ b=1 := by omega
  rcases cases with rfl | rfl <;> decide +kernel +revert

def shifted59 (u b : Nat) : List Nat :=
  (step 58 [16,18,11,10,u] b).take 5

theorem shifted59_fifth (u b : Nat) :
    (shifted59 u b).getD 4 0=(u+1)%10+(10+(u+b)/10)%10 := by
  rfl

theorem shifted59_upper (u : Fin 19) (b : Fin 2) :
    (shifted59 u.val b.val).getD 4 0≤10 := by
  rw [shifted59_fifth]
  have ub := u.isLt
  have bb := b.isLt
  have quotient : (u.val+b.val)/10≤1 := by omega
  have residue : (10+(u.val+b.val)/10)%10=(u.val+b.val)/10 := by omega
  rw [residue]
  have low := Nat.mod_lt (u.val+1) (by decide : 0<10)
  omega

def late60 (v : Fin 11) (c : Fin 2) : List Nat :=
  (step 59 [15,16,11,3,v.val] c.val).take 5
def late61 (v : Fin 11) (c d : Fin 2) : List Nat :=
  (step 60 (late60 v c) d.val).take 4

/-- Six closed leaf transports after the same-row source quotient. -/
theorem late_fourth_cases (v : Fin 11) (c d : Fin 2)
    (source : (v.val+c.val)/10=1) :
    (late61 v c d).getD 3 0∈[8,9,17,18] := by
  rcases v with ⟨v,hv⟩
  rcases c with ⟨c,hc⟩
  rcases d with ⟨d,hd⟩
  change (v+c)/10=1 at source
  have cases : (v=9 ∧ c=1) ∨ (v=10 ∧ c=0) ∨ (v=10 ∧ c=1) := by omega
  have dcases : d=0 ∨ d=1 := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases dcases with rfl | rfl <;> decide +kernel +revert

theorem disjoint_fourth (x : Nat)
    (bad : x∈[8,9,17,18]) (good : x∈[10,11,14,15]) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bad good
  omega

#print axioms selected_fifteen_low
#print axioms old_row58
#print axioms old_row59
#print axioms shifted59_fifth
#print axioms shifted59_upper
#print axioms late_fourth_cases
#print axioms disjoint_fourth
end W20ScalarT240.Terminal57FiveFifteenLowClosed
