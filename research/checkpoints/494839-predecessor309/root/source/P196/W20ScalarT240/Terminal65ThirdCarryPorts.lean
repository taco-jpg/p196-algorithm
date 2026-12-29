import P196.W20ScalarT240.Terminal65ThirdActual
namespace W20ScalarT240.Terminal65ThirdCarryPorts
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false

def Selection (y z a : Nat) : Prop :=
  (y,z,a)∈[(13,1,1),(13,2,1),(13,4,0),(13,6,0),(13,7,0),(13,8,1),(13,9,0),
    (15,9,1),(15,14,0),(17,11,1),(17,12,1),(17,16,0),(17,17,0),(17,18,1)]
private instance (y z a : Nat) : Decidable (Selection y z a) := by
  unfold Selection
  infer_instance

theorem from_selection (y z a b c v : Nat) (h : Terminal65Third.Selection y z a b c v) :
    Selection y z a := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rcases h with ⟨rfl,rfl,rfl,_⟩
  all_goals decide

theorem caps_phase65_third_carry_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    Selection ((rows.getD (base+65) []).getD 1 0) ((rows.getD (base+65) []).getD 2 0)
      (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 3) := by
  obtain ⟨y,z,a,b,c,d,p⟩ := Terminal65Third.caps_phase65_third_profile width rows hc base hb
  have result := from_selection y.val z.val a.val b.val c.val _ p.selection
  simpa only [p.second65_eq,p.third65_eq,p.carry65_eq] using result

#print axioms from_selection
#print axioms caps_phase65_third_carry_ports
end W20ScalarT240.Terminal65ThirdCarryPorts
