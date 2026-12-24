import Init

/-! The inward equality case at the actual root-fifteen preclosing edge.
The physical adapter must supply one shared fourth cell and its two
neighboring prefix exits; this arithmetic statement asserts no cap. -/
namespace UniformCapLeftTailDynamics.RootFifteenBackwardArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem predecessor_columns (v w z x beta k t : Nat)
    (hv : v≤18) (hw : w≤18) (hx : x≤18)
    (hbeta : beta≤1) (hk : k≤1)
    (hzcase : z=7 ∨ z=16)
    (hport : k=(v+beta)/10) (ht : t=4 ∨ t=9)
    (hpen : 17=(z+(w+k)/10)%10+
      (w+(z+(x+1)/10)/10)%10)
    (hthird : t=(w+k)%10+
      (v+(w+(z+(x+1)/10)/10)/10)%10) :
    z=7 ∧ w=9 ∧ k=1 ∧
      ((v=14 ∧ t=4) ∨ (v=9 ∧ beta=1 ∧ t=9)) := by
  have ha : (w+k)/10≤1 := by omega
  have hxc : (x+1)/10≤1 := by omega
  have hz7 : z=7 := by
    rcases hzcase with hz7 | hz16
    · exact hz7
    · rw [hz16] at hpen
      have hh : (16+(x+1)/10)/10=1 := by omega
      have hm : (16+(w+k)/10)%10=6+(w+k)/10 := by omega
      rw [hh,hm] at hpen
      have hb : (w+1)%10<10 := Nat.mod_lt _ (by decide)
      omega
  rw [hz7] at hpen hthird
  have hh : (7+(x+1)/10)/10=0 := by omega
  have hm : (7+(w+k)/10)%10=7+(w+k)/10 := by omega
  rw [hh,Nat.add_zero,hm] at hpen
  rw [hh,Nat.add_zero] at hthird
  have hb : w%10<10 := Nat.mod_lt _ (by decide)
  have ha1 : (w+k)/10=1 := by omega
  have hwm : w%10=9 := by omega
  have hw9 : w=9 := by omega
  have hk1 : k=1 := by omega
  rw [hw9,hk1] at hthird
  have h10 : (9+1)%10=0 := by decide
  have h9 : 9/10=0 := by decide
  rw [h10,h9,Nat.add_zero,Nat.zero_add] at hthird
  have hcases : (v=14 ∧ t=4) ∨ (v=9 ∧ beta=1 ∧ t=9) := by
    rcases ht with ht4 | ht9
    · left
      exact ⟨by omega,ht4⟩
    · right
      have hv9 : v=9 := by omega
      exact ⟨hv9,by omega,ht9⟩
  exact ⟨hz7,hw9,hk1,hcases⟩

#print axioms predecessor_columns
end UniformCapLeftTailDynamics.RootFifteenBackwardArithmetic
