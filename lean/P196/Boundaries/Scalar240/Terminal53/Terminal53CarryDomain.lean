import P196.Boundaries.Scalar240.Terminal53.Terminal53BranchOne
import P196.Boundaries.Scalar240.Terminal53.Terminal53CarrySixteen
import P196.Boundaries.Scalar240.OuterColumns.OuterThird53Ports
import P196.Boundaries.Scalar240.OuterColumns.OuterJoint53To61

/-!
Excluded composition of both full-word carry obstructions with the SAME
actual depth3 forward-port history. Original capsB is the only cap premise.
Dependency gates and this source's canonical verification remain pending.
-/
namespace W20ScalarT240.Terminal53CarryDomain
open JointChargeSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def pairDomain : List (Nat × Nat) :=
  [(10,2),(10,4),(10,5),(10,6),(10,7),
   (14,10),(14,11),(14,12),(14,14),(14,15)]

private theorem original_index (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    ∃ k : Fin 3, b+53 = 53+80*k.val := by
  rcases hb with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

/-- Both forward ports are read from the SAME actual history. -/
private theorem actual_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    ((rows.getD (b+53) []).getD 2 0 = 1 ->
      highCarry (b+53) (rows.getD (b+53) []) 3 = 0) ∧
    ((rows.getD (b+53) []).getD 2 0 = 16 ->
      highCarry (b+53) (rows.getD (b+53) []) 3 = 1) := by
  have hw4 := caps_width_four width rows hc
  obtain ⟨k,hrow⟩ := original_index b hb
  have hh := OuterThird53Ports.caps_high_port_history
    width rows (by omega) hc k
  rw [← hrow] at hh
  constructor
  · intro h1
    apply OuterThird53Ports.low_port_of_history _ _ _ _ hh
    exact Or.inl (by rw [h1])
  · intro h16
    apply OuterThird53Ports.high_port_of_history _ _ _ _ hh
    exact Or.inr (by rw [h16])

/-- Whole-word exclusion using the target's actual zero-port law. -/
theorem caps_phase53_third_ne_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+53) []).getD 2 0 ≠ 1 := by
  exact Terminal53BranchOne.caps_phase53_third_ne_one_of_zero_inlet
    width rows hc b hb (actual_ports width rows hc b hb).1

/-- Complementary whole-word exclusion using the target's one-port law. -/
theorem caps_phase53_third_ne_sixteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+53) []).getD 2 0 ≠ 16 := by
  exact Terminal53CarrySixteen.caps_phase53_third_ne_sixteen_of_one_inlet
    width rows hc b hb (actual_ports width rows hc b hb).2

/-- Keep the finite joint-domain elimination separate from the actual row
expressions. Each case uses an existing literal domain entry. -/
private theorem pair_mem_of_joint (s t : Nat)
    (hp : OuterJoint53To61.JointPair s t)
    (hlo : 1 ≤ t) (hhi : t ≤ 16) (hne1 : t ≠ 1) (hne16 : t ≠ 16) :
    (s,t) ∈ pairDomain := by
  rcases hp with ⟨rfl,ht⟩ | ⟨rfl,ht⟩
  · simp only [OuterJoint53To61.third10, List.mem_cons,
      List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · exact (hne1 rfl).elim
    · decide
    · decide
    · decide
    · decide
    · decide
  · simp only [OuterJoint53To61.third14, List.mem_cons,
      List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact (hne16 rfl).elim
    · omega

/-- Direct composition of the existing joint domain, bounds and exclusions. -/
theorem caps_phase53_pair_domain
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    ((rows.getD (b+53) []).getD 1 0,
      (rows.getD (b+53) []).getD 2 0) ∈ pairDomain := by
  have hw4 := caps_width_four width rows hc
  obtain ⟨k,hrow⟩ := original_index b hb
  have hpair := OuterJoint53To61.caps_pair_domain width rows (by omega) hc k
  rw [← hrow] at hpair
  have hbounds := Terminal53PredecessorFive.caps_phase53_third_bounds
    width rows hc b hb
  have hne1 := caps_phase53_third_ne_one width rows hc b hb
  have hne16 := caps_phase53_third_ne_sixteen width rows hc b hb
  exact pair_mem_of_joint _ _ hpair hbounds.1 hbounds.2 hne1 hne16

#print axioms caps_phase53_third_ne_one
#print axioms caps_phase53_third_ne_sixteen
#print axioms caps_phase53_pair_domain
end W20ScalarT240.Terminal53CarryDomain
