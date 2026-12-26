import P196.W20ScalarT240.Terminal53B13FifthChain
import P196.W20ScalarT240.Terminal48Back
import P196.W20ScalarT240.Terminal48B14Back
import P196.W20ScalarT240.Terminal48C5Back
import P196.W20ScalarT240.Terminal48C14Back
import P196.W20ScalarT240.Terminal48D5Back
import P196.W20ScalarT240.Terminal48D14Back

/-!
Combine original B13 fifth history with the same-row sixth profiles.
Every tuple entry denotes a specific actual row/coefficient/carry. This
necessary-condition composition gives no census or realization.
SOURCE ONLY: all pending dependency gates remain required.
-/
namespace W20ScalarT240.Terminal53B13Profile
open JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Correlated predecessor alternatives on the SAME original rows. -/
def SixthProfile (rows : List (List Nat)) (b : Nat) : Prop :=
  let Q (s : Nat) := rows.getD (b+s) []
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  ((Q 48).take 5=[7,12,5,1,14] ∧
    (((Q 49).getD 4 0=5 ∧ (Q 47).getD 5 0=10 ∧ c 47 6=0 ∧
      (Q 48).getD 5 0=0 ∧ c 48 5=0) ∨
    ((Q 49).getD 4 0=5 ∧ (Q 47).getD 5 0=9 ∧ c 47 6=1 ∧
      (Q 48).getD 5 0=9 ∧ c 48 5=1 ∧ c 48 6=1) ∨
    ((Q 49).getD 4 0=7 ∧ (Q 47).getD 5 0=11 ∧ c 47 6=0 ∧
      (Q 48).getD 5 0=2 ∧ c 48 5=0))) ∨
  ((Q 48).take 5=[7,3,14,10,5] ∧
    (((Q 49).getD 4 0=5 ∧ (Q 47).getD 5 0=10 ∧ c 47 6=0 ∧
      (Q 48).getD 5 0=0 ∧ c 48 5=0) ∨
    ((Q 49).getD 4 0=7 ∧ (Q 47).getD 5 0=11 ∧ c 47 6=0 ∧
      (Q 48).getD 5 0=2 ∧ c 48 5=0))) ∨
  ((Q 48).take 5=[7,12,5,10,5] ∧
    ((Q 49).getD 4 0=7 ∧ (Q 47).getD 5 0=5 ∧ c 47 6=0 ∧
      (Q 48).getD 5 0=11 ∧ c 48 5=1)) ∨
  ((Q 48).take 5=[7,12,5,10,14] ∧
    (((Q 49).getD 4 0=5 ∧ (Q 47).getD 5 0=9 ∧ c 47 6=1 ∧
      (Q 48).getD 5 0=0 ∧ c 48 5=0) ∨
    ((Q 49).getD 4 0=5 ∧ (Q 47).getD 5 0=14 ∧ c 47 6=0 ∧
      (Q 48).getD 5 0=9 ∧ c 48 5=1 ∧ c 48 6=1) ∨
    ((Q 49).getD 4 0=7 ∧ (Q 47).getD 5 0=10 ∧ c 47 6=1 ∧
      (Q 48).getD 5 0=2 ∧ c 48 5=0) ∨
    ((Q 49).getD 4 0=7 ∧ (Q 47).getD 5 0=15 ∧ c 47 6=0 ∧
      (Q 48).getD 5 0=11 ∧ c 48 5=1)))

/-- Combine exact fifth history with all remaining actual predecessor profiles. -/
theorem caps_phase52_b13_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h52 : (rows.getD (b+52) []).take 5∈
      [[13,17,2,13,8],[13,17,2,13,17],[13,17,2,13,18]]) :
    (rows.getD (b+49) []).take 4=[10,8,6,6] ∧
      Terminal53B13FifthChain.FifthChain rows b ∧ SixthProfile rows b := by
  obtain ⟨h49,hr,_⟩ :=
    Terminal53B13Reduced.caps_phase52_b13_reduced width rows hc b hb h52
  have hchain := Terminal53B13FifthChain.caps_phase52_b13_exact_fifths
    width rows hc b hb h52
  refine ⟨h49,hchain,?_⟩
  have h48 := Terminal48Back.caps_phase48_predecessors_of_six_six
    width rows hc b hb h49
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h48
  unfold SixthProfile
  rcases h48 with hB14 | hC5 | hC14 | hD5 | hD14
  · exact Or.inl ⟨hB14,
      Terminal48B14Back.caps_phase49_b_fourteen_sixth_branches
        width rows hc b hb hB14 hr⟩
  · exact Or.inr (Or.inl ⟨hC5,
      Terminal48C5Back.caps_phase49_c_five_sixth_branches
        width rows hc b hb hC5 hr⟩)
  · exact False.elim
      ((Terminal48C14Back.caps_phase48_c_fourteen_excluded
        width rows hc b hb hr) hC14)
  · exact Or.inr (Or.inr (Or.inl ⟨hD5,
      Terminal48D5Back.caps_phase49_d_five_sixth_forced
        width rows hc b hb hD5 hr⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hD14,
      Terminal48D14Back.caps_phase49_d_fourteen_sixth_branches
        width rows hc b hb hD14 hr⟩))

/-- The original phase53 third6/fourth>=12 condition stays explicit. -/
theorem caps_phase53_six_lower_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h6 : (rows.getD (b+53) []).getD 2 0=6)
    (h12 : 12≤(rows.getD (b+53) []).getD 3 0) :
    (rows.getD (b+49) []).take 4=[10,8,6,6] ∧
      Terminal53B13FifthChain.FifthChain rows b ∧ SixthProfile rows b := by
  exact caps_phase52_b13_profile width rows hc b hb
    (Terminal53C13Boundary.caps_phase53_six_lower_B_predecessors
      width rows hc b hb h6 h12)

#print axioms caps_phase52_b13_profile
#print axioms caps_phase53_six_lower_profile
end W20ScalarT240.Terminal53B13Profile
