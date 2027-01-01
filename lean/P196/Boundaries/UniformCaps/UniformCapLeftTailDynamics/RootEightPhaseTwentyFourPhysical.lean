import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseNineteenHeadPhysical

/-! Full SAME-word continuation through the actual phase26 high-pad wrap. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseSixteenPrefix PhaseTwentyFourPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem zero_aligned_reverse_one_head (A : List Nat)
    (hA : bounded A)
    (hW : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 0))
    (hrA : exitCarry A.reverse 0=0)
    (hrW : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 0).reverse 0=1) :
    A≠[] ∧ 4≤A.headD 0 ∧ A.headD 0≤9 ∧
      (A.headD 0=4 →
        exitCarry A.tail.reverse 0=1 ∧
        exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 0).tail.reverse 0=1) := by
  cases A with
  | nil =>
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry] at hrW
  | cons a B =>
    have hB : bounded B := by
      intro x hx
      exact hA x (by simp [hx])
    have hc := exit_bound B.reverse 0 (by decide)
      (by simpa [bounded] using hB)
    have hqA : (a+exitCarry B.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hrA
    have ham : a%10=a := Nat.mod_eq_of_lt (by omega)
    have hamb : (a+exitCarry B.reverse 0)%10=a+exitCarry B.reverse 0 :=
      Nat.mod_eq_of_lt (by omega)
    let u := a%10+(a+exitCarry B.reverse 0)%10
    let R := N152CarrySeparation.NeutralRunInverse.aligned B (a/10) 0
    have hWform :
        N152CarrySeparation.NeutralRunInverse.aligned (a::B) 0 0=u::R := by
      simpa only [Nat.add_zero] using aligned_cons a B 0 0
    have hR : bounded R := by
      intro x hx
      exact hW x (by rw [hWform]; simp [hx])
    have hd := exit_bound R.reverse 0 (by decide)
      (by simpa [bounded] using hR)
    have hqW : (u+exitCarry R.reverse 0)/10=1 := by
      simpa only [hWform,List.reverse_cons,exit_append,exitCarry] using hrW
    have hu : u=a+(a+exitCarry B.reverse 0) := by
      dsimp only [u]
      rw [ham,hamb]
    have hlow : 4≤a := by omega
    have hhigh : a≤9 := by omega
    have hboundary : a=4 →
        exitCarry B.reverse 0=1 ∧ exitCarry R.reverse 0=1 := by
      intro ha
      omega
    refine ⟨by simp,by simpa only [List.headD_cons] using hlow,
      by simpa only [List.headD_cons] using hhigh,?_⟩
    simpa only [List.headD_cons,List.tail_cons,hWform] using hboundary

abbrev PhaseTwentyThreeTwentySevenTrace
    (Q : Nat → List Nat) (A : List Nat) : Prop :=
  bounded A ∧ Q 23=A ∧ exitCarry A 1=1 ∧ exitCarry A.reverse 1=0 ∧ A≠[] ∧
    Q 24=N152CarrySeparation.NeutralRunInverse.aligned A 1 1 ∧
    bounded (Q 24) ∧ phase24Prefix (Q 24)=Q 25++[4] ∧
    bounded (Q 25) ∧ exitCarry (Q 25) 0=0 ∧ exitCarry (Q 25).reverse 0=0 ∧
    Q 26=N152CarrySeparation.NeutralRunInverse.aligned (Q 25) 0 0 ∧
    bounded (Q 26) ∧ exitCarry (Q 26).reverse 0=1 ∧
    phase26Prefix (Q 26)=Q 27++[16] ∧
    Q 25≠[] ∧ 4≤(Q 25).headD 0 ∧ (Q 25).headD 0≤9 ∧
    ((Q 25).headD 0=4 →
      exitCarry (Q 25).tail.reverse 0=1 ∧ exitCarry (Q 26).tail.reverse 0=1)

theorem returning_phase23_twenty_seven_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (A : List Nat) (hrow23 : Q 23=A) :
    PhaseTwentyThreeTwentySevenTrace Q A := by
  have h23 := h 23 (by decide)
  change Accept (leftFrame (tableFrame 23) 1 1 2)
    (Q 23++[10,10]) (Q 24++[2,2]) at h23
  rw [hrow23] at h23
  have hA : bounded A := by
    intro x hx
    exact h23.1 x (List.mem_append_left _ hx)
  obtain ⟨h24,hc,hr⟩ := phase23_ten_prefix A (Q 24) h23
  have hAne : A≠[] := by
    intro hz
    simp [hz,exitCarry] at hr
  have h24edge := h 24 (by decide)
  change Accept (leftFrame (tableFrame 24) 0 2 4)
    (Q 24++[2,2]) (Q 25++[4,4]) at h24edge
  have hW : bounded (Q 24) := by
    intro x hx
    exact h24edge.1 x (List.mem_append_left _ hx)
  have hm24 := phase24_two_prefix (Q 24) (Q 25) h24edge
  have h25 := h 25 (by decide)
  change Accept (leftFrame (tableFrame 25) 0 4 8)
    (Q 25++[4,4]) (Q 26++[8,8]) at h25
  have hV : bounded (Q 25) := by
    intro x hx
    exact h25.1 x (List.mem_append_left _ hx)
  obtain ⟨h26,hcV,hrV⟩ := phase25_four_prefix (Q 25) (Q 26) h25
  have h26edge := h 26 (by decide)
  change Accept (leftFrame (tableFrame 26) 0 8 16)
    (Q 26++[8,8]) (Q 27++[16,16]) at h26edge
  have hD : bounded (Q 26) := by
    intro x hx
    exact h26edge.1 x (List.mem_append_left _ hx)
  obtain ⟨hm26,hrD⟩ := phase26_eight_prefix (Q 26) (Q 27) h26edge
  have hDb : bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 25) 0 0) := by
    rw [← h26]
    exact hD
  have hDr : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 25) 0 0).reverse 0=1 := by
    simpa only [h26] using hrD
  have hhead := zero_aligned_reverse_one_head (Q 25) hV hDb hrV hDr
  have hheadQ :
      Q 25≠[] ∧ 4≤(Q 25).headD 0 ∧ (Q 25).headD 0≤9 ∧
      ((Q 25).headD 0=4 →
        exitCarry (Q 25).tail.reverse 0=1 ∧ exitCarry (Q 26).tail.reverse 0=1) := by
    simpa only [← h26] using hhead
  exact ⟨hA,hrow23,hc,hr,hAne,h24,hW,hm24,hV,hcV,hrV,h26,hD,hrD,hm26,hheadQ⟩

theorem returning_phase12_two_twenty_seven_trace
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (U : List Nat) (hrow12 : Q 12=U++[2]) :
    let V := phase12Prefix U
    PhaseFourteenEnds Q V ∧
      ∃ B, PhaseSixteenEighteenTrace Q B ∧
        PhaseNineteenHeadTrace Q
          (N152CarrySeparation.NeutralRunInverse.aligned
            (phase16Prefix
              (N152CarrySeparation.NeutralRunInverse.aligned B 1 1)) 1 1) ∧
        PhaseTwentyThreeTwentySevenTrace Q (Q 23) := by
  obtain ⟨hends,B,h16,h19⟩ := returning_phase12_two_twenty_three_head_trace Q h U hrow12
  exact ⟨hends,B,h16,h19,returning_phase23_twenty_seven_prefix Q h (Q 23) rfl⟩

#print axioms returning_phase23_twenty_seven_prefix
#print axioms returning_phase12_two_twenty_seven_trace
end UniformCapLeftTailDynamics
