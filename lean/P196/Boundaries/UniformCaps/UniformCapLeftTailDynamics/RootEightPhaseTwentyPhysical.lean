import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseEighteenPhysical

/-! SAME physical continuation through phase22's consumed head10.
The original phase21 reverse guard fixes the preceding head/carry pair. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseSixteenPrefix PhaseTwentyPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem phase22_seam_six (x b : Nat) (hx : x≤18) (hb : b≤1)
    (he : x%10+(x+b)/10=6) : x=6 ∨ x=15 := by
  by_cases h : x<10
  · have hm : x%10=x := Nat.mod_eq_of_lt h
    have hq : (x+b)/10≤1 := by omega
    have hx6 : x≤6 := by rw [hm] at he; omega
    have hq0 : (x+b)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hm,hq0] at he
    omega
  · have hm : x%10=x-10 := by omega
    have hq : (x+b)/10=1 := by omega
    rw [hm,hq] at he
    omega

private theorem phase22_head_predecessor (A Z : List Nat)
    (hA : bounded A)
    (hU : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1))
    (hr : exitCarry A.reverse 1=0)
    (hmap : phase22Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1)=10::Z) :
    A≠[] ∧
      ((A.headD 0=3 ∧ exitCarry A.tail.reverse 1=0) ∨
       (A.headD 0=7 ∧ exitCarry A.tail.reverse 1=1)) := by
  cases A with
  | nil =>
    have hh := congrArg (fun L : List Nat => L.headD 0) hmap
    simp [phase22Prefix,N152CarrySeparation.NeutralRunInverse.aligned,
      digits,exitCarry] at hh
  | cons a B =>
    have hB : bounded B := by
      intro x hx
      exact hA x (by simp [hx])
    have hb := exit_bound B.reverse 1 (by decide)
      (by simpa [bounded] using hB)
    have hq : (a+exitCarry B.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hr
    have ham : a%10=a := Nat.mod_eq_of_lt (by omega)
    have hamb : (a+exitCarry B.reverse 1)%10=a+exitCarry B.reverse 1 :=
      Nat.mod_eq_of_lt (by omega)
    let u := a%10+(a+exitCarry B.reverse 1)%10
    let R := N152CarrySeparation.NeutralRunInverse.aligned B (a/10) 1
    have hUform :
        N152CarrySeparation.NeutralRunInverse.aligned (a::B) 0 1=u::R := by
      simpa only [Nat.add_zero] using aligned_cons a B 0 1
    have hu : u≤18 := hU u (by rw [hUform]; simp)
    have hR : bounded R := by
      intro x hx
      exact hU x (by rw [hUform]; simp [hx])
    have hd := exit_bound R.reverse 1 (by decide)
      (by simpa [bounded] using hR)
    have hh := congrArg (fun L : List Nat => L.headD 0) hmap
    have he : u%10+(4+(u+exitCarry R.reverse 1)/10)=10 := by
      simpa only [hUform,phase22Prefix,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry,Nat.add_zero] using hh
    have hs := phase22_seam_six u (exitCarry R.reverse 1) hu hd (by omega)
    have huform : u=a+(a+exitCarry B.reverse 1) := by
      dsimp only [u]
      rw [ham,hamb]
    have hp : (a=3 ∧ exitCarry B.reverse 1=0) ∨
        (a=7 ∧ exitCarry B.reverse 1=1) := by
      rcases hs with h6|h15 <;> omega
    exact ⟨by simp,by simpa only [List.headD_cons,List.tail_cons] using hp⟩

abbrev PhaseTwentyTwentyThreeTrace (Q : Nat → List Nat) (W : List Nat) : Prop :=
  bounded W ∧ Q 20=W ∧ bounded (Q 21) ∧
    phase20Prefix W=Q 21++[16] ∧
    Q 22=N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1 ∧
    exitCarry (Q 21) 0=1 ∧ exitCarry (Q 21).reverse 1=0 ∧
    bounded (Q 22) ∧ phase22Prefix (Q 22)=10::Q 23 ∧ Q 21≠[] ∧
    (((Q 21).headD 0=3 ∧ exitCarry (Q 21).tail.reverse 1=0) ∨
     ((Q 21).headD 0=7 ∧ exitCarry (Q 21).tail.reverse 1=1))

theorem returning_phase20_twenty_three_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (W : List Nat) (hrow20 : Q 20=W) :
    PhaseTwentyTwentyThreeTrace Q W := by
  have h20 := h 20 (by decide)
  change Accept (leftFrame (tableFrame 20) 0 8 16)
    (Q 20++[8,8]) (Q 21++[16,16]) at h20
  rw [hrow20] at h20
  have hW : bounded W := by
    intro x hx
    exact h20.1 x (List.mem_append_left _ hx)
  have hm20 := phase20_eight_prefix W (Q 21) h20
  have h21 := h 21 (by decide)
  change Accept (leftFrame (tableFrame 21) 1 7 14)
    (Q 21++[16,16]) (Q 22++[14,14]) at h21
  have hA : bounded (Q 21) := by
    intro x hx
    exact h21.1 x (List.mem_append_left _ hx)
  obtain ⟨hrow22,hc,hr⟩ := phase21_sixteen_prefix (Q 21) (Q 22) h21
  have h22 := h 22 (by decide)
  change Accept (leftFrame (tableFrame 22) 1 5 10)
    (Q 22++[14,14]) (Q 23++[10,10]) at h22
  have hU : bounded (Q 22) := by
    intro x hx
    exact h22.1 x (List.mem_append_left _ hx)
  have hm22 := phase22_fourteen_prefix (Q 22) (Q 23) h22
  have hUb : bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1) := by
    rw [← hrow22]
    exact hU
  have hm : phase22Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1)=10::Q 23 := by
    simpa only [hrow22] using hm22
  have hpre := phase22_head_predecessor (Q 21) (Q 23) hA hUb hr hm
  exact ⟨hW,hrow20,hA,hm20,hrow22,hc,hr,hU,hm22,hpre.1,hpre.2⟩

theorem returning_phase12_two_twenty_three_trace
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (U : List Nat) (hrow12 : Q 12=U++[2]) :
    let V := phase12Prefix U
    PhaseFourteenEnds Q V ∧
      ∃ B, PhaseSixteenEighteenTrace Q B ∧
        PhaseEighteenTwentyTrace Q
          (N152CarrySeparation.NeutralRunInverse.aligned
            (phase16Prefix
              (N152CarrySeparation.NeutralRunInverse.aligned B 1 1)) 1 1) ∧
        PhaseTwentyTwentyThreeTrace Q
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0) := by
  obtain ⟨hends,B,h16,h18⟩ := returning_phase12_two_twenty_trace Q h U hrow12
  refine ⟨hends,B,h16,h18,?_⟩
  rcases h18 with ⟨_,_,_,_,_,hrow20,_,_,_⟩
  exact returning_phase20_twenty_three_prefix Q h _ hrow20

#print axioms returning_phase20_twenty_three_prefix
#print axioms returning_phase12_two_twenty_three_trace
end UniformCapLeftTailDynamics
