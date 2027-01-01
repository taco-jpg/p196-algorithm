import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourPhysical
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightBackwardArithmetic
import Lean.PrivateName
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseSixteenPrefix PhaseTwentyEightPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

macro "phase30_digit_preimage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightBackwardArithmetic
    `UniformCapLeftTailDynamics.RootEightBackwardArithmetic.digit_preimage_pair))

private theorem phase30_consumed_six_head_scalar
    (a c d u : Nat) (ha : a≤18) (hc : c≤1) (hd : d≤1)
    (hq : (a+c)/10=1)
    (hu : u=a%10+(a+c)%10)
    (he : (u+1)%10+5+(u+d)/10=6) :
    (a=9 ∧ c=1 ∧ d=1) ∨
      (a=10 ∧ c=0) ∨
      (a=14 ∧ c=1 ∧ d=1) := by
  have hu18 : u≤18 := by
    have h0 := Nat.mod_lt a (by decide : 0<10)
    have h1 := Nat.mod_lt (a+c) (by decide : 0<10)
    omega
  have hpre : (u+d)/10+(u+1)%10=1 := by omega
  have huCases : u=0 ∨ u=9 :=
    phase30_digit_preimage u d 0 hu18 hd (by decide) (Or.inr hpre)
  have ha9 : 9≤a := by omega
  by_cases h9 : a=9
  · have hc1 : c=1 := by omega
    have hu9 : u=9 := by simpa [h9,hc1] using hu
    have hd1 : d=1 := by
      rw [hu9] at he
      change 0+5+(9+d)/10=6 at he
      omega
    exact Or.inl ⟨h9,hc1,hd1⟩
  · have ha10 : 10≤a := by omega
    have hm0 : a%10=a-10 := by omega
    have hm1 : (a+c)%10=a+c-10 := by omega
    have hulin : u+20=2*a+c := by
      rw [hm0,hm1] at hu
      omega
    rcases huCases with h0|h9u
    · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
    · have hd1 : d=1 := by
        rw [h9u] at he
        change 0+5+(9+d)/10=6 at he
        omega
      exact Or.inr (Or.inr ⟨by omega,by omega,hd1⟩)

private theorem phase30_consumed_six_head
    (A D Z : List Nat) (hA : bounded A) (hD : bounded D)
    (hrA : exitCarry A.reverse 1=1)
    (hDform : D=N152CarrySeparation.NeutralRunInverse.aligned A 0 1)
    (hmap : phase30Prefix D=6::Z) :
    A≠[] ∧
      ((A.headD 0=9 ∧ exitCarry A.tail.reverse 1=1 ∧
          exitCarry D.tail.reverse 0=1) ∨
       (A.headD 0=10 ∧ exitCarry A.tail.reverse 1=0) ∨
       (A.headD 0=14 ∧ exitCarry A.tail.reverse 1=1 ∧
          exitCarry D.tail.reverse 0=1)) := by
  cases A with
  | nil =>
    simp [hDform,N152CarrySeparation.NeutralRunInverse.aligned,
      phase30Prefix,digits,exitCarry] at hmap
  | cons a T =>
    have ha : a≤18 := hA a (by simp)
    have hT : bounded T := by
      intro x hx
      exact hA x (List.mem_cons_of_mem a hx)
    let c := exitCarry T.reverse 1
    have hc : c≤1 := exit_bound T.reverse 1 (by decide)
      (by simpa [bounded] using hT)
    have hq : (a+c)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hrA
    let u := a%10+(a+c)%10
    let R := N152CarrySeparation.NeutralRunInverse.aligned T (a/10) 1
    let d := exitCarry R.reverse 0
    have hDword : D=u::R := by
      simpa only [aligned_cons,Nat.add_zero] using hDform
    have hR : bounded R := by
      intro x hx
      apply hD x
      rw [hDword]
      exact List.mem_cons_of_mem u hx
    have hd : d≤1 := exit_bound R.reverse 0 (by decide)
      (by simpa [bounded] using hR)
    have hDr : exitCarry (u::R).reverse 0=(u+d)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,d]
    have hh := congrArg (fun L : List Nat => L.headD 0) hmap
    rw [hDword] at hh
    change (u+1)%10+(5+exitCarry (u::R).reverse 0)=6 at hh
    rw [hDr] at hh
    have he : (u+1)%10+5+(u+d)/10=6 := by omega
    have hp := phase30_consumed_six_head_scalar a c d u ha hc hd hq rfl he
    refine ⟨by simp,?_⟩
    simpa only [List.headD_cons,List.tail_cons,hDword] using hp

abbrev PhaseTwentySevenThirtyOneTrace
    (Q : Nat → List Nat) (P : List Nat) : Prop :=
  bounded P ∧ Q 27=P ∧ exitCarry P 1=1 ∧ exitCarry P.reverse 1=0 ∧
    Q 28=N152CarrySeparation.NeutralRunInverse.aligned P 1 1 ∧
    bounded (Q 28) ∧ phase28Prefix (Q 28)=Q 29++[10] ∧
    bounded (Q 29) ∧
    Q 30=N152CarrySeparation.NeutralRunInverse.aligned (Q 29) 0 1 ∧
    exitCarry (Q 29) 0=1 ∧ exitCarry (Q 29).reverse 1=1 ∧
    bounded (Q 30) ∧ phase30Prefix (Q 30)=6::Q 31 ∧ Q 29≠[] ∧
    (((Q 29).headD 0=9 ∧ exitCarry (Q 29).tail.reverse 1=1 ∧
        exitCarry (Q 30).tail.reverse 0=1) ∨
     ((Q 29).headD 0=10 ∧ exitCarry (Q 29).tail.reverse 1=0) ∨
     ((Q 29).headD 0=14 ∧ exitCarry (Q 29).tail.reverse 1=1 ∧
        exitCarry (Q 30).tail.reverse 0=1))

theorem returning_phase27_thirty_one_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow27 : Q 27=P) :
    PhaseTwentySevenThirtyOneTrace Q P := by
  have h27 := h 27 (by decide)
  change Accept (leftFrame (tableFrame 27) 1 7 14)
    (Q 27++[16,16]) (Q 28++[14,14]) at h27
  rw [hrow27] at h27
  have hP : bounded P := by
    intro x hx
    exact h27.1 x (List.mem_append_left _ hx)
  obtain ⟨h28,hcP,hrP⟩ := phase27_sixteen_prefix P (Q 28) h27
  have h28edge := h 28 (by decide)
  change Accept (leftFrame (tableFrame 28) 1 5 10)
    (Q 28++[14,14]) (Q 29++[10,10]) at h28edge
  have hW : bounded (Q 28) := by
    intro x hx
    exact h28edge.1 x (List.mem_append_left _ hx)
  have hm28 := phase28_fourteen_prefix (Q 28) (Q 29) h28edge
  have h29 := h 29 (by decide)
  change Accept (leftFrame (tableFrame 29) 1 1 2)
    (Q 29++[10,10]) (Q 30++[2,2]) at h29
  have hA : bounded (Q 29) := by
    intro x hx
    exact h29.1 x (List.mem_append_left _ hx)
  obtain ⟨h30,hcA,hrA⟩ := phase29_ten_prefix (Q 29) (Q 30) h29
  have h30edge := h 30 (by decide)
  change Accept (leftFrame (tableFrame 30) 0 2 4)
    (Q 30++[2,2]) (Q 31++[4,4]) at h30edge
  have hD : bounded (Q 30) := by
    intro x hx
    exact h30edge.1 x (List.mem_append_left _ hx)
  have hm30 := phase30_two_prefix (Q 30) (Q 31) h30edge
  have hp := phase30_consumed_six_head (Q 29) (Q 30) (Q 31)
    hA hD hrA h30 hm30
  exact ⟨hP,hrow27,hcP,hrP,h28,hW,hm28,hA,h30,hcA,hrA,hD,hm30,hp⟩

theorem returning_phase12_two_thirty_one_trace
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (U : List Nat) (hrow12 : Q 12=U++[2]) :
    let V := phase12Prefix U
    PhaseFourteenEnds Q V ∧
      ∃ B, PhaseSixteenEighteenTrace Q B ∧
        PhaseNineteenHeadTrace Q
          (N152CarrySeparation.NeutralRunInverse.aligned
            (phase16Prefix
              (N152CarrySeparation.NeutralRunInverse.aligned B 1 1)) 1 1) ∧
        PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
        PhaseTwentySevenThirtyOneTrace Q (Q 27) := by
  obtain ⟨hends,B,h16,h19,h23⟩ := returning_phase12_two_twenty_seven_trace Q h U hrow12
  exact ⟨hends,B,h16,h19,h23,returning_phase27_thirty_one_prefix Q h (Q 27) rfl⟩

#print axioms returning_phase27_thirty_one_prefix
#print axioms returning_phase12_two_thirty_one_trace
end UniformCapLeftTailDynamics
