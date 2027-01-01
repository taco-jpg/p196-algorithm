import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseEightNineComplete
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTerminal
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFourteenEnds
import Lean.PrivateName

/-! Reuse the exact physical phase8/33 maps at phases38/39, then pull the
paired terminal condition through the SAME zero-inlet aligned word. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open OpeningThirdInternal PhaseEightSixteenPrefix PhaseThirtyTwoPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

macro "phase38_complete_phase8" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseEightNineComplete
    `UniformCapLeftTailDynamics.PhaseEightNineComplete.phase8_complete))
macro "phase38_seam_four" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFourteenEnds
    `UniformCapLeftTailDynamics.seam_four))
macro "phase38_seam_eight" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFourteenEnds
    `UniformCapLeftTailDynamics.seam_eight))

abbrev PhaseThirtyEightFortyTerminalState (t p a b : Nat) : Prop :=
  (t=2 ∧ p=0 ∧ a=12 ∧ b=0) ∨
  (t=6 ∧ p=1 ∧ a=12 ∧ b=0) ∨
  (t=4 ∧ p=0 ∧ a=16 ∧ b=1) ∨
  (t=8 ∧ p=1 ∧ a=16 ∧ b=1)

namespace PhaseThirtyEightFortyPrefix

theorem phase38_eight_prefix (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 38) 0 8 16)
      (A++[8,8]) (Z++[16,16])) :
    phase8Prefix A 8=Z++[16] := by
  have hf : leftFrame (tableFrame 38) 0 8 16=
      leftFrame (tableFrame 8) 0 8 16 := rfl
  rw [hf] at h
  exact phase38_complete_phase8 A Z h

theorem phase39_sixteen_prefix (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 39) 1 7 14)
      (A++[16,16]) (Z++[14,14])) :
    Z=N152CarrySeparation.NeutralRunInverse.aligned A 0 1 ∧
      exitCarry A 0=1 ∧ exitCarry A.reverse 1=1 := by
  have hf : leftFrame (tableFrame 39) 1 7 14=
      leftFrame (tableFrame 33) 1 7 14 := rfl
  rw [hf] at h
  exact phase33_sixteen_prefix A Z h

/-- The terminal8 is retained on both scans, including the empty R case. -/
theorem phase38_terminal_eight_factor (R : List Nat) (hR : bounded R) :
    phase8Prefix (R++[8]) 8=phase8Prefix R 8++[16] := by
  have hc : exitCarry R 1≤1 := exit_bound R 1 (by decide) hR
  have hq : (8+exitCarry R 1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (8+exitCarry R 1)%10=8+exitCarry R 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hlo : digits (R++[8]) 1=digits R 1++[8+exitCarry R 1] := by
    simp [digits_append,digits,hq,hm]
  have hhi : (digits (R++[8]).reverse 0).reverse=
      (digits R.reverse 0).reverse++[8] := by
    simp [List.reverse_append,digits]
  have hc0 : exitCarry (R++[8]) 1=0 := by
    simp [exit_append,exitCarry,hq]
  have hr : exitCarry (R++[8]).reverse 0=exitCarry R.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hlen : (digits R 1++[8+exitCarry R 1]).length=
      ((7+exitCarry R.reverse 0)::(digits R.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [8]) (l₂' := [8]) hlen
  calc
    phase8Prefix (R++[8]) 8 =
        List.zipWith (·+·) ((digits R 1++[8+exitCarry R 1])++[8])
          (((7+exitCarry R.reverse 0)::(digits R.reverse 0).reverse)++[8]) := by
      simp only [phase8Prefix,hlo,hhi,hc0,hr,Nat.add_zero,
        List.append_assoc,List.cons_append]
    _ = phase8Prefix R 8++[16] := by
      simpa only [phase8Prefix,List.zipWith_cons_cons,
        List.zipWith_nil_left,Nat.reduceAdd] using hj

/-- All four coordinates are obtained from one T and its actual image.
The phase39 carry pair excludes T=[]; no width premise is introduced. -/
theorem phase38_zero_aligned_terminal_pullback
    (T : List Nat) (hT : bounded T)
    (hR : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 0))
    (hcT : exitCarry T 0=0)
    (hp : PhaseThirtyThreeTerminalPair
      ((phase8Prefix (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) 8).getLastD 0)
      (exitCarry (phase8Prefix
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) 8).dropLast 0)) :
    T≠[] ∧ PhaseThirtyEightFortyTerminalState
      (T.getLastD 0) (exitCarry T.dropLast 0)
      ((phase8Prefix (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) 8).getLastD 0)
      (exitCarry (phase8Prefix
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) 8).dropLast 0) := by
  let R := N152CarrySeparation.NeutralRunInverse.aligned T 0 0
  let L := phase8Prefix R 8
  change PhaseThirtyThreeTerminalPair (L.getLastD 0)
    (exitCarry L.dropLast 0) at hp
  change T≠[] ∧ PhaseThirtyEightFortyTerminalState
    (T.getLastD 0) (exitCarry T.dropLast 0)
    (L.getLastD 0) (exitCarry L.dropLast 0)
  have hTne : T≠[] := by
    intro hz
    have hh := hp
    simp [L,R,hz,phase8Prefix,N152CarrySeparation.NeutralRunInverse.aligned,
      digits,exitCarry,PhaseThirtyThreeTerminalPair] at hh
  have hRne : R≠[] := by
    intro hz
    have he := congrArg List.length hz
    have ht0 : T.length=0 := by
      simpa [R,N152CarrySeparation.NeutralRunInverse.aligned,digits_length] using he
    exact hTne (List.length_eq_zero_iff.mp ht0)
  have hRl := phase14_last_bound R hR hRne
  have hRb := exit_bound R.dropLast 1 (by decide)
    (phase14_drop_bound R hR hRne)
  have hRq : exitCarry R 1=
      (R.getLastD 0+exitCarry R.dropLast 1)/10 := by
    have he := congrArg (fun A : List Nat => exitCarry A 1)
      (opening_split_last R hRne)
    simpa only [exit_append,exitCarry] using he
  have heL := phase14_shifted_last R 1 0 (8+exitCarry R 1)
    (7+exitCarry R.reverse 0) hRne
  change L.getLastD 0=8+exitCarry R 1+R.getLastD 0%10 at heL
  rw [hRq] at heL
  have hTb := exit_bound T.dropLast 0 (by decide)
    (phase14_drop_bound T hT hTne)
  have hTq : (T.getLastD 0+exitCarry T.dropLast 0)/10=0 := by
    have he := congrArg (fun A : List Nat => exitCarry A 0)
      (opening_split_last T hTne)
    have hh : exitCarry T 0=
        (T.getLastD 0+exitCarry T.dropLast 0)/10 := by
      simpa only [exit_append,exitCarry] using he
    exact hh.symm.trans hcT
  have htm : T.getLastD 0%10=T.getLastD 0 :=
    Nat.mod_eq_of_lt (by omega)
  have htmc : (T.getLastD 0+exitCarry T.dropLast 0)%10=
      T.getLastD 0+exitCarry T.dropLast 0 :=
    Nat.mod_eq_of_lt (by omega)
  have heT := phase14_aligned_last T 0 0 hTne
  change R.getLastD 0=(T.getLastD 0+exitCarry T.dropLast 0)%10+
    T.getLastD 0%10 at heT
  rw [htmc,htm] at heT
  refine ⟨hTne,?_⟩
  rcases hp with ⟨ha,hb⟩|⟨ha,hb⟩
  · have hr : R.getLastD 0=4 ∨ R.getLastD 0=13 :=
      phase38_seam_four (R.getLastD 0) (exitCarry R.dropLast 1)
        hRl hRb (by omega)
    rcases hr with h4|h13
    · exact Or.inl ⟨by omega,by omega,ha,hb⟩
    · exact Or.inr (Or.inl ⟨by omega,by omega,ha,hb⟩)
  · have hr : R.getLastD 0=8 ∨ R.getLastD 0=17 :=
      phase38_seam_eight (R.getLastD 0) (exitCarry R.dropLast 1)
        hRl hRb (by omega)
    rcases hr with h8|h17
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,ha,hb⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega,ha,hb⟩))

#print axioms phase38_eight_prefix
#print axioms phase39_sixteen_prefix
#print axioms phase38_terminal_eight_factor
#print axioms phase38_zero_aligned_terminal_pullback
end PhaseThirtyEightFortyPrefix
end UniformCapLeftTailDynamics
