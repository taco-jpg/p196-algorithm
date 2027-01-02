import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightPhysical
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainCertificate

/-! The actual phase38 terminal cell fixes the missing forward outlet in
the complete phase37 map. The SAME tail is retained, including T=[]. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open UniformCapLeftTailDomains OpeningThirdInternal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

abbrev PhaseThirtySevenTailZeroFrame (A W : List Nat) : Prop :=
  ∃ T, A=8::T ∧ bounded T ∧ exitCarry T 0=0 ∧
    exitCarry T.reverse 0=0 ∧
    W=N152CarrySeparation.NeutralRunInverse.aligned T 0 0++[8] ∧
    exitCarry A 1=0 ∧ exitCarry A 0=0

/-- This is a word consequence of the full consumed17 equation and the
actual target terminal8. It asserts no existence of a physical return. -/
theorem phase37_terminal_eight_zero_frame
    (A W : List Nat) (hA : bounded A)
    (hhead : A.headD 0=8) (hr : exitCarry A.tail.reverse 0=0)
    (hm : N152CarrySeparation.NeutralRunInverse.aligned A 1 0++
      [8+exitCarry A 1]=17::W)
    (hw : W.getLastD 0=8) :
    PhaseThirtySevenTailZeroFrame A W := by
  have hWne : W≠[] := by
    intro hz
    simp [hz] at hw
  have hWsplit : W=W.dropLast++[8] := by
    simpa only [hw] using opening_split_last W hWne
  have hA1 : exitCarry A 1=0 := by
    have he := congrArg (fun L : List Nat => L.getLastD 0) hm
    dsimp only at he
    rw [hWsplit] at he
    change (N152CarrySeparation.NeutralRunInverse.aligned A 1 0++
      [8+exitCarry A 1]).getLastD 0=
        ((17::W.dropLast)++[8]).getLastD 0 at he
    simp only [List.getLastD_concat] at he
    omega
  let T := A.tail
  have hword : A=8::T := by
    dsimp only [T]
    cases he : A with
    | nil =>
        have hh := hhead
        simp [he] at hh
    | cons a S =>
        have ha : a=8 := by simpa [he] using hhead
        subst a
        rfl
  have hT : bounded T := by
    intro x hx
    apply hA x
    rw [hword]
    exact List.mem_cons_of_mem 8 hx
  have hT0 : exitCarry T 0=0 := by
    have hc := hA1
    rw [hword] at hc
    change exitCarry T 0=0 at hc
    exact hc
  have hTr : exitCarry T.reverse 0=0 := by
    exact hr
  have hW : W=N152CarrySeparation.NeutralRunInverse.aligned T 0 0++[8] := by
    have he := hm
    rw [hA1,hword,aligned_cons,hTr] at he
    change 17::(N152CarrySeparation.NeutralRunInverse.aligned T 0 0++[8])=
      17::W at he
    exact (List.cons.inj he).2.symm
  have hA0 : exitCarry A 0=0 := by
    rw [hword]
    change exitCarry T 0=0
    exact hT0
  exact ⟨T,hword,hT,hT0,hTr,hW,hA1,hA0⟩

/-- The original all-phase domain certificate supplies only Q38.last=8.
Every further carry and the entire target word follow from the SAME
accepted phase31--38 trace. No nonempty-tail premise is introduced. -/
theorem returning_phase37_terminal_eight_zero_frame
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenTailZeroFrame (Q 37) (Q 38) := by
  have ht := returning_phase31_thirty_eight_trace Q h
  have hp := ht
  rcases hp with
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h37,hm37,_,_,hh37,hr37⟩
  have hd := returning_left_domain (0 : Fin 2) Q h (38 : Fin 228)
  change (Q 38).getLastD 0∈admissibleLast 0 38 at hd
  have hdom : admissibleLast 0 38=[8] := by decide
  rw [hdom] at hd
  have hw : (Q 38).getLastD 0=8 := by
    simpa only [List.mem_singleton] using hd
  exact ⟨ht,phase37_terminal_eight_zero_frame
    (Q 37) (Q 38) h37 hh37 hr37 hm37 hw⟩

#print axioms phase37_terminal_eight_zero_frame
#print axioms returning_phase37_terminal_eight_zero_frame
end UniformCapLeftTailDynamics
