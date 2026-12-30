import P196.UniformCapLeftTailDynamics.RootEightPhaseEighteenPenultimateScalar
import P196.UniformCapLeftTailDynamics.RootEightPhaseEighteenPhysical

/-! Pull the actual phase19 terminal alternatives back through the full
phase18 map of the SAME phase17 word. No suffix length is assumed.
The source prefix carry and aligned prefix carry remain independent.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open OpeningThirdInternal PhaseSixteenPrefix PhaseEighteenPrefix
open PhaseEighteenPenultimateScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseEighteenPenultimate

private def previousPrefix (W : List Nat) : List Nat :=
  List.zipWith (·+·) (digits W 0++[2+exitCarry W 0])
    ((3+exitCarry W.reverse 0)::(digits W.reverse 0).reverse)

private theorem phase18_peel_last_two
    (W : List Nat) (hW : bounded W) :
    phase18Prefix (W++[2])=previousPrefix W++[4] := by
  have hc : exitCarry W 0≤1 := exit_bound W 0 (by decide) hW
  have hq : (2+exitCarry W 0)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (2+exitCarry W 0)%10=2+exitCarry W 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hlo : digits (W++[2]) 0=digits W 0++[2+exitCarry W 0] := by
    simp [digits_append,digits,hm]
  have hhi : (digits (W++[2]).reverse 0).reverse=
      (digits W.reverse 0).reverse++[2] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (W++[2]) 0=0 := by
    simpa only [exit_append,exitCarry] using hq
  have hrev : exitCarry (W++[2]).reverse 0=exitCarry W.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hlen : (digits W 0++[2+exitCarry W 0]).length=
      ((3+exitCarry W.reverse 0)::(digits W.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [2]) (l₂' := [2]) hlen
  unfold phase18Prefix
  rw [hlo,hhi,hex,hrev]
  simpa only [previousPrefix,List.cons_append,List.append_assoc,
    List.zipWith_cons_cons,List.zipWith_nil_left,List.append_nil,
    Nat.add_zero,Nat.reduceAdd] using hj

abbrev PhaseEighteenPenultimateData (E S : List Nat) : Prop :=
  2≤E.length ∧
    PhaseEighteenPenultimateCase
      (E.dropLast.getLastD 0) (exitCarry E.dropLast.dropLast 1)
      ((N152CarrySeparation.NeutralRunInverse.aligned E.dropLast 1 1).getLastD 0)
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E.dropLast 1 1) 0)
      (S.getLastD 0)

theorem phase18_penultimate_cases
    (E S : List Nat) (hE : bounded E)
    (hU : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 1 1))
    (hLast : E.getLastD 0=10)
    (hCarry : exitCarry E.dropLast 1=1)
    (hTerminal : S.getLastD 0=4 ∨ S.getLastD 0=8)
    (hMap : phase18Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned E 1 1)=S++[4]) :
    PhaseEighteenPenultimateData E S := by
  have hEne : E≠[] := by
    intro hz
    simp [hz] at hLast
  let A := E.dropLast
  let W := N152CarrySeparation.NeutralRunInverse.aligned A 1 1
  have hForm : E=A++[10] := by
    simpa only [hLast] using opening_split_last E hEne
  have hA : bounded A := phase14_drop_bound E hE hEne
  have hAne : A≠[] := by
    intro hz
    have hShort : E=[10] := by
      calc
        E=A++[10] := hForm
        _=[10] := by rw [hz]; rfl
    have hSmallMap : [5]++[4]=S++[4] := by
      simpa [hShort,phase18Prefix,
        N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry] using hMap
    have hS : S=[5] := (List.append_cancel_right hSmallMap).symm
    simp [hS] at hTerminal
  have hALength : 0<A.length := by
    by_cases hz : A.length=0
    · exact False.elim (hAne (List.length_eq_zero.mp hz))
    · omega
  have hELength : 2≤E.length := by
    have hl := congrArg (fun L : List Nat => L.length) hForm
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  have hACarry : exitCarry A 1=1 := hCarry
  have hUForm :
      N152CarrySeparation.NeutralRunInverse.aligned E 1 1=W++[2] := by
    have he := congrArg
      (fun L : List Nat => N152CarrySeparation.NeutralRunInverse.aligned L 1 1) hForm
    dsimp only at he
    rw [aligned_append] at he
    simpa [W,hACarry,N152CarrySeparation.NeutralRunInverse.aligned,
      digits,exitCarry] using he
  have hW : bounded W := by
    intro x hx
    apply hU x
    rw [hUForm]
    exact List.mem_append_left _ hx
  have hWLength : W.length=A.length := by
    simp [W,N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
  have hWne : W≠[] := by
    intro hz
    have hl := congrArg (fun L : List Nat => L.length) hz
    have hAzero : A.length=0 := by
      simpa only [hWLength,List.length_nil] using hl
    exact hAne (List.length_eq_zero.mp hAzero)
  have hFull : previousPrefix W++[4]=S++[4] := by
    rw [hUForm,phase18_peel_last_two W hW] at hMap
    exact hMap
  have hPrevious : previousPrefix W=S := List.append_cancel_right hFull
  have hLastW := phase14_shifted_last W 0 0 (2+exitCarry W 0)
    (3+exitCarry W.reverse 0) hWne
  change (previousPrefix W).getLastD 0=
    2+exitCarry W 0+(W.getLastD 0+0)%10 at hLastW
  have hSum : S.getLastD 0=2+exitCarry W 0+W.getLastD 0%10 := by
    simpa only [hPrevious,Nat.add_zero] using hLastW
  have hd : exitCarry W.dropLast 0≤1 :=
    exit_bound W.dropLast 0 (by decide) (phase14_drop_bound W hW hWne)
  have hWCarry : exitCarry W 0=(W.getLastD 0+exitCarry W.dropLast 0)/10 := by
    have he := congrArg (fun L : List Nat => exitCarry L 0)
      (opening_split_last W hWne)
    simpa only [exit_append,exitCarry] using he
  have heBound : A.getLastD 0≤18 := phase14_last_bound A hA hAne
  have hf : exitCarry A.dropLast 1≤1 :=
    exit_bound A.dropLast 1 (by decide) (phase14_drop_bound A hA hAne)
  have hSourceCarry : (A.getLastD 0+exitCarry A.dropLast 1)/10=1 := by
    have he := congrArg (fun L : List Nat => exitCarry L 1)
      (opening_split_last A hAne)
    have hq : exitCarry A 1=(A.getLastD 0+exitCarry A.dropLast 1)/10 := by
      simpa only [exit_append,exitCarry] using he
    exact hq.symm.trans hACarry
  have hAligned := phase14_aligned_last A 1 1 hAne
  change W.getLastD 0=(A.getLastD 0+exitCarry A.dropLast 1)%10+
    (A.getLastD 0+1)%10 at hAligned
  exact ⟨hELength,
    phase18_penultimate_four_cases (A.getLastD 0) (exitCarry A.dropLast 1)
      (W.getLastD 0) (exitCarry W.dropLast 0) (exitCarry W 0) (S.getLastD 0)
      heBound hf hd hSourceCarry hAligned hWCarry hSum hTerminal⟩

theorem returning_phase17_nineteen_penultimate
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (B : List Nat) (hTrace : PhaseSixteenEighteenTrace Q B) :
    PhaseSixteenEighteenTrace Q B ∧
      PhaseEighteenTwentyTrace Q
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1) ∧
      PhaseEighteenPenultimateData (Q 17) (Q 19) := by
  have hData := hTrace
  rcases hData with
    ⟨hB,hBne,h15,hBForward,hBReverse,hD,h16,h17,hE,h18,
      hEForward,hEReverse,hELast,hECarry,hBPairs⟩
  have hBound : bounded (Q 17) := by simpa only [h17] using hE
  have hLast : (Q 17).getLastD 0=10 := by simpa only [h17] using hELast
  have hCarry : exitCarry (Q 17).dropLast 1=1 := by
    simpa only [h17] using hECarry
  have h18Same : Q 18=
      N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1 := by
    simpa only [h17] using h18
  have hNext := returning_phase18_twenty_prefix Q h
    (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1) h18Same
  have hNextData := hNext
  rcases hNextData with
    ⟨hU,h18Actual,hS,hSne,hMap,h20,hSForward,hSReverse,hEnds⟩
  have hTerminal : (Q 19).getLastD 0=4 ∨ (Q 19).getLastD 0=8 := by
    rcases hEnds with hFour | hEight
    · exact Or.inl hFour.1
    · exact Or.inr hEight.1
  exact ⟨hTrace,hNext,
    phase18_penultimate_cases (Q 17) (Q 19) hBound hU hLast hCarry hTerminal hMap⟩

#print axioms phase18_peel_last_two
#print axioms phase18_penultimate_cases
#print axioms returning_phase17_nineteen_penultimate
end PhaseEighteenPenultimate
end UniformCapLeftTailDynamics
