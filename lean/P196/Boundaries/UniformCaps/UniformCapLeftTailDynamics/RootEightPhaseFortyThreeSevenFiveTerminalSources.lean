import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenFiveSameCJoin
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.OpeningThirdLists

/-! Exact terminal4 restriction and full residual peel for the same K7/head5
words. Public append identities retain both true scan inlets. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting OpeningThirdInternal
open PhaseFortyThreeSevenFiveEarlierRows
open PhaseFortyThreeSevenPhaseFortySources
open PhaseFortyThreeSevenPhaseFortyTwoPreimages
open PhaseFortyThreeSevenFivePhaseFortyTwoPreimages
open PhaseFortyThreeSevenFiveSameCJoin
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyThreeSevenFiveTerminalSources

def phase42EndPrefix (V : List Nat) (m t : Nat) : List Nat :=
  List.zipWith (·+·) (digits V 1++[(m+exitCarry V 1)%10])
    ((t+exitCarry (V++[m]).reverse 0)::(digits V.reverse (m/10)).reverse)

/-- The full prefix retains the actual reflected quotient inlet m/10. -/
theorem phase42_end_factor (V : List Nat) (m t : Nat) :
    phase42FiveResidual (V++[m]) t =
      phase42EndPrefix V m t++[2+(m+exitCarry V 1)/10+m%10] := by
  let low := digits V 1++[(m+exitCarry V 1)%10]
  let high := (t+exitCarry (V++[m]).reverse 0)::
    (digits V.reverse (m/10)).reverse
  have hlow : digits (V++[m]) 1++[2+exitCarry (V++[m]) 1] =
      low++[2+(m+exitCarry V 1)/10] := by
    simp only [low,digits_append,digits,exit_append,exitCarry,List.append_assoc]
  have hhigh : (t+exitCarry (V++[m]).reverse 0)::
      (digits (V++[m]).reverse 0).reverse = high++[m%10] := by
    simp only [high,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,digits,Nat.add_zero,List.cons_append]
  have hlen : low.length=high.length := by
    simp only [low,high,List.length_append,List.length_cons,List.length_nil,
      digits_length,List.length_reverse,Nat.reduceAdd]
  unfold phase42FiveResidual
  rw [hlow,hhigh,List.zipWith_append hlen]
  rfl

def Phase42TerminalRows (D M : List Nat) : Prop :=
  (D.getLastD 0=10 ∧ exitCarry D.dropLast 0=1 ∧
    M.getLastD 0=2 ∧ exitCarry M 1=0) ∨
  (D.getLastD 0=15 ∧ exitCarry D.dropLast 0=0 ∧
    M.getLastD 0=11 ∧ exitCarry M 1=1)

private theorem phase42_last_scalar (d u m v q : Nat)
    (hd : d≤18) (hu : u≤1) (hm : m≤18) (hv : v≤1)
    (hsource : (d+u)/10=1)
    (haligned : m=(d+u)%10+(d+1)%10)
    (hquotient : q=(m+v)/10) (hterminal : 2+q+m%10=4) :
    (d=10 ∧ u=1 ∧ m=2 ∧ q=0) ∨
      (d=15 ∧ u=0 ∧ m=11 ∧ q=1) := by
  have hdlo : 9≤d := by omega
  have hmod0 : (d+u)%10+10=d+u := by omega
  have hmod1 : (d+1)%10+10=d+1 := by omega
  have hlinear : m+19=d+d+u := by omega
  have hchoices : (m=2 ∧ q=0) ∨ (m=11 ∧ q=1) := by
    by_cases hsmall : m<10
    · have hmod : m%10=m := Nat.mod_eq_of_lt hsmall
      have hm2 : m≤2 := by omega
      have hq0 : q=0 := by omega
      exact Or.inl ⟨by omega,hq0⟩
    · have hq1 : q=1 := by omega
      have hmod : m%10+10=m := by omega
      exact Or.inr ⟨by omega,hq1⟩
  rcases hchoices with h | h
  · exact Or.inl ⟨by omega,by omega,h.1,h.2⟩
  · exact Or.inr ⟨by omega,by omega,h.1,h.2⟩

/-- The actual terminal4 selects two last-cell rows and is then canceled
from the full map. No carry is chosen independently of its actual word. -/
theorem phase42_five_terminal_rows
    (D M R : List Nat) (t : Nat)
    (hD : bounded D) (hM : bounded M) (hDne : D≠[]) (hMne : M≠[])
    (hDf : exitCarry D 0=1)
    (hMdef : M=N152CarrySeparation.NeutralRunInverse.aligned D 0 1)
    (hmap : phase42FiveResidual M t=R++[4]) :
    Phase42TerminalRows D M ∧
      phase42EndPrefix M.dropLast (M.getLastD 0) t=R := by
  let U := D.dropLast
  let d := D.getLastD 0
  let V := M.dropLast
  let m := M.getLastD 0
  have hDsplit : D=U++[d] := opening_split_last D hDne
  have hMsplit : M=V++[m] := opening_split_last M hMne
  have hU : bounded U := by
    intro x hx
    apply hD x
    rw [hDsplit]
    exact List.mem_append_left [d] hx
  have hV : bounded V := by
    intro x hx
    apply hM x
    rw [hMsplit]
    exact List.mem_append_left [m] hx
  have hd : d≤18 := by
    apply hD d
    rw [hDsplit]
    exact List.mem_append_right U List.mem_cons_self
  have hm : m≤18 := by
    apply hM m
    rw [hMsplit]
    exact List.mem_append_right V List.mem_cons_self
  have hu : exitCarry U 0≤1 := exit_bound U 0 (by decide) hU
  have hv : exitCarry V 1≤1 := exit_bound V 1 (by decide) hV
  have hDquotient : (d+exitCarry U 0)/10=1 := by
    simpa only [hDsplit,exit_append,exitCarry] using hDf
  have hMquotient : exitCarry M 1=(m+exitCarry V 1)/10 := by
    simp only [hMsplit,exit_append,exitCarry]
  have hMword :
      M=N152CarrySeparation.NeutralRunInverse.aligned U 0 ((d+1)/10)++
        [(d+exitCarry U 0)%10+(d+1)%10] := by
    calc
      M=N152CarrySeparation.NeutralRunInverse.aligned (U++[d]) 0 1 := by
        rw [hMdef,hDsplit]
      _=N152CarrySeparation.NeutralRunInverse.aligned U 0
          (exitCarry ([d] : List Nat).reverse 1)++
        N152CarrySeparation.NeutralRunInverse.aligned [d] (exitCarry U 0) 1 :=
          aligned_append U [d] 0 1
      _=_ := rfl
  have hlast : m=(d+exitCarry U 0)%10+(d+1)%10 := by
    simpa only [List.getLastD_concat] using
      congrArg (fun X : List Nat => X.getLastD 0) hMword
  have hfull :
      phase42EndPrefix V m t++[2+(m+exitCarry V 1)/10+m%10]=R++[4] :=
    (phase42_end_factor V m t).symm.trans
      (by simpa only [hMsplit] using hmap)
  have hcell : 2+(m+exitCarry V 1)/10+m%10=4 := by
    simpa only [List.getLastD_concat] using
      congrArg (fun X : List Nat => X.getLastD 0) hfull
  have hterminal : 2+exitCarry M 1+m%10=4 := by
    simpa only [hMquotient] using hcell
  have hrows := phase42_last_scalar d (exitCarry U 0) m
    (exitCarry V 1) (exitCarry M 1)
    hd hu hm hv hDquotient hlast hMquotient hterminal
  have hpeel : phase42EndPrefix V m t=R := by
    apply List.append_cancel_right (bs := [4])
    simpa only [hcell] using hfull
  exact ⟨hrows,hpeel⟩

abbrev SevenFiveSameCTerminalTrace (Q : Nat → List Nat) : Prop :=
  let D := (Q 41).tail.tail.tail
  let M := (Q 42).tail.tail.tail
  let R := (Q 43).tail.tail.tail
  Phase42TerminalRows D M ∧
    phase42EndPrefix M.dropLast (M.getLastD 0) (exitCarry D.reverse 1)=R

theorem same_c_join_terminal (Q : Nat → List Nat)
    (hJoin : SevenFiveSameCJoinedTrace Q) :
    SevenFiveSameCJoinedTrace Q ∧ SevenFiveSameCTerminalTrace Q := by
  refine ⟨hJoin,?_⟩
  obtain ⟨A,B,D,M,R,t,h39,hAactual,h40,hBactual,h41,hDactual,h42,h43,
    hA,hB,hD,hM,hR,hAne,hBne,hDne,hMne,hRne,hBdef,hAr,hbit,ht,
    hDf,hMdef,hMD,hRM,hNr,hRr,h40map,h40pre,h42map⟩ := hJoin
  have hEnds := phase42_five_terminal_rows D M R t
    hD hM hDne hMne hDf hMdef h42map
  simpa only [SevenFiveSameCTerminalTrace,h41,h42,h43,List.tail_cons,hbit]
    using hEnds

theorem returning_phase43_seven_five_terminal_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) (h5 : (Q 49).headD 0=5) :
    (SevenFiveEarlierCompleteTrace Q ∧ SevenPhase40Trace Q ∧
      SevenFivePhase42PreimageTrace Q ∧ SevenFiveSameCJoinedTrace Q) ∧
      SevenFiveSameCTerminalTrace Q := by
  have hkeep := returning_phase43_seven_five_same_c Q h hsix hp hk7 h5
  exact ⟨hkeep,(same_c_join_terminal Q hkeep.2.2.2).2⟩

theorem returning_phase12_two_second9_seven_five_terminal_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7) (h5 : (Q 49).headD 0=5) :
    (SecondNineContinuationTrace Q ∧ SevenFiveEarlierCompleteTrace Q ∧
      SevenPhase40Trace Q ∧ SevenFivePhase42PreimageTrace Q ∧
      SevenFiveSameCJoinedTrace Q) ∧ SevenFiveSameCTerminalTrace Q := by
  have hkeep := returning_phase12_two_second9_seven_five_same_c
    Q h P hrow12 h9 hk7 h5
  exact ⟨hkeep,(same_c_join_terminal Q hkeep.2.2.2.2).2⟩

#print axioms phase42_end_factor
#print axioms phase42_five_terminal_rows
#print axioms same_c_join_terminal
#print axioms returning_phase43_seven_five_terminal_sources
#print axioms returning_phase12_two_second9_seven_five_terminal_sources
end PhaseFortyThreeSevenFiveTerminalSources
end UniformCapLeftTailDynamics
