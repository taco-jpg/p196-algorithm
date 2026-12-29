import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyNineFiftyTwoSevenOneTerminalRows

/-! One exact right-prefix reduction of the SAME actual B,C,T. The four terminal
rows become a correlated three-bit boundary state and a complete T equation.
The whole prior physical return is retained. DRAFT_SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyThreeTwelveTerminalSources
open PhaseFortyThreeSevenLaterSources
open PhaseFortyTwoFortyFiveSevenOneFollowing
open PhaseFortyFiveFortyNineSevenOneFollowing
open PhaseFortyFiveFortyNineSevenOneTerminal
open PhaseFortyThreeFortyFiveSevenOneTerminalPairs
open PhaseFortyThreeFortyFiveSevenOneLength
open PhaseFortyOneFortyThreeSevenOneTerminalSources
open PhaseFortyTwoFortyNineSevenOneThreeCellRows
open PhaseFortyTwoFortyNineSevenOneThreeCellActual
open PhaseFortyThreeFortyFiveSevenOneTerminalSixteenLength
open PhaseFortyNineFiftyTwoHeadRows
open PhaseFortySixFiftyComplete
open PhaseFortyNineFiftySevenOneThreeCellActual
open PhaseFortyNineFiftySevenOneThreeCellExclusion
open PhaseFortyNineFiftySevenOneTerminalSources
open PhaseFiftyOneFiftyThreeComplete
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyNineFiftyTwoSevenOneResidual

open PhaseFortyNineFiftyTwoSevenOneTerminalRows

namespace PhaseFortyNineFiftyTwoSevenOnePrefixPeel

abbrev SamePrefixPeelTrace (A D E F : List Nat) : Prop :=
  ∃ B C T P H : List Nat, ∃ b c : Nat,
    SamePrefixWitness A D E F B C T ∧
    bounded P ∧ bounded H ∧ B=P++[b] ∧ C=H++[c] ∧
    H=aligned P 1 (exitCarry B 1) ∧ b/10=exitCarry B 1 ∧
    FourTerminalRows b c (exitCarry P 1) (exitCarry B 1)
      (exitCarry C 0) (exitCarry T 0) ∧
    exitCarry P 1≤1 ∧ exitCarry B 1≤1 ∧ exitCarry T 0≤1 ∧
    b=2+4*exitCarry P 1+2*exitCarry T 0+10*exitCarry B 1 ∧
    c=4+9*exitCarry P 1+4*exitCarry T 0 ∧
    exitCarry C 0=exitCarry P 1 ∧
    exitCarry P.reverse (exitCarry B 1)=0 ∧
    exitCarry T.reverse 1=0 ∧
    T=paddedScan H 0 (exitCarry P 1)
      (1+exitCarry H.reverse (exitCarry P 1))
      (4-exitCarry P 1+4*exitCarry T 0) ∧
    P.length+1=B.length ∧ H.length+1=C.length

private theorem four_terminal_rows_affine
    (b c p u k v : Nat) (h : FourTerminalRows b c p u k v) :
    p≤1 ∧ v≤1 ∧ b=2+4*p+2*v+10*u ∧
      c=4+9*p+4*v ∧ k=p := by
  rcases h with h | h | h | h <;>
    rcases h with ⟨hc,hb,hp,hk,hv⟩ <;>
    refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

private theorem terminal_row_digit_identities
    (c p u v q : Nat) (hp : p≤1) (hu : u≤1)
    (hv : v≤1) (hq : q≤1) (hc : c=4+9*p+4*v) :
    (c+u)/10=p ∧ (c+q)/10=p ∧
    (c+q)%10=4-p+4*v+q ∧
    (8-u)+p+(c+u)%10=12+4*v := by
  have hpBits : p=0 ∨ p=1 := by omega
  rcases hpBits with hp0 | hp1
  · have hLowU : c+u<10 := by omega
    have hLowQ : c+q<10 := by omega
    have hdu : (c+u)/10=0 := Nat.div_eq_of_lt hLowU
    have hdq : (c+q)/10=0 := Nat.div_eq_of_lt hLowQ
    have hmu : (c+u)%10=c+u := Nat.mod_eq_of_lt hLowU
    have hmq : (c+q)%10=c+q := Nat.mod_eq_of_lt hLowQ
    refine ⟨hdu.trans hp0.symm,hdq.trans hp0.symm,?_,?_⟩
    · rw [hmq]
      omega
    · rw [hmu]
      omega
  · have hdu : (c+u)/10=1 := by omega
    have hdq : (c+q)/10=1 := by omega
    have hmu : (c+u)%10=c+u-10 := by omega
    have hmq : (c+q)%10=c+q-10 := by omega
    refine ⟨hdu.trans hp1.symm,hdq.trans hp1.symm,?_,?_⟩
    · rw [hmq]
      omega
    · rw [hmu]
      omega

private theorem terminal_row_end_carry (v : Nat) (hv : v≤1) :
    (12+4*v+1)/10=1 := by
  omega

theorem phase49_fiftytwo_same_prefix_peel
    (A D E F : List Nat) (hPrior : SamePrefixTerminalRowsTrace A D E F)
    (hAr : exitCarry A.reverse 0=0) (hEr : exitCarry E.reverse 1=0) :
    SamePrefixPeelTrace A D E F := by
  obtain ⟨B,C,T,P,H,b,c,hSame,hP,hH,hBword,hCword,hHword,hBdiv,hRows⟩ :=
    hPrior
  let p := exitCarry P 1
  let u := exitCarry B 1
  let v := exitCarry T 0
  have hAffine := four_terminal_rows_affine b c p u (exitCarry C 0) v hRows
  have hu : u≤1 := exit_bound B 1 (by decide) hSame.1
  have hq : exitCarry H 0≤1 := exit_bound H 0 (by decide) hH
  have hDigits := terminal_row_digit_identities c p u v (exitCarry H 0)
    hAffine.1 hu hAffine.2.1 hq hAffine.2.2.2.1
  have hShapes := hSame.2.2.2.2.2.2.1
  have hLater := hSame.2.2.2.2.2.2.2
  have hEpad : E=paddedScan C 0 u (1+exitCarry C.reverse u) (8-u) := by
    rcases hShapes with h4 | h8
    · have hu0 : u=0 := h4.2.1
      rw [hu0]
      exact h4.2.2.2.2
    · have hu1 : u=1 := h8.2.1
      rw [hu1]
      exact h8.2.2.2.2
  have hEword : E=T++[12+4*v] := by
    rcases hLater with h12 | h16
    · have hv0 : v=0 := h12.2.1
      simpa only [hv0,Nat.mul_zero,Nat.add_zero] using h12.1
    · have hv1 : v=1 := h16.2.1
      simpa only [hv1,Nat.mul_one,Nat.reduceAdd] using h16.1
  have hFactor :
      paddedScan (H++[c]) 0 u (1+exitCarry (H++[c]).reverse u) (8-u)=
        paddedScan H 0 p (1+exitCarry H.reverse p) (4-p+4*v)++
          [12+4*v] := by
    have hlen : (digits H 0++[(c+exitCarry H 0)%10]).length=
        ((1+exitCarry H.reverse p)::(digits H.reverse p).reverse).length := by
      simp [digits_length]
    have hj := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [8-u+(c+exitCarry H 0)/10])
      (l₂' := [(c+u)%10]) hlen
    simpa only [paddedScan,List.reverse_append,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.singleton_append,
      digits_append,digits,exit_append,exitCarry,
      hDigits.1,hDigits.2.1,hDigits.2.2.1,hDigits.2.2.2,
      List.append_assoc,List.cons_append,List.zipWith_cons_cons,
      List.zipWith_nil_left] using hj
  have hTword :
      T=paddedScan H 0 p (1+exitCarry H.reverse p) (4-p+4*v) := by
    have hCut : T++[12+4*v]=
        paddedScan H 0 p (1+exitCarry H.reverse p) (4-p+4*v)++[12+4*v] :=
      hEword.symm.trans
        (hEpad.trans (by simpa only [hCword] using hFactor))
    exact List.append_cancel_right hCut
  have hBr : exitCarry B.reverse 0=0 := by
    rcases hShapes with h4 | h8
    · simpa only [h4.1,List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.singleton_append,exitCarry,Nat.reduceAdd,
        Nat.reduceDiv] using hAr
    · simpa only [h8.1,List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.singleton_append,exitCarry,Nat.reduceAdd,
        Nat.reduceDiv] using hAr
  have hPr : exitCarry P.reverse u=0 := by
    simpa only [hBword,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry,Nat.add_zero,hBdiv] using hBr
  have hEndCarry : (12+4*v+1)/10=1 :=
    terminal_row_end_carry v hAffine.2.1
  have hTr : exitCarry T.reverse 1=0 := by
    simpa only [hEword,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry,hEndCarry] using hEr
  refine ⟨B,C,T,P,H,b,c,hSame,hP,hH,hBword,hCword,hHword,hBdiv,hRows,
    hAffine.1,hu,hAffine.2.1,hAffine.2.2.1,hAffine.2.2.2.1,
    hAffine.2.2.2.2,hPr,hTr,hTword,?_,?_⟩
  · simp only [hBword,List.length_append,List.length_cons,List.length_nil,
      Nat.reduceAdd]
  · simp only [hCword,List.length_append,List.length_cons,List.length_nil,
      Nat.reduceAdd]

theorem returning_phase39_seven_one_fiftytwo_prefix_peel
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::1::W) :
    (( (
  (
(
(
  (
  (
  (    ((((SevenOneFortyFiveFollowingBounds Q W ∧
      ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
        SevenContinuationTrace Q ∧
        (Q 47).headD 0=16 ∧ (Q 48).headD 0=14 ∧
        (Q 49).headD 0=7 ∧ exitCarry (Q 49).tail.reverse 0=0)) ∧
      ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
        SevenOneFortyNineWords Q)) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
      SevenOneTerminalTailTrace Q ∧
      ((Q 45).getLastD 0=9 ∨ (Q 45).getLastD 0=12 ∨
       (Q 45).getLastD 0=14 ∨ (Q 45).getLastD 0=16))) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
      SevenOneFortyThreeTerminalPairs Q ∧ 8≤(Q 43).length)) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
      SevenOnePhase42LengthTrace Q ∧ 9≤(Q 43).length)
  ) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      SevenOneEarlyTerminalTrace Q ∧
      (((Q 41).getLastD 0=10 ∧ (Q 42).getLastD 0=2) ∨
       ((Q 41).getLastD 0=15 ∧ (Q 42).getLastD 0=11)))
  ) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      (Q 43).length=9 →
        ThreeCellLateRows [Q 43,Q 44,Q 45,Q 46,Q 47,Q 48,Q 49])
  ) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      (Q 45).getLastD 0=16 → 10≤(Q 43).length)
  ) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      (Q 43).length=9 →
        FortyNineFiftyTwoTrace Q ∧ ThreeCellPhaseFiftyRows (Q 49) (Q 50))
  ) ∧ FortyNineFiftyTwoTrace Q ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      10≤(Q 43).length)
  ) ∧ Phase49FiftyTerminalTrace (Q 49) (Q 50)
  ) ∧ FiftyOneFiftyThreeTrace Q ∧
    SamePrefixFiftyTwoTrace (Q 49) (Q 50) (Q 51) (Q 52)) ∧
      SamePrefixTerminalRowsTrace (Q 49) (Q 50) (Q 51) (Q 52)) ∧
      SamePrefixPeelTrace (Q 49) (Q 50) (Q 51) (Q 52) := by
  have hKeep := returning_phase39_seven_one_fiftytwo_terminal_rows Q h W hPrefix
  have hWords : FortyNineFiftyTwoWords (Q 49) (Q 50) (Q 51) :=
    hKeep.1.1.1.2.1.1
  have hLate : FiftyOneFiftyThreeTrace Q := hKeep.1.2.1
  exact ⟨hKeep,phase49_fiftytwo_same_prefix_peel
    (Q 49) (Q 50) (Q 51) (Q 52) hKeep.2
    hWords.2.2.2.2.1 hLate.2.2.2.2.2.1⟩

#print axioms phase49_fiftytwo_same_prefix_peel
#print axioms returning_phase39_seven_one_fiftytwo_prefix_peel

end PhaseFortyNineFiftyTwoSevenOnePrefixPeel
end UniformCapLeftTailDynamics
