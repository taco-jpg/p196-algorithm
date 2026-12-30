import P196.NeutralNineCap.AlternatingOverflowEventualJointCycle
import P196.NeutralNineCap.AlternatingOverflowFourthCoefficient

/-!
Necessary fourth-coordinate recurrence for the SAME original iterPairs
trajectory under its infinite alternating actual overflow history.
The fourth-coefficient supplier is reused without redoing its arithmetic.
The width requirement is derived from the original global width bound.
Both reflected inputs are the actual carries at width-4 in the original
even row and its actual flat successor; no independent port is chosen.

This source does not assert a fourth-coordinate cycle, a complete return,
an infinite physical orbit, or an occurrence in the actual 196 orbit.
-/
namespace NeutralNineCap.AlternatingOverflowEventualFourthRecurrence

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open NeutralNineCap.AlternatingOverflowFiniteHeadWindow
open NeutralNineCap.AlternatingOverflowSecondCore
open NeutralNineCap.AlternatingOverflowEventualJointCycle
open NeutralNineCap.AlternatingOverflowFourthCoefficient

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem iterPairs_shift (L : Nat) (q : Nat→Nat) (s t : Nat) :
    iterPairs (iterPairs q L s).2 (iterPairs q L s).1 t=iterPairs q L (s+t) := by
  induction t with
  | zero => simp only [iterPairs,Nat.add_zero]
  | succ t ih =>
    rw [Nat.add_succ]
    exact congrArg (fun z : Nat×(Nat→Nat) =>
      (nextWidth z.2 z.1,nextColumns z.2 z.1)) ih

/-- From actual time16 onward, the original even state has width at
least4 and its next flat/growing pair obeys the exact fourthStep equation.
Every port and both width changes belong to this same original pair.
Only original initial admissibility and infinite alternation are assumed. -/
theorem infinite_alternation_eventual_fourth_recurrence
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hclock : ∀ i,carry (iterPairs q L i).2 (iterPairs q L i).1=i%2)
    (n : Nat) (hn : 7≤n) :
    let S := iterPairs q L (2*(n+1))
    let Q := nextColumns S.2 S.1
    4≤S.1 ∧
      nextWidth S.2 S.1=S.1 ∧
      nextWidth Q S.1=S.1+1 ∧
      carry S.2 (S.1-4)≤1 ∧
      carry Q (S.1-4)≤1 ∧
      (iterPairs q L (2*(n+2))).1=S.1+1 ∧
      (iterPairs q L (2*(n+2))).2 3=
        fourthStep (S.2 1) (S.2 2) (S.2 3)
          (carry S.2 (S.1-4)) (carry Q (S.1-4)) := by
  let S := iterPairs q L (2*(n+1))
  let Q := nextColumns S.2 S.1
  have hS : Admissible S.1 S.2 :=
    CarryHistory.iterPairs_admissible q L (2*(n+1)) hAd
  have hwidthBound : 2*(n+1)+4*L≤4*S.1+4 :=
    DecimalWidthGrowth.width_lower_bound q L (2*(n+1)) hAd
  have hL : 4≤S.1 := by
    have hpositive := hAd.1
    omega
  have clockAt (i : Nat) :
      carry (iterPairs S.2 S.1 i).2 (iterPairs S.2 S.1 i).1=i%2 := by
    change carry (iterPairs (iterPairs q L (2*(n+1))).2
      (iterPairs q L (2*(n+1))).1 i).2
      (iterPairs (iterPairs q L (2*(n+1))).2
        (iterPairs q L (2*(n+1))).1 i).1=i%2
    rw [iterPairs_shift]
    simpa [Nat.add_mod,Nat.mul_mod] using hclock (2*(n+1)+i)
  have hhead : S.2 0=8 :=
    (infinite_alternation_eventual_first_three_cycle L q hAd hclock n hn).1
  have hcore : SecondCore (S.2 1) :=
    (infinite_alternation_second_core L q hAd hclock n).1
  have hsecond : 10≤S.2 1 := by
    unfold SecondCore at hcore
    omega
  have hheadPair := nine_clock_values_force_initial_pair S.1 S.2 hS
    (clockAt 0) (clockAt 1) (clockAt 2)
    (clockAt 3) (clockAt 4) (clockAt 5)
    (clockAt 6) (clockAt 7) (clockAt 8)
  have hback : carry S.2 (S.1-1)=1 := hheadPair.2.2
  have hflat : carry S.2 S.1=0 := clockAt 0
  have hflatWidth : nextWidth S.2 S.1=S.1 := by
    simp only [nextWidth,hflat,ite_true]
  have hgrow : carry Q S.1=1 := by
    have h1 := clockAt 1
    change carry Q (nextWidth S.2 S.1)=1 at h1
    simpa only [hflatWidth] using h1
  have hQ : Admissible S.1 Q := by
    simpa only [hflatWidth] using
      NormalizationBridge.admissible_next S.2 S.1 hS
  have hgrowWidth : nextWidth Q S.1=S.1+1 := by
    simp only [nextWidth,hgrow,Nat.one_ne_zero,ite_false]
  have hu : carry S.2 (S.1-4)≤1 :=
    carry_bounded S.2 S.1 hS.2.2.1 (S.1-4) (by omega)
  have hv : carry Q (S.1-4)≤1 :=
    carry_bounded Q S.1 hQ.2.2.1 (S.1-4) (by omega)
  have hstep := actual_pair_fourth_step S.1 S.2 hS hL
    hhead hsecond hback hflat hgrow
  have htime : 2*(n+1)+2=2*(n+2) := by omega
  have hpair : iterPairs S.2 S.1 2=iterPairs q L (2*(n+2)) := by
    simpa only [htime] using iterPairs_shift L q (2*(n+1)) 2
  have hnextWidth : (iterPairs q L (2*(n+2))).1=S.1+1 := by
    have he := congrArg (fun z : Nat×(Nat→Nat) => z.1) hpair
    have he' : (iterPairs q L (2*(n+2))).1=nextWidth Q S.1 := by
      simpa only [iterPairs,hflatWidth] using he.symm
    exact he'.trans hgrowWidth
  have hnextFourth : (iterPairs q L (2*(n+2))).2 3=nextColumns Q S.1 3 := by
    have he := congrArg (fun z : Nat×(Nat→Nat) => z.2 3) hpair
    simpa only [iterPairs,hflatWidth] using he.symm
  exact ⟨hL,hflatWidth,hgrowWidth,hu,hv,hnextWidth,hnextFourth.trans hstep⟩

#print axioms infinite_alternation_eventual_fourth_recurrence
end NeutralNineCap.AlternatingOverflowEventualFourthRecurrence
