import Lean
import P196.Actual196ThreeLargeSecondObstruction
import P196.Actual196SevenNineTenCorrelatedFifthObstruction
import P196.Actual196TwelveTwelveLowerBitUpperFifthAncestry

/-!
Selected actual positive-fourth obstruction for the equal-bit lower-fifth family.
Every predecessor is the same canonical actual word supplied by the existing
actual relation. The accepted emitted-nine split keeps both source9/source14
alternatives. Uncons, exact inverse, growing balance, width and actual transport
methods are reused with their original hypotheses.
-/
namespace Actual196FifteenNineSixteenPositiveFourthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196ThreeLargeSecondObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "positiveFourthPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwelveTwelveLowerBitUpperFifthAncestry
    (`Actual196TwelveTwelveLowerBitUpperFifthAncestry ++ n.getId)))

macro "positiveFourthNine%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196SevenNineTenCorrelatedFifthObstruction
    (`Actual196TwoFourteenOuterOneZero ++ n.getId)))

theorem actual_seven_nine_eighteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[7,9,18]) : False := by
  have h0 : columnSum d L 0=7 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 : columnSum d L 1=9 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 : columnSum d L 2=18 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have hp4 : wordPrefix (columnSum d L) 4=
      [7,9,18,columnSum d L 3] := by
    rw [prefix_four,h0,h1,h2]
  exact (positiveFourthPrior% actual_seven_nine_eighteen_impossible)
    t L (columnSum d L 3) d (by omega) hd hp4

private theorem growing_seven_fourteen_seventeen_upper
    (C : Nat) (s : List Nat)
    (h : OverflowTail [14,17,C] s 16 1 1) : C≤9 := by
  obtain ⟨A,z0,_s1,_hs0,hA,hz0,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,z1,_s2,_hs1,hB,hz1,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨D,z2,_s3,_hs2,_hD,hz2,hy2,he2,_tail2⟩ := overflow_uncons tail1
  obtain ⟨hAshape,hAlower⟩ := growing_source_balance
    7 7 1 A z0 z1 (by decide) (by decide) (by decide)
    hA hz0 hz1 hy0 he0 hy1
  have hz00 : z0=0 := by
    by_cases hz : z0=0
    · exact hz
    · have hz01 : z0=1 := by omega
      have hprev : SevenColumn.lowDigit 16 z1≤7 := by
        have hc : z1=0 ∨ z1=1 := by omega
        rcases hc with rfl | rfl <;> decide +kernel
      have hnext : SevenColumn.lowDigit B 1<10 := by
        change (B+1)%10<10
        exact Nat.mod_lt _ (by decide)
      have hem := he1
      rw [hAlower,hAshape,hz01] at hem
      change 17=SevenColumn.lowDigit B 1+SevenColumn.lowDigit 16 z1 at hem
      omega
  have hA7 : A=7 := by omega
  rw [hAlower,hz00,hA7] at he1
  have hseven : SevenColumn.lowDigit 7 z1=7+z1 := by
    change (7+z1)%10=7+z1
    exact Nat.mod_eq_of_lt (by omega)
  have hBdigit : SevenColumn.lowDigit B 0<10 := by
    change (B+0)%10<10
    exact Nat.mod_lt _ (by decide)
  have hz11 : z1=1 := by omega
  have hBmod : SevenColumn.lowDigit B 0=9 := by omega
  have hB9 : B=9 := by
    unfold SevenColumn.lowDigit at hBmod
    omega
  have hz21 : z2=1 := by
    rw [hB9,hz11] at hy2
    unfold SevenColumn.carry at hy2
    omega
  have hB0 : SevenColumn.carry B 0=0 := by
    rw [hB9]
    all_goals decide +kernel
  have hBzero : SevenColumn.lowDigit B z2=0 := by
    rw [hB9,hz21]
    all_goals decide +kernel
  rw [hAlower,hz00,hB0,hBzero,Nat.add_zero] at he2
  have hDdigit : SevenColumn.lowDigit D 0<10 := by
    change (D+0)%10<10
    exact Nat.mod_lt _ (by decide)
  omega

theorem actual_seven_fourteen_seventeen_large_fourth_impossible
    (t L C : Nat) (d : Nat → Nat) (hL : 6≤L) (hC : 10≤C)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[7,14,17,C]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[7,14,17,C] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hip
    by_cases ho : DecimalDigits.carry q K=0
    · exact ho
    · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      have ho1 : DecimalDigits.carry q K=1 := by omega
      obtain ⟨_hq0,htail⟩ := growing_four_frame
        7 14 17 C (by decide) (by decide) q K ha hK ho1 hip
      have hupper := growing_seven_fourteen_seventeen_upper C _ htail
      omega
  obtain ⟨e,K,he,hKL,hno⟩ :=
    (threeLargeSecondAccepted% actual_nongrowing_four_relation)
      t L 7 14 17 C d (by omega) hd hp hmode
  obtain ⟨A,z,s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=3 ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 7 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,w,s2,hs1,hB,hw,hy1,he1,_tail1⟩ := nongrowing_uncons tail0
  have h1 : B=17 ∧ w=0 ∧ SevenColumn.carry B 0=1 := by
    simpa using nongrowing_inverse_unique 14 B 0 1 w
      (by decide) (by decide) (by decide) hB (by decide) hw hy1 he1
  have hs : wordPrefix (columnSum e K) 4=3::17::s2 := by
    rw [hs0,hs1,h0.1,h1.1]
  have hefirst : columnSum e K 0=3 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hs
  have hesecond : columnSum e K 1=17 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hs
  have heprefix : wordPrefix (columnSum e K) 2=[3,17] := by
    change [columnSum e K 0,columnSum e K 1]=[3,17]
    rw [hefirst,hesecond]
  exact actual_three_large_second_impossible (t-1) K 17 e
    (by omega) (by decide) he heprefix

private theorem fifteen_nine_sixteen_nongrowing_source
    (D : Nat) (s : List Nat) (hD : 0<D)
    (h : NoOverflow [15,9,16,D] s 0 0) :
    (∃ rest, s=7::9::18::rest) ∨
    ∃ E, 10≤E ∧ s=[7,14,17,E] := by
  obtain ⟨A,z,s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=7 ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 15 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,w,s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := (positiveFourthNine% nine_zero_one_complete_sources)
    B w hB hw hy1 he1
  rcases h1 with ⟨hB9,hw1,hlow⟩ | ⟨hB14,hw1,hlow⟩
  · rw [hlow,hw1] at tail1
    obtain ⟨C,v,s3,hs2,hC,hv,hy2,he2,_tail2⟩ := nongrowing_uncons tail1
    have h2 : C=18 ∧ v=0 ∧ SevenColumn.carry C 0=1 := by
      simpa using nongrowing_inverse_unique 16 C 0 1 v
        (by decide) (by decide) (by decide) hC (by decide) hv hy2 he2
    refine Or.inl ⟨s3,?_⟩
    rw [hs0,hs1,hs2,h0.1,hB9,h2.1]
  · rw [hlow,hw1] at tail1
    obtain ⟨C,v,s3,hs2,hC,hv,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 : C=17 ∧ v=1 ∧ SevenColumn.carry C 1=1 := by
      simpa using nongrowing_inverse_unique 16 C 1 1 v
        (by decide) (by decide) (by decide) hC (by decide) hv hy2 he2
    rw [h2.2.2,h2.2.1] at tail2
    obtain ⟨E,r,s4,hs3,_hE,hr,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have hE10 : 10≤E := by
      have hcarry := hy3
      unfold SevenColumn.carry at hcarry
      have hEge : 9≤E := by omega
      by_cases hE9 : E=9
      · have hr1 : r=1 := by omega
        have hem := he3
        rw [hE9,hr1] at hem
        change D=0 at hem
        omega
      · omega
    have hs4 : s4=[] := by
      cases tail3 <;> rfl
    refine Or.inr ⟨E,hE10,?_⟩
    rw [hs0,hs1,hs2,hs3,hs4,h0.1,hB14,h2.1]

theorem actual_fifteen_nine_sixteen_positive_fourth_impossible
    (t L B : Nat) (d : Nat → Nat) (hL : 6≤L) (hB : 0<B)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[15,9,16,B]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[15,9,16,B] →
      DecimalDigits.carry q K=0 := by
    intro q K ha _hK hip
    have hhead : nextColumns q K 0=15 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) hip
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨e,K,he,hKL,hno⟩ :=
    (threeLargeSecondAccepted% actual_nongrowing_four_relation)
      t L 15 9 16 B d (by omega) hd hp hmode
  rcases fifteen_nine_sixteen_nongrowing_source B _ hB hno with
    ⟨rest,hs⟩ | ⟨E,hE,hs⟩
  · have hpe := congrArg (fun xs : List Nat => xs.take 3) hs
    change wordPrefix (columnSum e K) 3=[7,9,18] at hpe
    exact actual_seven_nine_eighteen_impossible (t-1) K e
      (by omega) he hpe
  · exact actual_seven_fourteen_seventeen_large_fourth_impossible
      (t-1) K E e (by omega) hE he hs

end Actual196FifteenNineSixteenPositiveFourthObstruction

#print axioms Actual196FifteenNineSixteenPositiveFourthObstruction.actual_seven_nine_eighteen_impossible
#print axioms Actual196FifteenNineSixteenPositiveFourthObstruction.actual_seven_fourteen_seventeen_large_fourth_impossible
#print axioms Actual196FifteenNineSixteenPositiveFourthObstruction.actual_fifteen_nine_sixteen_positive_fourth_impossible
