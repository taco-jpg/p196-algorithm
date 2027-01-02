import Lean
import P196.CapActualFirstHitNineRunThirtyEightExitObstruction
import P196.Actual196FirstGrowingFifteenEThreeSevenCoupling
import P196.Actual196OriginalHighTailScalar

/-! The same actual high tail only needs q21>=15; q22 is unrestricted.
The exceptional right corner is handled with its forced pair of eighteen
columns. All reverse bits come from the same physical carry maps. -/
namespace Actual196OriginalHighTailObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization CarryHistory
open SevenColumnKernel.PalindromeBridge
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
open CapActualFirstHitNineRunFortyExitObstruction
open CapActualFirstHitNineRunThirtyEightExitObstruction
open Actual196FirstGrowingFifteenEThreeSevenCoupling

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "seventeenTwelveHighPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualFirstHitNineRunThirtyEightExitObstruction
    (`CapActualFirstHitNineRunThirtyEightExitObstruction ++ n.getId)))

private theorem final_tail_weight_violation
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 20<L)
    (h19 : q 19=17) (h20 : 12≤q 20 ∧ q 20≤13)
    (hleft : q 18=18 ∨ q 18=17 ∧ (q 17=9 ∨ 15≤q 17)) :
    ∃ j, j+1<nextWidth q L ∧
      nextColumns q L j≠9 ∧ nextColumns q L (j+1)≠9 ∧
      10≤digitWeight (nextColumns q L j)+digitWeight (nextColumns q L (j+1)) := by
  have hwidth : L≤nextWidth q L := by
    unfold nextWidth
    split <;> omega
  by_cases hmode : carry q L=0
  · have h18high : 10≤q 18 := by
      rcases hleft with h18 | ⟨h18,_⟩ <;> omega
    have hl19 := (fortyExitPrior% high_forward_carry) q L 18 ha (by omega) h18high
    have hl20 := (fortyExitPrior% high_forward_carry) q L 19 ha (by omega) (by omega)
    simp only [Nat.reduceAdd] at hl19 hl20
    have hr19 := (seventeenTwelveHighPrior% reverse_high_cell) q L 20 ha (by omega) (by omega)
    have he19 := folded_emission_no_overflow q L 19 (by omega) ha.2.2.2.1 hmode
    rw [show L-1-19=L-20 by omega,h19,hl19,hr19] at he19
    have hv19 : nextColumns q L 19=16 := by
      simpa only [Nat.reduceAdd,Nat.reduceMod] using he19
    have hr20 := carry_bounded q L ha.2.2.1 (L-1-20) (by omega)
    have he20 := folded_emission_no_overflow q L 20 (by omega) ha.2.2.2.1 hmode
    rw [hl20] at he20
    have hv20 : 5≤nextColumns q L 20 ∧ nextColumns q L 20≤8 := by omega
    refine ⟨19,by omega,?_,?_,?_⟩
    · simpa only [hv19] using (show (16:Nat)≠9 by decide)
    · change nextColumns q L 20≠9
      omega
    · change 10≤digitWeight (nextColumns q L 19)+digitWeight (nextColumns q L 20)
      rw [hv19]
      unfold digitWeight
      omega
  · have hmode1 : carry q L=1 := by
      have hb := carry_bounded q L ha.2.2.1 L (by omega)
      omega
    rcases hleft with h18 | ⟨h18,h17⟩
    · have he19 := ordinary_adjacent_emission q L 18 ha hmode1 (by omega)
        (by omega) (by simpa only [Nat.reduceAdd] using (show q 19≠9 by omega))
      have he20 := ordinary_adjacent_emission q L 19 ha hmode1 (by omega)
        (by omega) (by simpa only [Nat.reduceAdd] using (show q 20≠9 by omega))
      have hv19 : nextColumns q L 19=17 := by
        simpa only [Nat.reduceAdd,h18,h19,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he19
      have hv20 : 11≤nextColumns q L 20 ∧ nextColumns q L 20≤12 := by
        simp only [Nat.reduceAdd,h19,digitWeight,Nat.reduceMod,Nat.reduceDiv] at he20
        omega
      refine ⟨19,by omega,?_,?_,?_⟩
      · simpa only [hv19] using (show (17:Nat)≠9 by decide)
      · change nextColumns q L 20≠9
        omega
      · change 10≤digitWeight (nextColumns q L 19)+digitWeight (nextColumns q L 20)
        rw [hv19]
        unfold digitWeight
        omega
    · have he19 := ordinary_adjacent_emission q L 18 ha hmode1 (by omega)
        (by omega) (by simpa only [Nat.reduceAdd] using (show q 19≠9 by omega))
      have hv19 : nextColumns q L 19=16 := by
        simpa only [Nat.reduceAdd,h18,h19,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he19
      rcases h17 with h17 | h17
      · have hl18 := carry_bounded q L ha.2.2.1 18 (by omega)
        have hr18 := (seventeenTwelveHighPrior% reverse_high_cell) q L 18 ha (by omega) (by omega)
        have he18 := (eThreeSevenFolded% growing_emission) q L 18 ha
          (by omega) (by decide) hmode1
        change nextColumns q L 18=(q 18+carry q 18)%10+
          (q 17+carry q (L-18))%10 at he18
        rw [h18,h17,hr18] at he18
        have hv18 : 7≤nextColumns q L 18 ∧ nextColumns q L 18≤8 := by omega
        refine ⟨18,by omega,?_,?_,?_⟩
        · omega
        · simpa only [Nat.reduceAdd,hv19] using (show (16:Nat)≠9 by decide)
        · change 10≤digitWeight (nextColumns q L 18)+digitWeight (nextColumns q L 19)
          rw [hv19]
          unfold digitWeight
          omega
      · have hb17 := ha.2.2.1 17 (by omega)
        have he18 := ordinary_adjacent_emission q L 17 ha hmode1 (by omega)
          (by omega) (by simpa only [Nat.reduceAdd] using (show q 18≠9 by omega))
        have hv18 : 14≤nextColumns q L 18 ∧ nextColumns q L 18≤17 := by
          simp only [Nat.reduceAdd,h18,digitWeight,Nat.reduceMod,Nat.reduceDiv] at he18
          omega
        refine ⟨18,by omega,?_,?_,?_⟩
        · omega
        · simpa only [Nat.reduceAdd,hv19] using (show (16:Nat)≠9 by decide)
        · change 10≤digitWeight (nextColumns q L 18)+digitWeight (nextColumns q L 19)
          rw [hv19]
          unfold digitWeight
          omega

private theorem high_pair_final_weight_violation
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 22<L)
    (h20 : q 20=11) (h21 : q 21=18) (h22 : q 22=18) :
    ∃ j, j+1<nextWidth q L ∧
      nextColumns q L j≠9 ∧ nextColumns q L (j+1)≠9 ∧
      10≤digitWeight (nextColumns q L j)+digitWeight (nextColumns q L (j+1)) := by
  have hwidth : L≤nextWidth q L := by
    unfold nextWidth
    split <;> omega
  by_cases hmode : carry q L=0
  · have hl21 := (fortyExitPrior% high_forward_carry) q L 20 ha (by omega) (by omega)
    have hl22 := (fortyExitPrior% high_forward_carry) q L 21 ha (by omega) (by omega)
    simp only [Nat.reduceAdd] at hl21 hl22
    have hr21 := (seventeenTwelveHighPrior% reverse_high_cell) q L 22 ha (by omega) (by omega)
    have he21 := folded_emission_no_overflow q L 21 (by omega) ha.2.2.2.1 hmode
    rw [show L-1-21=L-22 by omega,h21,hl21,hr21] at he21
    have hv21 : nextColumns q L 21=18 := by
      simpa only [Nat.reduceAdd,Nat.reduceMod] using he21
    have hr22 := carry_bounded q L ha.2.2.1 (L-1-22) (by omega)
    have he22 := folded_emission_no_overflow q L 22 (by omega) ha.2.2.2.1 hmode
    rw [h22,hl22] at he22
    have hv22 : 17≤nextColumns q L 22 ∧ nextColumns q L 22≤18 := by omega
    refine ⟨21,by omega,?_,?_,?_⟩
    · omega
    · change nextColumns q L 22≠9
      omega
    · change 10≤digitWeight (nextColumns q L 21)+digitWeight (nextColumns q L 22)
      rw [hv21]
      unfold digitWeight
      omega
  · have hmode1 : carry q L=1 := by
      have hb := carry_bounded q L ha.2.2.1 L (by omega)
      omega
    have he21 := ordinary_adjacent_emission q L 20 ha hmode1 (by omega)
      (by omega) (by simpa only [Nat.reduceAdd] using (show q 21≠9 by omega))
    have he22 := ordinary_adjacent_emission q L 21 ha hmode1 (by omega)
      (by omega) (by simpa only [Nat.reduceAdd] using (show q 22≠9 by omega))
    have hv21 : nextColumns q L 21=11 := by
      simpa only [Nat.reduceAdd,h20,h21,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he21
    have hv22 : nextColumns q L 22=18 := by
      simpa only [Nat.reduceAdd,h21,h22,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he22
    refine ⟨21,by omega,?_,?_,?_⟩
    · omega
    · change nextColumns q L 22≠9
      omega
    · simpa only [Nat.reduceAdd,hv21,hv22,digitWeight,Nat.reduceMod,Nat.reduceDiv]
        using (show (10:Nat)≤11 by decide)


private theorem three_nongrowing_tail
    (y : Nat → Nat) (K : Nat) (hy : Admissible K y) (hK : 22<K)
    (hy0 : y 0=1) (hy17 : y 17=16) (hy18 : y 18=18)
    (hy19 : y 19=18) (hy20 : y 20=15) (hy21 : 12≤y 21 ∧ y 21≤15)
    (hy22 : y 21=14 → 7≤y 22) :
    (iterPairs y K 3).1=K ∧
      (iterPairs y K 3).2 19=17 ∧
      ((iterPairs y K 3).2 20=12 ∨ (iterPairs y K 3).2 20=13 ∨
        (iterPairs y K 3).2 20=11 ∧ (iterPairs y K 3).2 21=18 ∧
          (iterPairs y K 3).2 22=18) ∧
      ((iterPairs y K 3).2 18=18 ∨
        (iterPairs y K 3).2 18=17 ∧
          ((iterPairs y K 3).2 17=9 ∨ 15≤(iterPairs y K 3).2 17)) := by
  let z := nextColumns y K
  have hmy : carry y K=0 := outer_small_no_overflow y K hy (by omega)
  have hwy : nextWidth y K=K := by simp only [nextWidth,hmy,if_pos]
  have hz : Admissible K z := by
    have h := admissible_next y K hy
    rw [hwy] at h
    exact h
  have hz0 : z 0≤3 := by
    have h := (fortyExitPrior% nongrowing_small_head) y K 1 hy hmy (by omega) (by decide)
    change z 0≤3 at h
    exact h
  have hz17 : 13≤z 17 ∧ z 17≤14 := by
    have hl := carry_bounded y K hy.2.2.1 17 (by omega)
    have hr := (seventeenTwelveHighPrior% reverse_high_cell) y K 18 hy (by omega) (by omega)
    have he := folded_emission_no_overflow y K 17 (by omega) hy.2.2.2.1 hmy
    rw [show K-1-17=K-18 by omega,hy17,hr] at he
    change 13≤nextColumns y K 17 ∧ nextColumns y K 17≤14
    omega
  have hz18 : z 18=18 := by
    exact (fortyExitPrior% nongrowing_eighteen_cell) y K 18 hy hmy (by decide)
      (by omega)
      (by simpa only [Nat.reduceSub] using (show 10≤y 17 by omega))
      hy18
      (by simpa only [Nat.reduceAdd] using (show 10≤y 19 by omega))
  have hz19 : z 19=18 := by
    exact (fortyExitPrior% nongrowing_eighteen_cell) y K 19 hy hmy (by decide)
      (by omega)
      (by simpa only [Nat.reduceSub] using (show 10≤y 18 by omega))
      hy19
      (by simpa only [Nat.reduceAdd] using (show 10≤y 20 by omega))
  have hz20 : z 20=12 := by
    have hl := (fortyExitPrior% high_forward_carry) y K 19 hy (by omega) (by omega)
    have hr := (seventeenTwelveHighPrior% reverse_high_cell) y K 21 hy (by omega) (by omega)
    simp only [Nat.reduceAdd] at hl
    have he := folded_emission_no_overflow y K 20 (by omega) hy.2.2.2.1 hmy
    rw [show K-1-20=K-21 by omega,hy20,hl,hr] at he
    simpa only [z,Nat.reduceAdd,Nat.reduceMod] using he
  have hry22 : carry y (K-22)=(y 22+carry y (K-23))/10 := by
    have h := (folded_carry_transition y K 22 (by omega) hy.2.2.2.1).2
    simpa only [show K-1-22=K-23 by omega] using h
  have hz21 : z 21=(y 21+1)%10+(y 21+carry y (K-22))%10 := by
    have hl := (fortyExitPrior% high_forward_carry) y K 20 hy (by omega) (by omega)
    simp only [Nat.reduceAdd] at hl
    have he := folded_emission_no_overflow y K 21 (by omega) hy.2.2.2.1 hmy
    rw [show K-1-21=K-22 by omega,hl] at he
    exact he
  have hz21range : 5≤z 21 ∧ z 21≤12 := by
    have hr := carry_bounded y K hy.2.2.1 (K-22) (by omega)
    omega
  have hz22 : z 22=(y 22+1)%10+(y 22+carry y (K-23))%10 := by
    have hl := (fortyExitPrior% high_forward_carry) y K 21 hy (by omega) (by omega)
    simp only [Nat.reduceAdd] at hl
    have he := folded_emission_no_overflow y K 22 (by omega) hy.2.2.2.1 hmy
    rw [show K-1-22=K-23 by omega,hl] at he
    exact he
  let w := nextColumns z K
  have hmz : carry z K=0 := outer_small_no_overflow z K hz (by omega)
  have hwz : nextWidth z K=K := by simp only [nextWidth,hmz,if_pos]
  have hw : Admissible K w := by
    have h := admissible_next z K hz
    rw [hwz] at h
    exact h
  have hw0 : w 0≤7 := by
    have h := (fortyExitPrior% nongrowing_small_head) z K 3 hz hmz hz0 (by decide)
    change w 0≤7 at h
    exact h
  have hw17 : 7≤w 17 ∧ w 17≤10 := by
    have hl := carry_bounded z K hz.2.2.1 17 (by omega)
    have hr := (seventeenTwelveHighPrior% reverse_high_cell) z K 18 hz (by omega) (by omega)
    have he := folded_emission_no_overflow z K 17 (by omega) hz.2.2.2.1 hmz
    rw [show K-1-17=K-18 by omega,hr] at he
    change 7≤nextColumns z K 17 ∧ nextColumns z K 17≤10
    omega
  have hw18 : w 18=18 := by
    exact (fortyExitPrior% nongrowing_eighteen_cell) z K 18 hz hmz (by decide)
      (by omega)
      (by simpa only [Nat.reduceSub] using (show 10≤z 17 by omega))
      hz18
      (by simpa only [Nat.reduceAdd] using (show 10≤z 19 by omega))
  have hw19 : w 19=18 := by
    exact (fortyExitPrior% nongrowing_eighteen_cell) z K 19 hz hmz (by decide)
      (by omega)
      (by simpa only [Nat.reduceSub] using (show 10≤z 18 by omega))
      hz19
      (by simpa only [Nat.reduceAdd] using (show 10≤z 20 by omega))
  have hrz22 : carry z (K-22)=(z 22+carry z (K-23))/10 := by
    have h := (folded_carry_transition z K 22 (by omega) hz.2.2.2.1).2
    simpa only [show K-1-22=K-23 by omega] using h
  have hrz21 : carry z (K-21)=(z 21+carry z (K-22))/10 := by
    have h := (folded_carry_transition z K 21 (by omega) hz.2.2.2.1).2
    simpa only [show K-1-21=K-22 by omega] using h
  have hw20 : w 20=5+carry z (K-21) := by
    have hl := (fortyExitPrior% high_forward_carry) z K 19 hz (by omega) (by omega)
    have hr := carry_bounded z K hz.2.2.1 (K-21) (by omega)
    simp only [Nat.reduceAdd] at hl
    have he := folded_emission_no_overflow z K 20 (by omega) hz.2.2.2.1 hmz
    rw [show K-1-20=K-21 by omega,hz20,hl] at he
    change nextColumns z K 20=5+carry z (K-21)
    omega
  have hw20range : 5≤w 20 ∧ w 20≤6 := by
    have hr := carry_bounded z K hz.2.2.1 (K-21) (by omega)
    omega
  have hlz21 : carry z 21=1 := by
    have h := (fortyExitPrior% high_forward_carry) z K 20 hz (by omega) (by omega)
    simpa only [Nat.reduceAdd] using h
  have hw21 : w 21=(z 21+1)%10+(z 21+carry z (K-22))%10 := by
    have he := folded_emission_no_overflow z K 21 (by omega) hz.2.2.2.1 hmz
    rw [show K-1-21=K-22 by omega,hlz21] at he
    exact he
  have hlz22 : carry z 22=(z 21+1)/10 := by
    change (z 21+carry z 21)/10=(z 21+1)/10
    rw [hlz21]
  have hw22 : w 22=(z 22+(z 21+1)/10)%10+(z 22+carry z (K-23))%10 := by
    have he := folded_emission_no_overflow z K 22 (by omega) hz.2.2.2.1 hmz
    rw [show K-1-22=K-23 by omega,hlz22] at he
    exact he
  let u := nextColumns w K
  have hmw : carry w K=0 := outer_small_no_overflow w K hw (by omega)
  have hww : nextWidth w K=K := by simp only [nextWidth,hmw,if_pos]
  have hu19 : u 19=17 := by
    have hl := (fortyExitPrior% high_forward_carry) w K 18 hw (by omega) (by omega)
    have hr := (seventeenTwelveHighPrior% reverse_small_cell) w K 20 hw (by omega) (by omega)
    simp only [Nat.reduceAdd] at hl
    have he := folded_emission_no_overflow w K 19 (by omega) hw.2.2.2.1 hmw
    rw [show K-1-19=K-20 by omega,hw19,hl,hr] at he
    simpa only [u,Nat.reduceAdd,Nat.reduceMod] using he
  have hrw22 : carry w (K-22)=(w 22+carry w (K-23))/10 := by
    have h := (folded_carry_transition w K 22 (by omega) hw.2.2.2.1).2
    simpa only [show K-1-22=K-23 by omega] using h
  have hrw21 : carry w (K-21)=(w 21+carry w (K-22))/10 := by
    have h := (folded_carry_transition w K 21 (by omega) hw.2.2.2.1).2
    simpa only [show K-1-21=K-22 by omega] using h
  have hu20 : u 20=2*w 20+1+carry w (K-21) := by
    have hl := (fortyExitPrior% high_forward_carry) w K 19 hw (by omega) (by omega)
    have hr := carry_bounded w K hw.2.2.1 (K-21) (by omega)
    simp only [Nat.reduceAdd] at hl
    have he := folded_emission_no_overflow w K 20 (by omega) hw.2.2.2.1 hmw
    rw [show K-1-20=K-21 by omega,hl] at he
    change nextColumns w K 20=2*w 20+1+carry w (K-21)
    omega
  have hlw21 : carry w 21=0 := by
    have hb := carry_bounded w K hw.2.2.1 20 (by omega)
    change (w 20+carry w 20)/10=0
    omega
  have hu21 : u 21=w 21%10+(w 21+carry w (K-22))%10 := by
    have he := folded_emission_no_overflow w K 21 (by omega) hw.2.2.2.1 hmw
    rw [show K-1-21=K-22 by omega,hlw21] at he
    simpa only [Nat.add_zero] using he
  have hlw22 : carry w 22=w 21/10 := by
    change (w 21+carry w 21)/10=w 21/10
    rw [hlw21,Nat.add_zero]
  have hu22 : u 22=(w 22+w 21/10)%10+(w 22+carry w (K-23))%10 := by
    have he := folded_emission_no_overflow w K 22 (by omega) hw.2.2.2.1 hmw
    rw [show K-1-22=K-23 by omega,hlw22] at he
    exact he
  have hrightValues :
      Actual196OriginalHighTailScalar.rightTail (y 21) (y 22)
        (carry y (K-23)) (carry z (K-23)) (carry w (K-23)) =
      (u 20,u 21,u 22) := by
    dsimp only [Actual196OriginalHighTailScalar.rightTail]
    rw [← hry22,← hz21,← hz22,← hrz22,← hrz21,← hw20,
      ← hw21,← hw22,← hrw22,← hrw21,← hu20,← hu21,← hu22]
  have hright : u 20=12 ∨ u 20=13 ∨ u 20=11 ∧ u 21=18 ∧ u 22=18 := by
    have hy22bound := hy.2.2.1 22 (by omega)
    have hry23 := carry_bounded y K hy.2.2.1 (K-23) (by omega)
    have hrz23 := carry_bounded z K hz.2.2.1 (K-23) (by omega)
    have hrw23 := carry_bounded w K hw.2.2.1 (K-23) (by omega)
    have h := Actual196OriginalHighTailScalar.three_nongrowing_right_restriction
      (y 21) (y 22) (carry y (K-23)) (carry z (K-23)) (carry w (K-23))
      hy21.1 hy21.2 hy22bound (by omega) (by omega) (by omega) hy22
    simpa only [hrightValues] using h
  have hl18 := carry_bounded w K hw.2.2.1 18 (by omega)
  have hu18 : u 18=17+carry w 18 := by
    have hr := (seventeenTwelveHighPrior% reverse_high_cell) w K 19 hw (by omega) (by omega)
    have he := folded_emission_no_overflow w K 18 (by omega) hw.2.2.2.1 hmw
    rw [show K-1-18=K-19 by omega,hw18,hr] at he
    change nextColumns w K 18=17+carry w 18
    omega
  have huleft : u 18=18 ∨ u 18=17 ∧ (u 17=9 ∨ 15≤u 17) := by
    by_cases hu18high : u 18=18
    · exact Or.inl hu18high
    · have hu18low : u 18=17 := by omega
      have hcarry18 : carry w 18=0 := by omega
      have hl17 := carry_bounded w K hw.2.2.1 17 (by omega)
      have hc18 : carry w 18=(w 17+carry w 17)/10 := by rfl
      have hw17upper : w 17≤9 := by omega
      have hr := (seventeenTwelveHighPrior% reverse_high_cell) w K 18 hw (by omega) (by omega)
      have he := folded_emission_no_overflow w K 17 (by omega) hw.2.2.2.1 hmw
      rw [show K-1-17=K-18 by omega,hr] at he
      refine Or.inr ⟨hu18low,?_⟩
      by_cases h9 : w 17=9
      · have hc17 : carry w 17=0 := by omega
        left
        simpa only [u,h9,hc17,Nat.reduceAdd,Nat.reduceMod] using he
      · right
        change 15≤nextColumns w K 17
        omega
  have hiter1 : iterPairs y K 1=(K,z) := by
    change (nextWidth y K,nextColumns y K)=(K,z)
    rw [hwy]
  have hiter2 : iterPairs y K 2=(K,w) := by
    change (nextWidth (iterPairs y K 1).2 (iterPairs y K 1).1,
      nextColumns (iterPairs y K 1).2 (iterPairs y K 1).1)=(K,w)
    rw [hiter1]
    change (nextWidth z K,nextColumns z K)=(K,w)
    rw [hwz]
  have hiter3 : iterPairs y K 3=(K,u) := by
    change (nextWidth (iterPairs y K 2).2 (iterPairs y K 2).1,
      nextColumns (iterPairs y K 2).2 (iterPairs y K 2).1)=(K,u)
    rw [hiter2]
    change (nextWidth w K,nextColumns w K)=(K,u)
    rw [hww]
  rw [hiter3]
  exact ⟨rfl,hu19,hright,huleft⟩

private theorem four_step_tail
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 22<L)
    (h0 : q 0=10) (h16 : q 16=7) (h17 : q 17=18)
    (h18 : q 18=18) (h19 : q 19=18) (h20 : q 20=6)
    (h21 : 15≤q 21) :
    (iterPairs q L 4).1=L+1 ∧
      (iterPairs q L 4).2 19=17 ∧
      ((iterPairs q L 4).2 20=12 ∨ (iterPairs q L 4).2 20=13 ∨
        (iterPairs q L 4).2 20=11 ∧ (iterPairs q L 4).2 21=18 ∧
          (iterPairs q L 4).2 22=18) ∧
      ((iterPairs q L 4).2 18=18 ∨
        (iterPairs q L 4).2 18=17 ∧
          ((iterPairs q L 4).2 17=9 ∨ 15≤(iterPairs q L 4).2 17)) := by
  let K := L+1
  let y := nextColumns q L
  have hmode : carry q L=1 :=
    OverflowNormalizationNine.outer_large_overflow q L ha (by omega)
  have hwidth : nextWidth q L=K := by
    simp only [nextWidth,hmode,if_neg (show (1:Nat)≠0 by decide),K]
  have hy : Admissible K y := by
    have h := admissible_next q L ha
    rw [hwidth] at h
    exact h
  have hK : 22<K := by dsimp [K]; omega
  have hy0 : y 0=1 := by
    have hfirst := (fortyExitPrior% high_forward_carry) q L 0 ha
      (by omega) (by omega)
    simp only [Nat.reduceAdd] at hfirst
    have he := next_column_overflow_outer q L ha.1 hmode
    rw [h0,hfirst] at he
    change nextColumns q L 0=1
    omega
  have hy17 : y 17=16 := by
    have he := ordinary_adjacent_emission q L 16 ha hmode (by omega)
      (by omega) (by simpa only [Nat.reduceAdd] using (show q 17≠9 by omega))
    simpa only [y,Nat.reduceAdd,h16,h17,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hy18 : y 18=18 := by
    have he := ordinary_adjacent_emission q L 17 ha hmode (by omega)
      (by omega) (by simpa only [Nat.reduceAdd] using (show q 18≠9 by omega))
    simpa only [y,Nat.reduceAdd,h17,h18,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hy19 : y 19=18 := by
    have he := ordinary_adjacent_emission q L 18 ha hmode (by omega)
      (by omega) (by simpa only [Nat.reduceAdd] using (show q 19≠9 by omega))
    simpa only [y,Nat.reduceAdd,h18,h19,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hy20 : y 20=15 := by
    have he := ordinary_adjacent_emission q L 19 ha hmode (by omega)
      (by omega) (by simpa only [Nat.reduceAdd] using (show q 20≠9 by omega))
    simpa only [y,Nat.reduceAdd,h19,h20,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hq21bound := ha.2.2.1 21 (by omega)
  have hy21eq : y 21=6+digitWeight (q 21) := by
    have he := ordinary_adjacent_emission q L 20 ha hmode (by omega)
      (by omega) (by simpa only [Nat.reduceAdd] using (show q 21≠9 by omega))
    simpa only [y,Nat.reduceAdd,h20,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hy21 : 12≤y 21 ∧ y 21≤15 := by
    have he := hy21eq
    unfold digitWeight at he
    omega
  have hy22 : y 21=14 → 7≤y 22 := by
    intro hy21fourteen
    have hq21 : q 21=17 := by
      have he := hy21eq
      unfold digitWeight at he
      omega
    have hl := (fortyExitPrior% high_forward_carry) q L 21 ha (by omega) (by omega)
    simp only [Nat.reduceAdd] at hl
    have hr := carry_bounded q L ha.2.2.1 (L-22) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 22 ha
      (by omega) (by decide) hmode
    change nextColumns q L 22=(q 22+carry q 22)%10+
      (q 21+carry q (L-22))%10 at he
    rw [hq21,hl] at he
    change 7≤nextColumns q L 22
    omega
  have htail := three_nongrowing_tail y K hy hK hy0 hy17 hy18 hy19 hy20 hy21 hy22
  have hiter : iterPairs q L 4=iterPairs y K 3 := by
    simp only [iterPairs,hwidth,y]
  rw [hiter]
  exact htail

private theorem four_step_weight_violation
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 22<L)
    (h0 : q 0=10) (h16 : q 16=7) (h17 : q 17=18)
    (h18 : q 18=18) (h19 : q 19=18) (h20 : q 20=6)
    (h21 : 15≤q 21) :
    ∃ j, j+1<(iterPairs q L 5).1 ∧
      (iterPairs q L 5).2 j≠9 ∧ (iterPairs q L 5).2 (j+1)≠9 ∧
      10≤digitWeight ((iterPairs q L 5).2 j)+
        digitWeight ((iterPairs q L 5).2 (j+1)) := by
  obtain ⟨hw,h19u,hright,hleft⟩ :=
    four_step_tail q L ha hL h0 h16 h17 h18 h19 h20 h21
  have ha4 := iterPairs_admissible q L 4 ha
  have h22uWidth : 22<(iterPairs q L 4).1 := by rw [hw]; omega
  rcases hright with h12 | h13 | ⟨h11,h21u,h22u⟩
  · exact final_tail_weight_violation (iterPairs q L 4).2
      (iterPairs q L 4).1 ha4 (by omega) h19u (by omega) hleft
  · exact final_tail_weight_violation (iterPairs q L 4).2
      (iterPairs q L 4).1 ha4 (by omega) h19u (by omega) hleft
  · exact high_pair_final_weight_violation (iterPairs q L 4).2
      (iterPairs q L 4).1 ha4 h22uWidth h11 h21u h22u


theorem four_step_final_mode_impossible
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 22<L)
    (h0 : q 0=10) (h16 : q 16=7) (h17 : q 17=18)
    (h18 : q 18=18) (h19 : q 19=18) (h20 : q 20=6)
    (h21 : 15≤q 21)
    (hlow : GrowingLow (iterPairs q L 5).2 (iterPairs q L 5).1) : False := by
  obtain ⟨j,hj,hx,hy,hlarge⟩ :=
    four_step_weight_violation q L ha hL h0 h16 h17 h18 h19 h20 h21
  have hsmall := growing_low_ordinary_weight_bound (iterPairs q L 5).2
    (iterPairs q L 5).1 j (iterPairs_admissible q L 5 ha) hlow hj hx hy
  omega

theorem original_five_step_high_tail_impossible
    (tau W F t L : Nat) (g final x : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (hx : Canonical (orbit 196 t) x L) (htime : t+5=tau-1) (hL : 22<L)
    (h0 : columnSum x L 0=10) (h16 : columnSum x L 16=7)
    (h17 : columnSum x L 17=18) (h18 : columnSum x L 18=18)
    (h19 : columnSum x L 19=18) (h20 : columnSum x L 20=6)
    (h21 : 15≤columnSum x L 21) : False := by
  have ha := canonical_admissible (orbit 196 t) x L hx
  obtain ⟨j,hj,hj0,hj1,hlarge⟩ :=
    four_step_weight_violation (columnSum x L) L ha hL
      h0 h16 h17 h18 h19 h20 h21
  obtain ⟨u,hu,hrep⟩ := iterPairs_representation (orbit 196 t) x
    (columnSum x L) L 5 hx (fun _ _ => rfl)
  have huActual : Canonical (orbit 196 (tau-1)) u
      (iterPairs (columnSum x L) L 5).1 := by
    rw [← LychrelCertificates.orbit_add,htime] at hu
    exact hu
  obtain ⟨hwidth,hdigits⟩ := canonical_unique huActual segment0.incoming
  have hrepW := hrep
  have hdigitsW := hdigits
  rw [hwidth] at hrepW hdigitsW
  have hcolumns : ∀ n, n<W →
      (iterPairs (columnSum x L) L 5).2 n=columnSum g W n := by
    intro n hn
    rw [← hrepW n hn]
    simp only [columnSum,reflected]
    rw [hdigitsW n hn,hdigitsW (W-1-n) (by omega)]
  have hjW : j+1<W := by rw [hwidth] at hj; exact hj
  have hj0W : columnSum g W j≠9 := by
    rw [← hcolumns j (by omega)]
    exact hj0
  have hj1W : columnSum g W (j+1)≠9 := by
    rw [← hcolumns (j+1) hjW]
    exact hj1
  have hlargeW : 10≤digitWeight (columnSum g W j)+
      digitWeight (columnSum g W (j+1)) := by
    rw [← hcolumns j (by omega),← hcolumns (j+1) hjW]
    exact hlarge
  exact first_hit_k1_weight_violation_impossible tau W F j g final
    segment0 hjW hj0W hj1W hlargeW

#print axioms Actual196OriginalHighTailObstruction.four_step_final_mode_impossible
#print axioms Actual196OriginalHighTailObstruction.original_five_step_high_tail_impossible

end Actual196OriginalHighTailObstruction
