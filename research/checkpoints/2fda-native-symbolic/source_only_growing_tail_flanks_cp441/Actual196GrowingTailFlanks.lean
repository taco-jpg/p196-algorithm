import P196.Actual196OneGrowthFirstHitWord

namespace Actual196GrowingTailFlanks
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization CarryHistory
open SevenColumnKernel.PalindromeBridge
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Flank constraints on the retained growing tail. The predecessor weight
restriction is explicit: this module needs no unverified CP439 import.
The guards include the two additional columns used on the right. -/
theorem growing_tail_flank_constraints
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 22<L)
    (hg : carry q L=1) (h18 : q 18=17) (h19 : q 19=17)
    (h20 : q 20=12) (hw17 : 1≤digitWeight (q 17) ∧ digitWeight (q 17)≤3)
    (hlow : GrowingLow (nextColumns q L) (nextWidth q L)) :
    (digitWeight (q 17)=1 → q 16≠9 → 8≤digitWeight (q 16)) ∧
    (digitWeight (q 17)=3 → q 16≠9 → digitWeight (q 16)≠5) ∧
    digitWeight (q 21)≠5 ∧
    (digitWeight (q 21)=6 → q 22≠9 → 3≤digitWeight (q 22)) ∧
    nextColumns (nextColumns q L) (nextWidth q L) 20=9 := by
  have hwidth : L≤nextWidth q L := by
    unfold nextWidth
    split <;> omega
  have han := admissible_next q L ha
  have h17ne : q 17≠9 := by
    intro hn
    have hx : digitWeight (q 17)=9 := by rw [hn] <;> decide
    omega
  have he18 := ordinary_adjacent_emission q L 17 ha hg (by omega) h17ne
    (by simpa only [Nat.reduceAdd,h18] using (show (17:Nat)≠9 by decide))
  have hv18 : nextColumns q L 18=digitWeight (q 17)+8 := by
    simpa only [Nat.reduceAdd,h18,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he18
  have he19 := ordinary_adjacent_emission q L 18 ha hg (by omega)
    (by omega) (by simpa only [Nat.reduceAdd,h19] using (show (17:Nat)≠9 by decide))
  have hv19 : nextColumns q L 19=16 := by
    simpa only [Nat.reduceAdd,h18,h19,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he19
  have he20 := ordinary_adjacent_emission q L 19 ha hg (by omega)
    (by omega) (by simpa only [Nat.reduceAdd,h20] using (show (12:Nat)≠9 by decide))
  have hv20 : nextColumns q L 20=11 := by
    simpa only [Nat.reduceAdd,h19,h20,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he20
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro hw h16
    have hv : nextColumns q L 18=9 := by omega
    have hs := growing_low_nine_neighbors (nextColumns q L) (nextWidth q L)
      18 han hlow (by omega) hv
    have hp : 9≤nextColumns q L 17 := by
      rcases hs.2.2 with hz | ho
      · have hf := hz.2.2.2
        rw [show (18:Nat)+1=19 by decide,hv19] at hf
        omega
      · simpa only [Nat.reduceSub] using ho.2.2.1
    have he := ordinary_adjacent_emission q L 16 ha hg (by omega) h16
      (by simpa only [Nat.reduceAdd] using h17ne)
    rw [show (16:Nat)+1=17 by decide,hw] at he
    omega
  · intro hw h16 hw16
    have he := ordinary_adjacent_emission q L 16 ha hg (by omega) h16
      (by simpa only [Nat.reduceAdd] using h17ne)
    rw [show (16:Nat)+1=17 by decide,hw16,hw] at he
    have hv17 : nextColumns q L 17=8 := by omega
    have hv18x : nextColumns q L 18=11 := by omega
    have hs := growing_low_ordinary_weight_bound (nextColumns q L)
      (nextWidth q L) 17 han hlow (by omega) (by omega)
      (by simpa only [Nat.reduceAdd,hv18x] using (show (11:Nat)≠9 by decide))
    rw [hv17,show (17:Nat)+1=18 by decide,hv18x] at hs
    unfold digitWeight at hs
    omega
  · intro hw
    have h21 : q 21≠9 := by
      intro hn
      have hx : digitWeight (q 21)=9 := by rw [hn] <;> decide
      omega
    have he := ordinary_adjacent_emission q L 20 ha hg (by omega) (by omega)
      (by simpa only [Nat.reduceAdd] using h21)
    rw [show (20:Nat)+1=21 by decide,h20,hw] at he
    have hv21 : nextColumns q L 21=8 := by
      simpa only [digitWeight,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd] using he
    have hs := growing_low_ordinary_weight_bound (nextColumns q L)
      (nextWidth q L) 20 han hlow (by omega) (by omega)
      (by simpa only [Nat.reduceAdd,hv21] using (show (8:Nat)≠9 by decide))
    rw [hv20,show (20:Nat)+1=21 by decide,hv21] at hs
    unfold digitWeight at hs
    omega
  · intro hw h22
    have h21 : q 21≠9 := by
      intro hn
      have hx : digitWeight (q 21)=9 := by rw [hn] <;> decide
      omega
    have he := ordinary_adjacent_emission q L 20 ha hg (by omega) (by omega)
      (by simpa only [Nat.reduceAdd] using h21)
    rw [show (20:Nat)+1=21 by decide,h20,hw] at he
    have hv21 : nextColumns q L 21=9 := by
      simpa only [digitWeight,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd] using he
    have hs := growing_low_nine_neighbors (nextColumns q L) (nextWidth q L)
      21 han hlow (by omega) hv21
    have hp : 9≤nextColumns q L 22 := by
      rcases hs.2.2 with hz | ho
      · have hf := hz.2.2.1
        rw [show (21:Nat)-1=20 by decide,hv20] at hf
        omega
      · simpa only [Nat.reduceAdd] using ho.2.2.2
    have he22 := ordinary_adjacent_emission q L 21 ha hg (by omega) h21
      (by simpa only [Nat.reduceAdd] using h22)
    rw [show (21:Nat)+1=22 by decide,hw] at he22
    omega
  · have he := ordinary_adjacent_emission (nextColumns q L)
      (nextWidth q L) 19 han hlow.1 (by omega) (by omega)
      (by simpa only [Nat.reduceAdd,hv20] using (show (11:Nat)≠9 by decide))
    simpa only [Nat.reduceAdd,hv19,hv20,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he

#print axioms growing_tail_flank_constraints
end Actual196GrowingTailFlanks
