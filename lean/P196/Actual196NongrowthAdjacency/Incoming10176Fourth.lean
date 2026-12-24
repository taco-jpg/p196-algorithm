import P196.Actual196NongrowthAdjacency.Incoming1000NineBoundary

/-!
A forward restriction for the original incoming prefix10,17,6.
The same overflow row, two actual nongrowth carry tracks, and full final
small row are retained. The proof does not classify earlier predecessors.
Source-only until strict compilation, same-object replay and imported audits.
-/
namespace P196.Actual196NongrowthAdjacency.Incoming10176Fourth

open Lychrel196 DecimalDigits FoldedDecimal
open P196.Agent9.InverseFibers
open Incoming1000NineBoundary

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Correlated original incoming and post-growth fourth coefficients. -/
def FourthCases (q s : Nat → Nat) : Prop :=
  (q 3 = 8 ∧ s 3 = 14) ∨
  (q 3 = 9 ∧ (s 3 = 15 ∨ s 3 = 16)) ∨
  (q 3 = 17 ∧ s 3 = 14) ∨
  (q 3 = 18 ∧ s 3 = 15)

/-- The actual product state at cut3 is retained, with proof arguments
quantified so the statement depends only on the two physical rows. -/
def FourthConsequence (q s : Nat → Nat) (L : Nat) : Prop :=
  5 ≤ L ∧ s 2 = 14 ∧ FourthCases q s ∧
  ∀ (hb : ∀ j, j < L+1 → s j ≤ 18)
    (hc : carry s (L+1) = 0) (h3 : 3 ≤ L+1),
    profileState s (L+1) hb hc 3 h3 = 7

private theorem fourteen_from_five :
    ∀ p : ProductState, edgeB 14 5 p = true → p = 7 := by
  decide

private theorem seven_support : ∀ x : Symbol,
    outgoingB x 7 = true → x.val ∈ [14,15,16] := by
  decide

private theorem fourth_choices :
    ∀ x : Fin 19, ∀ c d : Fin 2,
      c.val = (x.val+d.val)/10 →
      x.val%10+(6+c.val)%10 ∈ [14,15,16] →
      (x.val=8 ∧ x.val%10+(6+c.val)%10=14) ∨
      (x.val=9 ∧
        (x.val%10+(6+c.val)%10=15 ∨ x.val%10+(6+c.val)%10=16)) ∨
      (x.val=17 ∧ x.val%10+(6+c.val)%10=14) ∨
      (x.val=18 ∧ x.val%10+(6+c.val)%10=15) := by
  decide

/-- Every carry in the conclusion comes from the same original full word.
No parity or first-hit assumption is needed for this necessary condition. -/
theorem incoming10176_fourth (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hg : carry q L = 1)
    (h0 : carry (nextColumns q L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hsmall : ∀ i, i < L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) i ≤ 9)
    (hq0 : q 0 = 10) (hq1 : q 1 = 17) (hq2 : q 2 = 6)
    (hs9 : nextColumns q L 1 = 9) :
    FourthConsequence q (nextColumns q L) L := by
  let s := nextColumns q L
  change carry s (L+1) = 0 at h0
  change carry (nextColumns s (L+1)) (L+1) = 0 at h1
  change (∀ i, i < L+1 →
    nextColumns (nextColumns s (L+1)) (L+1) i ≤ 9) at hsmall
  change s 1 = 9 at hs9
  change FourthConsequence q s L
  have hL5 : 5 ≤ L := by
    by_cases h3 : L = 3
    · have hsym := ha.2.2.2.1 0 ha.1
      have hsame : q 0 = q 2 := by simpa only [h3] using hsym
      omega
    · by_cases h4 : L = 4
      · have hsym := ha.2.2.2.1 1 (by omega)
        have hsame : q 1 = q 2 := by simpa only [h4] using hsym
        omega
      · omega
  have hs : Admissible (L+1) s := by
    have h := NormalizationBridge.admissible_next q L ha
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using h
  have hlo2 : carry q 2 = 1 := by
    simp only [carry, hq0, hq1, Nat.add_zero]
  have hlo3 : carry q 3 = 0 := by
    simp only [carry, hq0, hq1, hq2, Nat.add_zero]
  have hhi2 : carry q (L-2) = 0 := by
    have hb := carry_bounded q L ha.2.2.1 (L-1-2) (by omega)
    have h := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
    rw [hq2] at h
    omega
  have hd1 := folded_delay_update q L 1 (by omega) ha.2.2.2.1
  rw [show L-1-1 = L-2 by omega, hq1, hhi2] at hd1
  have he2 := folded_emission_overflow q L 2 (by omega) hg
  rw [hq2, hlo2, hd1] at he2
  have hs2 : s 2 = 14 := he2
  have h9 : ∀ j, j < 1 → s (j+1) = 9 := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst j
    exact hs9
  have hboundary := profile_nine_boundary s (L+1) hs h0 h1 hsmall
    1 (by decide) (by omega) h9
  have hstate2 := (hboundary.2.2 hs.2.2.1 h0 2 (by decide)
    (by decide) (by omega)).1
  have hedge2 := profile_edgeB s (L+1) hs.2.2.1 hs.2.2.2.1 h0 h1
    2 (by omega) (hsmall 2 (by omega))
  have hstate3 : profileState s (L+1) hs.2.2.1 h0 3 (by omega) = 7 :=
    fourteen_from_five _ (by simpa only [hstate2, hs2] using hedge2)
  have hedge3 := profile_edgeB s (L+1) hs.2.2.1 hs.2.2.2.1 h0 h1
    3 (by omega) (hsmall 3 (by omega))
  rw [hstate3] at hedge3
  have hallowed : s 3 ∈ [14,15,16] :=
    seven_support _ (edgeB_masks 7 _ _ hedge3).2
  let c := carry q (L-3)
  let d := carry q (L-1-3)
  have hcb : c < 2 := by
    have h := carry_bounded q L ha.2.2.1 (L-3) (by omega)
    change c ≤ 1 at h
    omega
  have hdb : d < 2 := by
    have h := carry_bounded q L ha.2.2.1 (L-1-3) (by omega)
    change d ≤ 1 at h
    omega
  have hxb : q 3 < 19 := by
    have h := ha.2.2.1 3 (by omega)
    omega
  have hguard := (folded_carry_transition q L 3 (by omega) ha.2.2.2.1).2
  change c = (q 3+d)/10 at hguard
  have hd2 := folded_delay_update q L 2 (by omega) ha.2.2.2.1
  rw [show L-1-2 = L-3 by omega, hq2] at hd2
  change extended q L (L-3) = (6+c)%10 at hd2
  have he3 : s 3 = q 3%10+(6+c)%10 := by
    have h := folded_emission_overflow q L 3 (by omega) hg
    rw [hlo3, hd2] at h
    simpa only [Nat.add_zero] using h
  have hcases := fourth_choices ⟨q 3,hxb⟩ ⟨c,hcb⟩ ⟨d,hdb⟩ hguard
    (by rw [← he3]; exact hallowed)
  have hfourth : FourthCases q s := by
    simpa only [FourthCases, he3] using hcases
  refine ⟨hL5, hs2, hfourth, ?_⟩
  intro hb hc h3
  exact hstate3

/-- The actual four-step1000 clock supplies the complete final small row. -/
theorem canonical_incoming10176_fourth
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hL : 3 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L+1)) (L+1)) (L+1) = 0)
    (hpal : Palindrome (step (step (step (step n)))))
    (hq0 : columnSum d L 0 = 10)
    (hq1 : columnSum d L 1 = 17)
    (hq2 : columnSum d L 2 = 6)
    (hs9 : nextColumns (columnSum d L) L 1 = 9) :
    FourthConsequence (columnSum d L) (nextColumns (columnSum d L) L) L := by
  have hc : Canonical (step n) (extended (columnSum d L) L) (L+1) :=
    canonical_next_overflow n d L hcan hg
  have hqnext : nextColumns (columnSum d L) L =
      columnSum (extended (columnSum d L) L) (L+1) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false]
  have hsmall := canonical_three_nongrowth_small (step n)
    (extended (columnSum d L) L) (L+1) hc
    (by simpa only [hqnext] using h0)
    (by simpa only [hqnext] using h1)
    (by simpa only [hqnext] using h2) hpal
  exact incoming10176_fourth (columnSum d L) L
    (NormalizationBridge.canonical_admissible n d L hcan) hL hg h0 h1
    (by simpa only [hqnext] using hsmall) hq0 hq1 hq2 hs9

/-- Literal original196 times t through t+4; no earlier inverse is selected. -/
theorem actual196_incoming10176_fourth
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L) (hL : 3 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L+1)) (L+1)) (L+1) = 0)
    (hpal : Palindrome (orbit 196 (t+4)))
    (hq0 : columnSum d L 0 = 10)
    (hq1 : columnSum d L 1 = 17)
    (hq2 : columnSum d L 2 = 6)
    (hs9 : nextColumns (columnSum d L) L 1 = 9) :
    FourthConsequence (columnSum d L) (nextColumns (columnSum d L) L) L := by
  apply canonical_incoming10176_fourth (orbit 196 t) d L hcan hL
    hg h0 h1 h2 ?_ hq0 hq1 hq2 hs9
  simpa only [show t+4 = (((t+1)+1)+1)+1 by omega, orbit] using hpal

#print axioms incoming10176_fourth
#print axioms canonical_incoming10176_fourth
#print axioms actual196_incoming10176_fourth

end P196.Actual196NongrowthAdjacency.Incoming10176Fourth
