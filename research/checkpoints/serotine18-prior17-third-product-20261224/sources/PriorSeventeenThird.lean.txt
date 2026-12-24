import P196.Actual196NongrowthAdjacency.PriorClockTen
import P196.Actual196NongrowthAdjacency.Incoming1000NineBoundary

/-!
Coherent third/fourth columns of growth then nongrowth into prefix10,17,
followed by the SAME incoming1000 history and first post-growth coefficient9.
Original carry cuts, actual widths, and the accepted two-track profile are
retained. Source-only; all native verification stages remain pending.
-/
namespace P196.Actual196NongrowthAdjacency.PriorSeventeenThird

open Lychrel196 DecimalDigits FoldedDecimal DecimalPrefixObstruction
open P196.Agent9.InverseFibers
open PriorClockTen Incoming1000NineBoundary

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def postRow (q : Nat → Nat) (L : Nat) : Nat → Nat :=
  nextColumns (afterGrowthThenZero q L) (L+1)

def ThirdCases (t r q s : Nat → Nat) : Prop :=
  (q 2 = 1 ∧ (t 2 = 7 ∨ t 2 = 16) ∧ s 2 = 9) ∨
  (q 2 = 6 ∧ t 1 = 3 ∧ t 2 = 9 ∧ r 2 = 13 ∧ s 2 = 14)

private def thirdR (a x c : Nat) : Nat :=
  (x+a/10)%10+(a+(x+c)/10)%10
private def thirdQ (a x c e : Nat) : Nat :=
  thirdR a x c % 10+(thirdR a x c+e)%10
private def thirdS (a x c e f : Nat) : Nat :=
  (thirdQ a x c e+1)%10+(17+(thirdQ a x c e+f)/10)%10

private theorem third_three :
    ∀ x : Fin 19, ∀ c e f : Fin 2,
      1 = (thirdR 3 x.val c.val+e.val)/10 →
      thirdS 3 x.val c.val e.val f.val ∈ [9,14,15,16,17] →
      (thirdQ 3 x.val c.val e.val = 1 ∧
        (x.val=7 ∨ x.val=16) ∧ thirdS 3 x.val c.val e.val f.val=9) ∨
      (x.val=9 ∧ c.val=1 ∧ thirdR 3 x.val c.val=13 ∧
        ((thirdQ 3 x.val c.val e.val=6 ∧ e.val=0 ∧
           thirdS 3 x.val c.val e.val f.val=14) ∨
         (thirdQ 3 x.val c.val e.val=7 ∧ e.val=1 ∧
           thirdS 3 x.val c.val e.val f.val=15))) := by
  decide

private theorem third_twelve :
    ∀ x : Fin 19, ∀ c e f : Fin 2,
      1 = (thirdR 12 x.val c.val+e.val)/10 →
      thirdS 12 x.val c.val e.val f.val ∈ [9,14,15,16,17] →
      thirdQ 12 x.val c.val e.val=1 ∧ (x.val=7 ∨ x.val=16) ∧
        thirdS 12 x.val c.val e.val f.val=9 := by
  decide

private theorem five_support : ∀ x : Symbol,
    outgoingB x 5 = true → x.val ∈ [9,14,15,16,17] := by
  decide

/-- The old head alternatives are refined by the actual future profile.
The coefficient7 branch is excluded by its forced adjacent post pair15,7. -/
theorem growth_zero_seventeen_future_third (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hr0 : carry (nextColumns q L) (L+1) = 0)
    (hQ0 : afterGrowthThenZero q L 0 = 10)
    (hQ1 : afterGrowthThenZero q L 1 = 17)
    (hQg : carry (afterGrowthThenZero q L) (L+1) = 1)
    (hs0 : carry (postRow q L) (L+2) = 0)
    (hs1 : carry (nextColumns (postRow q L) (L+2)) (L+2) = 0)
    (hsmall : ∀ i, i < L+2 →
      nextColumns (nextColumns (postRow q L) (L+2)) (L+2) i ≤ 9)
    (hs9 : postRow q L 1 = 9) :
    ThirdCases q (nextColumns q L) (afterGrowthThenZero q L) (postRow q L) := by
  let r := nextColumns q L
  let Q := afterGrowthThenZero q L
  let s := postRow q L
  change carry r (L+1) = 0 at hr0
  change Q 0 = 10 at hQ0
  change Q 1 = 17 at hQ1
  change carry Q (L+1) = 1 at hQg
  change carry s (L+2) = 0 at hs0
  change carry (nextColumns s (L+2)) (L+2) = 0 at hs1
  change (∀ i, i < L+2 →
    nextColumns (nextColumns s (L+2)) (L+2) i ≤ 9) at hsmall
  change s 1 = 9 at hs9
  have hhead := growth_nongrowth_head q L ha hg hr0 hQ0 (Or.inr hQ1)
  change 3 ≤ L ∧ Heads q r Q at hhead
  have hL : 3 ≤ L := hhead.1
  have hq0 : q 0 = 14 := hhead.2.1
  have hrsecond : r 1 = 8 ∧ (q 1 = 3 ∨ q 1 = 12) := by
    rcases hhead.2.2.2.2 with h8 | h17
    · have hbad := h8.1
      omega
    · exact h17.2
  have hr : Admissible (L+1) r := by
    have h := NormalizationBridge.admissible_next q L ha
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using h
  have hQ : Admissible (L+1) Q := by
    have h := NormalizationBridge.admissible_next r (L+1) hr
    simpa only [nextWidth, hr0, if_true] using h
  have hs : Admissible (L+2) s := by
    have h := NormalizationBridge.admissible_next Q (L+1) hQ
    simpa only [nextWidth, hQg, Nat.one_ne_zero, if_false, Nat.add_assoc] using h
  have hrstart := even_no_overflow_inverse r (L+1) 0 5 hr hr.1 hr0 rfl
    (by simpa only [Nat.sub_zero] using hr0) hQ0
  have hrlo2 : carry r 2 = 0 := by
    have h := (folded_carry_transition r (L+1) 1 (by omega) hr.2.2.2.1).1
    simpa only [hrsecond.1, hrstart.2.1] using h
  have hrhi2 : carry r ((L+1)-2) = 1 := by
    have h := folded_emission_no_overflow r (L+1) 1 (by omega) hr.2.2.2.1 hr0
    change Q 1 = (r 1 + carry r 1) % 10 +
      (r 1 + carry r ((L+1)-1-1)) % 10 at h
    have hb := carry_bounded r (L+1) hr.2.2.1 ((L+1)-1-1) (by omega)
    rw [hrstart.2.1, hrsecond.1, hQ1] at h
    have hh : carry r ((L+1)-1-1) = 1 := by omega
    simpa only [Nat.sub_sub] using hh
  have htlo2 : carry q 2 = q 1 / 10 := by
    rcases hrsecond.2 with h3 | h12
    · simp only [carry, hq0, h3, Nat.add_zero]
    · simp only [carry, hq0, h12, Nat.add_zero]
  have hQzero : Q 0 = 10 := hQ0
  have hQone : Q 1 = 17 := hQ1
  have hQlo2 : carry Q 2 = 1 := by
    simp only [carry, hQzero, hQone, Nat.add_zero]
  let c := carry q (L-1-2)
  let e := carry r ((L+1)-1-2)
  let f := carry Q ((L+1)-1-2)
  have hcb : c < 2 := by
    have h := carry_bounded q L ha.2.2.1 (L-1-2) (by omega)
    omega
  have heb : e < 2 := by
    have h := carry_bounded r (L+1) hr.2.2.1 ((L+1)-1-2) (by omega)
    omega
  have hfb : f < 2 := by
    have h := carry_bounded Q (L+1) hQ.2.2.1 ((L+1)-1-2) (by omega)
    omega
  have hxb : q 2 < 19 := by
    have h := ha.2.2.1 2 (by omega)
    omega
  have heR2 : r 2 = thirdR (q 1) (q 2) c := by
    have ht := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
    have hd := folded_delay_update q L 1 (by omega) ha.2.2.2.1
    rw [show L-1-1 = L-2 by omega, ht] at hd
    have he := folded_emission_overflow q L 2 (by omega) hg
    rw [htlo2, hd] at he
    exact he
  have heQ2 : Q 2 = thirdQ (q 1) (q 2) c e := by
    have he := folded_emission_no_overflow r (L+1) 2 (by omega) hr.2.2.2.1 hr0
    rw [hrlo2, heR2] at he
    simpa only [Nat.add_zero, thirdQ] using he
  have heS2 : s 2 = thirdS (q 1) (q 2) c e f := by
    have ht := (folded_carry_transition Q (L+1) 2 (by omega) hQ.2.2.2.1).2
    have hd := folded_delay_update Q (L+1) 1 (by omega) hQ.2.2.2.1
    rw [show (L+1)-1-1 = (L+1)-2 by omega, hQone, ht] at hd
    have he := folded_emission_overflow Q (L+1) 2 (by omega) hQg
    rw [hQlo2, hd, heQ2] at he
    exact he
  have hguard : 1 = (thirdR (q 1) (q 2) c+e)/10 := by
    have h := (folded_carry_transition r (L+1) 2 (by omega) hr.2.2.2.1).2
    rw [hrhi2, heR2] at h
    exact h
  have h9 : ∀ j, j < 1 → s (j+1) = 9 := by
    intro j hj
    have hj0 : j=0 := by omega
    subst j
    exact hs9
  have hboundary := profile_nine_boundary s (L+2) hs hs0 hs1 hsmall
    1 (by decide) (by omega) h9
  have hstate := (hboundary.2.2 hs.2.2.1 hs0 2 (by decide) (by decide)
    (by omega)).1
  have hedge := profile_edgeB s (L+2) hs.2.2.1 hs.2.2.2.1 hs0 hs1
    2 (by omega) (hsmall 2 (by omega))
  rw [hstate] at hedge
  have hallowedS : s 2 ∈ [9,14,15,16,17] :=
    five_support _ (edgeB_masks 5 _ _ hedge).2
  have hallowed : thirdS (q 1) (q 2) c e f ∈ [9,14,15,16,17] := by
    rw [← heS2]
    exact hallowedS
  have hcases :
      (Q 2=1 ∧ (q 2=7 ∨ q 2=16) ∧ s 2=9) ∨
      (q 1=3 ∧ q 2=9 ∧ c=1 ∧ r 2=13 ∧
        ((Q 2=6 ∧ e=0 ∧ s 2=14) ∨ (Q 2=7 ∧ e=1 ∧ s 2=15))) := by
    rcases hrsecond.2 with h3 | h12
    · rw [h3] at heR2 heQ2 heS2 hguard hallowed
      have hh := third_three ⟨q 2,hxb⟩ ⟨c,hcb⟩ ⟨e,heb⟩ ⟨f,hfb⟩ hguard hallowed
      rcases hh with hOne | hRest
      · exact Or.inl ⟨heQ2.trans hOne.1, hOne.2.1, heS2.trans hOne.2.2⟩
      · refine Or.inr ⟨h3, hRest.1, hRest.2.1, heR2.trans hRest.2.2.1, ?_⟩
        rcases hRest.2.2.2 with hSix | hSeven
        · exact Or.inl ⟨heQ2.trans hSix.1, hSix.2.1, heS2.trans hSix.2.2⟩
        · exact Or.inr ⟨heQ2.trans hSeven.1, hSeven.2.1, heS2.trans hSeven.2.2⟩
    · rw [h12] at heR2 heQ2 heS2 hguard hallowed
      have hh := third_twelve ⟨q 2,hxb⟩ ⟨c,hcb⟩ ⟨e,heb⟩ ⟨f,hfb⟩ hguard hallowed
      exact Or.inl ⟨heQ2.trans hh.1, hh.2.1, heS2.trans hh.2.2⟩
  rcases hcases with hOne | ⟨ha3,hx9,hc1,hy13,hRest⟩
  · exact Or.inl hOne
  · rcases hRest with hSix | hSeven
    · exact Or.inr ⟨hSix.1,ha3,hx9,hy13,hSix.2.2⟩
    · have hL4 : 4 ≤ L := by
        by_cases hL3 : L=3
        · have hsym := ha.2.2.2.1 0 ha.1
          have heq : q 0=q 2 := by simpa only [hL3] using hsym
          omega
        · omega
      have htlo3 : carry q 3=0 := by
        have h := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).1
        simpa only [hx9, htlo2, ha3] using h
      have hrlo3 : carry r 3=1 := by
        have h := (folded_carry_transition r (L+1) 2 (by omega) hr.2.2.2.1).1
        simpa only [hy13, hrlo2] using h
      have hdT2 := folded_delay_update q L 2 (by omega) ha.2.2.2.1
      change extended q L (L-3) = (q 2+c)%10 at hdT2
      rw [hx9, hc1] at hdT2
      have hR3eq : r 3=q 3%10 := by
        have h := folded_emission_overflow q L 3 (by omega) hg
        rw [htlo3, hdT2] at h
        simpa only [Nat.add_zero] using h
      have hrhi3 : carry r ((L+1)-3)=1 := by
        simpa only [e, Nat.sub_sub] using hSeven.2.1
      have hr3bound : r 3 < 10 := by
        rw [hR3eq]
        exact Nat.mod_lt _ (by decide)
      have hrinner := carry_bounded r (L+1) hr.2.2.1 ((L+1)-1-3) (by omega)
      have hrt3 := (folded_carry_transition r (L+1) 3 (by omega) hr.2.2.2.1).2
      rw [hrhi3] at hrt3
      have hr3 : r 3=9 ∧ carry r ((L+1)-1-3)=1 := by omega
      have hQthree : Q 3=0 := by
        have h := folded_emission_no_overflow r (L+1) 3 (by omega) hr.2.2.2.1 hr0
        rw [hr3.1, hrlo3, hr3.2] at h
        exact h
      have hQlo3 : carry Q 3=0 := by
        have h := (folded_carry_transition Q (L+1) 2 (by omega) hQ.2.2.2.1).1
        simpa only [hSeven.1, hQlo2] using h
      have hQhi3 : carry Q ((L+1)-3)=0 := by
        have hb := carry_bounded Q (L+1) hQ.2.2.1 ((L+1)-1-3) (by omega)
        have h := (folded_carry_transition Q (L+1) 3 (by omega) hQ.2.2.2.1).2
        rw [hQthree] at h
        omega
      have hdQ2 := folded_delay_update Q (L+1) 2 (by omega) hQ.2.2.2.1
      rw [show (L+1)-1-2 = (L+1)-3 by omega, hSeven.1, hQhi3] at hdQ2
      have hSthree : s 3=7 := by
        have h := folded_emission_overflow Q (L+1) 3 (by omega) hQg
        rw [hQthree, hQlo3, hdQ2] at h
        exact h
      have hadj := two_nongrowth_profile_adjacent s (L+2)
        hs.2.2.1 hs.2.2.2.1 hs0 hs1 hsmall 2 (by omega)
      have hbad : Compatible 15 7 := by
        simpa only [hSeven.2.2, hSthree] using hadj
      exact False.elim ((by decide : ¬ Compatible 15 7) hbad)

/-- Canonical six-step consequence. All six carries and the final palindrome
belong to the original ordinary sequence from the supplied canonical source. -/
theorem canonical_growth_zero_seventeen_future_third
    (n : Nat) (d : Nat → Nat) (L : Nat) (hcan : Canonical n d L)
    (hg : carry (columnSum d L) L = 1)
    (hr0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (hQ0 : afterGrowthThenZero (columnSum d L) L 0 = 10)
    (hQ1 : afterGrowthThenZero (columnSum d L) L 1 = 17)
    (hQg : carry (afterGrowthThenZero (columnSum d L) L) (L+1) = 1)
    (hs0 : carry (postRow (columnSum d L) L) (L+2) = 0)
    (hs1 : carry (nextColumns (postRow (columnSum d L) L) (L+2)) (L+2) = 0)
    (hs2 : carry (nextColumns (nextColumns (postRow (columnSum d L) L)
      (L+2)) (L+2)) (L+2) = 0)
    (hpal : Palindrome (step (step (step (step (step (step n)))))))
    (hs9 : postRow (columnSum d L) L 1 = 9) :
    ThirdCases (columnSum d L) (nextColumns (columnSum d L) L)
      (afterGrowthThenZero (columnSum d L) L) (postRow (columnSum d L) L) := by
  let t := columnSum d L
  change carry t L = 1 at hg
  change carry (nextColumns t L) (L+1) = 0 at hr0
  change afterGrowthThenZero t L 0 = 10 at hQ0
  change afterGrowthThenZero t L 1 = 17 at hQ1
  change carry (afterGrowthThenZero t L) (L+1) = 1 at hQg
  change carry (postRow t L) (L+2) = 0 at hs0
  change carry (nextColumns (postRow t L) (L+2)) (L+2) = 0 at hs1
  change carry (nextColumns (nextColumns (postRow t L) (L+2)) (L+2))
    (L+2) = 0 at hs2
  change postRow t L 1 = 9 at hs9
  let d1 := extended t L
  have hc1 : Canonical (step n) d1 (L+1) :=
    canonical_next_overflow n d L hcan hg
  have he1 : nextColumns t L = columnSum d1 (L+1) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false, d1]
  let d2 := DecimalDigits.output (nextColumns t L)
  have hc2 : Canonical (step (step n)) d2 (L+1) := by
    have hh := canonical_next_no_overflow (step n) d1 (L+1) hc1
      (by rw [← he1]; exact hr0)
    simpa only [d2, ← he1] using hh
  have he2 : afterGrowthThenZero t L = columnSum d2 (L+1) := by
    funext i
    change nextColumns (nextColumns t L) (L+1) i = columnSum d2 (L+1) i
    rw [nextColumns, if_pos hr0]
  let d3 := extended (afterGrowthThenZero t L) (L+1)
  have hc3 : Canonical (step (step (step n))) d3 (L+2) := by
    have hh := canonical_next_overflow (step (step n)) d2 (L+1) hc2
      (by rw [← he2]; exact hQg)
    simpa only [d3, ← he2, Nat.add_assoc] using hh
  have he3 : postRow t L = columnSum d3 (L+2) := by
    funext i
    simp only [postRow, nextColumns, hQg, Nat.one_ne_zero, if_false, d3,
      Nat.add_assoc]
  have hsmall := canonical_three_nongrowth_small (step (step (step n)))
    d3 (L+2) hc3
    (by rw [← he3]; exact hs0)
    (by rw [← he3]; exact hs1)
    (by rw [← he3]; exact hs2) hpal
  exact growth_zero_seventeen_future_third t L
    (NormalizationBridge.canonical_admissible n d L hcan) hg hr0 hQ0 hQ1
    hQg hs0 hs1 (by simpa only [he3] using hsmall) hs9

/-- Literal original196 times t through t+6, with exact carry clock101000. -/
theorem actual196_growth_zero_seventeen_future_third
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hg : carry (columnSum d L) L = 1)
    (hr0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (hQ0 : afterGrowthThenZero (columnSum d L) L 0 = 10)
    (hQ1 : afterGrowthThenZero (columnSum d L) L 1 = 17)
    (hQg : carry (afterGrowthThenZero (columnSum d L) L) (L+1) = 1)
    (hs0 : carry (postRow (columnSum d L) L) (L+2) = 0)
    (hs1 : carry (nextColumns (postRow (columnSum d L) L) (L+2)) (L+2) = 0)
    (hs2 : carry (nextColumns (nextColumns (postRow (columnSum d L) L)
      (L+2)) (L+2)) (L+2) = 0)
    (hpal : Palindrome (orbit 196 (t+6)))
    (hs9 : postRow (columnSum d L) L 1 = 9) :
    ThirdCases (columnSum d L) (nextColumns (columnSum d L) L)
      (afterGrowthThenZero (columnSum d L) L) (postRow (columnSum d L) L) := by
  exact canonical_growth_zero_seventeen_future_third (orbit 196 t) d L hcan
    hg hr0 hQ0 hQ1 hQg hs0 hs1 hs2 (by simpa only [orbit] using hpal) hs9

#print axioms growth_zero_seventeen_future_third
#print axioms canonical_growth_zero_seventeen_future_third
#print axioms actual196_growth_zero_seventeen_future_third

end P196.Actual196NongrowthAdjacency.PriorSeventeenThird
