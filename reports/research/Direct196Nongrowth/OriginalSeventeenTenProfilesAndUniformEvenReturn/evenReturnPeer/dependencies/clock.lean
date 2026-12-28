import P196.Direct196Nongrowth.ThreeEntryEarlierGrowth
import P196.Actual196NongrowthAdjacency.PriorClockTenNoEight

/-!
Attach the exact complementary prior11/prior10 ancestry to the SAME
selected one-nine k=3 branch of the complete actual196 first-hit frontier.
No third coefficient, independent inverse witness or earlier carry is
added as a hypothesis. Every older frontier alternative is retained.
SOURCE_ONLY_UNCOMPILED: all pending dependencies and this module still
require strict compilation, official same-object replay and imported audits.
-/
namespace Direct196Nongrowth.OneNineClockFrontier

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction
open Direct196Nongrowth.StrongEntryFrontier
open Direct196Nongrowth.OneNineEntryFrontier
open P196.Actual196NongrowthAdjacency
open IncomingNineParity

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Both alternatives refer to these SAME three consecutive physical rows.
The incoming second coefficient determines the middle transition's carry. -/
def ClockCases (f : Nat → Nat) (K : Nat) (r : Nat → Nat) (R : Nat)
    (g : Nat → Nat) (W : Nat) : Prop :=
  carry (columnSum f K) K = 1 ∧ columnSum g W 0 = 10 ∧
  ((carry (columnSum r R) R = 1 ∧ R = K+1 ∧ W = R+1 ∧
      columnSum g W 1 = 8 ∧ columnSum f K 0 = 18 ∧
      columnSum f K 1 = 18 ∧ columnSum r R 0 = 9 ∧ columnSum r R 1 = 18) ∨
   (carry (columnSum r R) R = 0 ∧ R = K+1 ∧ W = R ∧
      columnSum g W 1 = 17 ∧ columnSum f K 0 = 14 ∧
      columnSum r R 0 = 5 ∧ columnSum r R 1 = 8 ∧
      (columnSum f K 1 = 3 ∨ columnSum f K 1 = 12)))

/-- Independent canonical widths and the literal earlier times remain
explicit; the predicate does not choose a new inverse path. -/
def EarlierClock (t W : Nat) (g : Nat → Nat) : Prop :=
  ∀ (f : Nat → Nat) (K : Nat), Canonical (orbit 196 (t-5)) f K →
    ∀ (r : Nat → Nat) (R : Nat), Canonical (orbit 196 (t-4)) r R →
      ClockCases f K r R g W

private theorem canonical_clock_cases
    (n : Nat) (f r g : Nat → Nat) (K R W : Nat)
    (hf : Canonical n f K) (hr : Canonical (step n) r R)
    (hg : Canonical (step (step n)) g W) (hK : 2 ≤ K) (hW : 3 ≤ W)
    (hf1 : carry (columnSum f K) K = 1)
    (hq0 : columnSum g W 0 = 10)
    (hq1 : columnSum g W 1 = 8 ∨ columnSum g W 1 = 17) :
    ClockCases f K r R g W := by
  rcases actual_overflow_cases r R hr.2.1 with hr0 | hr1
  · have hhead := PriorClockTen.canonical_growth_nongrowth_head
      n f r g K R W hf hr hg hf1 hr0 hq0 hq1
    have hnot8 := PriorClockTenNoEight.canonical_growth_nongrowth_second_ne_eight
      n f r g K R W hf hr hg hf1 hr0 hq0
    obtain ⟨_, hRK, hWK, hf0, hrzero, _, hcases⟩ := hhead
    rcases hcases with he8 | he17
    · exact (hnot8 he8.1).elim
    · exact ⟨hf1, hq0, Or.inr
        ⟨hr0, hRK, by omega, he17.1, hf0, hrzero, he17.2.1, he17.2.2⟩⟩
  · obtain ⟨_, hRK, hWR, hf0, hfsecond, hrzero, hrsecond, hq8⟩ :=
      OneNineGrowthHead.canonical_double_growth_head_ten_eight
        n f r g K R W hf hr hg hK hW hr1 hq0 hq1
    exact ⟨hf1, hq0, Or.inl
      ⟨hr1, hRK, hWR, hq8, hf0, hfsecond, hrzero, hrsecond⟩⟩

-- The three-carry bridge is inserted verbatim from the still-pending
-- ThreeEntryEarlierGrowth source. Its private declaration cannot be imported.
-- It uses only the original representation and finite-prefix carry APIs.

private theorem incoming_three_carries
    (t W : Nat) (g : Nat → Nat) (ht : 3 ≤ t)
    (hg : Canonical (orbit 196 (t-3)) g W)
    (hov : carry (columnSum g W) W = 1)
    (hlater : ∀ s, t-3 < s → s ≤ t → ∀ (a : Nat → Nat) (A : Nat),
      Canonical (orbit 196 s) a A → carry (columnSum a A) A = 0) :
    carry (nextColumns (columnSum g W) W) (W+1) = 0 ∧
    carry (nextColumns (nextColumns (columnSum g W) W) (W+1)) (W+1) = 0 ∧
    carry (nextColumns (nextColumns (nextColumns (columnSum g W) W)
      (W+1)) (W+1)) (W+1) = 0 := by
  let q := columnSum g W
  let s := nextColumns q W
  let v := nextColumns s (W+1)
  let w := nextColumns v (W+1)
  have hw0 : nextWidth q W = W+1 := by
    simp only [nextWidth, q, hov, Nat.one_ne_zero, if_false]
  obtain ⟨d1, hd1, hrep1⟩ := representation_next
    (orbit 196 (t-3)) g q W hg (fun _ _ => rfl)
  rw [hw0] at hd1 hrep1
  change Canonical (orbit 196 (t-3+1)) d1 (W+1) at hd1
  have hdz1 := hlater (t-3+1) (by omega) (by omega) d1 (W+1) hd1
  have hs : carry s (W+1) = 0 :=
    (carry_congr_upto _ _ (W+1) hrep1 (W+1) (Nat.le_refl _)).symm.trans hdz1
  have hw1 : nextWidth s (W+1) = W+1 := by simp only [nextWidth, hs, if_true]
  obtain ⟨d2, hd2, hrep2⟩ := representation_next
    (orbit 196 (t-3+1)) d1 s (W+1) hd1 hrep1
  rw [hw1] at hd2 hrep2
  change Canonical (orbit 196 (t-3+1+1)) d2 (W+1) at hd2
  have hdz2 := hlater (t-3+1+1) (by omega) (by omega) d2 (W+1) hd2
  have hv : carry v (W+1) = 0 :=
    (carry_congr_upto _ _ (W+1) hrep2 (W+1) (Nat.le_refl _)).symm.trans hdz2
  have hw2 : nextWidth v (W+1) = W+1 := by simp only [nextWidth, hv, if_true]
  obtain ⟨d3, hd3, hrep3⟩ := representation_next
    (orbit 196 (t-3+1+1)) d2 v (W+1) hd2 hrep2
  rw [hw2] at hd3 hrep3
  change Canonical (orbit 196 (t-3+1+1+1)) d3 (W+1) at hd3
  have hdz3 := hlater (t-3+1+1+1) (by omega) (by omega) d3 (W+1) hd3
  have hw : carry w (W+1) = 0 :=
    (carry_congr_upto _ _ (W+1) hrep3 (W+1) (Nat.le_refl _)).symm.trans hdz3
  exact ⟨hs, hv, hw⟩

private theorem one_nine_incoming_head
    (t L W : Nat) (e g : Nat → Nat) (ht : 5 ≤ t)
    (hg : Canonical (orbit 196 (t-3)) g W)
    (hov : carry (columnSum g W) W = 1)
    (he : Canonical (orbit 196 (t-3+1)) e L)
    (hlater : ∀ s, t-3 < s → s ≤ t → ∀ (a : Nat → Nat) (A : Nat),
      Canonical (orbit 196 s) a A → carry (columnSum a A) A = 0)
    (hpal : Palindrome (orbit 196 (t+1)))
    (he9 : columnSum e L 1 = 9) :
    3 ≤ W ∧ columnSum g W 0 = 10 ∧
      (columnSum g W 1 = 8 ∨ columnSum g W 1 = 17) := by
  obtain ⟨a, A, ha, hlo, _⟩ := DecimalWidthGrowth.numeric196_width_bounds (t-3)
  have hWA : W = A :=
    (DecimalPrefixObstruction.canonical_columns_agree
      (orbit 196 (t-3)) g a W A hg ha).1
  have hW : 3 ≤ W := by omega
  have hout : Canonical (orbit 196 (t-3+1))
      (extended (columnSum g W) W) (W+1) :=
    canonical_next_overflow (orbit 196 (t-3)) g W hg hov
  obtain ⟨_, hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 (t-3+1)) (extended (columnSum g W) W) e (W+1) L hout he
  have hs9 : nextColumns (columnSum g W) W 1 = 9 := by
    have h := (hcols 1 (by omega)).trans he9
    simpa only [nextColumns, hov, Nat.one_ne_zero, if_false] using h
  obtain ⟨hz0, hz1, hz2⟩ := incoming_three_carries t W g (by omega) hg hov hlater
  have hpal4 : Palindrome (orbit 196 (t-3+4)) := by
    simpa only [show t-3+4 = t+1 by omega] using hpal
  have h9 : ∀ j, j < 1 → nextColumns (columnSum g W) W (j+1) = 9 := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst j
    exact hs9
  have hb := Incoming1000NineBoundary.actual1961000_nine_boundary
    (t-3) g W hg hov hz0 hz1 hz2 hpal4 1 (by decide) (by omega) h9
  have hgad := NormalizationBridge.canonical_admissible (orbit 196 (t-3)) g W hg
  have hnine : ∀ i, 1 ≤ i → i ≤ 1 → nextColumns (columnSum g W) W i = 9 := by
    intro i hi hi1
    have heq : i = 1 := by omega
    subst i
    exact hs9
  have halt := original_prefix_alternates (columnSum g W) W 1 hgad hov
    (by omega) hb.2.1 hnine
  have hg1 : columnSum g W 1 = 8 ∨ columnSum g W 1 = 17 := by
    simpa [Alternates, EightClass] using halt 1 (by decide)
  exact ⟨hW, hb.1, hg1⟩

/-- Complete one-nine ancestry at the SAME actual t-5,t-4,t-3 sources.
Neither earlier carry nor the incoming prefix is assumed. -/
theorem three_one_nine_clock_cases
    (t L W : Nat) (e g : Nat → Nat) (ht : 5 ≤ t)
    (hg : Canonical (orbit 196 (t-3)) g W)
    (hov : carry (columnSum g W) W = 1)
    (he : Canonical (orbit 196 (t-3+1)) e L)
    (hlater : ∀ s, t-3 < s → s ≤ t → ∀ (a : Nat → Nat) (A : Nat),
      Canonical (orbit 196 s) a A → carry (columnSum a A) A = 0)
    (hpal : Palindrome (orbit 196 (t+1)))
    (he9 : columnSum e L 1 = 9) : EarlierClock t W g := by
  have hforced := ThreeEntryEarlierGrowth.three_one_nine_earlier_growth
    t L W e g ht hg hov he hlater hpal he9
  obtain ⟨hW, hq0, hq1⟩ := one_nine_incoming_head
    t L W e g ht hg hov he hlater hpal he9
  intro f K hf r R hr
  obtain ⟨a, A, ha, hlo, _⟩ := DecimalWidthGrowth.numeric196_width_bounds (t-5)
  have hKA : K = A :=
    (DecimalPrefixObstruction.canonical_columns_agree
      (orbit 196 (t-5)) f a K A hf ha).1
  have hK : 2 ≤ K := by omega
  have hrstep : Canonical (step (orbit 196 (t-5))) r R := by
    change Canonical (orbit 196 (t-5+1)) r R
    rw [show t-5+1 = t-4 by omega]
    exact hr
  have hgstep : Canonical (step (step (orbit 196 (t-5)))) g W := by
    change Canonical (orbit 196 (t-5+1+1)) g W
    rw [show t-5+1+1 = t-3 by omega]
    exact hg
  exact canonical_clock_cases (orbit 196 (t-5)) f r g K R W
    hf hrstep hgstep hK hW (hforced f K hf) hq0 hq1

/-- Retain the complete previous first-hit record for this selected tuple. -/
structure OneNineClockProfiledRun
    (t L k W : Nat) (d e g : Nat → Nat) : Prop where
  previous : OneNineEntryProfiledRun t L k W d e g
  three : k = 3 → columnSum e L 1 = 9 → EarlierClock t W g

theorem complete_one_nine_clock_profiled_run
    (t L k W : Nat) (d e g : Nat → Nat) (ht : 5 ≤ t)
    (hold : StrongEntryProfiledRun t L k W d e g)
    (hg : Canonical (orbit 196 (t-k)) g W)
    (hov : carry (columnSum g W) W = 1)
    (hlater : ∀ s, t-k < s → s ≤ t → ∀ (a : Nat → Nat) (A : Nat),
      Canonical (orbit 196 s) a A → carry (columnSum a A) A = 0)
    (hpal : Palindrome (orbit 196 (t+1))) :
    OneNineClockProfiledRun t L k W d e g := by
  refine ⟨complete_one_nine_entry_profiled_run t L k W d e g ht
    hold hg hov hlater hpal, ?_⟩
  intro hk he9
  subst k
  exact three_one_nine_clock_cases t L W e g ht hg hov
    hold.entry.full.profiled.run.start hlater hpal he9

def OneNineClockNongrowthBranch (t L : Nat) (d : Nat → Nat) : Prop :=
  carry (columnSum d L) L = 0 ∧
  (∀ i, i < L → columnSum d L i ≤ 9) ∧
  ∃ (k : Nat) (g : Nat → Nat) (W : Nat) (e : Nat → Nat),
    1 ≤ k ∧ k ≤ 4 ∧ Canonical (orbit 196 (t-k)) g W ∧
    carry (columnSum g W) W = 1 ∧
    (∀ s, t-k < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) ∧
    OneNineClockProfiledRun t L k W d e g

def OneNineClockCases (t L : Nat) (d : Nat → Nat) : Prop :=
  (carry (columnSum d L) L = 1 ∧
    (NonfullA t L d ∨ EntryFrontier.NonfullB t L d)) ∨
  OneNineClockNongrowthBranch t L d

/-- Every original global branch survives; only the selected one-nine
k=3 branch receives its proved actual-history refinement. -/
theorem first_hit_one_nine_clock_cases (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t+1))) : OneNineClockCases t L d := by
  obtain hover | hnongrowth := first_hit_strong_entry_cases t L d ht hcan hfirst hpal
  · exact Or.inl hover
  · obtain ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hov, hlater, hold⟩ := hnongrowth
    exact Or.inr ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hov, hlater,
      complete_one_nine_clock_profiled_run t L k W d e g (by omega)
        hold hg hov hlater hpal⟩

/-- The refined frontier remains equivalent to failure of the original
decimal196 conjecture. This does not prove that the frontier is empty. -/
theorem not_conjecture_iff_one_nine_clock_frontier :
    (¬ Decimal196Conjecture) ↔
      ∃ (t L : Nat) (d : Nat → Nat),
        110 ≤ t ∧ Canonical (orbit 196 t) d L ∧
        (∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) ∧
        Palindrome (orbit 196 (t+1)) ∧ OneNineClockCases t L d := by
  constructor
  · intro hnot
    obtain ⟨t, L, d, ht, hcan, hfirst, hpal⟩ :=
      exists_first_hit_canonical_of_not_conjecture hnot
    exact ⟨t, L, d, ht, hcan, hfirst, hpal,
      first_hit_one_nine_clock_cases t L d ht hcan hfirst hpal⟩
  · rintro ⟨t, L, d, ht, hcan, hfirst, hpal, hcases⟩ hconjecture
    exact hconjecture (t+1) hpal

#print axioms three_one_nine_clock_cases
#print axioms complete_one_nine_clock_profiled_run
#print axioms first_hit_one_nine_clock_cases
#print axioms not_conjecture_iff_one_nine_clock_frontier

end Direct196Nongrowth.OneNineClockFrontier
