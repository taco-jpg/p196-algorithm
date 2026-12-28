import P196.Direct196Nongrowth.SelectedSeedReturnBinding
import P196.Direct196Nongrowth.K3NotNinePredecessorRefinement
import P196.Actual196NongrowthAdjacency.OuterElevenConsequence

/-!
SOURCE_ONLY_UNCOMPILED. This is a necessary-condition bridge under the complete
original first-hit K3NotNine domain, with no selected-seed premise.
The R64 head/forward sources retain their recorded failed native timeouts;
their mathematical contracts are reused without replay or acceptance upgrade.
All25 head alternatives and all six earlier outer histories remain explicit.
The earlier digit representatives are aligned only on their active ranges.
-/
namespace Direct196Nongrowth.K3NotNineEarlierHistoryResidual

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineHeadRefinement
open Direct196Nongrowth.K3NotNinePredecessorRefinement
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport
open P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn
open P196.Actual196NongrowthAdjacency.OuterElevenConsequence

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Exhaustive outer transitions. These are necessary physical relations,
not realizability claims for the displayed scalar rows. -/
private def OuterStep (a b c : Nat) : Prop :=
  (c = 0 ∧ a ≤ 9 ∧ (b = 2 * a ∨ b = 2 * a + 1)) ∨
  (c = 1 ∧ a = 9 ∧ b = 10) ∨
  (c = 1 ∧ 10 ≤ a ∧ a ≤ 18 ∧ b + 9 = a)

/-- The six possible earlier outer histories, ordered from T-6 to T-3.
The last three alternatives have growing final transition and G0=10.
The first three retain both G0=10 and G0=11. -/
def EarlierOuterCases (a b c g h k j : Nat) : Prop :=
  (h = 0 ∧ k = 0 ∧ j = 0 ∧ a = 1 ∧ b = 2 ∧ c = 5 ∧
    (g = 10 ∨ g = 11)) ∨
  (h = 1 ∧ k = 0 ∧ j = 0 ∧ a = 11 ∧ b = 2 ∧ c = 5 ∧
    (g = 10 ∨ g = 11)) ∨
  (h = 0 ∧ k = 1 ∧ j = 0 ∧ a = 7 ∧ b = 14 ∧ c = 5 ∧
    (g = 10 ∨ g = 11)) ∨
  (h = 0 ∧ k = 0 ∧ j = 1 ∧ a = 2 ∧ b = 4 ∧ c = 9 ∧ g = 10) ∨
  (h = 1 ∧ k = 0 ∧ j = 1 ∧ a = 13 ∧ b = 4 ∧ c = 9 ∧ g = 10) ∨
  (h = 0 ∧ k = 1 ∧ j = 1 ∧ a = 9 ∧ b = 18 ∧ c = 9 ∧ g = 10)

/-- Exact earlier first-three-column alternatives in the zero/zero/zero,
outer11, next coefficient2 arm. Following reflected carries stay correlated. -/
def ThreeZeroPrefix (u : Nat → Nat) (L : Nat) : Prop :=
  u 0 = 1 ∧ u 1 = 7 ∧ T u L 1 = 15 ∧ R u L 1 = 11 ∧
  carry u (L - 2) = 1 ∧ carry (T u L) (L - 2) = 1 ∧
  carry (R u L) (L - 2) = 0 ∧
  ((u 2 = 15 ∧ T u L 2 = 11 ∧ R u L 2 = 3 ∧ Q u L 2 = 7 ∧
      carry u (L - 3) = 1 ∧ carry (T u L) (L - 3) = 0 ∧
      carry (R u L) (L - 3) = 0) ∨
   (u 2 = 16 ∧ T u L 2 = 13 ∧ R u L 2 = 7 ∧ Q u L 2 = 16 ∧
      carry u (L - 3) = 1 ∧ carry (T u L) (L - 3) = 0 ∧
      carry (R u L) (L - 3) = 1))

/-- The entire existing R64 result, retaining every one of its25 head cases
and the SAME actual T-4 predecessor. This definition adds no premise. -/
def ExistingHeadRefinement
    (t ell W : Nat) (d e g : Nat → Nat) : Prop :=
  HeadCases (columnSum g W 0) (columnSum g W 1)
    (columnSum e ell 0) (columnSum e ell 1) (columnSum d ell 0) ∧
  (columnSum e ell 0 = 2 → columnSum e ell 1 = 4 →
    (columnSum g W 2 = 7 ∨ columnSum g W 2 = 16) ∧ columnSum e ell 2 = 9) ∧
  ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t - 4)) r R ∧ 2 ≤ R ∧
    PredecessorCases (columnSum r R) R g W ∧
    ((columnSum g W 0 = 11 ∨ 10 ≤ columnSum g W 1) →
      carry (columnSum r R) R = 0)

/-- Actual rows at T-6,T-5,T-4, with a bounded binding to the supplied G at
T-3. No total digit-function equality and no selected seed are asserted. -/
def EarlierHistory
    (t W : Nat) (g p : Nat → Nat) (L : Nat) : Prop :=
  let u := columnSum p L
  Canonical (orbit 196 (t - 6)) p L ∧ 29 ≤ L ∧
  (iterPairs u L 3).1 = W ∧
  (∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i) ∧
  (∃ p5 : Nat → Nat,
    Canonical (orbit 196 (t - 5)) p5 (iterPairs u L 1).1 ∧
    ∀ i, i < (iterPairs u L 1).1 →
      columnSum p5 (iterPairs u L 1).1 i = (iterPairs u L 1).2 i) ∧
  (∃ p4 : Nat → Nat,
    Canonical (orbit 196 (t - 4)) p4 (iterPairs u L 2).1 ∧
    ∀ i, i < (iterPairs u L 2).1 →
      columnSum p4 (iterPairs u L 2).1 i = (iterPairs u L 2).2 i) ∧
  EarlierOuterCases (u 0) ((iterPairs u L 1).2 0)
    ((iterPairs u L 2).2 0) (columnSum g W 0)
    (carry u L)
    (carry (iterPairs u L 1).2 (iterPairs u L 1).1)
    (carry (iterPairs u L 2).2 (iterPairs u L 2).1) ∧
  (columnSum g W 0 = 11 →
    carry u L = 0 → carry (T u L) L = 0 → carry (R u L) L = 0 →
    Remaining (columnSum g W 1) ∧
    (columnSum g W 1 = 2 → ThreeZeroPrefix u L) ∧
    (columnSum g W 1 = 14 →
      u 1 = 9 ∧ u 2 = 7 ∧ T u L 2 = 14 ∧ R u L 2 = 9 ∧
      Q u L 2 = 9 ∧ carry u (L - 3) = 0 ∧
      carry (T u L) (L - 3) = 0 ∧ carry (R u L) (L - 3) = 0))

private theorem physical_outer_step
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) :
    OuterStep (u 0) (nextColumns u L 0) (carry u L) := by
  have hb := hu.2.2.1 0 hu.1
  have hh := carry_bounded u L hu.2.2.1 (L - 1) (by omega)
  have ht := (folded_carry_transition u L 0 hu.1 hu.2.2.2.1).2
  simp only [Nat.sub_zero] at ht
  have hl : carry u 1 = u 0 / 10 := by simp only [carry, Nat.add_zero]
  have hc := carry_bounded u L hu.2.2.1 L (Nat.le_refl L)
  have hbit : carry u L = 0 ∨ carry u L = 1 := by omega
  rcases hbit with hzero | hone
  · have hu9 : u 0 ≤ 9 := by omega
    have hl0 : carry u 1 = 0 := by omega
    have he := next_column_no_overflow u L 0 hu.1 hu.2.2.2.1 hzero
    have hz : carry u 0 = 0 := rfl
    simp only [Nat.zero_add, Nat.sub_zero, hzero, hl0, hz,
      Nat.add_zero, Nat.mul_zero] at he
    have hback : carry u (L - 1) = 0 ∨ carry u (L - 1) = 1 := by omega
    apply Or.inl
    refine ⟨hzero, hu9, ?_⟩
    rcases hback with h0 | h1
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · have he := next_column_overflow_outer u L hu.1 hone
    have hu9 : 9 ≤ u 0 := by omega
    by_cases h9 : u 0 = 9
    · have hl0 : carry u 1 = 0 := by omega
      exact Or.inr (Or.inl ⟨hone, h9, by omega⟩)
    · have hu10 : 10 ≤ u 0 := by omega
      have hl1 : carry u 1 = 1 := by omega
      exact Or.inr (Or.inr ⟨hone, hu10, hb, by omega⟩)

private theorem three_outer_histories
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u)
    (hhead : (iterPairs u L 3).2 0 = 10 ∨ (iterPairs u L 3).2 0 = 11) :
    EarlierOuterCases (u 0) ((iterPairs u L 1).2 0)
      ((iterPairs u L 2).2 0) ((iterPairs u L 3).2 0)
      (carry u L)
      (carry (iterPairs u L 1).2 (iterPairs u L 1).1)
      (carry (iterPairs u L 2).2 (iterPairs u L 2).1) := by
  let v := nextColumns u L
  let L1 := nextWidth u L
  let r := nextColumns v L1
  let L2 := nextWidth v L1
  have hv : Admissible L1 v := NormalizationBridge.admissible_next u L hu
  have hr : Admissible L2 r := NormalizationBridge.admissible_next v L1 hv
  have h0 := physical_outer_step u L hu
  have h1 := physical_outer_step v L1 hv
  have h2 := physical_outer_step r L2 hr
  change nextColumns r L2 0 = 10 ∨ nextColumns r L2 0 = 11 at hhead
  change EarlierOuterCases (u 0) (v 0) (r 0) (nextColumns r L2 0)
    (carry u L) (carry v L1) (carry r L2)
  change OuterStep (u 0) (v 0) (carry u L) at h0
  change OuterStep (v 0) (r 0) (carry v L1) at h1
  unfold OuterStep at h0 h1 h2
  unfold EarlierOuterCases
  rcases h0 with h0 | h0 | h0 <;>
    rcases h1 with h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 <;> omega

private theorem two_third_profiles
    (x y v z hn kn jn : Nat)
    (hdata : ThirdData 7 15 11 1 1 0 x y v z hn kn jn)
    (hz : z = 7 ∨ z = 16) :
    (x = 15 ∧ y = 11 ∧ v = 3 ∧ z = 7 ∧ hn = 1 ∧ kn = 0 ∧ jn = 0) ∨
    (x = 16 ∧ y = 13 ∧ v = 7 ∧ z = 16 ∧ hn = 1 ∧ kn = 0 ∧ jn = 1) := by
  rcases hdata with
    ⟨hx, hy, hv, hhn, hkn, hjn, hcx, hey, hcy, hev, hcv, hez⟩
  change y = x % 10 + (x + hn) % 10 at hey
  change v = (y + 1) % 10 + (y + kn) % 10 at hev
  change z = (v + 1) % 10 + (v + jn) % 10 at hez
  have hx10 : 10 ≤ x := by
    by_cases hs : x ≤ 9
    · rcases hz with hz | hz <;> omega
    · omega
  have hy10 : 10 ≤ y := by
    by_cases hs : y ≤ 9
    · rcases hz with hz | hz <;> omega
    · omega
  have hv8 : v ≤ 8 := by
    by_cases hs : v = 9
    · rcases hz with hz | hz <;> omega
    · omega
  have hxy : y + 20 = 2 * x + hn := by omega
  have hyv : v + 19 = 2 * y + kn := by omega
  have hvz : z = 2 * v + 1 + jn := by omega
  rcases hz with hz | hz
  · exact Or.inl ⟨by omega, by omega, by omega, hz, by omega, by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega, by omega, hz, by omega, by omega, by omega⟩

theorem three_nongrowing_eleven_two_prefix
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 3 ≤ L)
    (hcU : carry u L = 0)
    (hcT : carry (T u L) L = 0)
    (hcR : carry (R u L) L = 0)
    (hQ0 : Q u L 0 = 11) (hQ1 : Q u L 1 = 2)
    (hQ2 : Q u L 2 = 7 ∨ Q u L 2 = 16) :
    ThreeZeroPrefix u L := by
  have houter := outer_chain u L hu hL hcU hcT hcR hQ0
  have hsecond := second_column_data u L hu hL hcU hcT hcR hQ0
  have hallowed : Allowed (Q u L 1) := by rw [hQ1]; decide
  have hscalar : ScalarData (u 1) (T u L 1) (R u L 1) (Q u L 1)
      (carry u (L - 2)) (carry (T u L) (L - 2))
      (carry (R u L) (L - 2)) := by
    rcases hsecond with ⟨ha,hb,hc,hh,hk,hj,h0,he,h1,hf,h2,hg⟩
    exact ⟨ha,hb,hc,hh,hk,hj,h0,he,h1,hf,h2,hg,hallowed⟩
  have hs := (scalar_support_iff _ _ _ _ _ _ _).mp hscalar
  have hports : u 1 = 7 ∧ T u L 1 = 15 ∧ R u L 1 = 11 ∧
      carry u (L - 2) = 1 ∧ carry (T u L) (L - 2) = 1 ∧
      carry (R u L) (L - 2) = 0 := by
    rcases hs with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs
    all_goals rcases hs with ⟨ha,hb,hc,hz,hh,hk,hj⟩
    all_goals omega
  have ht : ThirdData (u 1) (T u L 1) (R u L 1)
      (carry u (L - 2)) (carry (T u L) (L - 2))
      (carry (R u L) (L - 2))
      (u 2) (T u L 2) (R u L 2) (Q u L 2)
      (carry u (L - 3)) (carry (T u L) (L - 3))
      (carry (R u L) (L - 3)) :=
    third_column_data u L hu hL hcU hcT hcR hQ0
  rw [hports.1, hports.2.1, hports.2.2.1, hports.2.2.2.1,
    hports.2.2.2.2.1, hports.2.2.2.2.2] at ht
  have hrows := two_third_profiles _ _ _ _ _ _ _ ht hQ2
  exact ⟨houter.1, hports.1, hports.2.1, hports.2.2.1,
    hports.2.2.2.1, hports.2.2.2.2.1, hports.2.2.2.2.2, hrows⟩

theorem global_not_nine_earlier_history
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L := by
  rcases hCommon with ⟨ht,hcan,hfirst,hpal⟩
  rcases hK3 with ⟨hfinal,hlow,hg,hgrow,hlater,hfull,hnine⟩
  have hExisting : ExistingHeadRefinement t ell W d e g :=
    full_leaf_predecessor_refinement t ell W d e g ht hcan hfirst hpal
      hfinal hlow hg hgrow hlater hfull hnine
  have hhead : columnSum g W 0 = 10 ∨ columnSum g W 0 = 11 := by
    rcases hExisting.1 with hh | hh
    · exact Or.inl hh.1
    · exact Or.inr hh.1
  obtain ⟨p,L,hp,hLower,_⟩ := DecimalWidthGrowth.numeric196_width_bounds (t - 6)
  have hL : 29 ≤ L := by omega
  let u := columnSum p L
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 6)) p L hp
  obtain ⟨p5,hp5,hm5⟩ := OverflowCarryNormalization.iterPairs_representation
    (orbit 196 (t - 6)) p u L 1 hp (fun _ _ => rfl)
  obtain ⟨p4,hp4,hm4⟩ := OverflowCarryNormalization.iterPairs_representation
    (orbit 196 (t - 6)) p u L 2 hp (fun _ _ => rfl)
  obtain ⟨p3,hp3,hm3⟩ := OverflowCarryNormalization.iterPairs_representation
    (orbit 196 (t - 6)) p u L 3 hp (fun _ _ => rfl)
  have hTime5 : orbit (orbit 196 (t - 6)) 1 = orbit 196 (t - 5) := by
    rw [← LychrelCertificates.orbit_add, show t - 6 + 1 = t - 5 by omega]
  have hTime4 : orbit (orbit 196 (t - 6)) 2 = orbit 196 (t - 4) := by
    rw [← LychrelCertificates.orbit_add, show t - 6 + 2 = t - 4 by omega]
  have hTime3 : orbit (orbit 196 (t - 6)) 3 = orbit 196 (t - 3) := by
    rw [← LychrelCertificates.orbit_add, show t - 6 + 3 = t - 3 by omega]
  rw [hTime5] at hp5
  rw [hTime4] at hp4
  rw [hTime3] at hp3
  obtain ⟨hWidth,hSame⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 (t - 3)) p3 g (iterPairs u L 3).1 W hp3 hg
  have hMap : ∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i := by
    intro i hi
    exact (hm3 i (by omega)).symm.trans (hSame i (by omega))
  have hphysicalHead : (iterPairs u L 3).2 0 = 10 ∨
      (iterPairs u L 3).2 0 = 11 := by
    rw [hMap 0 hg.1]
    exact hhead
  have hHist := three_outer_histories u L hu hphysicalHead
  rw [hMap 0 hg.1] at hHist
  refine ⟨hExisting,p,L,hp,hL,hWidth,hMap,
    ⟨p5,hp5,hm5⟩,⟨p4,hp4,hm4⟩,hHist,?_⟩
  intro hEleven hcU hcT hcR
  have hCT : carry (nextColumns u L) L = 0 := hcT
  have hCR : carry (nextColumns (nextColumns u L) L) L = 0 := hcR
  have hWidthZero : (iterPairs u L 3).1 = L := by
    simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]
  have hWL : W = L := by omega
  have hQMap : ∀ i, i < L → Q u L i = columnSum g W i := by
    intro i hi
    have hm := hMap i (by omega)
    simpa only [iterPairs, nextWidth, hcU, hCT, hCR, if_true, Q, R, T] using hm
  have hQEleven : Q u L 0 = 11 := (hQMap 0 (by omega)).trans hEleven
  have hAllowed : Allowed (Q u L 1) := by
    rw [hQMap 1 (by omega)]
    simp only [Allowed, List.mem_cons, List.mem_singleton]
    have hh := hExisting.1
    unfold HeadCases at hh
    omega
  have hResidual := numeric_after_one_residual 196 (t - 6)
    (by decide) (by omega) p L hp (by omega) hcU hcT hcR hQEleven hAllowed
  change Remaining (Q u L 1) ∧
    (Q u L 1 = 14 → u 1 = 9 ∧ u 2 = 7 ∧ T u L 2 = 14 ∧
      R u L 2 = 9 ∧ Q u L 2 = 9 ∧ carry u (L - 3) = 0 ∧
      carry (T u L) (L - 3) = 0 ∧ carry (R u L) (L - 3) = 0) at hResidual
  rw [hQMap 1 (by omega)] at hResidual
  refine ⟨hResidual.1,?_,hResidual.2⟩
  intro hTwo
  have hE : columnSum e ell 0 = 2 ∧ columnSum e ell 1 = 4 := by
    have hh := hExisting.1
    unfold HeadCases at hh
    omega
  have hThird := hExisting.2.1 hE.1 hE.2
  have hQTwo : Q u L 1 = 2 := (hQMap 1 (by omega)).trans hTwo
  have hQThird : Q u L 2 = 7 ∨ Q u L 2 = 16 := by
    rw [hQMap 2 (by omega)]
    exact hThird.1
  exact three_nongrowing_eleven_two_prefix u L hu (by omega)
    hcU hcT hcR hQEleven hQTwo hQThird

#print axioms three_nongrowing_eleven_two_prefix
#print axioms global_not_nine_earlier_history
end Direct196Nongrowth.K3NotNineEarlierHistoryResidual
