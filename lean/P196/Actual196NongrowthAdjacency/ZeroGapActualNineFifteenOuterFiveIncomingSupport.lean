import P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenNongrowingBClock
import P196.Actual196NongrowthAdjacency.ZeroGapOuterFiveTwoOneIncoming

/-!
SOURCE_ONLY_NATIVE_PENDING.
The complete five-row conclusion, growing-b guard, and nongrowing-b guard
are retained. Three earlier canonical rows of the SAME orbit are constructed
from the already-derived age. Under the unchanged bNG and p1=9 guards, their
outer coefficients force a growth at one of the three incoming positions.
No extra age, width, clock, or ancestor-existence premise is introduced.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenOuterFiveIncomingSupport

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenNongrowingBClock
open P196.Actual196NongrowthAdjacency.ZeroGapOuterFiveTwoOneIncoming
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem canonical_pair_step
    (n m : Nat) (d e p q : Nat → Nat) (L W : Nat)
    (hd : Canonical n d L) (he : Canonical m e W)
    (hp : ∀ i, i < L → columnSum d L i = p i)
    (hq : ∀ i, i < W → columnSum e W i = q i)
    (hstep : step n = m) :
    nextWidth p L = W ∧
      ∀ i, i < W → nextColumns p L i = q i := by
  obtain ⟨f, hf, hfr⟩ := representation_next n d p L hd hp
  have hfTime : Canonical m f (nextWidth p L) := by
    simpa only [hstep] using hf
  have hw : nextWidth p L = W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      m f (nextWidth p L) hfTime).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical m e W he)
  have hfW : Canonical m f W := by
    simpa only [hw] using hfTime
  have hPair : ∀ i, i < W → columnSum f W i = columnSum e W i :=
    (ReverseAddInverse.same_width_step_eq_iff_pair_sums
      m m f e W hfW he).mp rfl
  refine ⟨hw, ?_⟩
  intro i hi
  have hi' : i < nextWidth p L := by omega
  have hOutput := hfr i hi'
  rw [hw] at hOutput
  exact hOutput.symm.trans ((hPair i hi).trans (hq i hi))

theorem actual196_residual_nongrowing_b_bounded_incoming_support
    (k : Nat) (d p : Nat → Nat) (L j : Nat)
    (hcan : Canonical (orbit 196 k) d L)
    (hrep : ∀ i, i < L → columnSum d L i = p i)
    (hj : 14 ≤ j) (hgeom : L = 2*j+14)
    (hhead : nextColumns p L 0 = 9 ∧
      nextColumns p L 1 = 9 ∧ nextColumns p L 2 = 10)
    (hNines : ∀ i, 3 ≤ i → i < j → nextColumns p L i = 9)
    (hTail : nextColumns p L j = 4 ∧
      nextColumns p L (j+1) = 17 ∧ nextColumns p L (j+2) = 16 ∧
      nextColumns p L (j+3) = 5 ∧ nextColumns p L (j+4) = 9 ∧
      nextColumns p L (j+5) = 13 ∧ nextColumns p L (j+6) = 2) :
    77 ≤ k ∧ Admissible L p ∧ carry p L = 0 ∧ nextWidth p L = L ∧
      NineNineTenNineNongrowthEntry p L ∧
      ∃ (dr dq da db r q a b : Nat → Nat) (R Q A B : Nat),
        Canonical (orbit 196 (k-4)) dr R ∧
        Canonical (orbit 196 (k-3)) dq Q ∧
        Canonical (orbit 196 (k-2)) da A ∧
        Canonical (orbit 196 (k-1)) db B ∧
        (∀ i, i < R → columnSum dr R i = r i) ∧
        (∀ i, i < Q → columnSum dq Q i = q i) ∧
        (∀ i, i < A → columnSum da A i = a i) ∧
        (∀ i, i < B → columnSum db B i = b i) ∧
        Admissible R r ∧ Admissible Q q ∧
        Admissible A a ∧ Admissible B b ∧
        4 ≤ R ∧ 4 ≤ Q ∧ 4 ≤ A ∧ 4 ≤ B ∧
        nextWidth r R = Q ∧
        (∀ i, i < Q → nextColumns r R i = q i) ∧
        nextWidth q Q = A ∧
        (∀ i, i < A → nextColumns q Q i = a i) ∧
        nextWidth a A = B ∧
        (∀ i, i < B → nextColumns a A i = b i) ∧
        nextWidth b B = L ∧
        (∀ i, i < L → nextColumns b B i = p i) ∧
        value r R = orbit 196 (k-3) ∧
        value q Q = orbit 196 (k-2) ∧
        value a A = orbit 196 (k-1) ∧
        value b B = orbit 196 k ∧ value p L = orbit 196 (k+1) ∧
        SecondPredecessorSupport b B p L ∧
        (carry b B = 1 →
          ThirteenFiveNinePredecessorEntry a A ∧ a 3 = 9 ∧
          PrefixCarryProfile a A 6 12 14 9 0 1 1 1 1 1 0 0 ∧
          PrefixCarryProfile b B 13 5 9 9 1 0 0 0 0 1 1 1 ∧
          p 1 = 9 ∧ p 2 = 15 ∧ p 3 = 9 ∧
          (carry r R = 0 ∧ carry q Q = 1 ∧ carry a A = 0 ∧
            carry b B = 1 ∧ carry p L = 0 ∧
            R = Q ∧ A = Q+1 ∧ B = A ∧ L = B+1 ∧ q 0 = 15)) ∧
        (carry b B = 0 → p 1 = 9 →
          carry r R = 0 ∧ carry q Q = 1 ∧ carry a A = 0 ∧
          R = Q ∧ A = Q+1 ∧ B = A ∧ L = B ∧
          r 0 = 5 ∧ q 0 = 10 ∧ a 0 = 1 ∧ b 0 = 2) ∧
        ∃ (du dt ds u t s : Nat → Nat) (U T S : Nat),
          Canonical (orbit 196 (k-7)) du U ∧
          Canonical (orbit 196 (k-6)) dt T ∧
          Canonical (orbit 196 (k-5)) ds S ∧
          (∀ i, i < U → columnSum du U i = u i) ∧
          (∀ i, i < T → columnSum dt T i = t i) ∧
          (∀ i, i < S → columnSum ds S i = s i) ∧
          Admissible U u ∧ Admissible T t ∧ Admissible S s ∧
          4 ≤ U ∧ 4 ≤ T ∧ 4 ≤ S ∧
          nextWidth u U = T ∧
          (∀ i, i < T → nextColumns u U i = t i) ∧
          nextWidth t T = S ∧
          (∀ i, i < S → nextColumns t T i = s i) ∧
          nextWidth s S = R ∧
          (∀ i, i < R → nextColumns s S i = r i) ∧
          step (orbit 196 (k-7)) = orbit 196 (k-6) ∧
          step (orbit 196 (k-6)) = orbit 196 (k-5) ∧
          step (orbit 196 (k-5)) = orbit 196 (k-4) ∧
          value u U = orbit 196 (k-6) ∧
          value t T = orbit 196 (k-5) ∧
          value s S = orbit 196 (k-4) ∧
          (carry b B = 0 → p 1 = 9 →
            OuterFiveIncomingGrowthCases u t s U T S R) := by
  obtain ⟨hk77, hp, hpNG, hpWidth, hpEntry,
    dr, dq, da, db, r, q, a, b, R, Q, A, B,
    hdr, hdq, hda, hdb, hrepR, hrepQ, hrepA, hrepB,
    hr, hq, ha, hb, hR4, hQ4, hA4, hB4,
    hwRQ, hrq, hwQA, hqa, hwAB, hab, hwBP, hbp,
    hvr, hvq, hva, hvb, hvp, hSupport, hGrow, hStay⟩ :=
    actual196_residual_nongrowing_b_clock_restriction
      k d p L j hcan hrep hj hgeom hhead hNines hTail
  refine ⟨hk77, hp, hpNG, hpWidth, hpEntry,
    dr, dq, da, db, r, q, a, b, R, Q, A, B,
    hdr, hdq, hda, hdb, hrepR, hrepQ, hrepA, hrepB,
    hr, hq, ha, hb, hR4, hQ4, hA4, hB4,
    hwRQ, hrq, hwQA, hqa, hwAB, hab, hwBP, hbp,
    hvr, hvq, hva, hvb, hvp, hSupport, hGrow, hStay, ?_⟩
  obtain ⟨du, U, hdu, hULower, _⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (k-7)
  obtain ⟨dt, T, hdt, hTLower, _⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (k-6)
  obtain ⟨ds, S, hds, hSLower, _⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (k-5)
  let u : Nat → Nat := columnSum du U
  let t : Nat → Nat := columnSum dt T
  let s : Nat → Nat := columnSum ds S
  have hrepU : ∀ i, i < U → columnSum du U i = u i :=
    fun _ _ => rfl
  have hrepT : ∀ i, i < T → columnSum dt T i = t i :=
    fun _ _ => rfl
  have hrepS : ∀ i, i < S → columnSum ds S i = s i :=
    fun _ _ => rfl
  have hu : Admissible U u :=
    NormalizationBridge.canonical_admissible (orbit 196 (k-7)) du U hdu
  have ht : Admissible T t :=
    NormalizationBridge.canonical_admissible (orbit 196 (k-6)) dt T hdt
  have hs : Admissible S s :=
    NormalizationBridge.canonical_admissible (orbit 196 (k-5)) ds S hds
  have hU4 : 4 ≤ U := by omega
  have hT4 : 4 ≤ T := by omega
  have hS4 : 4 ≤ S := by omega
  have hstepUT : step (orbit 196 (k-7)) = orbit 196 (k-6) := by
    change orbit 196 ((k-7)+1) = orbit 196 (k-6)
    congr 1 <;> omega
  have hstepTS : step (orbit 196 (k-6)) = orbit 196 (k-5) := by
    change orbit 196 ((k-6)+1) = orbit 196 (k-5)
    congr 1 <;> omega
  have hstepSR : step (orbit 196 (k-5)) = orbit 196 (k-4) := by
    change orbit 196 ((k-5)+1) = orbit 196 (k-4)
    congr 1 <;> omega
  obtain ⟨hwUT, hut⟩ := canonical_pair_step
    (orbit 196 (k-7)) (orbit 196 (k-6)) du dt u t U T
    hdu hdt hrepU hrepT hstepUT
  obtain ⟨hwTS, hts⟩ := canonical_pair_step
    (orbit 196 (k-6)) (orbit 196 (k-5)) dt ds t s T S
    hdt hds hrepT hrepS hstepTS
  obtain ⟨hwSR, hsr⟩ := canonical_pair_step
    (orbit 196 (k-5)) (orbit 196 (k-4)) ds dr s r S R
    hds hdr hrepS hrepR hstepSR
  have hvu : value u U = orbit 196 (k-6) :=
    (step_eq_word_value (orbit 196 (k-7)) du u U hdu hrepU).symm.trans hstepUT
  have hvt : value t T = orbit 196 (k-5) :=
    (step_eq_word_value (orbit 196 (k-6)) dt t T hdt hrepT).symm.trans hstepTS
  have hvs : value s S = orbit 196 (k-4) :=
    (step_eq_word_value (orbit 196 (k-5)) ds s S hds hrepS).symm.trans hstepSR
  have hIncoming : carry b B = 0 → p 1 = 9 →
      OuterFiveIncomingGrowthCases u t s U T S R := by
    intro hbNG hpNine
    obtain ⟨_, _, _, _, _, _, _, hr0, _, _, _⟩ := hStay hbNG hpNine
    exact outer_five_two_incoming_growth_cases
      u t s r U T S R hu ht hs hr hwUT hut hwTS hts hwSR hsr hr0
  exact ⟨du, dt, ds, u, t, s, U, T, S,
    hdu, hdt, hds, hrepU, hrepT, hrepS,
    hu, ht, hs, hU4, hT4, hS4, hwUT, hut, hwTS, hts, hwSR, hsr,
    hstepUT, hstepTS, hstepSR, hvu, hvt, hvs, hIncoming⟩

#print axioms actual196_residual_nongrowing_b_bounded_incoming_support

end P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenOuterFiveIncomingSupport
