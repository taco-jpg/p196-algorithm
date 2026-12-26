import P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenOuterFiveIncomingSupport
import P196.Actual196NongrowthAdjacency.ZeroGapOuterFiveSecondGrowth

/-!
SOURCE_ONLY_NATIVE_PENDING.
The complete prior actual-orbit support is retained. Only its second
outer-five growth placement is narrowed: under the existing bNG/p1-nine
guard, sNG and tG force p3=4. The immediate-sG branch is unchanged.
No new age, ancestor, clock or canonical-row premise is added.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenSecondGrowthFourthFour

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenOuterFiveIncomingSupport
open P196.Actual196NongrowthAdjacency.ZeroGapOuterFiveSecondGrowth
open P196.Actual196NongrowthAdjacency.ZeroGapOuterFiveTwoOneIncoming
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem actual196_residual_second_growth_fourth_four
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
            OuterFiveIncomingGrowthCases u t s U T S R) ∧
          (carry b B = 0 → p 1 = 9 →
            carry s S = 0 → carry t T = 1 → p 3 = 4) := by
  obtain ⟨hk77, hp, hpNG, hpWidth, hpEntry, dr, dq, da, db,
    r, q, a, b, R, Q, A, B, hdr,
    hdq, hda, hdb, hrepR, hrepQ, hrepA, hrepB, hr, hq,
    ha, hb, hR4, hQ4, hA4, hB4, hwRQ, hrq, hwQA,
    hqa, hwAB, hab, hwBP, hbp, hvr, hvq, hva, hvb,
    hvp, hSupport, hGrow, hStay, du, dt, ds, u, t,
    s, U, T, S, hdu, hdt, hds, hrepU, hrepT,
    hrepS, hu, ht, hs, hU4, hT4, hS4, hwUT, hut,
    hwTS, hts, hwSR, hsr, hstepUT, hstepTS, hstepSR, hvu, hvt,
    hvs, hIncoming⟩ :=
    actual196_residual_nongrowing_b_bounded_incoming_support
      k d p L j hcan hrep hj hgeom hhead hNines hTail
  refine ⟨hk77, hp, hpNG, hpWidth, hpEntry, dr, dq, da, db,
    r, q, a, b, R, Q, A, B, hdr,
    hdq, hda, hdb, hrepR, hrepQ, hrepA, hrepB, hr, hq,
    ha, hb, hR4, hQ4, hA4, hB4, hwRQ, hrq, hwQA,
    hqa, hwAB, hab, hwBP, hbp, hvr, hvq, hva, hvb,
    hvp, hSupport, hGrow, hStay, du, dt, ds, u, t,
    s, U, T, S, hdu, hdt, hds, hrepU, hrepT,
    hrepS, hu, ht, hs, hU4, hT4, hS4, hwUT, hut,
    hwTS, hts, hwSR, hsr, hstepUT, hstepTS, hstepSR, hvu, hvt,
    hvs, hIncoming, ?_⟩
  intro hbNG hpNine hsNG htG
  rcases hIncoming hbNG hpNine with hsGrow | htGrow | huGrow
  · obtain ⟨hsG, _, _⟩ := hsGrow
    omega
  · obtain ⟨_, hs0, hSR, _, ht0, hST⟩ := htGrow
    obtain ⟨hrNG, hqG, haNG, hRQ, hAQ, hBA, hLB,
      hr0, hq0, ha0, hb0⟩ := hStay hbNG hpNine
    have hRT : R = T+1 := by omega
    have hQT : Q = T+1 := by omega
    have hAT : A = T+2 := by omega
    have hBT : B = T+2 := by omega
    rcases hSupport with ⟨_, _, hCases⟩ | ⟨hbG, _⟩
    · rcases hCases with ⟨_, _, hLast⟩ | ⟨hpFourteen, _⟩
      · rcases hLast with ⟨hpFour, _⟩ | ⟨_, hProfile⟩
        · exact hpFour
        · have hbOne : b 1 = 4 := hProfile.2.1
          have hbTwo : b 2 = 17 := hProfile.2.2.1
          have hbThree : b 3 = 14 := hProfile.2.2.2.1
          exact False.elim (second_growth_fourteen_impossible
            t s r q a b T (by omega)
            ht
            (by simpa only [hST] using hs)
            (by simpa only [hRT] using hr)
            (by simpa only [hQT] using hq)
            (by simpa only [hAT] using ha)
            (by simpa only [hBT] using hb)
            htG
            (by simpa only [hST] using hsNG)
            (by simpa only [hRT] using hrNG)
            (by simpa only [hQT] using hqG)
            (by simpa only [hAT] using haNG)
            (by simpa only [hST] using hts)
            (by simpa only [hST, hRT] using hsr)
            (by simpa only [hRT, hQT] using hrq)
            (by simpa only [hQT, hAT] using hqa)
            (by simpa only [hAT, hBT] using hab)
            ⟨ht0, hs0, hr0, hq0, ha0, hb0⟩ hbOne hbTwo hbThree)
      · omega
    · omega
  · obtain ⟨_, _, _, htNG, _, _, _, _, _⟩ := huGrow
    omega

theorem actual196_residual_outer_five_two_growth_places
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
            OuterFiveIncomingGrowthCases u t s U T S R) ∧
          (carry b B = 0 → p 1 = 9 →
            carry s S = 0 → carry t T = 1 → p 3 = 4) ∧
          (carry b B = 0 → p 1 = 9 →
            (carry s S = 1 ∧ s 0 = 14 ∧ R = S+1) ∨
            (carry s S = 0 ∧ s 0 = 2 ∧ S = R ∧
              carry t T = 0 ∧ t 0 = 1 ∧ T = S ∧
              carry u U = 1 ∧ u 0 = 10 ∧ T = U+1)) := by
  obtain ⟨hk77, hp, hpNG, hpWidth, hpEntry, dr, dq, da, db,
    r, q, a, b, R, Q, A, B, hdr,
    hdq, hda, hdb, hrepR, hrepQ, hrepA, hrepB, hr, hq,
    ha, hb, hR4, hQ4, hA4, hB4, hwRQ, hrq, hwQA,
    hqa, hwAB, hab, hwBP, hbp, hvr, hvq, hva, hvb,
    hvp, hSupport, hGrow, hStay, du, dt, ds, u, t,
    s, U, T, S, hdu, hdt, hds, hrepU, hrepT,
    hrepS, hu, ht, hs, hU4, hT4, hS4, hwUT, hut,
    hwTS, hts, hwSR, hsr, hstepUT, hstepTS, hstepSR, hvu, hvt,
    hvs, hIncoming, hFourth⟩ :=
    actual196_residual_second_growth_fourth_four
      k d p L j hcan hrep hj hgeom hhead hNines hTail
  refine ⟨hk77, hp, hpNG, hpWidth, hpEntry, dr, dq, da, db,
    r, q, a, b, R, Q, A, B, hdr,
    hdq, hda, hdb, hrepR, hrepQ, hrepA, hrepB, hr, hq,
    ha, hb, hR4, hQ4, hA4, hB4, hwRQ, hrq, hwQA,
    hqa, hwAB, hab, hwBP, hbp, hvr, hvq, hva, hvb,
    hvp, hSupport, hGrow, hStay, du, dt, ds, u, t,
    s, U, T, S, hdu, hdt, hds, hrepU, hrepT,
    hrepS, hu, ht, hs, hU4, hT4, hS4, hwUT, hut,
    hwTS, hts, hwSR, hsr, hstepUT, hstepTS, hstepSR, hvu, hvt,
    hvs, hIncoming, hFourth, ?_⟩
  intro hbNG hpNine
  rcases hIncoming hbNG hpNine with hsGrow | htGrow | huGrow
  · exact Or.inl hsGrow
  · obtain ⟨hsNG, hs0, hSR, htG, ht0, hST⟩ := htGrow
    have hpFour : p 3 = 4 := hFourth hbNG hpNine hsNG htG
    obtain ⟨hrNG, hqG, haNG, hRQ, hAQ, hBA, hLB,
      hr0, hq0, ha0, hb0⟩ := hStay hbNG hpNine
    have hRT : R = T+1 := by omega
    have hQT : Q = T+1 := by omega
    have hAT : A = T+2 := by omega
    have hBT : B = T+2 := by omega
    rcases hSupport with ⟨_, _, hCases⟩ | ⟨hbG, _⟩
    · rcases hCases with ⟨_, _, hLast⟩ | ⟨hpFourteen, _⟩
      · rcases hLast with ⟨_, hProfile⟩ | ⟨hpNineThird, _⟩
        · have hbOne : b 1 = 4 := hProfile.2.1
          have hbTwo : b 2 = 17 := hProfile.2.2.1
          have hbThree : b 3 = 11 := hProfile.2.2.2.1
          exact False.elim (second_growth_eleven_impossible
            t s r q a b T (by omega)
            ht
            (by simpa only [hST] using hs)
            (by simpa only [hRT] using hr)
            (by simpa only [hQT] using hq)
            (by simpa only [hAT] using ha)
            (by simpa only [hBT] using hb)
            htG
            (by simpa only [hST] using hsNG)
            (by simpa only [hRT] using hrNG)
            (by simpa only [hQT] using hqG)
            (by simpa only [hAT] using haNG)
            (by simpa only [hST] using hts)
            (by simpa only [hST, hRT] using hsr)
            (by simpa only [hRT, hQT] using hrq)
            (by simpa only [hQT, hAT] using hqa)
            (by simpa only [hAT, hBT] using hab)
            ⟨ht0, hs0, hr0, hq0, ha0, hb0⟩ hbOne hbTwo hbThree)
        · omega
      · omega
    · omega
  · exact Or.inr huGrow

#print axioms actual196_residual_second_growth_fourth_four
#print axioms actual196_residual_outer_five_two_growth_places

end P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenSecondGrowthFourthFour
