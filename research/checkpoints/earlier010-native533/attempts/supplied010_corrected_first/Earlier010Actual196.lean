import P196.Direct196Nongrowth.Earlier010SecondColumn
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED.
Literal196 earlier010 transport for the SAME supplied canonical p at
T-6 and g at T-3. The three transitions have widths L,L,L+1,L+1.
The full active coefficient map and W=L+1 are derived from iterated
representation and canonical uniqueness, not assumed.

The entire raw010 conclusion is retained as one conjunct. Its complete
middle phases, ten/eleven bounds and ten/nine exact ports are then obtained
by the existing raw projections. No new source scalar classification or
Original24 premise is introduced. Raw010 and the literal001 transport
template have closed source peers; their native status remains separately
qualified. The sole raw010 first-native route is owned by529.
-/
namespace P196.Direct196Nongrowth.Earlier010Actual196

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier010SecondColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

private theorem iterPairs010 (u : Nat → Nat) (L : Nat)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 1)
    (hcR : carry (nextColumns (nextColumns u L) L) (L + 1) = 0) :
    iterPairs u L 3 = (L + 1,
      nextColumns (nextColumns (nextColumns u L) L) (L + 1)) := by
  simp only [iterPairs, nextWidth, hcU, hcV, hcR, if_true,
    Nat.one_ne_zero, if_false]

private theorem earlier010_clock (T : Nat) (hT : 6 ≤ T) :
    T - 6 + 3 = T - 3 := by omega

/-- Full14 literal196 supplied-row bridge. All raw010 facts remain joined
to the supplied p,g and their original active ranges. The internal canonical
representative is used only to derive the complete map to the supplied g. -/
theorem actual196010_second_profiles
    (T L W : Nat) (p g : Nat → Nat)
    (hT : 6 ≤ T)
    (hp : Canonical (orbit 196 (T - 6)) p L)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hL : 2 ≤ L) (hu0 : columnSum p L 0 = 7)
    (hcU : carry (columnSum p L) L = 0)
    (hcV : carry (nextColumns (columnSum p L) L) L = 1)
    (hcR : carry (nextColumns (nextColumns (columnSum p L) L) L) (L + 1) = 0)
    (hG : columnSum g W 0 = 10 ∨ columnSum g W 0 = 11) :
    let u := columnSum p L
    let v := nextColumns u L
    let r := nextColumns v L
    W = L + 1 ∧
    (∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i) ∧
    (v 0 = 14 ∧ r 0 = 5 ∧
      carry u 1 = 0 ∧ carry u 2 = 0 ∧ carry u (L - 1) = 0 ∧
      carry v 1 = 1 ∧ carry r 1 = 0 ∧
      carry v 2 = (v 1 + 1) / 10 ∧
      carry v (L - 1) = (v 1 + carry v (L - 2)) / 10 ∧
      carry r 2 = r 1 / 10 ∧
      carry r L = (r 1 + carry r (L - 1)) / 10 ∧
      SecondProfiles (u 1) (v 1) (r 1) (columnSum g W 0) (columnSum g W 1)
        (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 1))) ∧
    (4 ≤ r 1 ∧ r 1 ≤ 14 ∧
      ((v 1 ≤ 8 ∧ r 1 = v 1 + 5) ∨
        (v 1 = 9 ∧ r 1 = 4 + carry v (L - 2)) ∨
        (10 ≤ v 1 ∧ r 1 + 4 = v 1))) ∧
    (columnSum g W 0 = 10 →
      8 ≤ columnSum g W 1 ∧ columnSum g W 1 ≤ 18) ∧
    (columnSum g W 0 = 11 → columnSum g W 1 ≤ 9) ∧
    (columnSum g W 0 = 10 → columnSum g W 1 = 9 →
      u 1 = 4 ∧ v 1 = 9 ∧ r 1 = 4 ∧
      carry u (L - 2) = 1 ∧ carry v (L - 2) = 0 ∧
      carry r (L - 1) = 1 ∧
      carry v 2 = 1 ∧ carry v (L - 1) = 0 ∧ carry r 2 = 0) := by
  let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  let gRaw := nextColumns r (L + 1)
  have hu : Admissible L u := NormalizationBridge.canonical_admissible _ _ _ hp
  have hIter : iterPairs u L 3 = (L + 1, gRaw) :=
    iterPairs010 u L hcU hcV hcR
  obtain ⟨d, hd, hm⟩ := iterPairs_representation (orbit 196 (T - 6)) p u L 3 hp
    (fun _ _ => rfl)
  rw [hIter] at hd hm
  have hTime : orbit (orbit 196 (T - 6)) 3 = orbit 196 (T - 3) := by
    rw [← LychrelCertificates.orbit_add, earlier010_clock T hT]
  rw [hTime] at hd
  obtain ⟨hWidth, hSame⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 (T - 3)) d g (L + 1) W hd hg
  have hMap : ∀ i, i < W → gRaw i = columnSum g W i := by
    intro i hi
    have hiL : i < L + 1 := by simpa only [hWidth] using hi
    exact (hm i hiL).symm.trans (hSame i hiL)
  have hWTwo : 2 ≤ W := by
    rw [← hWidth]
    exact Nat.le_trans hL (Nat.le_succ L)
  have hZeroW : 0 < W := Nat.lt_of_lt_of_le (by decide : 0 < 2) hWTwo
  have hOneW : 1 < W := Nat.lt_of_lt_of_le (by decide : 1 < 2) hWTwo
  have hRaw : gRaw 0 = 10 ∨ gRaw 0 = 11 := by
    rw [hMap 0 hZeroW]
    exact hG
  have hPhysical := physical010_second_profiles u L hu hL hu0 hcU hcV hcR hRaw
  change
    v 0 = 14 ∧ r 0 = 5 ∧
    carry u 1 = 0 ∧ carry u 2 = 0 ∧ carry u (L - 1) = 0 ∧
    carry v 1 = 1 ∧ carry r 1 = 0 ∧
    carry v 2 = (v 1 + 1) / 10 ∧
    carry v (L - 1) = (v 1 + carry v (L - 2)) / 10 ∧
    carry r 2 = r 1 / 10 ∧
    carry r L = (r 1 + carry r (L - 1)) / 10 ∧
    SecondProfiles (u 1) (v 1) (r 1) (gRaw 0) (gRaw 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 1)) at hPhysical
  rw [hMap 0 hZeroW, hMap 1 hOneW] at hPhysical
  have hData := hPhysical
  rcases hData with ⟨hv0, hr0, huLow, hu2, huBack, hvLow, hrLow,
    hv2, hvBack, hr2, hrBack, hP⟩
  have hMiddle := middle_profile (u 1) (v 1) (r 1)
    (columnSum g W 0) (columnSum g W 1)
    (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 1)) hP
  have hTen : columnSum g W 0 = 10 →
      8 ≤ columnSum g W 1 ∧ columnSum g W 1 ≤ 18 := by
    intro hTenHead
    exact ten_profile (u 1) (v 1) (r 1)
      (columnSum g W 0) (columnSum g W 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 1)) hP hTenHead
  have hEleven : columnSum g W 0 = 11 → columnSum g W 1 ≤ 9 := by
    intro hElevenHead
    exact eleven_profile (u 1) (v 1) (r 1)
      (columnSum g W 0) (columnSum g W 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 1)) hP hElevenHead
  have hNine : columnSum g W 0 = 10 → columnSum g W 1 = 9 →
      u 1 = 4 ∧ v 1 = 9 ∧ r 1 = 4 ∧
      carry u (L - 2) = 1 ∧ carry v (L - 2) = 0 ∧
      carry r (L - 1) = 1 ∧
      carry v 2 = 1 ∧ carry v (L - 1) = 0 ∧ carry r 2 = 0 := by
    intro hTenHead hNineSecond
    have hPorts := ten_nine_profile (u 1) (v 1) (r 1)
      (columnSum g W 0) (columnSum g W 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 1))
      hP hTenHead hNineSecond
    rcases hPorts with ⟨hx, hy, hz, hb, hk, hj, hc, hh, hd⟩
    exact ⟨hx, hy, hz, hb, hk, hj, hv2.trans hc, hvBack.trans hh, hr2.trans hd⟩
  refine ⟨hWidth.symm, ?_, hPhysical, hMiddle, hTen, hEleven, hNine⟩
  intro i hi
  change (iterPairs u L 3).2 i = columnSum g W i
  rw [hIter]
  exact hMap i hi

#print axioms actual196010_second_profiles

end P196.Direct196Nongrowth.Earlier010Actual196
