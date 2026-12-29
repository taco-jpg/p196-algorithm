import P196.Direct196Nongrowth.Earlier001Actual196
import P196.Direct196Nongrowth.Earlier001NineThirdColumn
import P196.Direct196Nongrowth.Earlier001IncomingPhases

/-!
SOURCE_ONLY_UNCOMPILED.
Literal196 incoming-phase attachment for SAME supplied p at T-6 and g
at T-3. The complete prior actual second result and complete physical
G[10,9,9] third result are retained before the new supplied-row ancestry.
The explicit T>=8 premise supplies the two-step age of p. All four U
prefixes remain; the new conclusions distinguish only incoming phases.
The newly authored incoming-phase core and the third-column source have
no native acceptance in this creation packet.
-/
namespace P196.Direct196Nongrowth.Earlier001ActualIncomingPhases

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier001SecondColumn
open P196.Direct196Nongrowth.Earlier001NineThirdColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem iterPairs001 (u : Nat → Nat) (L : Nat)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 1) :
    iterPairs u L 3 = (L + 1,
      nextColumns (nextColumns (nextColumns u L) L) L) := by
  simp only [iterPairs, nextWidth, hcU, hcV, hcR, if_true,
    Nat.one_ne_zero, if_false]

private theorem earlier_clocks (T : Nat) (hT : 8 ≤ T) :
    6 ≤ T ∧ 2 ≤ T-6 ∧ 1 ≤ T-6 ∧
    (T-6)-1 = T-7 ∧ T-7+1 = T-6 := by omega

private theorem output_room (L W : Nat) (hL : 3 ≤ L) (hW : W = L+1) :
    0 < W ∧ 1 < W ∧ 2 < W := by omega

theorem actual196001_nine_nine_incoming_phases
    (T L W : Nat) (p g : Nat → Nat)
    (hT : 8 ≤ T)
    (hp : Canonical (orbit 196 (T-6)) p L)
    (hg : Canonical (orbit 196 (T-3)) g W)
    (hL : 3 ≤ L) (hu0 : columnSum p L 0 = 2)
    (hcU : carry (columnSum p L) L = 0)
    (hcV : carry (nextColumns (columnSum p L) L) L = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum p L) L) L) L = 1)
    (hG0 : columnSum g W 0 = 10)
    (hG1 : columnSum g W 1 = 9)
    (hG2 : columnSum g W 2 = 9) :
    (
    let u := columnSum p L
    let v := nextColumns u L
    let r := nextColumns v L
    W = L + 1 ∧
    (∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i) ∧
    v 0 = 4 ∧ r 0 = 9 ∧
    carry u (L - 1) = 0 ∧ carry v (L - 1) = 1 ∧
    carry r (L - 1) = 1 ∧
    nextWidth u L = L ∧ nextWidth v L = L ∧ nextWidth r L = L + 1 ∧
    SecondProfiles (u 1) (v 1) (r 1) (columnSum g W 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2))
    ) ∧
    (
    let u := columnSum p L
    let v := nextColumns u L
    let r := nextColumns v L
    let gRaw := nextColumns r L
    ((
    v 0 = 4 ∧ r 0 = 9 ∧
    carry u (L - 1) = 0 ∧ carry v (L - 1) = 1 ∧
    carry r (L - 1) = 1 ∧
    nextWidth u L = L ∧ nextWidth v L = L ∧ nextWidth r L = L + 1 ∧
    SecondProfiles (u 1) (v 1) (r 1) (gRaw 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2))
    ) ∧
    ThirdEquations u v r gRaw L ∧ r 1=9 ∧
    carry v (L-2)=1 ∧ carry r (L-2)=1 ∧ gRaw 2≤9 ∧
    ((u 1=4 ∧ v 1=9 ∧ carry v 2=0 ∧ carry u (L-2)=1 ∧
        FourThirdProfiles (u 2) (v 2) (r 2) (gRaw 2)
          (carry u (L-3)) (carry v (L-3)) (carry r (L-3)) ∧
        (u 2=9 ∨ u 2=14 ∨ u 2=17 ∨ u 2=18) ∧ (gRaw 2≤5 ∨ gRaw 2=9)) ∨
     (u 1=7 ∧ v 1=14 ∧ carry v 2=1 ∧ carry u (L-2)=0 ∧
        SevenThirdProfiles (u 2) (v 2) (r 2) (gRaw 2)
          (carry u (L-3)) (carry v (L-3)) (carry r (L-3)) ∧
        (u 2=7 ∨ u 2=8 ∨ u 2=9)))) ∧
    r 2=9 ∧ carry r (L-3)=1 ∧
    ((u 1=4 ∧ u 2=9 ∧ v 2=9 ∧ carry u (L-3)=1 ∧ carry v (L-3)=1) ∨
     (u 1=4 ∧ u 2=14 ∧ v 2=9 ∧ carry u (L-3)=1 ∧ carry v (L-3)=1) ∨
     (u 1=4 ∧ u 2=17 ∧ v 2=14 ∧ carry u (L-3)=0 ∧ carry v (L-3)=1) ∨
     (u 1=7 ∧ u 2=7 ∧ v 2=14 ∧ carry u (L-3)=0 ∧ carry v (L-3)=0))
    ) ∧
    (
    let u := columnSum p L
    ∃ a N,
      Canonical (orbit 196 (T-7)) a N ∧
      nextWidth (columnSum a N) N = L ∧
      (∀ i, i < L → nextColumns (columnSum a N) N i = u i) ∧
      ((u 1 = 7 ∧ u 2 = 7) →
        carry (columnSum a N) N = 1 ∧ L = N+1) ∧
      ((u 1 = 4 ∧ (u 2 = 14 ∨ u 2 = 17)) →
        carry (columnSum a N) N = 0 ∧ L = N)
    ) := by
  let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  let gRaw := nextColumns r L
  have hClock := earlier_clocks T hT
  have hu : Admissible L u := NormalizationBridge.canonical_admissible _ _ _ hp
  have hOld := Earlier001Actual196.actual196001_second_profiles
    T L W p g hClock.1 hp hg
    (Nat.le_trans (by decide : 2 ≤ 3) hL) hu0 hcU hcV hcR hG0
  have hW : W = L+1 := hOld.1
  have hRoom := output_room L W hL hW
  have hIter : iterPairs u L 3 = (L+1, gRaw) := iterPairs001 u L hcU hcV hcR
  have hGMap : ∀ i, i < W → gRaw i = columnSum g W i := by
    intro i hi
    have he := hOld.2.1 i hi
    simpa only [hIter] using he
  have hRaw0 : gRaw 0 = 10 := (hGMap 0 hRoom.1).trans hG0
  have hRaw1 : gRaw 1 = 9 := (hGMap 1 hRoom.2.1).trans hG1
  have hRaw2 : gRaw 2 = 9 := (hGMap 2 hRoom.2.2).trans hG2
  have hThird := Earlier001NineThirdColumn.physical001_nine_nine_third_profiles
    u L hu hL hu0 hcU hcV hcR hRaw0 hRaw1 hRaw2
  refine ⟨hOld, hThird, ?_⟩
  obtain ⟨a, N, ha⟩ := canonical_exists (orbit 196 (T-7))
    (orbit_positive 196 (by decide) _)
  let q := columnSum a N
  obtain ⟨e, he, hm⟩ := representation_next (orbit 196 (T-7)) a q N ha
    (fun _ _ => rfl)
  have he' : Canonical (orbit (orbit 196 (T-7)) 1) e (nextWidth q N) := he
  have hTime : orbit (orbit 196 (T-7)) 1 = orbit 196 (T-6) := by
    rw [← LychrelCertificates.orbit_add, hClock.2.2.2.2]
  rw [hTime] at he'
  obtain ⟨hWidth, hSame⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 (T-6)) e p (nextWidth q N) L he' hp
  have hAMap : ∀ i, i < L → nextColumns q N i = u i := by
    intro i hi
    have hi' : i < nextWidth q N := by simpa only [hWidth] using hi
    exact (hm i hi').symm.trans (hSame i hi')
  have haPrev : Canonical (orbit 196 ((T-6)-1)) a N := by
    simpa only [hClock.2.2.2.1] using ha
  refine ⟨a, N, ha, hWidth, hAMap, ?_, ?_⟩
  · intro hRow
    have hIncoming := Earlier001IncomingPhases.canonical_two_seven_seven_incoming_growth
      196 (T-6) (by decide) hClock.2.1 a p N L haPrev hp
      ⟨hL, hu0, hRow.1, hRow.2⟩
    exact ⟨hIncoming.1, hIncoming.2.1⟩
  · intro hRow
    have hIncoming := Earlier001IncomingPhases.canonical_two_four_high_incoming_nongrowth
      196 (T-6) (by decide) hClock.2.2.1 a p N L haPrev hp
      (u 2) hRow.2 ⟨hL, hu0, hRow.1, rfl⟩
    exact ⟨hIncoming.1, hIncoming.2.1⟩

#print axioms actual196001_nine_nine_incoming_phases

end P196.Direct196Nongrowth.Earlier001ActualIncomingPhases
