import P196.Agent124FourDigit.A124F5AllRows
import P196.Agent124FourDigit.A124F5Short
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! A new supplied-canonical consumer of the existing width-five rank
certificate. No certificate row or forward core is recomputed.
SOURCE_ONLY_UNCOMPILED until this module's own receipts are published. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization SevenColumnProjection DecimalPrefixObstruction
open Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR

namespace P196.Direct196Nongrowth.Earlier100U18RankRestriction

private def Forbidden (x y : Nat) : Prop :=
  (x = 0 ∧ ((4 ≤ y ∧ y ≤ 9) ∨ 13 ≤ y)) ∨ (x = 9 ∧ 13 ≤ y)

/-- These are lookups in the unchanged certificate, not new row checks. -/
private theorem lookup_forbidden (x y : Nat) (hy : y ≤ 18)
    (h : Forbidden x y) :
    ∃ r, R Agent124.CertF5.ranks [11, 7, 18, x, y] = some r ∧ r ≤ 7 := by
  rcases h with ⟨rfl, hsmall | hlarge⟩ | ⟨rfl, hlarge⟩
  · have hc : y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨3, by decide +kernel, by decide⟩
  · have hc : y = 13 ∨ y = 14 ∨ y = 15 ∨ y = 16 ∨ y = 17 ∨ y = 18 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, by decide +kernel, by decide⟩
    · exact ⟨3, by decide +kernel, by decide⟩
    · exact ⟨7, by decide +kernel, by decide⟩
    · exact ⟨7, by decide +kernel, by decide⟩
    · exact ⟨7, by decide +kernel, by decide⟩
    · exact ⟨7, by decide +kernel, by decide⟩
  · have hc : y = 13 ∨ y = 14 ∨ y = 15 ∨ y = 16 ∨ y = 17 ∨ y = 18 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨7, by decide +kernel, by decide⟩

/-- Exact supplied actual row, age at least eight, full active canonical map. -/
theorem actual196_u18_fourth_fifth_restriction
    (t W : Nat) (d : Nat → Nat)
    (ht : 8 ≤ t) (hW : 5 ≤ W)
    (hd : Canonical (orbit 196 t) d W)
    (h0 : columnSum d W 0 = 11)
    (h1 : columnSum d W 1 = 7)
    (h2 : columnSum d W 2 = 18) :
    (columnSum d W 3 = 0 →
      columnSum d W 4 ≤ 3 ∨ columnSum d W 4 = 10 ∨
        columnSum d W 4 = 11 ∨ columnSum d W 4 = 12) ∧
    (columnSum d W 3 = 9 → columnSum d W 4 ≤ 12) := by
  obtain ⟨e, N, he⟩ := canonical_exists 196 (by decide)
  let q := columnSum e N
  let s := iterPairs q N t
  have ha : Admissible N q := canonical_admissible 196 e N he
  obtain ⟨f, hf, hrep⟩ := iterPairs_representation 196 e q N t he (fun _ _ => rfl)
  obtain ⟨hWidth, hColumns⟩ := canonical_columns_agree (orbit 196 t)
    f d s.1 W hf hd
  have hMap : ∀ i, i < W → s.2 i = columnSum d W i := by
    intro i hi
    have hiS : i < s.1 := by omega
    exact (hrep i hiS).symm.trans (hColumns i hiS)
  have hSWidth : 5 ≤ s.1 := by omega
  have hPrefix : wordPrefix s.2 5 =
      [11, 7, 18, columnSum d W 3, columnSum d W 4] := by
    change [s.2 0, s.2 1, s.2 2, s.2 3, s.2 4] = _
    rw [hMap 0 (by omega), hMap 1 (by omega), hMap 2 (by omega),
      hMap 3 (by omega), hMap 4 (by omega), h0, h1, h2]
  have haEnd := canonical_admissible (orbit 196 t) d W hd
  have hFifth := haEnd.2.2.1 4 (by omega)
  have hNo : ¬ Forbidden (columnSum d W 3) (columnSum d W 4) := by
    intro hBad
    obtain ⟨r, hr, hr7⟩ := lookup_forbidden
      (columnSum d W 3) (columnSum d W 4) hFifth hBad
    have hRank : R Agent124.CertF5.ranks (projectK 5 s.2 s.1) = some r := by
      rw [projectK_long _ _ _ hSWidth, hPrefix]
      exact hr
    have hAge := actual_iterPairs_rank_R (k := 5) (by decide)
      Agent124.CertF5.allRows Agent124.CertF5.short q N ha t hRank
    omega
  constructor
  · intro hFourth
    by_cases hGood : columnSum d W 4 ≤ 3 ∨ columnSum d W 4 = 10 ∨
        columnSum d W 4 = 11 ∨ columnSum d W 4 = 12
    · exact hGood
    · have hBad : (4 ≤ columnSum d W 4 ∧ columnSum d W 4 ≤ 9) ∨
          13 ≤ columnSum d W 4 := by omega
      exact False.elim (hNo (Or.inl ⟨hFourth, hBad⟩))
  · intro hFourth
    by_cases hGood : columnSum d W 4 ≤ 12
    · exact hGood
    · exact False.elim (hNo (Or.inr ⟨hFourth, by omega⟩))

#print axioms actual196_u18_fourth_fifth_restriction
end P196.Direct196Nongrowth.Earlier100U18RankRestriction
