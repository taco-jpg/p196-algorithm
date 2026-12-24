import P196.K1Finite.K1Twist

/-!
Exact interpretation of the original odd-overflow scan entries.
The existing scan and finite tables are unchanged. This module supplies both
directions of their correspondence with the original mismatch predicate.
Source is pending compilation, official replay, and endpoint axiom audit.
-/

namespace K1Twist

private abbrev ScanRow := Nat × Nat × Nat × Nat × Nat

private theorem flipList_append (A B : List ScanRow) :
    flipList (A ++ B) = flipList A ++ flipList B := by
  simp only [flipList, List.filter_append, List.flatMap_append]

private theorem flipList_cons (r : ScanRow) (A : List ScanRow) :
    flipList (r :: A) = flipList [r] ++ flipList A := by
  exact flipList_append [r] A

/-- Forget only the redundant stored overflow and displacement fields. -/
private theorem flipList_singleton_hit (t e d k g a b : Nat) (he : e ≤ 1) :
    (∃ v s, (t, e, k, v, s) ∈ flipList [(t, d, g, a, b)]) ↔
      k = d ∧ g % 2 = 1 ∧ (if e = 0 then a = 0 else b = 0) := by
  have hep : e = 0 ∨ e = 1 := by omega
  rcases hep with rfl | rfl <;>
    by_cases hg : g % 2 = 1 <;>
    by_cases ha : a = 0 <;>
    by_cases hb : b = 0 <;>
    simp [flipList, hg, ha, hb]

private def scanEntry (L : Lat) (t d : Nat) : ScanRow :=
  if L.G t d % 2 = 0 then
    (t, d, L.G t d, L.mis t d (L.G t d / 2),
      L.ordMis t d (L.G t d / 2))
  else
    (t, d, L.G t d, L.mis t d ((L.G t d + 1) / 2),
      L.mis t d (L.G t d / 2))

private theorem scan_succ_eq (L : Lat) (t f d : Nat) :
    L.scan t (f + 1) d (L.G t d) =
      scanEntry L t d :: L.scan t f (d + 1) (L.G t (d + 1)) := by
  rfl

private theorem scanEntry_hit (L : Lat) (t e d k : Nat) (he : e ≤ 1) :
    (∃ g s, (t, e, k, g, s) ∈ flipList [scanEntry L t d]) ↔
      k = d ∧ L.G t d % 2 = 1 ∧
        L.mis t d ((L.G t d + 1 - e) / 2) = 0 := by
  by_cases hg : L.G t d % 2 = 0
  · have hn : L.G t d % 2 ≠ 1 := by omega
    simp only [scanEntry, hg, if_true]
    rw [flipList_singleton_hit t e d k (L.G t d)
      (L.mis t d (L.G t d / 2)) (L.ordMis t d (L.G t d / 2)) he]
    simp [hn]
  · have ho : L.G t d % 2 = 1 := by omega
    simp only [scanEntry, hg, if_false]
    rw [flipList_singleton_hit t e d k (L.G t d)
      (L.mis t d ((L.G t d + 1) / 2)) (L.mis t d (L.G t d / 2)) he]
    have hep : e = 0 ∨ e = 1 := by omega
    rcases hep with rfl | rfl <;> simp [ho]

/-- A retained scan entry is exactly an advance inside the scanned interval
with odd physical overflow and zero original complement mismatch. -/
theorem flipList_scan_iff (L : Lat) (t e f d k : Nat) (he : e ≤ 1) :
    (∃ g s, (t, e, k, g, s) ∈ flipList (L.scan t f d (L.G t d))) ↔
      d ≤ k ∧ k < d + f ∧ L.G t k % 2 = 1 ∧
        L.mis t k ((L.G t k + 1 - e) / 2) = 0 := by
  induction f generalizing d with
  | zero =>
      simp [Lat.scan, flipList] <;> omega
  | succ f ih =>
      rw [scan_succ_eq, flipList_cons]
      simp only [List.mem_append, exists_or]
      rw [scanEntry_hit L t e d k he, ih (d + 1)]
      constructor
      · intro h
        rcases h with h | h
        · rcases h with ⟨hk, ho, hm⟩
          subst k
          exact ⟨Nat.le_refl _, by omega, ho, hm⟩
        · rcases h with ⟨hlo, hhi, ho, hm⟩
          exact ⟨by omega, by omega, ho, hm⟩
      · rintro ⟨hlo, hhi, ho, hm⟩
        by_cases hk : k = d
        · left
          subst k
          exact ⟨rfl, ho, hm⟩
        · right
          exact ⟨by omega, by omega, ho, hm⟩

/-- Direct consumer interface for the existing finite `flipList` tables. -/
theorem odd_complement_iff_mem_flipList_scan (L : Lat) (t e f d k : Nat)
    (he : e ≤ 1) (hlo : d ≤ k) (hhi : k < d + f) :
    (L.G t k % 2 = 1 ∧ L.mis t k ((L.G t k + 1 - e) / 2) = 0) ↔
      ∃ g s, (t, e, k, g, s) ∈ flipList (L.scan t f d (L.G t d)) := by
  rw [flipList_scan_iff L t e f d k he]
  exact ⟨fun h => ⟨hlo, hhi, h⟩, fun h => h.2.2⟩

#print axioms flipList_scan_iff
#print axioms odd_complement_iff_mem_flipList_scan

end K1Twist
