import P196.Obstructions.UniformTargets.ExtremeRoots.Columns

/-! E2's remaining physical-root conclusion, in the original schoolbook
TStep semantics. There is no bound on radix, period, or spatial depth. -/

namespace P196.PaperExtremeRoots

theorem zero_cuts_backward {b p width : Nat} {g : Nat → Bool}
    (P : PhysicalPrefix b p width g) (hb : 2 ≤ b) (k : Nat) :
    k ≤ width → ZeroCut p g (P.state k) →
      ∀ i, i ≤ k → ZeroCut p g (P.state i) := by
  induction k with
  | zero =>
    intro _ hc i hi
    have he : i = 0 := by omega
    subst i
    exact hc
  | succ k ih =>
    intro hk hc i hi
    have hp := (zero_column_predecessor P hb k (by omega) hc).1
    by_cases hle : i ≤ k
    · exact ih (by omega) hp i hle
    · have he : i = k + 1 := by omega
      subst i
      exact hc

theorem top_cuts_backward {b p width : Nat} {g : Nat → Bool}
    (P : PhysicalPrefix b p width g) (hb : 2 ≤ b) (k : Nat) :
    k ≤ width → TopCut b p g (P.state k) →
      ∀ i, i ≤ k → TopCut b p g (P.state i) := by
  induction k with
  | zero =>
    intro _ hc i hi
    have he : i = 0 := by omega
    subst i
    exact hc
  | succ k ih =>
    intro hk hc i hi
    have hp := (top_column_predecessor P hb k (by omega) hc).1
    by_cases hle : i ≤ k
    · exact ih (by omega) hp i hle
    · have he : i = k + 1 := by omega
      subst i
      exact hc

/-- This includes the all-zero overflow stream: its root ports agree with
the lower target, but its first coefficient must still be positive. -/
theorem no_zero_target {b p width : Nat} {g : Nat → Bool}
    (P : PhysicalPrefix b p width g) (hb : 2 ≤ b) (k : Nat)
    (hkpos : 0 < k) (hk : k ≤ width) : ¬ ZeroCut p g (P.state k) := by
  intro hc
  have hfirst := zero_cuts_backward P hb k hk hc 1 (by omega)
  have hz := (zero_column_predecessor P hb 0 (by omega) hfirst).2 0 P.positivePeriod
  have hp := P.firstPositive
  omega

/-- The upper target is distinct from the physical root already at its
low carry port; this stronger conclusion also allows spatial depth zero. -/
theorem no_top_target {b p width : Nat} {g : Nat → Bool}
    (P : PhysicalPrefix b p width g) (hb : 2 ≤ b) (k : Nat)
    (hk : k ≤ width) : ¬ TopCut b p g (P.state k) := by
  intro hc
  have hh := (top_cuts_backward P hb k hk hc 0 (Nat.zero_le k) 0 P.positivePeriod).1
  rw [P.canonical 0 P.positivePeriod] at hh
  contradiction

/-- The physical position-0 root cannot reach either uniform extreme at
any positive cut of any finite actual prefix. -/
theorem no_extreme_target {b p width : Nat} {g : Nat → Bool}
    (P : PhysicalPrefix b p width g) (hb : 2 ≤ b) (k : Nat)
    (hkpos : 0 < k) (hk : k ≤ width) :
    ¬ (ZeroCut p g (P.state k) ∨ TopCut b p g (P.state k)) := by
  intro hc
  cases hc with
  | inl hz => exact no_zero_target P hb k hkpos hk hz
  | inr ht => exact no_top_target P hb k hk ht

theorem physical_root_unreachable {b p width : Nat} {g : Nat → Bool}
    (P : PhysicalPrefix b p width g) (hb : 2 ≤ b) (hw : 0 < width) :
    ¬ (ZeroCut p g (P.state width) ∨ TopCut b p g (P.state width)) :=
  no_extreme_target P hb width hw (Nat.le_refl width)

#print axioms zero_cuts_backward
#print axioms top_cuts_backward
#print axioms no_zero_target
#print axioms no_top_target
#print axioms no_extreme_target
#print axioms physical_root_unreachable

end P196.PaperExtremeRoots
