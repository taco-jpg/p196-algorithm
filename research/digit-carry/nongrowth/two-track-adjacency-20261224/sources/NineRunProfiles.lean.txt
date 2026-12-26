import P196.Actual196NongrowthAdjacency.NineRuns
import P196.Actual196NongrowthAdjacency.Profiles

/-! Uniform positive-nine-run constraints for the SAME two actual full
nongrowth profiles. The ordinary consumer retains all three original
terminal carries and every canonical column, including odd centres. -/
namespace P196.Actual196NongrowthAdjacency
open DecimalDigits FoldedDecimal Lychrel196
open P196.Agent9.InverseFibers
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- A compact equivalent form of the exact finite flank table. -/
def CompactNineFlanks (x y : Nat) : Prop :=
  Compatible x y ∧ x ≠ 2 ∧ x ≠ 7 ∧ y ≠ 2 ∧ y ≠ 7 ∧
  ¬ (x < 9 ∧ y < 9) ∧
  ¬ ((x = 0 ∨ x = 1) ∧ (y = 10 ∨ y = 11 ∨ y = 12)) ∧
  ¬ ((y = 0 ∨ y = 1) ∧ (x = 10 ∨ x = 11 ∨ x = 12))
instance (x y : Nat) : Decidable (CompactNineFlanks x y) := by
  unfold CompactNineFlanks
  infer_instance

theorem nine_flanks_compact : ∀ x y : Symbol,
    NineFlanks x.val y.val ↔ CompactNineFlanks x.val y.val := by decide

/-- Arbitrary positive run length, actual shared endpoints, no width parity. -/
theorem two_nongrowth_profile_nine_flanks (q : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j ≤ 18)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc0 : carry q L = 0) (hc1 : carry (nextColumns q L) L = 0)
    (hsmall : ∀ j, j < L → nextColumns (nextColumns q L) L j ≤ 9)
    (i k : Nat) (hk : 0 < k) (hi : i + k + 1 < L)
    (h9 : ∀ j, j < k → q (i + 1 + j) = 9) :
    NineFlanks (q i) (q (i + k + 1)) := by
  let v : Nat → ProductState := fun j =>
    if hj : j ≤ L then profileState q L hq hc0 j hj else 0
  let a : Nat → Symbol := fun j => ⟨q j % 19, Nat.mod_lt _ (by decide)⟩
  have hv (j : Nat) (hj : j ≤ L) :
      v j = profileState q L hq hc0 j hj := by
    simp only [v, dif_pos hj]
  have ha (j : Nat) (hj : j < L) : (a j).val = q j := by
    exact Nat.mod_eq_of_lt (by have h := hq j hj; omega)
  have hstep (j : Nat) (hj : j < L) :
      edgeB (a j) (v j) (v (j + 1)) = true := by
    have he : a j = ⟨q j, by have h := hq j hj; omega⟩ := Fin.ext (ha j hj)
    rw [he, hv j (by omega), hv (j + 1) (by omega)]
    exact profile_edgeB q L hq hs hc0 hc1 j hj (hsmall j hj)
  let u : Nat → ProductState := fun j => v (i + 1 + j)
  have hx : edgeB (a i) (v i) (u 0) = true := by
    simpa only [u, Nat.add_zero] using hstep i (by omega)
  have hy : edgeB (a (i + k + 1)) (u k) (v (i + k + 2)) = true := by
    simpa only [u, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      hstep (i + k + 1) hi
  have hm : ∀ j, j < k → edgeB 9 (u j) (u (j + 1)) = true := by
    intro j hj
    have hh := hstep (i + 1 + j) (by omega)
    have he : a (i + 1 + j) = 9 := by
      apply Fin.ext
      rw [ha (i + 1 + j) (by omega), h9 j hj]
      rfl
    rw [he] at hh
    simpa only [u, Nat.add_assoc] using hh
  have hh := nine_run_flanks (a i) (a (i + k + 1)) (v i) (v (i + k + 2))
    u k hk hx hm hy
  simpa only [ha i (by omega), ha (i + k + 1) hi] using hh

/-- Canonical arithmetic is supplied by the shared three-step adapter. -/
theorem canonical_three_nongrowth_nine_flanks (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hpal : Palindrome (step (step (step n))))
    (i k : Nat) (hk : 0 < k) (hi : i + k + 1 < L)
    (h9 : ∀ j, j < k → columnSum d L (i + 1 + j) = 9) :
    NineFlanks (columnSum d L i) (columnSum d L (i + k + 1)) := by
  exact two_nongrowth_profile_nine_flanks (columnSum d L) L
    (columnSum_bounded d L hcan.2.1) (columnSum_symmetric d L) hc0 hc1
    (canonical_three_nongrowth_small n d L hcan hc0 hc1 hc2 hpal) i k hk hi h9

/-- Original196 three-nongrowth first-hit candidates retain this all-width law. -/
theorem actual196_three_nongrowth_nine_flanks (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hpal : Palindrome (orbit 196 (t + 3)))
    (i k : Nat) (hk : 0 < k) (hi : i + k + 1 < L)
    (h9 : ∀ j, j < k → columnSum d L (i + 1 + j) = 9) :
    NineFlanks (columnSum d L i) (columnSum d L (i + k + 1)) := by
  apply canonical_three_nongrowth_nine_flanks (orbit 196 t) d L hcan hc0 hc1 hc2
    ?_ i k hk hi h9
  simpa only [show t + 3 = ((t + 1) + 1) + 1 by omega, orbit] using hpal

/-- Concrete all-run-length exclusion in the SAME ordinary196 history. -/
theorem actual196_twelve_nines_low_excludes_palindrome
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (i k : Nat) (hk : 0 < k) (hi : i + k + 1 < L)
    (h9 : ∀ j, j < k → columnSum d L (i + 1 + j) = 9)
    (hleft : columnSum d L i = 12) (hright : columnSum d L (i + k + 1) ≤ 1) :
    ¬ Palindrome (orbit 196 (t + 3)) := by
  intro hp
  have h := actual196_three_nongrowth_nine_flanks t d L hcan hc0 hc1 hc2
    hp i k hk hi h9
  have he : columnSum d L (i + k + 1) = 0 ∨
      columnSum d L (i + k + 1) = 1 := by omega
  rcases he with he | he
  · rw [hleft, he] at h
    exact twelve_nines_zero_excluded h
  · rw [hleft, he] at h
    exact twelve_nines_one_excluded h

#print axioms nine_flanks_compact
#print axioms two_nongrowth_profile_nine_flanks
#print axioms canonical_three_nongrowth_nine_flanks
#print axioms actual196_three_nongrowth_nine_flanks
#print axioms actual196_twelve_nines_low_excludes_palindrome
end P196.Actual196NongrowthAdjacency
