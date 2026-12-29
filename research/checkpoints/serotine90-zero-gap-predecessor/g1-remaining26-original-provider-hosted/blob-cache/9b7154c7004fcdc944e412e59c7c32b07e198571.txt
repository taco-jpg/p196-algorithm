import P196.Foundations.LychrelDigitSums

/-! Transport the universal later-canonical-nongrowth field of the original
K3 record to the actual column iterates of the same supplied G. This module
does not import the source-only original K3 specification or its frontier.
The exact field is an explicit hypothesis; no selected predecessor is used. -/
namespace P196.Direct196Nongrowth.TerminalTailOuterHead
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

/-- The supplied G is at T-3. Universal nongrowth after that time supplies
the two actual carries, with canonical witnesses at T-2 and T-1 and their
complete active-column maps. -/
theorem actual196_later_nongrowth_flags
    (T W : Nat) (g : Nat → Nat) (hT : 3 ≤ T)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hcG : carry (columnSum g W) W = 1)
    (hlater : ∀ s, T - 3 < s → s ≤ T → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) :
    let u := columnSum g W
    let v := nextColumns u W
    let r := nextColumns v (W + 1)
    carry v (W + 1) = 0 ∧ carry r (W + 1) = 0 ∧
    ∃ (e q : Nat → Nat),
      Canonical (orbit 196 (T - 2)) e (W + 1) ∧
      (∀ i, i < W + 1 → columnSum e (W + 1) i = v i) ∧
      Canonical (orbit 196 (T - 1)) q (W + 1) ∧
      (∀ i, i < W + 1 → columnSum q (W + 1) i = r i) := by
  let u := columnSum g W
  let v := nextColumns u W
  let r := nextColumns v (W + 1)
  have hG : carry u W = 1 := hcG
  have hIter1 : iterPairs u W 1 = (W + 1, v) := by
    simp only [iterPairs, nextWidth, hG, Nat.one_ne_zero, if_false]
    rfl
  obtain ⟨e, he, hmE⟩ := iterPairs_representation (orbit 196 (T - 3)) g u W 1 hg
    (fun _ _ => rfl)
  rw [hIter1] at he hmE
  have hTime1 : orbit (orbit 196 (T - 3)) 1 = orbit 196 (T - 2) := by
    rw [← LychrelCertificates.orbit_add, show T - 3 + 1 = T - 2 by omega]
  rw [hTime1] at he
  have hEC : carry (columnSum e (W + 1)) (W + 1) = 0 :=
    hlater (T - 2) (by omega) (by omega) e (W + 1) he
  have hE : carry v (W + 1) = 0 :=
    (carry_congr_upto (columnSum e (W + 1)) v (W + 1) hmE
      (W + 1) (Nat.le_refl _)).symm.trans hEC
  have hIter2 : iterPairs u W 2 = (W + 1, r) := by
    simp only [iterPairs, nextWidth, hG, Nat.one_ne_zero, if_false]
    change (nextWidth v (W + 1), nextColumns v (W + 1)) = (W + 1, r)
    simp only [nextWidth, hE, if_true]
    rfl
  obtain ⟨q, hq, hmQ⟩ := iterPairs_representation (orbit 196 (T - 3)) g u W 2 hg
    (fun _ _ => rfl)
  rw [hIter2] at hq hmQ
  have hTime2 : orbit (orbit 196 (T - 3)) 2 = orbit 196 (T - 1) := by
    rw [← LychrelCertificates.orbit_add, show T - 3 + 2 = T - 1 by omega]
  rw [hTime2] at hq
  have hQC : carry (columnSum q (W + 1)) (W + 1) = 0 :=
    hlater (T - 1) (by omega) (by omega) q (W + 1) hq
  have hQ : carry r (W + 1) = 0 :=
    (carry_congr_upto (columnSum q (W + 1)) r (W + 1) hmQ
      (W + 1) (Nat.le_refl _)).symm.trans hQC
  exact ⟨hE, hQ, e, q, he, hmE, hq, hmQ⟩

#print axioms actual196_later_nongrowth_flags
end P196.Direct196Nongrowth.TerminalTailOuterHead
