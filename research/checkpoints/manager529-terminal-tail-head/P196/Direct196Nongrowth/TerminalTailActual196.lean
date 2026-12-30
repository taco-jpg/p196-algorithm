import P196.Direct196Nongrowth.TerminalTailOuterHead
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

namespace P196.Direct196Nongrowth.TerminalTailOuterHead
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

/-- Supplied canonical G and D are at the exact times T-3 and T. The
growth100 clock derives their width and complete active-column map; a low
outer column of supplied D then forces the outer head of supplied G. -/
theorem actual196_tail100_source_head
    (T W Z : Nat) (g d : Nat → Nat) (hT : 3 ≤ T)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hd : Canonical (orbit 196 T) d Z)
    (hcG : carry (columnSum g W) W = 1)
    (hcE : carry (nextColumns (columnSum g W) W) (W + 1) = 0)
    (hcQ : carry (nextColumns (nextColumns (columnSum g W) W) (W + 1)) (W + 1) = 0)
    (hD : columnSum d Z 0 ≤ 9) :
    Z = W + 1 ∧
    (∀ i, i < Z → (iterPairs (columnSum g W) W 3).2 i = columnSum d Z i) ∧
    (columnSum g W 0 = 10 ∨ columnSum g W 0 = 11) := by
  let v := columnSum g W
  let out := nextColumns (nextColumns (nextColumns v W) (W + 1)) (W + 1)
  have hIter : iterPairs v W 3 = (W + 1, out) := by
    have hG : carry v W = 1 := hcG
    have hE : carry (nextColumns v W) (W + 1) = 0 := hcE
    have hQ : carry (nextColumns (nextColumns v W) (W + 1)) (W + 1) = 0 := hcQ
    simp only [iterPairs, nextWidth, hG, Nat.one_ne_zero, if_false, hE, hQ, if_true]
    rfl
  obtain ⟨r, hr, hm⟩ := iterPairs_representation (orbit 196 (T - 3)) g v W 3 hg
    (fun _ _ => rfl)
  rw [hIter] at hr hm
  have hTime : orbit (orbit 196 (T - 3)) 3 = orbit 196 T := by
    rw [← LychrelCertificates.orbit_add, show T - 3 + 3 = T by omega]
  rw [hTime] at hr
  obtain ⟨hWidth, hSame⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 T) r d (W + 1) Z hr hd
  have hMap : ∀ i, i < Z → out i = columnSum d Z i := by
    intro i hi
    exact (hm i (by omega)).symm.trans (hSame i (by omega))
  have hLow : out 0 ≤ 9 := by rw [hMap 0 hd.1]; exact hD
  have hHead := canonical196_tail100_source_head (T - 3) W g hg hcG hcE hcQ hLow
  refine ⟨hWidth.symm, ?_, hHead⟩
  intro i hi
  change (iterPairs v W 3).2 i = columnSum d Z i
  rw [hIter]
  exact hMap i hi

#print axioms actual196_tail100_source_head
end P196.Direct196Nongrowth.TerminalTailOuterHead
