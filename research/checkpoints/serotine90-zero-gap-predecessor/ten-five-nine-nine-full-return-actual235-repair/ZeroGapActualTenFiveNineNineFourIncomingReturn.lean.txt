import P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingReturn
import P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingRefinement

/-!
SOURCE_ONLY_NATIVE_PENDING.
Extend the existing canonical four-step attachment on its SAME returned
witnesses. All original canonical, admissibility, width and full finite-join
fields are retained, and the new correlated return is appended.
No new caller time or ancestor premise is introduced.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingReturn

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingRefinement
open P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingRefinement
open P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- All eight SAME witnesses and all seventeen prior fields, then the new return. -/
def CanonicalFourIncomingReturn (n : Nat) (d : Nat → Nat) (L : Nat) : Prop :=
  ∃ a A b B c C v V,
    Canonical (orbit n 3) a A ∧
    Canonical (orbit n 2) b B ∧
    Canonical (orbit n 1) c C ∧
    Canonical n v V ∧
    Admissible A (columnSum a A) ∧
    Admissible B (columnSum b B) ∧
    Admissible C (columnSum c C) ∧
    Admissible V (columnSum v V) ∧
    nextWidth (columnSum a A) A = L ∧
    (∀ i, i < L → columnSum d L i = nextColumns (columnSum a A) A i) ∧
    nextWidth (columnSum b B) B = A ∧
    (∀ i, i < A → nextColumns (columnSum b B) B i = columnSum a A i) ∧
    nextWidth (columnSum c C) C = B ∧
    (∀ i, i < B → nextColumns (columnSum c C) C i = columnSum b B i) ∧
    nextWidth (columnSum v V) V = C ∧
    (∀ i, i < C → nextColumns (columnSum v V) V i = columnSum c C i) ∧
    FourIncomingRefinement (columnSum b B) (columnSum a A) B A ∧
    FourIncomingReturn (columnSum v V) (columnSum c C) (columnSum b B) (columnSum a A) V C B A

private theorem extend_canonical_return
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 5)
    (h2 : columnSum d L 2 = 9)
    (h3 : columnSum d L 3 = 9)
    (hparent : CanonicalFourIncoming n d L) :
    CanonicalFourIncomingReturn n d L := by
  obtain ⟨a, A, b, B, c, C, v, V, ha, hb, hc, hv,
    haAdm, hbAdm, hcAdm, hvAdm, hAL, hda, hBA, hba, hCB, hcb, hVC, hvc, hold⟩ := hparent
  have hnew := four_incoming_ten_five_nine_nine_return
    (columnSum v V) (columnSum c C) (columnSum b B) (columnSum a A)
    V C B A hvAdm hcAdm hbAdm haAdm hVC hvc hCB hcb hBA hba
    (by rw [hAL]; exact hL)
    ((hda 0 (by omega)).symm.trans h0)
    ((hda 1 (by omega)).symm.trans h1)
    ((hda 2 (by omega)).symm.trans h2)
    ((hda 3 (by omega)).symm.trans h3)
  exact ⟨a, A, b, B, c, C, v, V, ha, hb, hc, hv,
    haAdm, hbAdm, hcAdm, hvAdm, hAL, hda, hBA, hba, hCB, hcb, hVC, hvc, hold, hnew⟩

theorem four_reverse_add_ten_five_nine_nine_return
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (orbit n 4) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 5)
    (h2 : columnSum d L 2 = 9)
    (h3 : columnSum d L 3 = 9) :
    CanonicalFourIncomingReturn n d L := by
  have hparent := four_reverse_add_ten_five_nine_nine_refinement
    n d L hn hd hL h0 h1 h2 h3
  exact extend_canonical_return n d L hL h0 h1 h2 h3 hparent

theorem actual196_ten_five_nine_nine_return
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hk : 4 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 5)
    (h2 : columnSum d L 2 = 9)
    (h3 : columnSum d L 3 = 9) :
    CanonicalFourIncomingReturn (orbit 196 (k-4)) d L := by
  have hparent := actual196_ten_five_nine_nine_refinement
    k d L hk hd hL h0 h1 h2 h3
  exact extend_canonical_return (orbit 196 (k-4)) d L hL h0 h1 h2 h3 hparent

#print axioms four_reverse_add_ten_five_nine_nine_return
#print axioms actual196_ten_five_nine_nine_return

end P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingReturn
