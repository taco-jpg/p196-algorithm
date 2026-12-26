import P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFourIncomingReturn
import P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFifthColumnReturn

/-!
SOURCE_ONLY_NATIVE_PENDING.
The existing public four-incoming wrapper supplies all eight SAME row/width
witnesses. This module reuses them without choosing a new representation.
Every canonical fact, admissibility, width join and complete finite join
remains in the result. The actual196 age premise stays exactly four steps.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFifthColumnReturn

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn
open P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFourIncomingReturn
open P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFifthColumnReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def FifthColumnData
    (v c b a : Nat → Nat) (V C B A : Nat) : Prop :=
  FourIncomingReturn v c b a V C B A ∧
  a 4 = 9 ∧ b 4 = 9 ∧ c 4 = 14 ∧
  carry a 5 = 0 ∧ carry b 5 = 0 ∧ carry c 5 = 1 ∧
  carry a (A-5) = 1 ∧ carry b (B-5) = 1 ∧ carry c (C-5) = 0 ∧
  11 ≤ C ∧ 10 ≤ V ∧ OldestFourteenFifth v V

def CanonicalFourIncomingFifth (n : Nat) (d : Nat → Nat) (L : Nat) : Prop :=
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
    FifthColumnData (columnSum v V) (columnSum c C)
      (columnSum b B) (columnSum a A) V C B A


private theorem canonical_fifth_of_return
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hret : CanonicalFourIncoming n d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 4)
    (h2 : columnSum d L 2 = 18)
    (h3 : columnSum d L 3 = 9) :
    CanonicalFourIncomingFifth n d L := by
  obtain ⟨a, A, b, B, c, C, v, V, ha, hb, hc, hv,
    haAdm, hbAdm, hcAdm, hvAdm, hAL, hda, hBA, hba,
    hCB, hcb, hVC, hvc, _hOld⟩ := hret
  have hFifth : FifthColumnData
      (columnSum v V) (columnSum c C) (columnSum b B) (columnSum a A)
      V C B A := by
    exact four_incoming_ten_four_eighteen_nine_fifth_column_return
      (columnSum v V) (columnSum c C) (columnSum b B) (columnSum a A)
      V C B A hvAdm hcAdm hbAdm haAdm hVC hCB hBA hvc hcb hba
      (by rw [hAL]; exact hL)
      ((hda 0 (by omega)).symm.trans h0)
      ((hda 1 (by omega)).symm.trans h1)
      ((hda 2 (by omega)).symm.trans h2)
      ((hda 3 (by omega)).symm.trans h3)
  exact ⟨a, A, b, B, c, C, v, V, ha, hb, hc, hv,
    haAdm, hbAdm, hcAdm, hvAdm, hAL, hda, hBA, hba,
    hCB, hcb, hVC, hvc, hFifth⟩

theorem four_reverse_add_ten_four_eighteen_nine_fifth_column_return
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (orbit n 4) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 4)
    (h2 : columnSum d L 2 = 18)
    (h3 : columnSum d L 3 = 9) :
    CanonicalFourIncomingFifth n d L := by
  exact canonical_fifth_of_return n d L
    (four_reverse_add_ten_four_eighteen_nine_return
      n d L hn hd hL h0 h1 h2 h3)
    hL h0 h1 h2 h3

theorem actual196_ten_four_eighteen_nine_fifth_column_return
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hk : 4 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 4)
    (h2 : columnSum d L 2 = 18)
    (h3 : columnSum d L 3 = 9) :
    CanonicalFourIncomingFifth (orbit 196 (k-4)) d L := by
  exact canonical_fifth_of_return (orbit 196 (k-4)) d L
    (actual196_ten_four_eighteen_nine_return
      k d L hk hd hL h0 h1 h2 h3)
    hL h0 h1 h2 h3

#print axioms four_reverse_add_ten_four_eighteen_nine_fifth_column_return
#print axioms actual196_ten_four_eighteen_nine_fifth_column_return

end P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFifthColumnReturn
