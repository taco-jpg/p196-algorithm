import P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFifthColumnReturn
import P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineSixthColumnReturn

/-!
SOURCE_ONLY_NATIVE_PENDING.
The existing canonical fifth-column result supplies all eight SAME witnesses.
Its complete fifth-column data is retained. The sixth-column refinement is
applied to precisely those rows and complete joins; no representation is
chosen again. Both public interfaces retain all ten original arguments.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineSixthColumnReturn

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFifthColumnReturn
open P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineSixthColumnReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def SixthColumnData
    (v c b a : Nat → Nat) (V C B A : Nat) : Prop :=
  FifthColumnData v c b a V C B A ∧ SixthColumnSplit v c b a V C B A

def CanonicalFourIncomingSixth (n : Nat) (d : Nat → Nat) (L : Nat) : Prop :=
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
    SixthColumnData (columnSum v V) (columnSum c C)
      (columnSum b B) (columnSum a A) V C B A

private theorem canonical_sixth_of_fifth
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hret : CanonicalFourIncomingFifth n d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 4)
    (h2 : columnSum d L 2 = 18)
    (h3 : columnSum d L 3 = 9) :
    CanonicalFourIncomingSixth n d L := by
  obtain ⟨a, A, b, B, c, C, v, V, ha, hb, hc, hv,
    haAdm, hbAdm, hcAdm, hvAdm, hAL, hda, hBA, hba,
    hCB, hcb, hVC, hvc, hOld⟩ := hret
  have hSplit : SixthColumnSplit
      (columnSum v V) (columnSum c C) (columnSum b B) (columnSum a A)
      V C B A := by
    exact (four_incoming_ten_four_eighteen_nine_sixth_column_return
      (columnSum v V) (columnSum c C) (columnSum b B) (columnSum a A)
      V C B A hvAdm hcAdm hbAdm haAdm hVC hCB hBA hvc hcb hba
      (by rw [hAL]; exact hL)
      ((hda 0 (by omega)).symm.trans h0)
      ((hda 1 (by omega)).symm.trans h1)
      ((hda 2 (by omega)).symm.trans h2)
      ((hda 3 (by omega)).symm.trans h3)).2
  have hSixth : SixthColumnData
      (columnSum v V) (columnSum c C) (columnSum b B) (columnSum a A)
      V C B A := ⟨hOld, hSplit⟩
  exact ⟨a, A, b, B, c, C, v, V, ha, hb, hc, hv,
    haAdm, hbAdm, hcAdm, hvAdm, hAL, hda, hBA, hba,
    hCB, hcb, hVC, hvc, hSixth⟩

theorem four_reverse_add_ten_four_eighteen_nine_sixth_column_return
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (orbit n 4) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 4)
    (h2 : columnSum d L 2 = 18)
    (h3 : columnSum d L 3 = 9) :
    CanonicalFourIncomingSixth n d L := by
  exact canonical_sixth_of_fifth n d L
    (four_reverse_add_ten_four_eighteen_nine_fifth_column_return
      n d L hn hd hL h0 h1 h2 h3)
    hL h0 h1 h2 h3

theorem actual196_ten_four_eighteen_nine_sixth_column_return
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hk : 4 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 4)
    (h2 : columnSum d L 2 = 18)
    (h3 : columnSum d L 3 = 9) :
    CanonicalFourIncomingSixth (orbit 196 (k-4)) d L := by
  exact canonical_sixth_of_fifth (orbit 196 (k-4)) d L
    (actual196_ten_four_eighteen_nine_fifth_column_return
      k d L hk hd hL h0 h1 h2 h3)
    hL h0 h1 h2 h3

#print axioms four_reverse_add_ten_four_eighteen_nine_sixth_column_return
#print axioms actual196_ten_four_eighteen_nine_sixth_column_return

end P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineSixthColumnReturn
