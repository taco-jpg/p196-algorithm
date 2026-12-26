import P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases
import P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth

/-!
SOURCE_ONLY_NATIVE_PENDING.

Four SAME incoming rows into10/5/9/9 refine the existing two-row alternatives.
Exactly the two second-row tails2/11/4/4 and2/11/4/7 are removed using
the independent two-incoming2/11/4 fourth restriction on v→c→b.
The other four correlated tails, the complete nearest-growing branch,
and the nearest nongrowing5/2/14/14 alternative are retained.
No occurrence or global orbit assertion is made.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingRefinement

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- The four retained clauses are byte-exact clauses2/3/5/6 of SecondTail. -/
def RefinedSecondTail (b a : Nat → Nat) (B : Nat) : Prop :=
  (a 2 = 9 ∧ a 3 = 9 ∧ b 2 = 9 ∧ b 3 = 4 ∧
   carry b 3 = 1 ∧ carry b 4 = 0 ∧ carry b (B-3) = 0 ∧ carry b (B-4) = 0) ∨
  (a 2 = 9 ∧ a 3 = 9 ∧ b 2 = 9 ∧ b 3 = 9 ∧
   carry b 3 = 1 ∧ carry b 4 = 1 ∧ carry b (B-3) = 0 ∧ carry b (B-4) = 0) ∨
  (a 2 = 9 ∧ a 3 = 14 ∧ b 2 = 9 ∧ b 3 = 6 ∧
   carry b 3 = 1 ∧ carry b 4 = 0 ∧ carry b (B-3) = 0 ∧ carry b (B-4) = 1) ∨
  (a 2 = 14 ∧ a 3 = 14 ∧ b 2 = 6 ∧ b 3 = 17 ∧
   carry b 3 = 0 ∧ carry b 4 = 1 ∧ carry b (B-3) = 1 ∧ carry b (B-4) = 0)

/-- Preserve every common SecondProfile field. -/
def RefinedSecondProfile (b a : Nat → Nat) (B : Nat) : Prop :=
  4 ≤ B ∧ b 0 = 2 ∧ b 1 = 11 ∧
  carry b 1 = 0 ∧ carry b 2 = 1 ∧
  carry b (B-1) = 1 ∧ carry b (B-2) = 0 ∧ RefinedSecondTail b a B

/-- The nearest-growing branch is unchanged. -/
def FourIncomingRefinement (b a : Nat → Nat) (B A : Nat) : Prop :=
  (carry a A = 1 ∧ GrowingProfile a A) ∨
  (carry a A = 0 ∧ carry b B = 0 ∧ B = A ∧
   NongrowingProfile a A ∧ RefinedSecondProfile b a B)

private theorem refine_second_tail
    (v c b a : Nat → Nat) (V C B : Nat)
    (hv : Admissible V v) (hc : Admissible C c)
    (hVC : nextWidth v V = C)
    (hvc : ∀ i, i < C → nextColumns v V i = c i)
    (hCB : nextWidth c C = B)
    (hcb : ∀ i, i < B → nextColumns c C i = b i)
    (hB : 4 ≤ B) (hb0 : b 0 = 2) (hb1 : b 1 = 11)
    (htail : SecondTail b a B) :
    RefinedSecondTail b a B := by
  have hprune : b 2 = 4 → b 3 ≠ 4 ∧ b 3 ≠ 7 := by
    intro hb2
    have hfourth := two_incoming_two_eleven_four_fourth_cases
      v c V C hv hc hVC hvc
      (by simpa only [hCB] using hB)
      ((hcb 0 (by omega)).trans hb0)
      ((hcb 1 (by omega)).trans hb1)
      ((hcb 2 (by omega)).trans hb2)
    have hsame : nextColumns c C 3 = b 3 := hcb 3 (by omega)
    rw [hsame] at hfourth
    constructor
    · intro hbad
      omega
    · intro hbad
      omega
  rcases htail with h1 | h2 | h3 | h4 | h5 | h6
  · have hb2 : b 2 = 4 := h1.2.2.1
    have hb3 : b 3 = 4 := h1.2.2.2.1
    exact False.elim ((hprune hb2).1 hb3)
  · exact Or.inl h2
  · exact Or.inr (Or.inl h3)
  · have hb2 : b 2 = 4 := h4.2.2.1
    have hb3 : b 3 = 7 := h4.2.2.2.1
    exact False.elim ((hprune hb2).2 hb3)
  · exact Or.inr (Or.inr (Or.inl h5))
  · exact Or.inr (Or.inr (Or.inr h6))

/-- Thin composition on the full v→c→b→a→target history. -/
theorem four_incoming_ten_five_nine_nine_refinement
    (v c b a : Nat → Nat) (V C B A : Nat)
    (hv : Admissible V v) (hc : Admissible C c)
    (hb : Admissible B b) (ha : Admissible A a)
    (hVC : nextWidth v V = C)
    (hvc : ∀ i, i < C → nextColumns v V i = c i)
    (hCB : nextWidth c C = B)
    (hcb : ∀ i, i < B → nextColumns c C i = b i)
    (hBA : nextWidth b B = A)
    (hba : ∀ i, i < A → nextColumns b B i = a i)
    (hW : 4 ≤ nextWidth a A)
    (h0 : nextColumns a A 0 = 10)
    (h1 : nextColumns a A 1 = 5)
    (h2 : nextColumns a A 2 = 9)
    (h3 : nextColumns a A 3 = 9) :
    FourIncomingRefinement b a B A := by
  have hold := two_incoming_ten_five_nine_nine_cases
    b a B A hb ha hBA hba hW h0 h1 h2 h3
  rcases hold with hG | ⟨haNG, hbNG, hBAeq, haProfile, hbProfile⟩
  · exact Or.inl hG
  · rcases hbProfile with ⟨hB, hb0, hb1, hl1, hl2, hr1, hr2, htail⟩
    have htailNew := refine_second_tail v c b a V C B hv hc
      hVC hvc hCB hcb hB hb0 hb1 htail
    exact Or.inr ⟨haNG, hbNG, hBAeq, haProfile,
      ⟨hB, hb0, hb1, hl1, hl2, hr1, hr2, htailNew⟩⟩

#print axioms four_incoming_ten_five_nine_nine_refinement

end P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingRefinement
