import P196.Actual196NongrowthAdjacency.ZeroFourSixth
import P196.Actual196NongrowthAdjacency.ZeroFourWidth

/-! Source-only composition of the separate width and sixth-column results.
The original predecessor width premise remains K >= 4.
No dependency is compiled or re-proved in this file.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroFourSixthRefined

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
set_option autoImplicit false
set_option Elab.async false

/-- The same actual history has width at least eleven and only two fifth tuples. -/
theorem same_history_width_and_sixth_restriction
    (P : Nat → Nat) (K : Nat) (hP : Admissible K P) (hK : 4 ≤ K) :
    let U := nextColumns P K
    let L := nextWidth P K
    carry U L = 0 →
    carry (T U L) L = 0 →
    carry (R U L) L = 0 →
    Q U L 0 = 11 →
    U 1 = 7 →
    (U 2 = 10 ∨ U 2 = 11) →
    Q U L 1 = 0 →
    Q U L 2 = 4 →
    carry (Q U L) L = 1 →
    carry (nextColumns (Q U L) L) (L+1) = 0 →
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) (L+1) = 0 →
    nextColumns (nextColumns (nextColumns (Q U L) L) (L+1)) (L+1) 2 ≤ 9 →
    11 ≤ K ∧
    (U 3,Q U L 3,carry U (L-4),carry (T U L) (L-4),carry (R U L) (L-4))
      = (3,14,1,1,0) ∧
    ((P 4,U 4,Q U L 4,carry U (L-5),carry (T U L) (L-5),carry (R U L) (L-5))
        = (5,15,4,0,1,1) ∨
     (P 4,U 4,Q U L 4,carry U (L-5),carry (T U L) (L-5),carry (R U L) (L-5))
        = (6,16,13,1,0,0)) := by
  dsimp only
  intro hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hgQ hA hB hS2
  have hWidth := ZeroFourWidth.same_history_width_ge_eleven P K hP hK
    hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hgQ hA hB hS2
  have hK6 : 6 ≤ K := Nat.le_trans (by decide : 6 ≤ 11) hWidth
  exact ⟨hWidth,
    ZeroFourSixth.same_history_sixth_excludes_eighteen P K hP hK6
      hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hgQ hA hB hS2⟩

#print axioms same_history_width_and_sixth_restriction

end P196.Actual196NongrowthAdjacency.ZeroFourSixthRefined
