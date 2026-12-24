import P196.Direct196Overflow.ZeroGapA
import P196.Direct196Overflow.ZeroGapBActual

/-! Actual one-step A-family restrictions. Fit is required only in the next
actual word; its head eleven then proves no width growth and previous fit. -/
namespace Direct196Overflow.ZeroGapAActual
open DecimalDigits FoldedDecimal SevenColumnProjection
set_option Elab.async false

/-- Both possible binary followers retain their exact previous prefixes. -/
theorem actual_pair_image (q : Nat → Nat) (L m b : Nat)
    (ha : Admissible L q) (hfit : m + 5 ≤ nextWidth q L)
    (hb : b = 0 ∨ b = 11)
    (hp : wordPrefix (nextColumns q L) (m + 5) = ZeroGapA.target m b) :
    DecimalDigits.carry q L = 0 ∧
      ((b = 0 ∧ wordPrefix q (m + 5) = ZeroGapA.source m 10) ∨
       (b = 11 ∧ wordPrefix q (m + 5) = ZeroGapA.source m 15)) := by
  have hh := congrArg (fun w : List Nat => w.headD 0) hp
  have hhead : nextColumns q L 0 = 11 := by
    simpa [wordPrefix, segment, ZeroGapA.target] using hh
  have hc := ZeroGapBActual.head_eleven_no_overflow q L ha hhead
  have hw : m + 5 ≤ L := by
    simpa [nextWidth, hc] using hfit
  have hactual := actual_longCompatible q L (m + 5) ha (by omega) hw
  rw [hp] at hactual
  refine ⟨hc, ?_⟩
  rcases hb with rfl | rfl
  · exact Or.inl ⟨rfl, (ZeroGapA.compatible m (wordPrefix q (m + 5))).1.mp hactual⟩
  · exact Or.inr ⟨rfl, (ZeroGapA.compatible m (wordPrefix q (m + 5))).2.mp hactual⟩

#print axioms actual_pair_image
end Direct196Overflow.ZeroGapAActual
