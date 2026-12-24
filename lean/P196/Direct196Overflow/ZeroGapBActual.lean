import P196.Direct196Overflow.ZeroGapB
import P196.Agent104P620Witness.ActualPrefix

/-!
# Actual one-step image of the B zero-gap family

The actual final carry is retained. A next head of eleven rules out width
growth, so a fitting next prefix also fits the previous full word. This
discharges the otherwise necessary short-boundary case before applying the
existing actual prefix projection.
-/
namespace Direct196Overflow.ZeroGapBActual

open DecimalDigits FoldedDecimal SevenColumnProjection

set_option Elab.async false

/-- An actual next column-sum head of eleven cannot be an overflow image. -/
theorem head_eleven_no_overflow (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hh : nextColumns q L 0 = 11) :
    DecimalDigits.carry q L = 0 := by
  by_cases h0 : DecimalDigits.carry q L = 0
  · exact h0
  · have hb := DecimalDigits.carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
    have h1 : DecimalDigits.carry q L = 1 := by omega
    have he := folded_emission_overflow q L 0 ha.1 h1
    have hc0 : DecimalDigits.carry q 0 = 0 := rfl
    simp only [Nat.sub_zero, extended, Nat.lt_irrefl, if_false, h1,
      hc0, Nat.add_zero] at he
    have hm : q 0 % 10 < 10 := Nat.mod_lt _ (by decide)
    omega

/-- An actual next B prefix with a binary follower forces follower eleven
and the exact previous prefix. The only width premise is fit in the next
actual word; no previous-width or free-carry assumption is added. -/
theorem actual_pair_image (q : Nat → Nat) (L m b : Nat)
    (ha : Admissible L q) (hfit : m + 4 ≤ nextWidth q L)
    (hb : b = 0 ∨ b = 11)
    (hp : wordPrefix (nextColumns q L) (m + 4) = ZeroGapB.target m b) :
    b = 11 ∧ DecimalDigits.carry q L = 0 ∧
      wordPrefix q (m + 4) = ZeroGapB.source m := by
  have hh := congrArg (fun w : List Nat => w.headD 0) hp
  have hhead : nextColumns q L 0 = 11 := by
    simpa [wordPrefix, segment, ZeroGapB.target] using hh
  have hc := head_eleven_no_overflow q L ha hhead
  have hw : m + 4 ≤ L := by
    simpa [nextWidth, hc] using hfit
  have hactual := actual_longCompatible q L (m + 4) ha (by omega) hw
  rw [hp] at hactual
  rcases hb with rfl | rfl
  · exact False.elim ((ZeroGapB.compatible m (wordPrefix q (m + 4))).1 hactual)
  · exact ⟨rfl, hc, (ZeroGapB.compatible m (wordPrefix q (m + 4))).2.mp hactual⟩

#print axioms head_eleven_no_overflow
#print axioms actual_pair_image

end Direct196Overflow.ZeroGapBActual
