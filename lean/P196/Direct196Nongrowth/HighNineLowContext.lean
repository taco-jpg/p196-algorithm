import P196.Direct196Nongrowth.SourceNineRuns
import P196.Direct196Nongrowth.TwoOverflowPrefix

/-!
# Exterior context of high/low original nine contacts

INACTIVE SOURCE DRAFT: not compiled or kernel-replayed.

The original word, actual overflow, and complete successor grammar are
unchanged. An opposite-flank nine-run is already known to be a singleton.
When its high flank is at least fifteen, the next source coefficient on
that high side is nonnine and satisfies two scalar inequalities.

The neutral exterior case is excluded with its actual entering carry;
it is never passed to a reset-pair theorem. Both physical margins are
derived, including the possible first or last source position.
The eighteen specializations use the accepted companion theorem.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- The reset emission beside a high flank must itself be high. The
adjacent base bound then becomes the two original-coefficient inequalities. -/
private theorem high_flank_reset_bounds (p s r : Nat)
    (hp : 15 ≤ p) (hemit : r = base s + (p - 9))
    (hadj : base r + (p - 10) ≤ 9) :
    19 ≤ p + base s ∧ 2 * p + base s ≤ 37 := by
  have hrHigh : 10 ≤ r := by
    by_cases hh : 10 ≤ r
    · exact hh
    · have hk : kap r = 0 := if_neg hh
      have hb : base r = r := by
        simp only [base, hk, Nat.mul_zero, Nat.sub_zero]
      rw [hb] at hadj
      omega
  have hk : kap r = 1 := if_pos hrHigh
  have hb : base r = r - 9 := by
    simp only [base, hk, Nat.mul_one]
  rw [hb] at hadj
  constructor <;> omega

/-- On the high-left side of an opposite-flank original nine-run, a flank
p at least fifteen forces the exterior nonnine coefficient s to satisfy
19 <= p + base s and 2*p + base s <= 37. The source exterior index is
strictly beyond position zero; no extra margin or carry is assumed. -/
theorem overflow_before_small_grammar_high_low_nine_context
    (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hgrammar : LocalSmallGrammar (nextColumns q L) (L + 1))
    (hr : MaximalRun q L 9 a b) (hal : 0 < a) (hbr : b < L)
    (hp : 15 ≤ q (a - 1)) (hlow : q b < 9) :
    b = a + 1 ∧ 2 < a ∧ q (a - 2) ≠ 9 ∧
      19 ≤ q (a - 1) + base (q (a - 2)) ∧
      2 * q (a - 1) + base (q (a - 2)) ≤ 37 := by
  have hab := hr.1
  have hpBound := ha.2.2.1 (a - 1) (by omega)
  have hhead : q 0 = 9 :=
    (overflow_before_small_grammar_prefix q L ha hg hgrammar).2.1
  have hnotHead : a - 1 ≠ 0 := by
    intro h
    have hh := hp
    rw [h, hhead] at hh
    omega
  have hprevPositive : 0 < a - 1 := by omega
  have hkl : kap (q (a - 1)) = 1 := if_pos (by omega)
  have hkr : kap (q b) = 0 := if_neg (by omega)
  have hop : kap (q (a - 1)) + kap (q b) = 1 := by rw [hkl, hkr]
  have hsingle := overflow_before_small_grammar_opposite_nine_singleton
    q L a b ha hg hgrammar hr hal hbr hop
  obtain ⟨hboundaryInt, _⟩ :=
    nine_overflow_boundaries q L a b ha hr hal hbr hg
  rw [hkl, hkr] at hboundaryInt
  have hboundary : nextColumns q L a = q (a - 1) - 10 := by omega
  have hnonOutput : nextColumns q L (a - 1) ≠ 9 := by
    intro hnine
    have hlocal := hgrammar.2.2 (a - 1) hprevPositive (by omega) hnine
    rw [show a - 1 + 1 = a by omega, hboundary] at hlocal
    rcases hlocal with hzeros | hhighs <;> omega
  have hbaseBoundary : base (q (a - 1) - 10) = q (a - 1) - 10 := by
    have hk : kap (q (a - 1) - 10) = 0 := if_neg (by omega)
    simp only [base, hk, Nat.mul_zero, Nat.sub_zero]
  have hadj := hgrammar.2.1 a hal (by omega) hnonOutput (by omega)
  rw [hboundary, hbaseBoundary] at hadj

  have hnonSource : q (a - 2) ≠ 9 := by
    intro hnine
    have hlowBit := carry_bounded q L ha.2.2.1 (a - 1) (by omega)
    have hinnerBit := carry_bounded q L ha.2.2.1
      (L - 1 - (a - 1)) (by omega)
    have hback := (folded_carry_transition q L (a - 1)
      (by omega) ha.2.2.2.1).2
    have hhighCarry : carry q (L - (a - 1)) = 1 := by omega
    have hemit := next_overflow_pos q L (a - 1) ha hg
      hprevPositive (by omega)
    rw [hhighCarry, show a - 1 - 1 = a - 2 by omega, hnine] at hemit
    have hvalue : nextColumns q L (a - 1) =
        (q (a - 1) - 10) + carry q (a - 1) := by omega
    have hk : kap (nextColumns q L (a - 1)) = 0 := if_neg (by omega)
    have hb : base (nextColumns q L (a - 1)) = nextColumns q L (a - 1) := by
      simp only [base, hk, Nat.mul_zero, Nat.sub_zero]
    rw [hb] at hadj
    omega

  have hreset := overflow_reset_pair q L (a - 1) ha hg
    hprevPositive (by omega)
    (by simpa only [show a - 1 - 1 = a - 2 by omega] using hnonSource)
    (by omega)
  have hbaseHigh : base (q (a - 1)) = q (a - 1) - 9 := by
    simp only [base, hkl, Nat.mul_one]
  rw [show a - 1 - 1 = a - 2 by omega, hbaseHigh] at hreset
  have hbounds := high_flank_reset_bounds (q (a - 1)) (q (a - 2))
    (nextColumns q L (a - 1)) hp hreset hadj
  have hnotZero : a - 2 ≠ 0 := by
    intro h
    rw [h, hhead] at hnonSource
    exact hnonSource rfl
  have hmargin : 2 < a := by omega
  exact ⟨hsingle, hmargin, hnonSource, hbounds.1, hbounds.2⟩

/-- The reflected high-right contact has the same scalar restrictions,
with the literal following source coefficient and a derived right margin.
Every carry in the neutral-case exclusion belongs to the original q. -/
theorem overflow_before_small_grammar_low_high_nine_context
    (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hgrammar : LocalSmallGrammar (nextColumns q L) (L + 1))
    (hr : MaximalRun q L 9 a b) (hal : 0 < a) (hbr : b < L)
    (hlow : q (a - 1) < 9) (hp : 15 ≤ q b) :
    b = a + 1 ∧ b + 2 < L ∧ q (b + 1) ≠ 9 ∧
      19 ≤ q b + base (q (b + 1)) ∧
      2 * q b + base (q (b + 1)) ≤ 37 := by
  have hab := hr.1
  have hpBound := ha.2.2.1 b hbr
  have hhead : q 0 = 9 :=
    (overflow_before_small_grammar_prefix q L ha hg hgrammar).2.1
  have hmirrorHead : q (L - 1) = 9 := by
    have hs := ha.2.2.2.1 0 ha.1
    simpa only [Nat.sub_zero] using (hs.symm.trans hhead)
  have hnotLast : b ≠ L - 1 := by
    intro h
    have hh := hp
    rw [h, hmirrorHead] at hh
    omega
  have hnextInterior : b + 1 < L := by omega
  have hkl : kap (q (a - 1)) = 0 := if_neg (by omega)
  have hkr : kap (q b) = 1 := if_pos (by omega)
  have hop : kap (q (a - 1)) + kap (q b) = 1 := by rw [hkl, hkr]
  have hsingle := overflow_before_small_grammar_opposite_nine_singleton
    q L a b ha hg hgrammar hr hal hbr hop
  obtain ⟨_, hboundaryInt⟩ :=
    nine_overflow_boundaries q L a b ha hr hal hbr hg
  rw [hkl, hkr] at hboundaryInt
  have hboundary : nextColumns q L b = q b - 10 := by omega
  have hnonOutput : nextColumns q L (b + 1) ≠ 9 := by
    intro hnine
    have hlocal := hgrammar.2.2 (b + 1) (by omega) (by omega) hnine
    rw [show b + 1 - 1 = b by omega, hboundary] at hlocal
    rcases hlocal with hzeros | hhighs <;> omega
  have hbaseBoundary : base (q b - 10) = q b - 10 := by
    have hk : kap (q b - 10) = 0 := if_neg (by omega)
    simp only [base, hk, Nat.mul_zero, Nat.sub_zero]
  have hadj := hgrammar.2.1 (b + 1) (by omega) (by omega)
    (by simpa only [show b + 1 - 1 = b by omega] using
      (show nextColumns q L b ≠ 9 by omega)) hnonOutput
  rw [show b + 1 - 1 = b by omega, hboundary, hbaseBoundary] at hadj

  have hnonSource : q (b + 1) ≠ 9 := by
    intro hnine
    have hlowCarry := carry_reset q L (q b) b ha hbr rfl (by omega)
    rw [hkr] at hlowCarry
    have hhighBit := carry_bounded q L ha.2.2.1 (L - (b + 1)) (by omega)
    have hemit := next_overflow_pos q L (b + 1) ha hg
      (by omega) hnextInterior
    rw [hlowCarry, hnine, show b + 1 - 1 = b by omega] at hemit
    have hvalue : nextColumns q L (b + 1) =
        (q b - 10) + carry q (L - (b + 1)) := by omega
    have hk : kap (nextColumns q L (b + 1)) = 0 := if_neg (by omega)
    have hb : base (nextColumns q L (b + 1)) = nextColumns q L (b + 1) := by
      simp only [base, hk, Nat.mul_zero, Nat.sub_zero]
    rw [hb] at hadj
    omega

  have hreset := overflow_reset_pair q L (b + 1) ha hg
    (by omega) hnextInterior
    (by simpa only [show b + 1 - 1 = b by omega] using (show q b ≠ 9 by omega))
    hnonSource
  have hbaseHigh : base (q b) = q b - 9 := by
    simp only [base, hkr, Nat.mul_one]
  rw [show b + 1 - 1 = b by omega, hbaseHigh] at hreset
  have hemit : nextColumns q L (b + 1) = base (q (b + 1)) + (q b - 9) := by omega
  have hbounds := high_flank_reset_bounds (q b) (q (b + 1))
    (nextColumns q L (b + 1)) hp hemit (by omega)
  have hnotOuter : b + 1 ≠ L - 1 := by
    intro h
    rw [h, hmirrorHead] at hnonSource
    exact hnonSource rfl
  have hmargin : b + 2 < L := by omega
  exact ⟨hsingle, hmargin, hnonSource, hbounds.1, hbounds.2⟩

/-- In the eighteen-nine-zero contact, the preceding original coefficient
is one or ten. The run is a singleton and the exterior position is physical. -/
theorem overflow_before_small_grammar_eighteen_nine_zero_context
    (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hgrammar : LocalSmallGrammar (nextColumns q L) (L + 1))
    (hr : MaximalRun q L 9 a b) (hal : 0 < a) (hbr : b < L)
    (hleft : q (a - 1) = 18) (hright : q b = 0) :
    b = a + 1 ∧ 2 < a ∧ (q (a - 2) = 1 ∨ q (a - 2) = 10) := by
  have hab := hr.1
  obtain ⟨hsingle, hmargin, hnon, hlo, hhi⟩ :=
    overflow_before_small_grammar_high_low_nine_context
      q L a b ha hg hgrammar hr hal hbr (by omega) (by omega)
  have hbaseOne : base (q (a - 2)) = 1 := by
    rw [hleft] at hlo hhi
    omega
  have hcomp := own_companion (q (a - 2)) (ha.2.2.1 (a - 2) (by omega)) hnon
  have hcases : q (a - 2) = 1 ∨ q (a - 2) = 10 := by
    simpa only [Companion, hbaseOne, Nat.reduceAdd] using hcomp
  exact ⟨hsingle, hmargin, hcases⟩

/-- The reflected zero-nine-eighteen contact forces one or ten on the
following original coefficient, with the right physical margin derived. -/
theorem overflow_before_small_grammar_zero_nine_eighteen_context
    (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hgrammar : LocalSmallGrammar (nextColumns q L) (L + 1))
    (hr : MaximalRun q L 9 a b) (hal : 0 < a) (hbr : b < L)
    (hleft : q (a - 1) = 0) (hright : q b = 18) :
    b = a + 1 ∧ b + 2 < L ∧ (q (b + 1) = 1 ∨ q (b + 1) = 10) := by
  obtain ⟨hsingle, hmargin, hnon, hlo, hhi⟩ :=
    overflow_before_small_grammar_low_high_nine_context
      q L a b ha hg hgrammar hr hal hbr (by omega) (by omega)
  have hbaseOne : base (q (b + 1)) = 1 := by
    rw [hright] at hlo hhi
    omega
  have hcomp := own_companion (q (b + 1)) (ha.2.2.1 (b + 1) (by omega)) hnon
  have hcases : q (b + 1) = 1 ∨ q (b + 1) = 10 := by
    simpa only [Companion, hbaseOne, Nat.reduceAdd] using hcomp
  exact ⟨hsingle, hmargin, hcases⟩

#print axioms overflow_before_small_grammar_high_low_nine_context
#print axioms overflow_before_small_grammar_low_high_nine_context
#print axioms overflow_before_small_grammar_eighteen_nine_zero_context
#print axioms overflow_before_small_grammar_zero_nine_eighteen_context

end Direct196Nongrowth
