import P196.Foundations.LychrelDigitSums

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace P196.Direct196Nongrowth.NongrowingNineColumn

open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

private theorem ng_emission (q : Nat → Nat) (L i : Nat)
    (hng : carry q L = 0) :
    nextColumns q L i = output q i + backOutput q L i := by
  simp only [nextColumns, hng, if_true, columnSum, reflected, backOutput]

theorem nongrowing_nine_column_outputs
    (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L)
    (hNG : carry q L=0) (hNine : q i=9) :
    nextColumns q L i=0 ∨ nextColumns q L i=9 ∨
      nextColumns q L i=18 := by
  have hl : carry q i≤1 :=
    carry_bounded q L ha.2.2.1 i (by omega)
  have hb : backCarry q L (i+1)≤1 :=
    carry_bounded q L ha.2.2.1 (L-(i+1)) (Nat.sub_le _ _)
  have hc := column_equation q i
  have hr := back_column_equation q L i ha.2.2.2.1 hi
  have ho := output_bounded q i
  have hro : backOutput q L i≤9 :=
    output_bounded q (L-1-i)
  have hLow : output q i=0 ∨ output q i=9 := by omega
  have hBack : backOutput q L i=0 ∨ backOutput q L i=9 := by omega
  have he := ng_emission q L i hNG
  rcases hLow with hLow | hLow <;>
    rcases hBack with hBack | hBack <;> omega

end P196.Direct196Nongrowth.NongrowingNineColumn
