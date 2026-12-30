import P196.Orbit196.NongrowthWindows.NineZero.NongrowingColumn

open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L)
    (hNG : carry q L=0) (hNine : q i=9) :
    nextColumns q L i=0 ∨ nextColumns q L i=9 ∨
      nextColumns q L i=18 := by
  exact @P196.Direct196Nongrowth.NongrowingNineColumn.nongrowing_nine_column_outputs q L i ha hi hNG hNine

#print axioms P196.Direct196Nongrowth.NongrowingNineColumn.nongrowing_nine_column_outputs
