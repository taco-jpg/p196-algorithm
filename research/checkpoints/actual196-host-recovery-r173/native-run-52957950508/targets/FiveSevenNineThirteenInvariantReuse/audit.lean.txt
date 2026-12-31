import P196.Actual196NongrowthAdjacency.FiveSevenNineThirteenInvariantReuse
open Agent124.CodeCert Agent124.FwdW3 SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example
    (p z : Nat) (hp : p<2) (hz : z<2) :
    lookupC fset (wordCode [14,2+9*p,7+9*z]) = some 0 := by
  exact P196.Actual196NongrowthAdjacency.FiveSevenNineThirteenInvariantReuse.retained_b_source_heads_mem p z hp hz

#print axioms P196.Actual196NongrowthAdjacency.FiveSevenNineThirteenInvariantReuse.retained_b_source_heads_mem
