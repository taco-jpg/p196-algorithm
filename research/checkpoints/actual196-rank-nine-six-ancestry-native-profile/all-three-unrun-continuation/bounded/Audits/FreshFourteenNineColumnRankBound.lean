import P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound

open SevenColumn SevenColumn.Certificate

example
    (n a b c d e : Nat) (q : List Nat)
    (ha : a=9 ∨ a=18) (hb : b=5 ∨ b=14) (hc : c=2 ∨ c=11)
    (hd : d=8 ∨ d=17) (he : e=1 ∨ e=10)
    (path : BackPath (LongEdge 9) n [14,3,11,0,a,b,c,d,e] q) : n≤14 :=
  P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound n a b c d e q ha hb hc hd he path

#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound
