import P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles

set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hG : carry q L = 1) (h0 : nextColumns q L 0 = 10) :
    nextColumns q L 1 ≤ 9 := by
  exact growing_outer_ten_second_le_nine q L hq hG h0

example
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (h0 : nextColumns q L 0 = 10) (h1 : 10 ≤ nextColumns q L 1) :
    carry q L = 0 := by
  exact outer_ten_large_second_forces_nongrowth q L hq h0 h1

example
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hW : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 10)
    (h1 : nextColumns q L 1 = 13)
    (h2 : nextColumns q L 2 = 5 ∨ nextColumns q L 2 = 14)
    (h3 : nextColumns q L 3 = 5 ∨ nextColumns q L 3 = 14) :
    TenThirteenFiveFourteenIncomingProfile q L := by
  exact ten_thirteen_five_fourteen_incoming_profile q L hq hW h0 h1 h2 h3

#check @P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles.growing_outer_ten_second_le_nine
#check @P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles.outer_ten_large_second_forces_nongrowth
#check @P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles.ten_thirteen_five_fourteen_incoming_profile

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles.growing_outer_ten_second_le_nine
#print axioms P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles.outer_ten_large_second_forces_nongrowth
#print axioms P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles.ten_thirteen_five_fourteen_incoming_profile
