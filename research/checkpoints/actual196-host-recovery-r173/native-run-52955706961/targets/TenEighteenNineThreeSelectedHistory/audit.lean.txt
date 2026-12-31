import P196.Actual196NongrowthAdjacency.TenEighteenNineThreeSelectedHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.TenEighteenNineThreeSelectedHistory
set_option autoImplicit false
set_option Elab.async false

example (u r m : Nat) :
    ASelectedFifth u r m =
  10*(1-r)+2+u+4*m := by
  rfl

#print P196.Actual196NongrowthAdjacency.TenEighteenNineThreeSelectedHistory.ASelectedFifth

example (u v : Nat) :
    BSelectedFifth u v =
  10+(3+u+9*v)/2 := by
  rfl

#print P196.Actual196NongrowthAdjacency.TenEighteenNineThreeSelectedHistory.BSelectedFifth

example (q : Nat → Nat) (K r m n : Nat) :
    APorts q K r m n ↔
  r<2 ∧ m<2 ∧ n<2 ∧ r≤m ∧
  r=DecimalDigits.carry q (K-3) ∧ m=DecimalDigits.carry q (K-4) ∧
  n=DecimalDigits.carry q (K-5) ∧
  [DecimalDigits.carry q 0,DecimalDigits.carry q 1,DecimalDigits.carry q 2,
    DecimalDigits.carry q 3,DecimalDigits.carry q 4,DecimalDigits.carry q 5]=
    [0,1,0,1,r,m] ∧
  [DecimalDigits.carry q K,DecimalDigits.carry q (K-1),
    DecimalDigits.carry q (K-2),DecimalDigits.carry q (K-3),
    DecimalDigits.carry q (K-4),DecimalDigits.carry q (K-5)]=[1,0,1,r,m,n] := by
  rfl

#print P196.Actual196NongrowthAdjacency.TenEighteenNineThreeSelectedHistory.APorts

example (q : Nat → Nat) (K v n : Nat) :
    BPorts q K v n ↔
  v<2 ∧ n<2 ∧ v=DecimalDigits.carry q (K-4) ∧
  n=DecimalDigits.carry q (K-5) ∧
  [DecimalDigits.carry q 0,DecimalDigits.carry q 1,DecimalDigits.carry q 2,
    DecimalDigits.carry q 3,DecimalDigits.carry q 4,DecimalDigits.carry q 5]=
    [0,1,1,1,0,v] ∧
  [DecimalDigits.carry q K,DecimalDigits.carry q (K-1),
    DecimalDigits.carry q (K-2),DecimalDigits.carry q (K-3),
    DecimalDigits.carry q (K-4),DecimalDigits.carry q (K-5)]=[1,1,0,0,v,n] := by
  rfl

#print P196.Actual196NongrowthAdjacency.TenEighteenNineThreeSelectedHistory.BPorts

example (t W u : Nat) (d : Nat → Nat) :
    AHistory t W u d ↔
  Canonical (orbit 196 t) d W ∧
  wordPrefix (columnSum d W) 5=[2,9,12,5,5+2*u] ∧ 10≤W ∧ 2≤t ∧
  ∃ (e h : Nat → Nat) (K r m n : Nat),
    PreviousColumnRow t W d e K 1 ∧ K+1=W ∧ 9≤K ∧
    wordPrefix (columnSum e K) 5=[11,7,14,9*r,5+2*u+9*m] ∧
    APorts (columnSum e K) K r m n ∧
    PreviousColumnRow (t-1) K e h K 0 ∧
    wordPrefix (columnSum h K) 5=[5,13,16,9+5*r,ASelectedFifth u r m] ∧
    (K=9 → u=0 ∧ m=1 ∧ n=r) := by
  rfl

#print P196.Actual196NongrowthAdjacency.TenEighteenNineThreeSelectedHistory.AHistory

example (t W u : Nat) (d : Nat → Nat) :
    BHistory t W u d ↔
  Canonical (orbit 196 t) d W ∧
  wordPrefix (columnSum d W) 5=[2,14,11,15,4+2*u] ∧ 10≤W ∧ 3≤t ∧
  ∃ (e f h : Nat → Nat) (K v n : Nat),
    PreviousColumnRow t W d e W 0 ∧
    wordPrefix (columnSum e W) 5=[1,7,5,17,11+u] ∧
    PreviousColumnRow (t-1) W e f K 1 ∧ K+1=W ∧ 9≤K ∧
    wordPrefix (columnSum f K) 5=[10,15,9,7,4+u+9*v] ∧
    BPorts (columnSum f K) K v n ∧
    PreviousColumnRow (t-1-1) K f h K 0 ∧
    wordPrefix (columnSum h K) 5=[5,7,9,13,BSelectedFifth u v] ∧
    (K=9 → u=1 ∧ v=1 ∧ n=0) := by
  rfl

#print P196.Actual196NongrowthAdjacency.TenEighteenNineThreeSelectedHistory.BHistory

example (t W u : Nat) (d : Nat → Nat) :
    SelectedHistory t W u d ↔
  Canonical (orbit 196 t) d W ∧
  wordPrefix (columnSum d W) 5=[10,18,9,3,1+9*u] ∧
  u<2 ∧ 10≤W ∧ 4≤t ∧
  ∃ (e f : Nat → Nat),
    PreviousColumnRow t W d e W 0 ∧
    wordPrefix (columnSum e W) 5=[5,9,4,11,10+4*u] ∧
    PreviousColumnRow (t-1) W e f W 0 ∧
    (AHistory (t-1-1) W u f ∨ BHistory (t-1-1) W u f) := by
  rfl

#print P196.Actual196NongrowthAdjacency.TenEighteenNineThreeSelectedHistory.SelectedHistory

example
    (t W u : Nat) (d : Nat → Nat) (room : 4≤W) (hu : u<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[10,18,9,3,1+9*u]) :
    SelectedHistory t W u d := by
  exact P196.Actual196NongrowthAdjacency.TenEighteenNineThreeSelectedHistory.actual_ten_eighteen_nine_three_selected_history t W u d room hu can word

example
    (t W u : Nat) (d : Nat → Nat) (room : 4≤W) (hu : u<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[10,18,9,3,1+9*u]) :
    10≤W := by
  exact P196.Actual196NongrowthAdjacency.TenEighteenNineThreeSelectedHistory.actual_ten_eighteen_nine_three_width t W u d room hu can word

#print axioms P196.Actual196NongrowthAdjacency.TenEighteenNineThreeSelectedHistory.actual_ten_eighteen_nine_three_selected_history
#print axioms P196.Actual196NongrowthAdjacency.TenEighteenNineThreeSelectedHistory.actual_ten_eighteen_nine_three_width
