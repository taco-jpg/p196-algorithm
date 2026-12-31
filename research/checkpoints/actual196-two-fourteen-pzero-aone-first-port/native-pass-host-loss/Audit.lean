import P196.Actual196NongrowthAdjacency.TwoFourteenPZeroAOneFirstPort

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196TwoFourteenOuterAncestry Actual196TwoFourteenOuterDescent
open Actual196TwoFourteenPZeroPrehistory Actual196TwoFourteenPZeroAOne
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice (FiveTwelveGrowingPorts)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open P196.Actual196NongrowthAdjacency.TwoFourteenPZeroFifthHistory

open P196.Actual196NongrowthAdjacency.TwoFourteenPZeroAOneFirstPort

example
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : PZeroFifthRefinedFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7) :
    PZeroAOneFirstPortFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 := by
  exact P196.Actual196NongrowthAdjacency.TwoFourteenPZeroAOneFirstPort.seven_step_pzero_aone_first_port_refined t L d e1 e2 e3 e4 e5 e6 e7 J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 history

example
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : PZeroAOneFirstPortFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7) :
    PZeroFifthRefinedFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 := by
  exact P196.Actual196NongrowthAdjacency.TwoFourteenPZeroAOneFirstPort.seven_step_pzero_aone_first_port_forget t L d e1 e2 e3 e4 e5 e6 e7 J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 history

example
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat)
    (history : PZeroAOneFirstPortHistory t L J7 z r b c n7 e7) :
    PZeroAOneBZeroHistory t L J7 z r b c n7 e7 := by
  exact P196.Actual196NongrowthAdjacency.TwoFourteenPZeroAOneFirstPort.pzero_aone_first_port_history_forget t L J7 z r b c n7 e7 history

example
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat) :
    PZeroAOneFirstPortHistory t L J7 z r b c n7 e7 ↔
  PZeroActualSource t L J7 z r 1 b c n7 e7 ∧
    ∃ e K f Q p j k n0,
      SameNongrowingFourStep (t-7) J7 e7 e K
        [12,16,4+2*z+9*b,2+3*z+2*r+9*c]
        [6,8,2+z+4*b,10*b+(2+3*z+2*r+9*c)/2] ∧
      Canonical (orbit 196 (t-9)) f Q ∧ Q+1 = K ∧ 5 ≤ Q ∧ Q+4 = L ∧
      nextWidth (columnSum f Q) Q = K ∧
      (∀ i, i < K → nextColumns (columnSum f Q) Q i = columnSum e K i) ∧
      AOneGrowingPorts (columnSum f Q) Q z r b c p j k n0 ∧
      ∃ g H x, SameNongrowingFourStep (t-9) Q f g H
        [15,2+9*p,z+4*b+9*j,(10*b+(2+3*z+2*r+9*c)/2-(z+4*b))+9*k]
        [7,11+4*p,AOneNGThird p z b j,x] ∧
      ∃ h W a l m n w, Canonical (orbit 196 (t-11)) h W ∧
        W+1 = H ∧ W+5 = L ∧ 5 ≤ W ∧ t-11 < t ∧ W < L ∧
        nextWidth (columnSum h W) W = H ∧
        (∀ i, i < H → nextColumns (columnSum h W) W i = columnSum g H i) ∧
        SixteenAOneNextPorts (columnSum h W) W p z b j a l m n x w ∧
        (p = 0 → j = 1) ∧ (p = 0 → 0 < z+4*b) ∧
        (p = 0 → a = 1 ∧ z+b = 1 ∧
          (b = 0 → r = 0 ∧ c = 0 ∧ k = 0 ∧ l = 0 ∧ m = 1 ∧ n = 1 ∧
            w = 9 ∧ x = 10 ∧
            wordPrefix (columnSum h W) 4 = [16,13,0,9] ∧ 7 ≤ W)) ∧
        (p = 0 → b = 0 → 9 ≤ W ∧ CorrelatedBZeroAncestry (t-11) W h) ∧ p=1 := by
  rfl

#print PZeroAOneFirstPortHistory

example
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat) :
    PZeroAOneFirstPortFrame t L d e1 e2 e3 e4 e5 e6 e7 J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 ↔
  PZeroFifthRefinedFrame t L d e1 e2 e3 e4 e5 e6 e7
    J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 ∧
  (a=1 → PZeroAOneFirstPortHistory t L J7 z r b c n7 e7) := by
  rfl

#print PZeroAOneFirstPortFrame

example
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat) :
    SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7 J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 ↔
  wordPrefix (columnSum d L) 4 = [2,14,11,17] ∧ 8 ≤ L ∧
  (PreviousColumnRow t L d e1 J1 0 ∧ J1 = L ∧
    wordPrefix (columnSum e1 J1) 4 = [1,7,5,18] ∧
    TwoFourteenNongrowingPorts (columnSum e1 J1) J1) ∧
  (PreviousColumnRow (t-1) J1 e1 e2 J2 1 ∧ J2+1 = J1 ∧ 7 ≤ J2 ∧
    OneSevenFiveGrowingPorts (columnSum e2 J2) J2 n0 ∧
    wordPrefix (columnSum e2 J2) 4 = [10,15,9,8] ∧ (J2 = 7 → n0 = 1)) ∧
  (PreviousColumnRow (t-2) J2 e2 e3 J3 0 ∧ J3 = J2 ∧ 7 ≤ J3 ∧
    wordPrefix (columnSum e3 J3) 4 = [5,7,9,14] ∧
    FiveSevenNineNongrowingPorts (columnSum e3 J3) J3) ∧
  (PreviousColumnRow (t-3) J3 e3 e4 J4 1 ∧ J4+1 = J3 ∧ 6 ≤ J4 ∧
    FiveTwelveGrowingPorts (columnSum e4 J4) J4 p z r n4 ∧
    DecimalDigits.carry (columnSum e4 J4) 4 = r ∧
    wordPrefix (columnSum e4 J4) 4 = [14,2+9*p,7+9*z,7+9*r] ∧
    (J4 = 6 → z = r ∧ n4 = p) ∧ (J4 = 7 → r = 1 ∧ n4 = z) ∧
    (J4 = 6 → p = 0 ∧ z = 1 ∧ r = 1 ∧ n4 = 0)) ∧
  (PreviousColumnRow (t-4) J4 e4 e5 J5 0 ∧ J5 = J4 ∧ 6 ≤ J5 ∧
    wordPrefix (columnSum e5 J5) 4 =
      [7,1+4*p,3+5*z+10*p,FourteenTwoFourth p z r] ∧
    FourteenTwoNongrowingPorts (columnSum e5 J5) J5 p z r) ∧
  (PreviousColumnRow (t-5) J5 e5 e6 J6 0 ∧ J6 = J5 ∧ 6 ≤ J6 ∧
    wordPrefix (columnSum e6 J6) 4 = [3,10+2*p,11+5*p+2*z,6+5*z+2*r] ∧
    SevenOnePlusNongrowingPorts (columnSum e6 J6) J6 p z r) ∧
  (PreviousColumnRow (t-6) J6 e6 e7 J7 1 ∧ J7+1 = J6 ∧ 5 ≤ J7 ∧
    FiveTwelveGrowingPorts (columnSum e7 J7) J7 a b c n7 ∧
    ThreeTenPlusGrowingCases (columnSum e7 J7) p z r a b c n7) := by
  rfl

#print SevenStepFrame

example
    (t L J7 z r a b c n7 : Nat) (e7 : Nat → Nat) :
    PZeroActualSource t L J7 z r a b c n7 e7 ↔
  Canonical (orbit 196 (t-7)) e7 J7 ∧ J7+3 = L ∧ 5 ≤ J7 ∧
    z < 2 ∧ r < 2 ∧ FiveTwelveGrowingPorts (columnSum e7 J7) J7 a b c n7 ∧
    DecimalDigits.carry (columnSum e7 J7) 4 = c ∧
    wordPrefix (columnSum e7 J7) 4 = [12,7+9*a,4+2*z+9*b,2+3*z+2*r+9*c] := by
  rfl

#print PZeroActualSource

example (t L z r a b c : Nat) (d : Nat → Nat) :
    PZeroPrevious t L z r a b c d ↔
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 0 ∧
    NoOverflow [12,7+9*a,4+2*z+9*b,2+3*z+2*r+9*c]
      (wordPrefix (columnSum e K) 4) 0 0 ∧
    wordPrefix (columnSum e K) 4 =
      [6,3+5*a,10*(1-a)+2+z+4*b,10*b+(1+a+3*z+2*r+9*c)/2] := by
  rfl

#print PZeroPrevious

example
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat) :
    PZeroAOneBZeroHistory t L J7 z r b c n7 e7 ↔
  PZeroActualSource t L J7 z r 1 b c n7 e7 ∧
    ∃ e K f Q p j k n0,
      SameNongrowingFourStep (t-7) J7 e7 e K
        [12,16,4+2*z+9*b,2+3*z+2*r+9*c]
        [6,8,2+z+4*b,10*b+(2+3*z+2*r+9*c)/2] ∧
      Canonical (orbit 196 (t-9)) f Q ∧ Q+1 = K ∧ 5 ≤ Q ∧ Q+4 = L ∧
      nextWidth (columnSum f Q) Q = K ∧
      (∀ i, i < K → nextColumns (columnSum f Q) Q i = columnSum e K i) ∧
      AOneGrowingPorts (columnSum f Q) Q z r b c p j k n0 ∧
      ∃ g H x, SameNongrowingFourStep (t-9) Q f g H
        [15,2+9*p,z+4*b+9*j,(10*b+(2+3*z+2*r+9*c)/2-(z+4*b))+9*k]
        [7,11+4*p,AOneNGThird p z b j,x] ∧
      ∃ h W a l m n w, Canonical (orbit 196 (t-11)) h W ∧
        W+1 = H ∧ W+5 = L ∧ 5 ≤ W ∧ t-11 < t ∧ W < L ∧
        nextWidth (columnSum h W) W = H ∧
        (∀ i, i < H → nextColumns (columnSum h W) W i = columnSum g H i) ∧
        SixteenAOneNextPorts (columnSum h W) W p z b j a l m n x w ∧
        (p = 0 → j = 1) ∧ (p = 0 → 0 < z+4*b) ∧
        (p = 0 → a = 1 ∧ z+b = 1 ∧
          (b = 0 → r = 0 ∧ c = 0 ∧ k = 0 ∧ l = 0 ∧ m = 1 ∧ n = 1 ∧
            w = 9 ∧ x = 10 ∧
            wordPrefix (columnSum h W) 4 = [16,13,0,9] ∧ 7 ≤ W)) ∧
        (p = 0 → b = 0 → 9 ≤ W ∧ CorrelatedBZeroAncestry (t-11) W h) := by
  rfl

#print PZeroAOneBZeroHistory

example (z r X : Nat) :
    PZeroFifthValues z r X ↔
  (z=0 ∧ r=0 ∧ (X=2 ∨ X=3 ∨ X=5 ∨ X=11 ∨ X=12 ∨ X=14)) ∨
  (z=0 ∧ r=1 ∧ (X=5 ∨ X=6 ∨ X=8 ∨ X=9 ∨ X=14 ∨ X=15 ∨ X=17)) ∨
  (z=1 ∧ r=0 ∧ (X=2 ∨ X=9 ∨ X=11)) ∨
  (z=1 ∧ r=1 ∧ (X=2 ∨ X=4 ∨ X=5 ∨ X=11 ∨ X=13 ∨ X=14)) := by
  rfl

#print PZeroFifthValues

example (q : Nat → Nat) (K z r c : Nat) :
    PZeroFifthRestriction q K z r c ↔
  PZeroFifthValues z r (q 4) ∧
  DecimalDigits.carry q (K-5)<2 ∧ DecimalDigits.carry q 4=c ∧
  DecimalDigits.carry q (K-4)=(q 4+DecimalDigits.carry q (K-5))/10 ∧
  (q 4=9 →
    (z=0 ∧ r=1 ∧ c=0 ∧ DecimalDigits.carry q (K-5)=1) ∨
    (z=1 ∧ r=0 ∧ c=1 ∧ DecimalDigits.carry q (K-5)=0)) := by
  rfl

#print PZeroFifthRestriction

example
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat) :
    PZeroFifthRefinedFrame t L d e1 e2 e3 e4 e5 e6 e7 J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 ↔
  SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
    J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 ∧ p=0 ∧
  (columnSum d L 4=11 ∨ columnSum d L 4=14) ∧
  PZeroActualSource t L J7 z r a b c n7 e7 ∧
  PZeroPrevious (t-7) J7 z r a b c e7 ∧
  PZeroFifthRestriction (columnSum e7 J7) J7 z r c ∧
  8≤J7 ∧ 11≤L ∧
  (J7=8 → z=0 ∧ r=0 ∧ columnSum e7 J7 4=2+9*c) ∧
  (a=1 → PZeroAOneBZeroHistory t L J7 z r b c n7 e7) := by
  rfl

#print PZeroFifthRefinedFrame

example
    (t L : Nat) (d e : Nat → Nat) (K mode : Nat) :
    PreviousColumnRow t L d e K mode ↔
  Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = mode := by
  rfl

#print PreviousColumnRow

example (p z b j : Nat) :
    AOneNGThird p z b j = (z+4*b+9*j+20*p-1)/2 := by
  rfl

#print AOneNGThird

example (q : Nat → Nat) (K z r b c p j k n : Nat) :
    AOneGrowingPorts q K z r b c p j k n ↔
  p < 2 ∧ j < 2 ∧ k < 2 ∧ n < 2 ∧
  DecimalDigits.carry q K = 1 ∧
  DecimalDigits.carry q 1 = 1 ∧
  DecimalDigits.carry q 2 = p ∧
  DecimalDigits.carry q 3 = j ∧
  DecimalDigits.carry q 4 = k ∧
  DecimalDigits.carry q (K-1) = p ∧
  DecimalDigits.carry q (K-2) = j ∧
  DecimalDigits.carry q (K-3) = k ∧
  DecimalDigits.carry q (K-4) = n ∧
  wordPrefix q 4 =
    [15,2+9*p,z+4*b+9*j,
      (10*b+(2+3*z+2*r+9*c)/2-(z+4*b))+9*k] ∧
  (b = 1 → c = 0) ∧ (z = 0 → b = 0 → j ≤ p) := by
  rfl

#print AOneGrowingPorts

example
    (q : Nat → Nat) (K p z b j a l m n x w : Nat) :
    SixteenAOneNextPorts q K p z b j a l m n x w ↔
  a < 2 ∧ l < 2 ∧ m < 2 ∧ n < 2 ∧ w < 19 ∧
    DecimalDigits.carry q K = 1 ∧
    DecimalDigits.carry q 1 = 1 ∧
    DecimalDigits.carry q 2 = a ∧
    DecimalDigits.carry q 3 = l ∧
    DecimalDigits.carry q (K-1) = a ∧
    DecimalDigits.carry q (K-2) = l ∧
    DecimalDigits.carry q (K-3) = m ∧
    DecimalDigits.carry q (K-4) = n ∧
    wordPrefix q 4 =
      [16,4+4*p+9*a,AOneNGThird p z b j-(4+4*p)+9*l,w] ∧
    SevenColumn.carry (AOneNGThird p z b j-(4+4*p)+9*l) m = l ∧
    SevenColumn.carry w n = m ∧
    x = lowDigit w l +
      lowDigit (AOneNGThird p z b j-(4+4*p)+9*l) m ∧
    (AOneNGThird p z b j = 4+4*p → l ≤ a) := by
  rfl

#print SixteenAOneNextPorts

example (t L : Nat) (d : Nat → Nat) :
    CorrelatedBZeroAncestry t L d ↔
  ∃ e a K b H c J, e < 2 ∧
    SameNongrowingFourStep t L d a K
      [16,13,0,9] [8,6,10,4+5*e] ∧
    SameNongrowingFourStep (t-1) K a b H
      [8,6,10,4+5*e] [4,3,5,2+2*e] ∧
    SameNongrowingFourStep ((t-1)-1) H b c J
      [4,3,5,2+2*e] [2,1,12,10+e] ∧
    ∃ f Q v n, Canonical (orbit 196 (t-4)) f Q ∧
      Q+1 = L ∧ 6 ≤ Q ∧ t-4 < t ∧ Q < L ∧
      nextWidth (columnSum f Q) Q = J ∧
      (∀ i, i < J → nextColumns (columnSum f Q) Q i = columnSum c J i) ∧
      ElevenNineTwoPorts (columnSum f Q) Q e v n := by
  rfl

#print CorrelatedBZeroAncestry

example
    (t L : Nat) (d e : Nat → Nat) (K : Nat) (p s : List Nat) :
    SameNongrowingFourStep t L d e K p s ↔
  Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 0 ∧
    wordPrefix (columnSum d L) 4 = p ∧
    wordPrefix (columnSum e K) 4 = s ∧
    NoOverflow p (wordPrefix (columnSum e K) 4) 0 0 := by
  rfl

#print SameNongrowingFourStep

#check P196.Actual196NongrowthAdjacency.TwoFourteenPZeroAOneFirstPort.seven_step_pzero_aone_first_port_refined
#print axioms P196.Actual196NongrowthAdjacency.TwoFourteenPZeroAOneFirstPort.seven_step_pzero_aone_first_port_refined

#check P196.Actual196NongrowthAdjacency.TwoFourteenPZeroAOneFirstPort.seven_step_pzero_aone_first_port_forget
#print axioms P196.Actual196NongrowthAdjacency.TwoFourteenPZeroAOneFirstPort.seven_step_pzero_aone_first_port_forget

#check P196.Actual196NongrowthAdjacency.TwoFourteenPZeroAOneFirstPort.pzero_aone_first_port_history_forget
#print axioms P196.Actual196NongrowthAdjacency.TwoFourteenPZeroAOneFirstPort.pzero_aone_first_port_history_forget

example
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7)
    (hpzero : p=0) :
    PZeroAOneUnguardedFirstPortFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 := by
  exact P196.Actual196NongrowthAdjacency.TwoFourteenPZeroAOneFirstPort.seven_step_pzero_aone_first_port_unguarded t L d e1 e2 e3 e4 e5 e6 e7 J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 history hpzero

example
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : PZeroAOneUnguardedFirstPortFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7) :
    SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 := by
  exact P196.Actual196NongrowthAdjacency.TwoFourteenPZeroAOneFirstPort.seven_step_pzero_aone_first_port_unguarded_forget t L d e1 e2 e3 e4 e5 e6 e7 J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 history

example
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat) :
    PZeroAOneUnguardedFirstPortFrame t L d e1 e2 e3 e4 e5 e6 e7 J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 ↔
  SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
    J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 ∧ p=0 ∧
  (a=1 → PZeroAOneFirstPortHistory t L J7 z r b c n7 e7) := by
  rfl

#print PZeroAOneUnguardedFirstPortFrame

example
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat) :
    PZeroAOneFurtherHistory t L J7 z r b c n7 e7 ↔
  PZeroActualSource t L J7 z r 1 b c n7 e7 ∧
    ∃ e K f Q p j k n0,
      SameNongrowingFourStep (t-7) J7 e7 e K
        [12,16,4+2*z+9*b,2+3*z+2*r+9*c]
        [6,8,2+z+4*b,10*b+(2+3*z+2*r+9*c)/2] ∧
      Canonical (orbit 196 (t-9)) f Q ∧ Q+1 = K ∧ 5 ≤ Q ∧ Q+4 = L ∧
      nextWidth (columnSum f Q) Q = K ∧
      (∀ i, i < K → nextColumns (columnSum f Q) Q i = columnSum e K i) ∧
      AOneGrowingPorts (columnSum f Q) Q z r b c p j k n0 ∧
      ∃ g H x, SameNongrowingFourStep (t-9) Q f g H
        [15,2+9*p,z+4*b+9*j,(10*b+(2+3*z+2*r+9*c)/2-(z+4*b))+9*k]
        [7,11+4*p,AOneNGThird p z b j,x] ∧
      ∃ h W a l m n w, Canonical (orbit 196 (t-11)) h W ∧
        W+1 = H ∧ W+5 = L ∧ 5 ≤ W ∧ t-11 < t ∧ W < L ∧
        nextWidth (columnSum h W) W = H ∧
        (∀ i, i < H → nextColumns (columnSum h W) W i = columnSum g H i) ∧
        SixteenAOneNextPorts (columnSum h W) W p z b j a l m n x w ∧
        (p = 0 → j = 1) ∧ (p = 0 → 0 < z+4*b) := by
  rfl

#print PZeroAOneFurtherHistory

example
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat) :
    PZeroAOneCorrelatedHistory t L J7 z r b c n7 e7 ↔
  PZeroActualSource t L J7 z r 1 b c n7 e7 ∧
    ∃ e K f Q p j k n0,
      SameNongrowingFourStep (t-7) J7 e7 e K
        [12,16,4+2*z+9*b,2+3*z+2*r+9*c]
        [6,8,2+z+4*b,10*b+(2+3*z+2*r+9*c)/2] ∧
      Canonical (orbit 196 (t-9)) f Q ∧ Q+1 = K ∧ 5 ≤ Q ∧ Q+4 = L ∧
      nextWidth (columnSum f Q) Q = K ∧
      (∀ i, i < K → nextColumns (columnSum f Q) Q i = columnSum e K i) ∧
      AOneGrowingPorts (columnSum f Q) Q z r b c p j k n0 ∧
      ∃ g H x, SameNongrowingFourStep (t-9) Q f g H
        [15,2+9*p,z+4*b+9*j,(10*b+(2+3*z+2*r+9*c)/2-(z+4*b))+9*k]
        [7,11+4*p,AOneNGThird p z b j,x] ∧
      ∃ h W a l m n w, Canonical (orbit 196 (t-11)) h W ∧
        W+1 = H ∧ W+5 = L ∧ 5 ≤ W ∧ t-11 < t ∧ W < L ∧
        nextWidth (columnSum h W) W = H ∧
        (∀ i, i < H → nextColumns (columnSum h W) W i = columnSum g H i) ∧
        SixteenAOneNextPorts (columnSum h W) W p z b j a l m n x w ∧
        (p = 0 → j = 1) ∧ (p = 0 → 0 < z+4*b) ∧
        (p = 0 → a = 1 ∧ z+b = 1 ∧
          (b = 0 → r = 0 ∧ c = 0 ∧ k = 0 ∧ l = 0 ∧ m = 1 ∧ n = 1 ∧
            w = 9 ∧ x = 10 ∧
            wordPrefix (columnSum h W) 4 = [16,13,0,9] ∧ 7 ≤ W)) := by
  rfl

#print PZeroAOneCorrelatedHistory

#check P196.Actual196NongrowthAdjacency.TwoFourteenPZeroAOneFirstPort.seven_step_pzero_aone_first_port_unguarded
#print axioms P196.Actual196NongrowthAdjacency.TwoFourteenPZeroAOneFirstPort.seven_step_pzero_aone_first_port_unguarded

#check P196.Actual196NongrowthAdjacency.TwoFourteenPZeroAOneFirstPort.seven_step_pzero_aone_first_port_unguarded_forget
#print axioms P196.Actual196NongrowthAdjacency.TwoFourteenPZeroAOneFirstPort.seven_step_pzero_aone_first_port_unguarded_forget
