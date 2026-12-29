import P196.Direct196Nongrowth.ThreeFourFourteenTwoOlderObstruction
import P196.Direct196Nongrowth.ThreeFourNineTwoOlderIncoming

/-!
SOURCE_ONLY_NOT_RUN. Literal public carrier declarations relocated from three
pending source modules. Names, binders, field order and definition bodies are
unchanged. This module constructs no history and proves no new theorem.
The companion owner sources import this module and omit only these declarations.
-/

set_option autoImplicit false
set_option Elab.async false

namespace Direct196Nongrowth.ThreeFourElevenTwoOlderIncoming

open DecimalDigits FoldedDecimal DecimalPrefixObstruction
  P196.Prefix10171.Branch1279Transport
  Direct196Nongrowth.FourteenCorrelatedTailOneOlderIncoming
  Direct196Nongrowth.ThreeFourFourteenTwoOlderObstruction

def ThreeFourElevenTwoOlderData
    (w z y : Nat → Nat) (LW LZ LY : Nat) : Prop :=
  Admissible LZ z ∧ Admissible LY y ∧
  PhysicalStep z w LZ LW ∧ PhysicalStep y z LY LZ ∧
  Prefix w LW 3 4 11 ∧
  carry z LZ = 1 ∧ LW = LZ + 1 ∧ LZ = LY ∧ 6 ≤ LY ∧
  Prefix z LZ 12 1 9 ∧
  carry z 1 = 1 ∧ carry z 2 = 0 ∧ carry z 3 = 0 ∧
  carry z (LZ - 1) = 0 ∧ carry z (LZ - 2) = 1 ∧
  carry z (LZ - 3) = 1 ∧
  carry y LY = 0 ∧ Prefix y LY 6 0 (y 2) ∧
  carry y 1 = 0 ∧ carry y 2 = 0 ∧
  carry y (LY - 1) = 0 ∧ carry y (LY - 2) = 1 ∧
  carry y (LY - 3) = 1 ∧
  ((y 2 = 9 ∧ carry y 3 = 0) ∨ (y 2 = 14 ∧ carry y 3 = 1))

def CorrelatedTailElevenBranchData
    (t u v w z y : Nat → Nat) (LT LU LV LW LZ LY U V : Nat) : Prop :=
  CorrelatedTailTwoMoreOlderData t u v w z y LT LU LV LW LZ LY U V ∧
  (carry w LW = 0 → carry u (LU - 1) = 1 → U = 1 →
    carry u (LU - 2) = 0 →
    V = 0 ∧ ThreeFourElevenTwoOlderData w z y LW LZ LY)

def FourteenCorrelatedTailElevenBranchData
    (r s t u v w z y : Nat → Nat)
    (LR LS LT LU LV LW LZ LY : Nat) : Prop :=
  FourteenCorrelatedTailTwoMoreOlderData r s t u v w z y LR LS LT LU LV LW LZ LY ∧
  CorrelatedTailElevenBranchData t u v w z y LT LU LV LW LZ LY
    (carry r (LR - 1)) (carry r (LR - 2))

end Direct196Nongrowth.ThreeFourElevenTwoOlderIncoming

namespace Direct196Nongrowth.FourteenCorrelatedTailNoEleven

open DecimalDigits FoldedDecimal DecimalPrefixObstruction
  P196.Prefix10171.Branch1279Transport
  Direct196Nongrowth.ThreeFourElevenTwoOlderIncoming

def CorrelatedTailNoElevenData
    (t u v w z y a b c : Nat → Nat)
    (LT LU LV LW LZ LY LA LB LC U V : Nat) : Prop :=
  CorrelatedTailElevenBranchData t u v w z y LT LU LV LW LZ LY U V ∧
  Admissible LA a ∧ Admissible LB b ∧ Admissible LC c ∧
  PhysicalStep a y LA LY ∧ PhysicalStep b a LB LA ∧
  PhysicalStep c b LC LB ∧
  (carry w LW = 0 → carry u (LU - 1) = 1 → U = 1 →
    carry u (LU - 2) = 1 ∧ V = 1 ∧ w 2 = 9 ∧
    carry w 3 = 0 ∧ carry w (LW - 3) = 1)

def FourteenCorrelatedTailNoElevenData
    (r s t u v w z y a b c : Nat → Nat)
    (LR LS LT LU LV LW LZ LY LA LB LC : Nat) : Prop :=
  FourteenCorrelatedTailElevenBranchData r s t u v w z y LR LS LT LU LV LW LZ LY ∧
  CorrelatedTailNoElevenData t u v w z y a b c LT LU LV LW LZ LY LA LB LC
    (carry r (LR - 1)) (carry r (LR - 2))

end Direct196Nongrowth.FourteenCorrelatedTailNoEleven

namespace Direct196Nongrowth.CanonicalTenNineThreeBOneCZeroAOneTailOlderReturn

open Lychrel196 DecimalDigits FoldedDecimal DecimalPrefixObstruction
  P196.Prefix10171.Branch1279Transport
  Direct196Nongrowth.ThreeFourElevenTwoOlderIncoming
  Direct196Nongrowth.FourteenCorrelatedTailNoEleven
  Direct196Nongrowth.ThreeFourNineTwoOlderIncoming

def ActualCorrelatedTailLateReturnData
    (time : Nat) (dT dU dV w z y : Nat → Nat)
    (LT LU LV LW LZ LY U V : Nat) : Prop :=
  44 ≤ time ∧
  ∃ (a b c d e f : Nat → Nat) (LA LB LC LD LE LF : Nat),
  Canonical (orbit 196 (time - 38)) a LA ∧
  Canonical (orbit 196 (time - 39)) b LB ∧
  Canonical (orbit 196 (time - 40)) c LC ∧
  Canonical (orbit 196 (time - 41)) d LD ∧
  Canonical (orbit 196 (time - 42)) e LE ∧
  Canonical (orbit 196 (time - 43)) f LF ∧
  (time - 38) + 1 = time - 37 ∧
  (time - 39) + 1 = time - 38 ∧
  (time - 40) + 1 = time - 39 ∧
  (time - 41) + 1 = time - 40 ∧
  (time - 42) + 1 = time - 41 ∧
  (time - 43) + 1 = time - 42 ∧
  PhysicalStep (columnSum a LA) (columnSum y LY) LA LY ∧
  PhysicalStep (columnSum b LB) (columnSum a LA) LB LA ∧
  PhysicalStep (columnSum c LC) (columnSum b LB) LC LB ∧
  PhysicalStep (columnSum d LD) (columnSum c LC) LD LC ∧
  PhysicalStep (columnSum e LE) (columnSum d LD) LE LD ∧
  PhysicalStep (columnSum f LF) (columnSum e LE) LF LE ∧
  Admissible LA (columnSum a LA) ∧
  Admissible LB (columnSum b LB) ∧
  Admissible LC (columnSum c LC) ∧
  Admissible LD (columnSum d LD) ∧
  Admissible LE (columnSum e LE) ∧
  Admissible LF (columnSum f LF) ∧
  CorrelatedTailNoElevenData
    (columnSum dT LT) (columnSum dU LU) (columnSum dV LV) (columnSum w LW) (columnSum z LZ) (columnSum y LY) (columnSum a LA) (columnSum b LB) (columnSum c LC)
    LT LU LV LW LZ LY LA LB LC U V ∧
  ThreeFourNineEightOlderData
    (columnSum w LW) (columnSum z LZ) (columnSum y LY) (columnSum a LA) (columnSum b LB) (columnSum c LC) (columnSum d LD) (columnSum e LE) (columnSum f LF)
    LW LZ LY LA LB LC LD LE LF ∧
  carry (columnSum dU LU) (LU - 2) = 1 ∧
  V = 1 ∧
  (columnSum w LW) 2 = 9 ∧
  carry (columnSum w LW) 3 = 0 ∧
  carry (columnSum w LW) (LW - 3) = 1

def ActualCorrelatedTailOlderHistoryData
    (time : Nat) (dT dU dV : Nat → Nat) (LT LU LV U V : Nat) : Prop :=
  ∃ (w z y : Nat → Nat) (LW LZ LY : Nat),
  Canonical (orbit 196 (time - 35)) w LW ∧
  Canonical (orbit 196 (time - 36)) z LZ ∧
  Canonical (orbit 196 (time - 37)) y LY ∧
  (time - 35) + 1 = time - 34 ∧
  (time - 36) + 1 = time - 35 ∧
  (time - 37) + 1 = time - 36 ∧
  PhysicalStep (columnSum w LW) (columnSum dV LV) LW LV ∧
  PhysicalStep (columnSum z LZ) (columnSum w LW) LZ LW ∧
  PhysicalStep (columnSum y LY) (columnSum z LZ) LY LZ ∧
  Admissible LW (columnSum w LW) ∧
  Admissible LZ (columnSum z LZ) ∧
  Admissible LY (columnSum y LY) ∧
  CorrelatedTailElevenBranchData
    (columnSum dT LT) (columnSum dU LU) (columnSum dV LV) (columnSum w LW) (columnSum z LZ) (columnSum y LY)
    LT LU LV LW LZ LY U V ∧
  (carry (columnSum w LW) LW = 0 →
   carry (columnSum dU LU) (LU - 1) = 1 → U = 1 →
   ActualCorrelatedTailLateReturnData time dT dU dV w z y LT LU LV LW LZ LY U V)

end Direct196Nongrowth.CanonicalTenNineThreeBOneCZeroAOneTailOlderReturn
