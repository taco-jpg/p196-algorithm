import P196.Actual196NongrowthAdjacency.OneFourThreeLowZeroHistory
import P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory

/-! SOURCE_ONLY_NATIVE_PENDING.
Attach the new fifth4/13 continuation to the SAME e/K/f selected by
the actual low-zero theorem. The original complete selected history is
the first conjunct. Only the next h is selected by the imported extender.
The old fifth5/14 case is outside b+c=1 and uses its existing TailModes. -/
namespace P196.Actual196NongrowthAdjacency.OneFourThreeFourThirteenHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn (actual_width_four_positive)
open P196.Actual196NongrowthAdjacency.OneFourThreeLowZeroHistory
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
set_option autoImplicit false
set_option Elab.async false

def FourThirteenRootHistory
    (t W b c : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat) : Prop :=
  (PreviousColumnRow t W d e K 1 ∧ K+1=W ∧
    LowGrowingZeroSources b c (wordPrefix (columnSum e K) 5) ∧
    PreviousColumnRow (t-1) K e f K 0) ∧
  ∃ r z h, FourThirteenTwoStepHistory (t-1) K e f h b r z

theorem extend_same_four_thirteen_root_history
    (t W b c : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat)
    (newFifth : b+c=1) (room : 8≤W)
    (previousE : PreviousColumnRow t W d e K 1) (width : K+1=W)
    (profile : LowGrowingZeroSources b c (wordPrefix (columnSum e K) 5))
    (previousF : PreviousColumnRow (t-1) K e f K 0) :
    FourThirteenRootHistory t W b c d e K f := by
  have retained : PreviousColumnRow t W d e K 1 ∧ K+1=W ∧
      LowGrowingZeroSources b c (wordPrefix (columnSum e K) 5) ∧
      PreviousColumnRow (t-1) K e f K 0 :=
    ⟨previousE,width,profile,previousF⟩
  have bBit : b<2 := profile.1.1
  obtain ⟨r,z,rBit,zBit,sourceE⟩ := profile.2
  have fifth : 3+b+c+9*z=4+9*z := by omega
  have wordE : wordPrefix (columnSum e K) 5=[10,3,0,7+b+9*r,4+9*z] := by
    simpa only [fifth] using sourceE
  have positiveF := actual_width_four_positive ((t-1)-1) K f
    (by omega) previousF.1
  have clockE : 2≤t-1 := by omega
  obtain ⟨h,history⟩ := extend_same_four_thirteen_two_step_history
    (t-1) K b r z e f clockE (by omega) bBit rBit zBit
      previousE.1 wordE previousF
  exact ⟨retained,r,z,h,history⟩

theorem actual_one_four_three_four_thirteen_history
    (t W b c : Nat) (d : Nat → Nat)
    (bBit : b<2) (cBit : c<2) (newFifth : b+c=1)
    (room : 8≤W) (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[1,4,3,7+b,10+2*b+c]) :
    ∃ e K f, FourThirteenRootHistory t W b c d e K f := by
  obtain ⟨e,K,f,previousE,width,profile,previousF⟩ :=
    actual_one_four_three_low_zero_history t W b c d
      bBit cBit (by intro bZero; omega) room can word
  exact ⟨e,K,f,extend_same_four_thirteen_root_history
    t W b c d e K f newFifth room previousE width profile previousF⟩

#print axioms extend_same_four_thirteen_root_history
#print axioms actual_one_four_three_four_thirteen_history
end P196.Actual196NongrowthAdjacency.OneFourThreeFourThirteenHistory
