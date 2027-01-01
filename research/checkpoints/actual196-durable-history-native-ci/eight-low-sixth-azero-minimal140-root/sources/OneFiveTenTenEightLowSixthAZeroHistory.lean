import P196.Actual196NongrowthAdjacency.OneFiveTenTenEightLowSixthHistory
import P196.Direct196Overflow.BTenThirteenSixFifteenRestriction

/-! SOURCE_ONLY_UNCOMPILED.
SAME growing predecessor refinement of the new actual1510108 low-sixth history.
The accepted original Native113 restriction is reused through its public API. -/
namespace P196.Actual196NongrowthAdjacency.OneFiveTenTenEightLowSixthAZeroHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.OneFiveTenTenEightLowSixthHistory
set_option autoImplicit false
set_option Elab.async false

private theorem actual_source_a_zero
    (t K v a b c u z n : Nat) (e : Nat → Nat)
    (can : Canonical (orbit 196 t) e K)
    (ports : LowSixthEightPorts (columnSum e K) K v a b c u z n) :
    a=0 := by
  have ha : a<2 := ports.1.1
  have hb : b<2 := ports.1.2.1
  have hc : c<2 := ports.1.2.2.1
  have word := congrArg (fun xs : List Nat => xs.take 4) ports.1.2.2.2.2.1
  change wordPrefix (columnSum e K) 4=[10,4+9*a,6+9*b,4+9*c] at word
  rcases (show a=0 ∨ a=1 by omega) with zero | one
  · exact zero
  · have head := congrArg (fun xs : List Nat => xs.take 3) word
    rw [one] at head
    change wordPrefix (columnSum e K) 3=[10,13,6+9*b] at head
    have restricted :=
      Direct196Overflow.BTenThirteenSixFifteenRestriction.actual_ten_thirteen_six_fifteen_restriction
        t K b e hb can head
    have fourth := congrArg (fun xs : List Nat => xs.getD 3 0) word
    change columnSum e K 3=4+9*c at fourth
    omega

def AZeroEightLowSixthHistory (t W v : Nat) (d : Nat → Nat) : Prop :=
  EightLowSixthGrowingHistory t W v d ∧
    ∃ e K b c u z n, 11≤K ∧ K+1=W ∧
      Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      LowSixthEightPorts (columnSum e K) K v 0 b c u z n

theorem refine_supplied_low_sixth_eight_history
    (t W v : Nat) (d : Nat → Nat)
    (history : EightLowSixthGrowingHistory t W v d) :
    AZeroEightLowSixthHistory t W v d := by
  have retained := history
  obtain ⟨_can,_room,_hv,_word,_positive,_wide,
    e,K,a,b,c,u,z,n,sourceRoom,sameWidth,ce,width,columns,mode,ports⟩ := history
  have aZero := actual_source_a_zero (t-1) K v a b c u z n e ce ports
  subst a
  exact ⟨retained,e,K,b,c,u,z,n,sourceRoom,sameWidth,ce,width,columns,mode,ports⟩

theorem actual_one_five_ten_ten_eight_low_sixth_azero_history
    (t W v : Nat) (d : Nat → Nat) (room : 6≤W) (hv : v<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,10,10,8,3+v]) :
    AZeroEightLowSixthHistory t W v d := by
  exact refine_supplied_low_sixth_eight_history t W v d
    (actual_one_five_ten_ten_eight_low_sixth_growing_history t W v d room hv can word)

theorem azero_eight_low_sixth_history_forget
    (t W v : Nat) (d : Nat → Nat)
    (history : AZeroEightLowSixthHistory t W v d) :
    EightLowSixthGrowingHistory t W v d := by
  exact history.1

#print axioms refine_supplied_low_sixth_eight_history
#print axioms actual_one_five_ten_ten_eight_low_sixth_azero_history
#print axioms azero_eight_low_sixth_history_forget
end P196.Actual196NongrowthAdjacency.OneFiveTenTenEightLowSixthAZeroHistory
