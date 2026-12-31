import P196.Actual196TenThreeFourZeroHighSixthNonzero
import P196.Actual196NineThirteenNineIncoming

/-!
Append the incoming alternatives inside the SAME first-P witness.
The complete prior nonzero history and all its independent ports remain
literal fields. Only the growing alternative forces its original s=0;
both nongrowing fourth-column forms remain open.
-/
namespace Actual196TenThreeFourZeroHighSixthIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TenThreeFourZeroHighSixthGrowingHistory
open Actual196TenThreeFourZeroHighSixthNonzero
open Actual196NineThirteenNineIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FirstPHighSixthIncomingHistory
    (t L v : Nat) (d : Nat → Nat) : Prop :=
  ∃ a K,
    Canonical (orbit 196 (t-1)) a K ∧ 6≤K ∧ t-1<t ∧ K+1=L ∧
    nextWidth (columnSum a K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum a K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum a K) K=1 ∧
    FirstPHighSixthFrame K v (columnSum a K) ∧
    ∃ s m,
      s<2 ∧ m<2 ∧
      wordPrefix (columnSum a K) 6=[9,13,9,9,14,6+v+9*s] ∧
      DecimalDigits.carry (columnSum a K) 1=0 ∧
      DecimalDigits.carry (columnSum a K) 2=1 ∧
      DecimalDigits.carry (columnSum a K) 3=1 ∧
      DecimalDigits.carry (columnSum a K) 4=1 ∧
      DecimalDigits.carry (columnSum a K) 5=1 ∧
      DecimalDigits.carry (columnSum a K) 6=s ∧
      DecimalDigits.carry (columnSum a K) (K-1)=1 ∧
      DecimalDigits.carry (columnSum a K) (K-2)=1 ∧
      DecimalDigits.carry (columnSum a K) (K-3)=1 ∧
      DecimalDigits.carry (columnSum a K) (K-4)=1 ∧
      DecimalDigits.carry (columnSum a K) (K-5)=s ∧
      DecimalDigits.carry (columnSum a K) (K-6)=m ∧
      SevenColumn.carry (columnSum a K 5) m=s ∧
      NineThirteenNineIncomingHistory (t-1) K v s a

theorem refine_first_p_high_sixth_incoming
    (t L v : Nat) (d : Nat → Nat) (hv : v<2)
    (old : FirstPHighSixthNonzeroHistory t L v d) :
    FirstPHighSixthIncomingHistory t L v d := by
  obtain ⟨a,K,ha,hK,ht,hstep,hnext,hcols,hmode,hframe,
    s,m,hs,hm,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast⟩ := old
  have hincoming := actual_nine_thirteen_nine_incoming_history
    (t-1) K v s a hK hv hs ha hprefix
  exact ⟨a,K,ha,hK,ht,hstep,hnext,hcols,hmode,hframe,
    s,m,hs,hm,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hincoming⟩

theorem first_p_high_sixth_incoming_preserves
    (t L v : Nat) (d : Nat → Nat)
    (h : FirstPHighSixthIncomingHistory t L v d) :
    FirstPHighSixthNonzeroHistory t L v d := by
  obtain ⟨a,K,ha,hK,ht,hstep,hnext,hcols,hmode,hframe,
    s,m,hs,hm,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,_incoming⟩ := h
  exact ⟨a,K,ha,hK,ht,hstep,hnext,hcols,hmode,hframe,
    s,m,hs,hm,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast⟩

theorem actual_ten_three_four_zero_high_sixth_incoming
    (t L v : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,3,4,0,5,11+v]) :
    FirstPHighSixthIncomingHistory t L v d :=
  refine_first_p_high_sixth_incoming t L v d hv
    (actual_ten_three_four_zero_high_sixth_nonzero t L v d hL hv hd hp)

#print axioms refine_first_p_high_sixth_incoming
#print axioms first_p_high_sixth_incoming_preserves
#print axioms actual_ten_three_four_zero_high_sixth_incoming

end Actual196TenThreeFourZeroHighSixthIncoming
