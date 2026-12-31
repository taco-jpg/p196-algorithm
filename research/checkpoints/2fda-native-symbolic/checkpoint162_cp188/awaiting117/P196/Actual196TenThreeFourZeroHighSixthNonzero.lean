import P196.Actual196TenThreeFourZeroHighSixthGrowingHistory
import P196.Actual196NineThirteenZeroObstruction

/-!
Refine the SAME actual incoming source of [10,3,4,0,5,11+v].
The zero-third source is excluded by its actual ancestry. The original
witness, every full map, and its complete initial port frame are retained.
The independent sixth bit and the final reverse port remain unrestricted.
-/
namespace Actual196TenThreeFourZeroHighSixthNonzero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TenThreeFourZeroHighSixthGrowingHistory
open Actual196NineThirteenZeroObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FirstPHighSixthNonzeroHistory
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
      SevenColumn.carry (columnSum a K 5) m=s

theorem refine_first_p_high_sixth_nonzero
    (t L v : Nat) (d : Nat → Nat)
    (old : FirstPHighSixthGrowingHistory t L v d) :
    FirstPHighSixthNonzeroHistory t L v d := by
  obtain ⟨a,K,ha,hK,ht,hstep,hnext,hcols,hmode,hframe⟩ := old
  have saved := hframe
  obtain ⟨z,n,s,m,hz,hn,hs,hm,hzn,hprefix,
    hl1,hl2,hl3,hl4,hl5,hl6,hr1,hr2,hr3,hr4,hr5,hr6,hlast⟩ := hframe.ports
  have hz1 : z=1 := by
    by_cases hz0 : z=0
    · have hthree : wordPrefix (columnSum a K) 3=[9,13,9*z] := by
        exact congrArg (fun xs : List Nat => xs.take 3) hprefix
      have hzero : wordPrefix (columnSum a K) 3=[9,13,0] := by
        simpa only [hz0,Nat.mul_zero] using hthree
      exact False.elim (actual_nine_thirteen_zero_impossible
        (t-1) K a (by omega) ha hzero)
    · omega
  have hn1 : n=1 := by omega
  have hshape : wordPrefix (columnSum a K) 6=[9,13,9,9,14,6+v+9*s] := by
    simpa only [hz1,hn1,Nat.mul_one,Nat.reduceAdd] using hprefix
  refine ⟨a,K,ha,hK,ht,hstep,hnext,hcols,hmode,saved,
    s,m,hs,hm,hshape,hl1,hl2,?_,?_,?_,hl6,hr1,?_,?_,?_,hr5,hr6,hlast⟩
  · simpa only [hz1] using hl3
  · simpa only [hz1] using hl4
  · simpa only [hn1] using hl5
  · simpa only [hz1] using hr2
  · simpa only [hz1] using hr3
  · simpa only [hn1] using hr4

theorem first_p_high_sixth_nonzero_preserves
    (t L v : Nat) (d : Nat → Nat)
    (h : FirstPHighSixthNonzeroHistory t L v d) :
    FirstPHighSixthGrowingHistory t L v d := by
  obtain ⟨a,K,ha,hK,ht,hstep,hnext,hcols,hmode,hframe,_ports⟩ := h
  exact ⟨a,K,ha,hK,ht,hstep,hnext,hcols,hmode,hframe⟩

theorem actual_ten_three_four_zero_high_sixth_nonzero
    (t L v : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,3,4,0,5,11+v]) :
    FirstPHighSixthNonzeroHistory t L v d :=
  refine_first_p_high_sixth_nonzero t L v d
    (actual_ten_three_four_zero_high_sixth_growing_history t L v d hL hv hd hp)

#print axioms refine_first_p_high_sixth_nonzero
#print axioms first_p_high_sixth_nonzero_preserves
#print axioms actual_ten_three_four_zero_high_sixth_nonzero

end Actual196TenThreeFourZeroHighSixthNonzero
