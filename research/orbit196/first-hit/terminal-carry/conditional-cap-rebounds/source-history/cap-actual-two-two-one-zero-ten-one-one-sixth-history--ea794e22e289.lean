import P196.CapActualOneOneZeroTenFourTenSixthHistory
import P196.Actual196TwoTwoOneZeroTenSixthHistory

/-! Keep the whole sixth boundary record and its SAME immediate witness.
The nongrowing arm gains the complete two-growing-predecessor refinement.
The growing [11,9,10,9,0,10] arm remains, with v=1 unchanged. -/
namespace CapActualTwoTwoOneZeroTenOneOneSixthHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (OverflowTail NoOverflow)
open Actual196TwoTwoOneZeroTenIncomingHistory
open Actual196TwoTwoOneZeroTenSixthHistory
open Actual196OneOneZeroTenFourRefinement
open CapActualOneOneZeroTenFourTenSixthHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def OneOneRefinedSixthBoundaryHistory
    (t L v : Nat) (d : Nat → Nat) : Prop :=
  SixthBoundaryHistory t L v d ∧ 8≤L ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 5=[1,1,0,10,4] ∧
      OneOneZeroTenFourHistory (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      ∃ a D, a<2 ∧ (D=0 ∨ D=10) ∧
        wordPrefix (columnSum e K) 5=[11,9*a,10,9,D] ∧
        OverflowTail [2,1,0,10] (segment (columnSum e K) 1 4) 11 1 1))
    ∧ (wordPrefix (columnSum e K) 6=[1,1,0,10,4,10] ∨
      (v=1 ∧ wordPrefix (columnSum e K) 6=[11,9,10,9,0,10]))
    ∧ (DecimalDigits.carry (columnSum e K) K=0 →
      OneOneZeroTenFourTenSixthHistory (t-1) K e)

theorem refine_one_one_sixth_boundary
    (t L v : Nat) (d : Nat → Nat) (old : SixthBoundaryHistory t L v d) :
    OneOneRefinedSixthBoundaryHistory t L v d := by
  have hcopy := old
  obtain ⟨hTwo,hv,hL,hp,e,K,he,hage,hw,hmap,hcases,hselected⟩ := hcopy
  have ha := canonical_admissible _ _ _ hTwo.1
  have h0 : columnSum d L 0=2 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h5 : columnSum d L 5=v :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hp
  have hL7 : 7≤L := by
    by_cases hwide : 7≤L
    · exact hwide
    · have hindex : L-1-0=5 := by omega
      have href := ha.2.2.2.1 0 (by omega)
      rw [hindex] at href
      omega
  have hK6 : 6≤K := by
    rcases hcases with hN | hG
    · have hKL := hN.2.1
      omega
    · have hKL := hG.2.1
      omega
  have hnew : DecimalDigits.carry (columnSum e K) K=0 →
      OneOneZeroTenFourTenSixthHistory (t-1) K e := by
    intro hz
    rcases hcases with hN | hG
    · obtain ⟨_hm,_hKL,hprefix,hOne⟩ := hN
      have hp6 : wordPrefix (columnSum e K) 6=[1,1,0,10,4,10] := by
        rcases hselected with hN6 | hG6
        · exact hN6
        · have hn0 : columnSum e K 0=1 :=
            congrArg (fun xs : List Nat => xs.getD 0 0) hprefix
          have hg0 : columnSum e K 0=11 :=
            congrArg (fun xs : List Nat => xs.getD 0 0) hG6.2
          omega
      exact refine_one_one_zero_ten_four_ten_sixth (t-1) K e
        (refine_one_one_zero_ten_four_history (t-1) K e hOne) hK6 hp6
    · have hm := hG.1
      omega
  have hL8 : 8≤L := by
    rcases hcases with hN | hG
    · have hOne := hnew hN.1
      have hK9 : 9≤K := hOne.2.2.2.1
      have hKL := hN.2.1
      omega
    · obtain ⟨_hm,hKL,_a,_D,_ha,_hD,hprefix,_htail⟩ := hG
      have hp6 : wordPrefix (columnSum e K) 6=[11,9,10,9,0,10] := by
        rcases hselected with hN6 | hG6
        · have hn0 : columnSum e K 0=1 :=
            congrArg (fun xs : List Nat => xs.getD 0 0) hN6
          have hg0 : columnSum e K 0=11 :=
            congrArg (fun xs : List Nat => xs.getD 0 0) hprefix
          omega
        · exact hG6.2
      have heA := canonical_admissible _ _ _ he
      have he0 : columnSum e K 0=11 :=
        congrArg (fun xs : List Nat => xs.getD 0 0) hp6
      have he5 : columnSum e K 5=10 :=
        congrArg (fun xs : List Nat => xs.getD 5 0) hp6
      have hK7 : 7≤K := by
        by_cases hwide : 7≤K
        · exact hwide
        · have hindex : K-1-0=5 := by omega
          have href := heA.2.2.2.1 0 (by omega)
          rw [hindex] at href
          omega
      omega
  exact ⟨old,hL8,e,K,he,hage,hw,hmap,hcases,hselected,hnew⟩

end CapActualTwoTwoOneZeroTenOneOneSixthHistory

#print axioms CapActualTwoTwoOneZeroTenOneOneSixthHistory.refine_one_one_sixth_boundary
