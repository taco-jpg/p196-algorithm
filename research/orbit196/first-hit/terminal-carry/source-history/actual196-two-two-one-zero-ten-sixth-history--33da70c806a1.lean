import P196.Actual196ElevenZeroTenNineObstruction
import P196.Actual196ElevenNineTenNineZeroSmallSixthObstruction
import P196.Actual196TwoTwoOneZeroTenIncomingHistory

/-! Preserve the whole incoming history on the SAME actual predecessor and
use the sixth column. All five finite predecessors are checked by the accepted
complete inverse. Only the nongrowing source and the v=1 growing source remain.
The original conjecture and the remaining incoming histories are still open. -/
namespace Actual196TwoTwoOneZeroTenSixthHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196TwoTwoOneZeroTenIncomingHistory
open Actual196ElevenZeroTenNineObstruction
open Actual196ElevenNineTenNineZeroSmallSixthObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem prune_actual_six_source
    (t K v : Nat) (e : Nat → Nat) (hK : 6≤K)
    (he : Canonical (orbit 196 t) e K) (hv : v<2)
    (hm : wordPrefix (columnSum e K) 6 ∈
      fastPrefixPredecessors [2,2,1,0,10,v]) :
    wordPrefix (columnSum e K) 6=[1,1,0,10,4,10] ∨
      (v=1 ∧ wordPrefix (columnSum e K) 6=[11,9,10,9,0,10]) := by
  have hv01 : v=0 ∨ v=1 := by omega
  rcases hv01 with rfl | rfl
  · have hrows : fastPrefixPredecessors [2,2,1,0,10,0]=
        [[1,1,0,10,4,10],[11,0,10,9,0,0],[11,9,10,9,0,0]] := by
      decide +kernel
    rw [hrows] at hm
    simp only [List.mem_cons,List.mem_singleton] at hm
    rcases hm with hN | hA | hB | hnil
    · exact Or.inl hN
    · have h5 : wordPrefix (columnSum e K) 5=[11,0,10,9,0] :=
        congrArg (fun s : List Nat => s.take 5) hA
      exact False.elim (actual_eleven_zero_ten_nine_zero_impossible
        t K e (by omega) he h5)
    · exact False.elim (actual_eleven_nine_ten_nine_zero_zero_impossible
        t K e hK he hB)
    · cases hnil
  · have hrows : fastPrefixPredecessors [2,2,1,0,10,1]=
        [[1,1,0,10,4,10],[11,0,10,9,0,1],[11,0,10,9,0,10],
          [11,9,10,9,0,1],[11,9,10,9,0,10]] := by
      decide +kernel
    rw [hrows] at hm
    simp only [List.mem_cons,List.mem_singleton] at hm
    rcases hm with hN | hA | hB | hC | hD | hnil
    · exact Or.inl hN
    · have h5 : wordPrefix (columnSum e K) 5=[11,0,10,9,0] :=
        congrArg (fun s : List Nat => s.take 5) hA
      exact False.elim (actual_eleven_zero_ten_nine_zero_impossible
        t K e (by omega) he h5)
    · have h5 : wordPrefix (columnSum e K) 5=[11,0,10,9,0] :=
        congrArg (fun s : List Nat => s.take 5) hB
      exact False.elim (actual_eleven_zero_ten_nine_zero_impossible
        t K e (by omega) he h5)
    · exact False.elim (actual_eleven_nine_ten_nine_zero_one_impossible
        t K e hK he hC)
    · exact Or.inr ⟨rfl,hD⟩
    · cases hnil

def SixthBoundaryHistory (t L v : Nat) (d : Nat → Nat) : Prop :=
  TwoTwoOneZeroTenHistory t L d ∧ v<2 ∧ 6≤L ∧
  wordPrefix (columnSum d L) 6=[2,2,1,0,10,v] ∧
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

theorem refine_boundary_sixth
    (t L v : Nat) (d : Nat → Nat) (old : TwoTwoOneZeroTenHistory t L d)
    (hv : v<2) (hL : 6≤L)
    (hp : wordPrefix (columnSum d L) 6=[2,2,1,0,10,v]) :
    SixthBoundaryHistory t L v d := by
  have hcopy := old
  obtain ⟨hd,_hL,_hp,_ht,e,K,he,hage,hw,hmap,hcases⟩ := hcopy
  have ha := canonical_admissible _ _ _ hd
  have h0 : columnSum d L 0=2 :=
    congrArg (fun s : List Nat => s.getD 0 0) hp
  have h5 : columnSum d L 5=v :=
    congrArg (fun s : List Nat => s.getD 5 0) hp
  have hL7 : 7≤L := by
    by_cases hwide : 7≤L
    · exact hwide
    · have hL6 : L=6 := by omega
      have href := ha.2.2.2.1 0 (by omega)
      have hi : L-1-0=5 := by omega
      rw [hi,h0,h5] at href
      omega
  let q := columnSum e K
  have hqa : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : nextWidth q K≤K+1 := by unfold nextWidth; split <;> omega
  have hK : 6≤K := by omega
  have hcols : wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d L) 6 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5]
    rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
      hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega)]
  have hm := actual_mem_prefixPredecessors q K 6 hqa (by decide) hK
  rw [hcols,hp] at hm
  have hf := fastPrefixPredecessors_mem_iff.mpr hm
  have hnew := prune_actual_six_source (t-1) K v e hK he hv hf
  exact ⟨old,hv,hL,hp,e,K,he,hage,hw,hmap,hcases,hnew⟩

end Actual196TwoTwoOneZeroTenSixthHistory

#print axioms Actual196TwoTwoOneZeroTenSixthHistory.refine_boundary_sixth
