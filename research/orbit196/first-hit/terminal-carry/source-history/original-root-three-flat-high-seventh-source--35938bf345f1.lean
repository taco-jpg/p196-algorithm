import P196.Actual196TwoTwoOneZeroTenOneHighSeventhObstruction
import P196.Actual196FifteenNineTwelveCZeroSixthHistory

/-! The genuine three-flat history with high sixth column is incompatible
with the bounded seventh columns supplied by the original T parameter.
All three predecessor words and maps are the witnesses in the old history. -/
namespace Actual196ThreeFlatHighSeventhObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FifteenNineTwelveCZeroSixthHistory
open Actual196TwoTwoOneZeroTenOneHighSeventhObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem three_flat_high_seventh_rows
    (F : Nat) (hF : (2≤F ∧ F≤4) ∨ (11≤F ∧ F≤13)) :
    fastNoOverflowPred [16,16,8,4,0,18,F] 0 0=
      [[8,8,4,2,0,9,F/2]] ∧
    fastNoOverflowPred [8,8,4,2,0,9,F/2] 0 0=
      [[4,4,2,1,0,4,10+F/4]] ∧
    fastNoOverflowPred [4,4,2,1,0,4,10+F/4] 0 0=
      [[2,2,1,0,10,1,15+F/8]] := by
  have hcases : F=2 ∨ F=3 ∨ F=4 ∨ F=11 ∨ F=12 ∨ F=13 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem same_nongrowing_prefix7
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat) (p : List Nat)
    (ha : Admissible K q) (hK : 7≤K) (hL : 7≤L)
    (hm : DecimalDigits.carry q K=0)
    (hmap : ∀ i, i<L → nextColumns q K i=columnSum d L i)
    (hp : wordPrefix (columnSum d L) 7=p) :
    NoOverflow p (wordPrefix q 7) 0 0 := by
  have hcols : wordPrefix (nextColumns q K) 7=wordPrefix (columnSum d L) 7 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4,nextColumns q K 5,nextColumns q K 6]=
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5,columnSum d L 6]
    rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
      hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega),hmap 6 (by omega)]
  exact nongrowing_prefix q K 7 p ha hK hm (hcols.trans hp)

theorem three_flat_high_seventh_impossible
    (t L F : Nat) (d : Nat → Nat)
    (old : ThreeFlatSixthHistory t L 1 d)
    (hF : (2≤F ∧ F≤4) ∨ (11≤F ∧ F≤13))
    (hp : wordPrefix (columnSum d L) 7=[16,16,8,4,0,18,F]) : False := by
  have hd : Canonical (orbit 196 t) d L := old.1.1.1
  have hL6 : 6≤L := old.2.2.1
  have hp6 := old.2.2.2.1
  have h0 : columnSum d L 0=16 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp6
  have h5 : columnSum d L 5=18 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hp6
  have hL7 : 7≤L := by
    by_cases hwide : 7≤L
    · exact hwide
    · have hLsix : L=6 := by omega
      have ha := canonical_admissible _ _ _ hd
      have href := ha.2.2.2.1 0 (by omega)
      have hi : L-1-0=5 := by omega
      rw [hi,h0,h5] at href
      omega
  obtain ⟨e,K,f,J,g,I,he,_heAge,hKL,_heWidth,heMap,heMode,_hePrefix,
    hf,_hfAge,hJK,_hfWidth,hfMap,hfMode,_hfPrefix,
    hg,_hgAge,hIJ,_hgWidth,hgMap,hgMode,_hgPrefix,_hTwo,
    _he6,_hf6,_hg6,_hSixth⟩ := old.2.2.2.2
  have rows := three_flat_high_seventh_rows F hF
  have heNo := same_nongrowing_prefix7 (columnSum e K) K L d _
    (canonical_admissible _ _ _ he) (by omega) hL7 heMode heMap hp
  have hemem := heNo.mem_fastNoOverflowPred (by decide)
  rw [rows.1] at hemem
  have he7 := List.mem_singleton.mp hemem
  have hfNo := same_nongrowing_prefix7 (columnSum f J) J K e _
    (canonical_admissible _ _ _ hf) (by omega) (by omega) hfMode hfMap he7
  have hfmem := hfNo.mem_fastNoOverflowPred (by decide)
  rw [rows.2.1] at hfmem
  have hf7 := List.mem_singleton.mp hfmem
  have hgNo := same_nongrowing_prefix7 (columnSum g I) I J f _
    (canonical_admissible _ _ _ hg) (by omega) (by omega) hgMode hgMap hf7
  have hgmem := hgNo.mem_fastNoOverflowPred (by decide)
  rw [rows.2.2] at hgmem
  have hg7 := List.mem_singleton.mp hgmem
  exact actual_two_two_one_zero_ten_one_high_seventh_impossible
    (((t-1)-1)-1) I (15+F/8) g (by omega) (by omega) hg hg7

end Actual196ThreeFlatHighSeventhObstruction

#print axioms Actual196ThreeFlatHighSeventhObstruction.three_flat_high_seventh_impossible
