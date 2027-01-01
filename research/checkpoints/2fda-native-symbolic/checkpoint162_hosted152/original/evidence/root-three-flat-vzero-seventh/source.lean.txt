import P196.Actual196FifteenNineTwelveCZeroSixthHistory

/-! Seventh-column transport through the SAME three old nongrowing rows
in the v=0 arm. Every old witness and full history is retained. -/
namespace Actual196ThreeFlatVZeroSeventhHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoTwoOneZeroTenIncomingHistory
open Actual196TwoTwoOneZeroTenSixthHistory
open Actual196FifteenNineTwelveCZeroBoundaryHistory
open Actual196FifteenNineTwelveCZeroSixthHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem three_flat_vzero_seventh_rows
    (F : Nat) (hF2 : 2≤F) (hF4 : F≤4) :
    fastNoOverflowPred [16,16,8,4,0,9,F] 0 0=
      [[8,8,4,2,0,4,10+F/2]] ∧
    fastNoOverflowPred [8,8,4,2,0,4,10+F/2] 0 0=
      [[4,4,2,1,0,2,5+F/4]] ∧
    fastNoOverflowPred [4,4,2,1,0,2,5+F/4] 0 0=
      [[2,2,1,0,10,0,12+F/4]] := by
  have hcases : F=2 ∨ F=3 ∨ F=4 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide +kernel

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

def ThreeFlatVZeroSeventhHistory
    (t L F : Nat) (d : Nat → Nat) : Prop :=
  ThreeFlatSixthHistory t L 0 d ∧ 2≤F ∧ F≤4 ∧ 7≤L ∧
  wordPrefix (columnSum d L) 7=[16,16,8,4,0,9,F] ∧
  ∃ e K f J g I,
    Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧ K=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    wordPrefix (columnSum e K) 5=[8,8,4,2,0] ∧
    Canonical (orbit 196 ((t-1)-1)) f J ∧ (t-1)-1<t-1 ∧ J=K ∧
    nextWidth (columnSum f J) J=K ∧
    (∀ i, i<K → nextColumns (columnSum f J) J i=columnSum e K i) ∧
    DecimalDigits.carry (columnSum f J) J=0 ∧
    wordPrefix (columnSum f J) 5=[4,4,2,1,0] ∧
    Canonical (orbit 196 (((t-1)-1)-1)) g I ∧ ((t-1)-1)-1<(t-1)-1 ∧ I=J ∧
    nextWidth (columnSum g I) I=J ∧
    (∀ i, i<J → nextColumns (columnSum g I) I i=columnSum f J i) ∧
    DecimalDigits.carry (columnSum g I) I=0 ∧
    wordPrefix (columnSum g I) 5=[2,2,1,0,10] ∧
    TwoTwoOneZeroTenHistory (((t-1)-1)-1) I g
    ∧ wordPrefix (columnSum e K) 6=[8,8,4,2,0,4+5*0]
    ∧ wordPrefix (columnSum f J) 6=[4,4,2,1,0,2+2*0]
    ∧ wordPrefix (columnSum g I) 6=[2,2,1,0,10,0]
    ∧ SixthBoundaryHistory (((t-1)-1)-1) I 0 g
    ∧ wordPrefix (columnSum e K) 7=[8,8,4,2,0,4,10+F/2]
    ∧ wordPrefix (columnSum f J) 7=[4,4,2,1,0,2,5+F/4]
    ∧ wordPrefix (columnSum g I) 7=[2,2,1,0,10,0,12+F/4]

theorem refine_three_flat_vzero_seventh
    (t L F : Nat) (d : Nat → Nat)
    (old : ThreeFlatSixthHistory t L 0 d)
    (hF2 : 2≤F) (hF4 : F≤4)
    (hp : wordPrefix (columnSum d L) 7=[16,16,8,4,0,9,F]) :
    ThreeFlatVZeroSeventhHistory t L F d := by
  have hd : Canonical (orbit 196 t) d L := old.1.1.1
  have hL6 : 6≤L := old.2.2.1
  have hp6 := old.2.2.2.1
  have h0 : columnSum d L 0=16 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp6
  have h5 : columnSum d L 5=9 :=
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
  obtain ⟨e,K,f,J,g,I,he,heAge,hKL,heWidth,heMap,heMode,hePrefix,
    hf,hfAge,hJK,hfWidth,hfMap,hfMode,hfPrefix,
    hg,hgAge,hIJ,hgWidth,hgMap,hgMode,hgPrefix,hTwo,
    he6,hf6,hg6,hSixth⟩ := old.2.2.2.2
  have rows := three_flat_vzero_seventh_rows F hF2 hF4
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
  exact ⟨old,hF2,hF4,hL7,hp,e,K,f,J,g,I,he,heAge,hKL,heWidth,heMap,heMode,hePrefix,
    hf,hfAge,hJK,hfWidth,hfMap,hfMode,hfPrefix,
    hg,hgAge,hIJ,hgWidth,hgMap,hgMode,hgPrefix,hTwo,
    he6,hf6,hg6,hSixth,he7,hf7,hg7⟩

end Actual196ThreeFlatVZeroSeventhHistory

#print axioms Actual196ThreeFlatVZeroSeventhHistory.refine_three_flat_vzero_seventh
