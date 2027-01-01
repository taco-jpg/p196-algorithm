import P196.Actual196OneOneVZeroSeventhNineHistory
import P196.Actual196ThreeFlatVZeroSeventhHistory
import P196.CapActualTwoTwoOneZeroTenOneOneSixthHistory

/-! Carry the original bounded seventh cell from the SAME boundary and
three-flat histories into the finite Nine ancestors. Every old tuple remains. -/
namespace Actual196ThreeFlatVZeroSeventhNineHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoTwoOneZeroTenIncomingHistory
open Actual196TwoTwoOneZeroTenSixthHistory
open Actual196FifteenNineTwelveCZeroBoundaryHistory
open Actual196FifteenNineTwelveCZeroSixthHistory
open CapActualOneOneZeroTenFourTenSixthHistory
open CapActualTwoTwoOneZeroTenOneOneSixthHistory
open Actual196ThreeFlatVZeroSeventhHistory
open Actual196OneOneVZeroSeventhNineHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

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

private theorem boundary_vzero_seventh_rows (S : Nat) (hS : S=12 ∨ S=13) :
    fastNoOverflowPred [2,2,1,0,10,0,S] 0 0 =
      [[1,1,0,10,4,10,S-7]] := by
  rcases hS with rfl | rfl <;> decide +kernel

def BoundaryVZeroSeventhNineHistory
    (t L S : Nat) (d : Nat → Nat) : Prop :=
  OneOneRefinedSixthBoundaryHistory t L 0 d ∧ (S=12 ∨ S=13) ∧
  wordPrefix (columnSum d L) 7=[2,2,1,0,10,0,S] ∧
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
      (0=1 ∧ wordPrefix (columnSum e K) 6=[11,9,10,9,0,10]))
    ∧ (DecimalDigits.carry (columnSum e K) K=0 →
      OneOneZeroTenFourTenSixthHistory (t-1) K e)
    ∧ DecimalDigits.carry (columnSum e K) K=0 ∧ K=L
    ∧ wordPrefix (columnSum e K) 7=[1,1,0,10,4,10,S-7]
    ∧ OneOneVZeroSeventhNineHistory (t-1) K (S-7) e

theorem refine_vzero_seventh_boundary_nine
    (t L S : Nat) (d : Nat → Nat)
    (old : OneOneRefinedSixthBoundaryHistory t L 0 d)
    (hS : S=12 ∨ S=13)
    (hp : wordPrefix (columnSum d L) 7=[2,2,1,0,10,0,S]) :
    BoundaryVZeroSeventhNineHistory t L S d := by
  have hL8 : 8≤L := old.2.1
  obtain ⟨e,K,he,hage,hw,hmap,hcases,hselected,hOne⟩ := old.2.2
  have he6 : wordPrefix (columnSum e K) 6=[1,1,0,10,4,10] := by
    rcases hselected with hN | hG
    · exact hN
    · have hf := hG.1
      omega
  have hNG : DecimalDigits.carry (columnSum e K) K=0 ∧ K=L := by
    rcases hcases with hN | hG
    · exact ⟨hN.1,hN.2.1⟩
    · obtain ⟨_hm,_hKL,a,D,_ha,_hD,hprefix,_htail⟩ := hG
      have h0N : columnSum e K 0=1 :=
        congrArg (fun xs : List Nat => xs.getD 0 0) he6
      have h0G : columnSum e K 0=11 :=
        congrArg (fun xs : List Nat => xs.getD 0 0) hprefix
      omega
  have hno := same_nongrowing_prefix7 (columnSum e K) K L d _
    (canonical_admissible _ _ _ he) (by omega) (by omega) hNG.1 hmap hp
  have hmem := hno.mem_fastNoOverflowPred (by decide)
  rw [boundary_vzero_seventh_rows S hS] at hmem
  have he7 := List.mem_singleton.mp hmem
  have hnew := refine_one_one_vzero_seventh_nine
    (t-1) K (S-7) e (hOne hNG.1) (by omega) he7
  exact ⟨old,hS,hp,e,K,he,hage,hw,hmap,hcases,hselected,hOne,
    hNG.1,hNG.2,he7,hnew⟩

def ThreeFlatVZeroSeventhNineHistory
    (t L F : Nat) (d : Nat → Nat) : Prop :=
  ThreeFlatVZeroSeventhHistory t L F d ∧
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
    ∧ BoundaryVZeroSeventhNineHistory (((t-1)-1)-1) I (12+F/4) g

theorem refine_three_flat_vzero_seventh_nine
    (t L F : Nat) (d : Nat → Nat)
    (old : ThreeFlatVZeroSeventhHistory t L F d) :
    ThreeFlatVZeroSeventhNineHistory t L F d := by
  have hF2 := old.2.1
  have hF4 := old.2.2.1
  obtain ⟨e,K,f,J,g,I,he,heAge,hKL,heWidth,heMap,heMode,hePrefix,
    hf,hfAge,hJK,hfWidth,hfMap,hfMode,hfPrefix,
    hg,hgAge,hIJ,hgWidth,hgMap,hgMode,hgPrefix,hTwo,
    he6,hf6,hg6,hSixth,he7,hf7,hg7⟩ := old.2.2.2.2.2
  have hOne := refine_one_one_sixth_boundary (((t-1)-1)-1) I 0 g hSixth
  have hnew := refine_vzero_seventh_boundary_nine
    (((t-1)-1)-1) I (12+F/4) g hOne (by omega) hg7
  exact ⟨old,e,K,f,J,g,I,he,heAge,hKL,heWidth,heMap,heMode,hePrefix,
    hf,hfAge,hJK,hfWidth,hfMap,hfMode,hfPrefix,
    hg,hgAge,hIJ,hgWidth,hgMap,hgMode,hgPrefix,hTwo,
    he6,hf6,hg6,hSixth,he7,hf7,hg7,hnew⟩

end Actual196ThreeFlatVZeroSeventhNineHistory

#print axioms Actual196ThreeFlatVZeroSeventhNineHistory.refine_vzero_seventh_boundary_nine
#print axioms Actual196ThreeFlatVZeroSeventhNineHistory.refine_three_flat_vzero_seventh_nine
