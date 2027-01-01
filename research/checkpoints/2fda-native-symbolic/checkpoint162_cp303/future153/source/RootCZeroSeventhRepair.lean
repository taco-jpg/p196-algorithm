import P196.Actual196ThreeFlatHighSeventhObstruction

/-! Use the original seventh column T-10 instead of replacing it by a free
six-column prefix. The complete old records and their SAME witnesses remain.
In the c=0 arm the bounded seventh column excludes v=1; all other arms remain. -/
namespace Actual196FifteenNineTwelveCZeroSeventhHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FifteenNineTwelveCZeroBoundaryHistory
open Actual196FifteenNineTwelveCZeroSixthHistory
open Actual196FifteenNineTwelveCZeroThreeFlatHistory
open Actual196SixteenSixteenEightFourZeroThreeFlatHistory
open Actual196FirstFamilyZeroSixthUpperHead
open Actual196ThreeFlatHighSeventhObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem selected_nongrowing_seventh_rows
    (Z : Nat) (hZ2 : 2≤Z) (hZ7 : Z≤7) :
    (fastNoOverflowPred [15,9,12,5,10,9,Z] 0 0).filter
      (fun s => s.take 6 == [7,14,15,12,4,9]) =
    [[7,14,15,12,4,9,10+Z/2]] := by
  have hcases : Z=2 ∨ Z=3 ∨ Z=4 ∨ Z=5 ∨ Z=6 ∨ Z=7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem selected_high_growing_seventh_rows
    (H : Nat) (hH11 : 11≤H) (hH13 : H≤13) :
    ((fastOverflowTailPred [14,15,12,4,9,H] 16 1 1).map
      (fun s => 16 :: s)).filter
      (fun s => s.take 6 == [16,16,8,4,0,18]) =
    [[16,16,8,4,0,18,H-9],[16,16,8,4,0,18,H]] := by
  have hcases : H=11 ∨ H=12 ∨ H=13 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide +kernel

private theorem same_image_seven
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 7≤L)
    (hmap : ∀ i, i<L → nextColumns q K i=columnSum d L i) :
    wordPrefix (nextColumns q K) 7=wordPrefix (columnSum d L) 7 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
    nextColumns q K 3,nextColumns q K 4,nextColumns q K 5,nextColumns q K 6]=
    [columnSum d L 0,columnSum d L 1,columnSum d L 2,
    columnSum d L 3,columnSum d L 4,columnSum d L 5,columnSum d L 6]
  rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
    hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega),hmap 6 (by omega)]

def CZeroSeventhAncestorHistory
    (t L Z : Nat) (d : Nat → Nat) : Prop :=
  CZeroSixthAncestorHistory t L d ∧ 2≤Z ∧ Z≤7 ∧
  wordPrefix (columnSum d L) 7=[15,9,12,5,10,9,Z] ∧
  ∃ e K f J a b c u v r,
    Canonical (orbit 196 (t-1)) e K ∧ K=L ∧ 7≤K ∧
    Canonical (orbit 196 ((t-1)-1)) f J ∧ J+1=K ∧ 6≤J ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    wordPrefix (columnSum e K) 6=[7,14,15,12,4,9] ∧
    nextWidth (columnSum f J) J=K ∧
    (∀ i, i<K → nextColumns (columnSum f J) J i=columnSum e K i) ∧
    DecimalDigits.carry (columnSum f J) J=1 ∧ a<2 ∧ b<2 ∧
    wordPrefix (columnSum f J) 3=[16,7+9*a,8+9*b] ∧
    t-1<t ∧ (t-1)-1<t-1 ∧ a=1 ∧
    c<2 ∧ u<2 ∧ v<2 ∧ r<2 ∧ b≤c ∧ u≤c ∧ u≤v ∧ r≤v ∧
    wordPrefix (columnSum f J) 6=[16,16,8+9*b,4+9*c,9*u,9+9*v] ∧
    SevenColumn.carry (9+9*v) r=v
    ∧ (b=1 → u=v)
    ∧ (c=0 → SixteenSixteenEightFourZeroHistory ((t-1)-1) J f)
    ∧ (c=0 → ThreeFlatBoundaryHistory ((t-1)-1) J f)
    ∧ (c=0 → ThreeFlatSixthHistory ((t-1)-1) J v f)
    ∧ (c=0 → v=0)

theorem refine_c_zero_seventh_ancestor
    (t L Z : Nat) (d : Nat → Nat)
    (old : CZeroSixthAncestorHistory t L d)
    (hZ2 : 2≤Z) (hZ7 : Z≤7)
    (hp : wordPrefix (columnSum d L) 7=[15,9,12,5,10,9,Z]) :
    CZeroSeventhAncestorHistory t L Z d := by
  obtain ⟨e,K,f,J,a,b,c,u,v,r,he,hKL,hK7,hf,hJK,hJ6,
    heWidth,heMap,heMode,hePrefix,hfWidth,hfMap,hfMode,ha,hb,
    hfPrefix,heAge,hfAge,ha1,hc,hu,hv,hr,hbc,huc,huv,hrv,hp6,hterminal,
    heq,hprior,hboundary,hthree⟩ := old.2
  have hnew : c=0 → v=0 := by
    intro hc0
    by_cases hv0 : v=0
    · exact hv0
    · have hv1 : v=1 := by omega
      have hb0 : b=0 := by omega
      have hu0 : u=0 := by omega
      let q := columnSum e K
      have hqa : Admissible K q := canonical_admissible _ _ _ he
      have hip := (same_image_seven q K L d (by omega) heMap).trans hp
      have hno := nongrowing_prefix q K 7 [15,9,12,5,10,9,Z]
        hqa hK7 heMode hip
      have hmem := hno.mem_fastNoOverflowPred (by decide)
      have hE6 : (wordPrefix q 7).take 6=[7,14,15,12,4,9] := by
        change wordPrefix q 6=[7,14,15,12,4,9]
        exact hePrefix
      have hselected : wordPrefix q 7 ∈
          (fastNoOverflowPred [15,9,12,5,10,9,Z] 0 0).filter
            (fun s => s.take 6 == [7,14,15,12,4,9]) :=
        List.mem_filter.mpr ⟨hmem,by simp [hE6]⟩
      rw [selected_nongrowing_seventh_rows Z hZ2 hZ7] at hselected
      let H := 10+Z/2
      have hH11 : 11≤H := by dsimp [H]; omega
      have hH13 : H≤13 := by dsimp [H]; omega
      have he7 : wordPrefix q 7=[7,14,15,12,4,9,H] :=
        List.mem_singleton.mp hselected
      let w := columnSum f J
      have hwa : Admissible J w := canonical_admissible _ _ _ hf
      have hf6 : wordPrefix w 6=[16,16,8,4,0,18] := by
        simpa only [hb0,hc0,hu0,hv1,Nat.mul_zero,Nat.mul_one,
          Nat.add_zero,Nat.reduceAdd] using hp6
      have hhead : w 0=16 := congrArg (fun xs : List Nat => xs.getD 0 0) hf6
      have hlast : w 5=18 := congrArg (fun xs : List Nat => xs.getD 5 0) hf6
      have hJ7 : 7≤J := by
        by_cases hwide : 7≤J
        · exact hwide
        · have hJsix : J=6 := by omega
          have href := hwa.2.2.2.1 0 (by omega)
          have hi : J-1-0=5 := by omega
          rw [hi,hhead,hlast] at href
          omega
      have hfuture := (same_image_seven w J K e hK7 hfMap).trans he7
      have htail := actual_overflowTail w J 1 6 hwa (by decide) (by omega) hfMode
      have hidx : J-1+1=J := by omega
      rw [Nat.sub_self,hidx,hfMode] at htail
      change OverflowTail (segment (nextColumns w J) 1 6) (segment w 1 6)
        (w 0) (SevenColumn.carry (w 0) 0) 1 at htail
      have hrest := congrArg List.tail hfuture
      change segment (nextColumns w J) 1 6=[14,15,12,4,9,H] at hrest
      have hlow : SevenColumn.carry 16 0=1 := by decide +kernel
      rw [hrest,hhead,hlow] at htail
      have hgm := htail.mem_fastOverflowTailPred (by decide)
      have hsource : wordPrefix w 7=16 :: segment w 1 6 := by
        change w 0 :: segment w 1 6=16 :: segment w 1 6
        rw [hhead]
      have hgmap : wordPrefix w 7 ∈
          (fastOverflowTailPred [14,15,12,4,9,H] 16 1 1).map
            (fun s => 16 :: s) := by
        rw [hsource]
        exact List.mem_map.mpr ⟨segment w 1 6,hgm,rfl⟩
      have hF6 : (wordPrefix w 7).take 6=[16,16,8,4,0,18] := by
        change wordPrefix w 6=[16,16,8,4,0,18]
        exact hf6
      have hgselected : wordPrefix w 7 ∈
          ((fastOverflowTailPred [14,15,12,4,9,H] 16 1 1).map
            (fun s => 16 :: s)).filter
            (fun s => s.take 6 == [16,16,8,4,0,18]) :=
        List.mem_filter.mpr ⟨hgmap,by simp [hF6]⟩
      rw [selected_high_growing_seventh_rows H hH11 hH13] at hgselected
      simp only [List.mem_cons,List.mem_singleton] at hgselected
      have hflat : ThreeFlatSixthHistory ((t-1)-1) J 1 f := by
        simpa only [hv1] using hthree hc0
      rcases hgselected with hsmall | hlarge | hnil
      · exact False.elim (three_flat_high_seventh_impossible
          ((t-1)-1) J (H-9) f hflat (by omega) hsmall)
      · exact False.elim (three_flat_high_seventh_impossible
          ((t-1)-1) J H f hflat (by omega) hlarge)
      · cases hnil
  exact ⟨old,hZ2,hZ7,hp,e,K,f,J,a,b,c,u,v,r,he,hKL,hK7,hf,hJK,hJ6,
    heWidth,heMap,heMode,hePrefix,hfWidth,hfMap,hfMode,ha,hb,
    hfPrefix,heAge,hfAge,ha1,hc,hu,hv,hr,hbc,huc,huv,hrv,hp6,hterminal,
    heq,hprior,hboundary,hthree,hnew⟩

def CZeroSeventhActualHistory
    (t L T : Nat) (d : Nat → Nat) : Prop :=
  CZeroSixthActualHistory t L T d ∧
  ∃ e K,
    Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 7≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    wordPrefix (columnSum e K) 7=[15,9,12,5,10,9,T-10] ∧
    OverflowTail [6,3,8,6,0,T] (segment (columnSum e K) 1 6) 15 1 1 ∧
    CZeroThreeFlatAncestorHistory (t-1) K e ∧ t-1<t ∧
    CZeroBoundaryAncestorHistory (t-1) K e
    ∧ CZeroSixthAncestorHistory (t-1) K e
    ∧ CZeroSeventhAncestorHistory (t-1) K (T-10) e

theorem refine_c_zero_seventh_actual
    (t L T : Nat) (d : Nat → Nat)
    (old : CZeroSixthActualHistory t L T d) :
    CZeroSeventhActualHistory t L T d := by
  have hUpper : UpperHeadZeroSixthHistory t L T d := old.1.1.1.1.1.1
  have hT12 := hUpper.1.1.2.2.1
  have hT17 := hUpper.1.1.2.2.2.1
  obtain ⟨e,K,he,hKL,hK,hw,hcols,hmode,hprefix,htail,hprior,hage,
    hboundary,hsixth⟩ := old.2
  have hnew := refine_c_zero_seventh_ancestor
    (t-1) K (T-10) e hsixth (by omega) (by omega) hprefix
  exact ⟨old,e,K,he,hKL,hK,hw,hcols,hmode,hprefix,htail,hprior,hage,
    hboundary,hsixth,hnew⟩

end Actual196FifteenNineTwelveCZeroSeventhHistory

#print axioms Actual196FifteenNineTwelveCZeroSeventhHistory.refine_c_zero_seventh_ancestor
#print axioms Actual196FifteenNineTwelveCZeroSeventhHistory.refine_c_zero_seventh_actual
