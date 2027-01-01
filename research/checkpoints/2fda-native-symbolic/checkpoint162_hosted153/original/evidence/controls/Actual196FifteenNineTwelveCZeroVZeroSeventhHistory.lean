import P196.Actual196ThreeFlatVZeroSeventhHistory
import P196.Actual196FifteenNineTwelveCZeroSeventhHistory

/-! The original T parameter fixes the seventh column of the c=0,v=0
ancestor. All old histories and SAME witnesses remain; c=1 remains open. -/
namespace Actual196FifteenNineTwelveCZeroVZeroSeventhHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FifteenNineTwelveCZeroBoundaryHistory
open Actual196FifteenNineTwelveCZeroSixthHistory
open Actual196FifteenNineTwelveCZeroThreeFlatHistory
open Actual196SixteenSixteenEightFourZeroThreeFlatHistory
open Actual196FifteenNineTwelveCZeroSeventhHistory
open Actual196ThreeFlatVZeroSeventhHistory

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

private theorem selected_vzero_growing_seventh_rows
    (H : Nat) (hH11 : 11≤H) (hH13 : H≤13) :
    ((fastOverflowTailPred [14,15,12,4,9,H] 16 1 1).map
      (fun s => 16 :: s)).filter
      (fun s => s.take 6 == [16,16,8,4,0,9]) =
    [[16,16,8,4,0,9,H-9]] := by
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

def CZeroVZeroSeventhAncestorHistory
    (t L Z : Nat) (d : Nat → Nat) : Prop :=
  CZeroSeventhAncestorHistory t L Z d ∧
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
    ∧ (c=0 →
      wordPrefix (columnSum f J) 7=[16,16,8,4,0,9,1+Z/2] ∧
      ThreeFlatVZeroSeventhHistory ((t-1)-1) J (1+Z/2) f)

theorem refine_c_zero_vzero_seventh_ancestor
    (t L Z : Nat) (d : Nat → Nat)
    (old : CZeroSeventhAncestorHistory t L Z d) :
    CZeroVZeroSeventhAncestorHistory t L Z d := by
  have hZ2 := old.2.1
  have hZ7 := old.2.2.1
  have hp := old.2.2.2.1
  obtain ⟨e,K,f,J,a,b,c,u,v,r,he,hKL,hK7,hf,hJK,hJ6,
    heWidth,heMap,heMode,hePrefix,hfWidth,hfMap,hfMode,ha,hb,
    hfPrefix,heAge,hfAge,ha1,hc,hu,hv,hr,hbc,huc,huv,hrv,hp6,hterminal,
    heq,hprior,hboundary,hthree,hvzero⟩ := old.2.2.2.2
  have hnew : c=0 →
      wordPrefix (columnSum f J) 7=[16,16,8,4,0,9,1+Z/2] ∧
      ThreeFlatVZeroSeventhHistory ((t-1)-1) J (1+Z/2) f := by
    intro hc0
    have hv0 : v=0 := hvzero hc0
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
    have hf6 : wordPrefix w 6=[16,16,8,4,0,9] := by
      simpa only [hb0,hc0,hu0,hv0,Nat.mul_zero,Nat.add_zero] using hp6
    have hhead : w 0=16 := congrArg (fun xs : List Nat => xs.getD 0 0) hf6
    have hlast : w 5=9 := congrArg (fun xs : List Nat => xs.getD 5 0) hf6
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
    have hF6 : (wordPrefix w 7).take 6=[16,16,8,4,0,9] := by
      change wordPrefix w 6=[16,16,8,4,0,9]
      exact hf6
    have hgselected : wordPrefix w 7 ∈
        ((fastOverflowTailPred [14,15,12,4,9,H] 16 1 1).map
          (fun s => 16 :: s)).filter
          (fun s => s.take 6 == [16,16,8,4,0,9]) :=
      List.mem_filter.mpr ⟨hgmap,by simp [hF6]⟩
    rw [selected_vzero_growing_seventh_rows H hH11 hH13] at hgselected
    have hf7 := List.mem_singleton.mp hgselected
    have hF : H-9=1+Z/2 := by dsimp [H]; omega
    rw [hF] at hf7
    have hflat : ThreeFlatSixthHistory ((t-1)-1) J 0 f := by
      simpa only [hv0] using hthree hc0
    exact ⟨hf7,refine_three_flat_vzero_seventh
      ((t-1)-1) J (1+Z/2) f hflat (by omega) (by omega) hf7⟩
  exact ⟨old,e,K,f,J,a,b,c,u,v,r,he,hKL,hK7,hf,hJK,hJ6,
    heWidth,heMap,heMode,hePrefix,hfWidth,hfMap,hfMode,ha,hb,
    hfPrefix,heAge,hfAge,ha1,hc,hu,hv,hr,hbc,huc,huv,hrv,hp6,hterminal,
    heq,hprior,hboundary,hthree,hvzero,hnew⟩

def CZeroVZeroSeventhActualHistory
    (t L T : Nat) (d : Nat → Nat) : Prop :=
  CZeroSeventhActualHistory t L T d ∧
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
    ∧ CZeroVZeroSeventhAncestorHistory (t-1) K (T-10) e

theorem refine_c_zero_vzero_seventh_actual
    (t L T : Nat) (d : Nat → Nat)
    (old : CZeroSeventhActualHistory t L T d) :
    CZeroVZeroSeventhActualHistory t L T d := by
  obtain ⟨e,K,he,hKL,hK,hw,hcols,hmode,hprefix,htail,hprior,hage,
    hboundary,hsixth,hseventh⟩ := old.2
  have hnew := refine_c_zero_vzero_seventh_ancestor
    (t-1) K (T-10) e hseventh
  exact ⟨old,e,K,he,hKL,hK,hw,hcols,hmode,hprefix,htail,hprior,hage,
    hboundary,hsixth,hseventh,hnew⟩

end Actual196FifteenNineTwelveCZeroVZeroSeventhHistory

#print axioms Actual196FifteenNineTwelveCZeroVZeroSeventhHistory.refine_c_zero_vzero_seventh_ancestor
#print axioms Actual196FifteenNineTwelveCZeroVZeroSeventhHistory.refine_c_zero_vzero_seventh_actual
