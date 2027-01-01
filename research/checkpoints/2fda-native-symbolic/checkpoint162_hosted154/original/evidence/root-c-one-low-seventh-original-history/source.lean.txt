import Lean
import P196.Actual196FifteenNineTwelveCZeroSeventhHistory
import P196.Actual196TwoTwoOneZeroTenOneHighSeventhObstruction

/-! Retain the complete original seventh-column records and SAME canonical
ancestors. In the c=1,b=1,v=0 arm the original seventh residue satisfies Z>=4.
The two exact inverse rows are new; width/projection and the preceding seventh
image calculation reuse the accepted declarations. All other arms remain.
This source does not establish the global P196 conjecture. -/
namespace Actual196FifteenNineTwelveCOneLowSeventhHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FifteenNineTwelveCZeroBoundaryHistory
open Actual196FifteenNineTwelveCZeroSixthHistory
open Actual196FifteenNineTwelveCZeroThreeFlatHistory
open Actual196SixteenSixteenEightFourZeroThreeFlatHistory
open Actual196FirstFamilyZeroSixthUpperHead
open Actual196ThreeFlatHighSeventhObstruction
open Actual196FifteenNineTwelveCZeroSeventhHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "cOneSevenProjection%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwoTwoOneZeroTenOneHighSeventhObstruction
    (`Actual196TwoTwoOneZeroTenOneHighSeventhObstruction ++ n.getId)))

macro "cOneSevenPrevious%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FifteenNineTwelveCZeroSeventhHistory
    (`Actual196FifteenNineTwelveCZeroSeventhHistory ++ n.getId)))

private theorem actual_eight_eight_eight_sixteen_nine_fourteen_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[8,8,8,16,9,14,0]) : False := by
  have hL8 := (cOneSevenProjection% actual_seven_nonreflection_width)
    t L d _ hL hd hp (by decide +kernel)
  obtain ⟨e,K,_he,_hK,hm⟩ :=
    (cOneSevenProjection% same_actual_seven_predecessor) t L d _ hL8 hd hp
  have hempty : fastPrefixPredecessors [8,8,8,16,9,14,0]=[] := by
    decide +kernel
  rw [hempty] at hm
  cases hm

theorem actual_sixteen_sixteen_seventeen_thirteen_zero_nine_two_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[16,16,17,13,0,9,2]) : False := by
  have hL8 := (cOneSevenProjection% actual_seven_nonreflection_width)
    t L d _ hL hd hp (by decide +kernel)
  obtain ⟨e,K,he,hK,hm⟩ :=
    (cOneSevenProjection% same_actual_seven_predecessor) t L d _ hL8 hd hp
  have hrows : fastPrefixPredecessors [16,16,17,13,0,9,2]=
      [[8,8,8,16,9,14,0]] := by decide +kernel
  rw [hrows] at hm
  exact actual_eight_eight_eight_sixteen_nine_fourteen_zero_impossible
    (t-1) K e hK he (List.mem_singleton.mp hm)

def COneLowSeventhAncestorHistory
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
    ∧ (c=1 → b=1 → v=0 → 4≤Z)

theorem refine_c_one_low_seventh_ancestor
    (t L Z : Nat) (d : Nat → Nat)
    (old : CZeroSeventhAncestorHistory t L Z d) :
    COneLowSeventhAncestorHistory t L Z d := by
  have hZ2 := old.2.1
  have hZ7 := old.2.2.1
  have hp := old.2.2.2.1
  obtain ⟨e,K,f,J,a,b,c,u,v,r,he,hKL,hK7,hf,hJK,hJ6,
    heWidth,heMap,heMode,hePrefix,hfWidth,hfMap,hfMode,ha,hb,
    hfPrefix,heAge,hfAge,ha1,hc,hu,hv,hr,hbc,huc,huv,hrv,hp6,hterminal,
    heq,hprior,hboundary,hthree,hvzero⟩ := old.2.2.2.2
  have hnew : c=1 → b=1 → v=0 → 4≤Z := by
    intro hc1 hb1 hv0
    by_cases hwide : 4≤Z
    · exact hwide
    · have hu0 : u=0 := by omega
      have hZsmall : Z=2 ∨ Z=3 := by omega
      let q := columnSum e K
      have hqa : Admissible K q := canonical_admissible _ _ _ he
      have hip := ((cOneSevenPrevious% same_image_seven)
        q K L d (by omega) heMap).trans hp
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
      rw [(cOneSevenPrevious% selected_nongrowing_seventh_rows)
        Z hZ2 hZ7] at hselected
      have hH : 10+Z/2=11 := by omega
      have he7 : wordPrefix q 7=[7,14,15,12,4,9,11] := by
        simpa only [hH] using List.mem_singleton.mp hselected
      let w := columnSum f J
      have hwa : Admissible J w := canonical_admissible _ _ _ hf
      have hf6 : wordPrefix w 6=[16,16,17,13,0,9] := by
        simpa only [hb1,hc1,hu0,hv0,Nat.mul_zero,Nat.mul_one,
          Nat.add_zero,Nat.reduceAdd] using hp6
      have hhead : w 0=16 := congrArg (fun xs : List Nat => xs.getD 0 0) hf6
      have hlast : w 5=9 := congrArg (fun xs : List Nat => xs.getD 5 0) hf6
      have hJ7 : 7≤J := by
        by_cases hwideJ : 7≤J
        · exact hwideJ
        · have hi : J-1-0=5 := by omega
          have href := hwa.2.2.2.1 0 (by omega)
          rw [hi,hhead,hlast] at href
          omega
      have hfuture := ((cOneSevenPrevious% same_image_seven)
        w J K e hK7 hfMap).trans he7
      have htail := actual_overflowTail w J 1 6 hwa (by decide) (by omega) hfMode
      have hidx : J-1+1=J := by omega
      rw [Nat.sub_self,hidx,hfMode] at htail
      change OverflowTail (segment (nextColumns w J) 1 6) (segment w 1 6)
        (w 0) (SevenColumn.carry (w 0) 0) 1 at htail
      have hrest := congrArg List.tail hfuture
      change segment (nextColumns w J) 1 6=[14,15,12,4,9,11] at hrest
      have hlow : SevenColumn.carry 16 0=1 := by decide +kernel
      rw [hrest,hhead,hlow] at htail
      have hgm := htail.mem_fastOverflowTailPred (by decide)
      have hsource : wordPrefix w 7=16 :: segment w 1 6 := by
        change w 0 :: segment w 1 6=16 :: segment w 1 6
        rw [hhead]
      have hgmap : wordPrefix w 7 ∈
          (fastOverflowTailPred [14,15,12,4,9,11] 16 1 1).map
            (fun s => 16 :: s) := by
        rw [hsource]
        exact List.mem_map.mpr ⟨segment w 1 6,hgm,rfl⟩
      have hF6 : (wordPrefix w 7).take 6=[16,16,17,13,0,9] := by
        change wordPrefix w 6=[16,16,17,13,0,9]
        exact hf6
      have hgselected : wordPrefix w 7 ∈
          ((fastOverflowTailPred [14,15,12,4,9,11] 16 1 1).map
            (fun s => 16 :: s)).filter
            (fun s => s.take 6 == [16,16,17,13,0,9]) :=
        List.mem_filter.mpr ⟨hgmap,by simp [hF6]⟩
      have hgrows :
          ((fastOverflowTailPred [14,15,12,4,9,11] 16 1 1).map
            (fun s => 16 :: s)).filter
            (fun s => s.take 6 == [16,16,17,13,0,9]) =
          [[16,16,17,13,0,9,2]] := by decide +kernel
      rw [hgrows] at hgselected
      exact False.elim
        (actual_sixteen_sixteen_seventeen_thirteen_zero_nine_two_impossible
          ((t-1)-1) J f hJ7 hf (List.mem_singleton.mp hgselected))
  exact ⟨old,e,K,f,J,a,b,c,u,v,r,he,hKL,hK7,hf,hJK,hJ6,
    heWidth,heMap,heMode,hePrefix,hfWidth,hfMap,hfMode,ha,hb,
    hfPrefix,heAge,hfAge,ha1,hc,hu,hv,hr,hbc,huc,huv,hrv,hp6,hterminal,
    heq,hprior,hboundary,hthree,hvzero,hnew⟩

def COneLowSeventhActualHistory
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
    ∧ COneLowSeventhAncestorHistory (t-1) K (T-10) e

theorem refine_c_one_low_seventh_actual
    (t L T : Nat) (d : Nat → Nat)
    (old : CZeroSeventhActualHistory t L T d) :
    COneLowSeventhActualHistory t L T d := by
  obtain ⟨e,K,he,hKL,hK,hw,hcols,hmode,hprefix,htail,hprior,hage,
    hboundary,hsixth,hseventh⟩ := old.2
  have hnew := refine_c_one_low_seventh_ancestor
    (t-1) K (T-10) e hseventh
  exact ⟨old,e,K,he,hKL,hK,hw,hcols,hmode,hprefix,htail,hprior,hage,
    hboundary,hsixth,hseventh,hnew⟩

end Actual196FifteenNineTwelveCOneLowSeventhHistory

#print axioms Actual196FifteenNineTwelveCOneLowSeventhHistory.actual_sixteen_sixteen_seventeen_thirteen_zero_nine_two_impossible
#print axioms Actual196FifteenNineTwelveCOneLowSeventhHistory.refine_c_one_low_seventh_ancestor
#print axioms Actual196FifteenNineTwelveCOneLowSeventhHistory.refine_c_one_low_seventh_actual
