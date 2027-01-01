import P196.CapActualOneOneZeroTenFourTenSixthHistory
import P196.Actual196NineTenNineNineFourTenZeroObstruction

/-! Attach two SAME actual growing predecessors to the bounded seventh
column of the OneOne row. Both complete old histories and every old witness
remain. The finite lists retain all source-nine alternatives. -/
namespace Actual196OneOneVZeroSeventhNineHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196TenZeroZeroNineIncomingHistory
open Actual196OneOneZeroTenFourRefinement
open CapActualOneOneZeroTenFourTenSixthHistory
open Actual196NineTenNineNineFourTenZeroObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def rawNineCandidates (H : Nat) : List (List Nat) :=
  ((((fastOverflowTailPred [1,0,10,4,10,H] 10 1 1).map
      (fun s => 10 :: s)).filter
      (fun s => s.take 5 == [10,0,0,9,14])).flatMap
    (fun ten =>
      ((fastOverflowTailPred ten.tail 9 0 1).map
        (fun s => 9 :: s)).filter
        (fun s => s.take 5 == [9,10,9,9,4])))

def NineSeventhRows (H : Nat) : List (List Nat) :=
  (if H=5 then [[9,10,9,9,4,10,9],[9,10,9,9,4,9,10],[9,10,9,9,4,9,9]]
   else [[9,10,9,9,4,1,0],[9,10,9,9,4,10,0],[9,10,9,9,4,10,9],[9,10,9,9,4,1,9],[9,10,9,9,4,1,18],[9,10,9,9,4,10,18],[9,10,9,9,4,9,11]]).filter (fun s => s != [9,10,9,9,4,10,0])

private theorem computed_nine_rows (H : Nat) (hH : H=5 ∨ H=6) :
    rawNineCandidates H=(if H=5 then [[9,10,9,9,4,10,9],[9,10,9,9,4,9,10],[9,10,9,9,4,9,9]]
   else [[9,10,9,9,4,1,0],[9,10,9,9,4,10,0],[9,10,9,9,4,10,9],[9,10,9,9,4,1,9],[9,10,9,9,4,1,18],[9,10,9,9,4,10,18],[9,10,9,9,4,9,11]]) := by
  rcases hH with rfl | rfl <;> decide +kernel

private theorem same_growing_prefix7
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat) (a : Nat) (p : List Nat)
    (ha : Admissible K q) (hK : 7≤K) (hL : 7≤L)
    (hm : DecimalDigits.carry q K=1)
    (hmap : ∀ i, i<L → nextColumns q K i=columnSum d L i)
    (hp : wordPrefix (columnSum d L) 7=p) (hhead : q 0=a) :
    wordPrefix q 7 ∈
      (fastOverflowTailPred p.tail a (SevenColumn.carry a 0) 1).map
        (fun s => a :: s) := by
  have hcols : wordPrefix (nextColumns q K) 7=wordPrefix (columnSum d L) 7 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4,nextColumns q K 5,nextColumns q K 6]=
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
       columnSum d L 3,columnSum d L 4,columnSum d L 5,columnSum d L 6]
    rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
      hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega),hmap 6 (by omega)]
  have hfuture := hcols.trans hp
  have htail := actual_overflowTail q K 1 6 ha (by decide) (by omega) hm
  have hindex : K-1+1=K := by omega
  rw [Nat.sub_self,hindex,hm] at htail
  change OverflowTail (segment (nextColumns q K) 1 6) (segment q 1 6)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hrest := congrArg List.tail hfuture
  change segment (nextColumns q K) 1 6=p.tail at hrest
  rw [hrest,hhead] at htail
  have hbound := ha.2.2.1 0 (by omega)
  have hx : SevenColumn.carry a 0<2 :=
    SevenColumn.carry_lt_two (by omega) (by decide)
  have hmem := htail.mem_fastOverflowTailPred hx
  have hsource : wordPrefix q 7=a :: segment q 1 6 := by
    change q 0 :: segment q 1 6=a :: segment q 1 6
    rw [hhead]
  rw [hsource]
  exact List.mem_map.mpr ⟨segment q 1 6,hmem,rfl⟩

def OneOneVZeroSeventhNineHistory
    (t L H : Nat) (d : Nat → Nat) : Prop :=
  OneOneZeroTenFourTenSixthHistory t L d ∧ (H=5 ∨ H=6) ∧
  wordPrefix (columnSum d L) 7=[1,1,0,10,4,10,H] ∧
  ∃ e K D, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    (D=4 ∨ D=14) ∧ wordPrefix (columnSum e K) 5=[10,0,0,9,D] ∧
    OverflowTail [1,0,10,4] (segment (columnSum e K) 1 4) 10 1 1 ∧
    5≤K ∧ D=14 ∧ TenZeroZeroNineActualHistory (t-1) K D e ∧
    ∃ p s, p<2 ∧ s<2 ∧ 6≤K ∧
      wordPrefix (columnSum e K) 6=[10,0,0,9,14,5+9*p] ∧
      OverflowTail [1,0,10,4,10] (segment (columnSum e K) 1 5) 10 1 1 ∧
      SevenColumn.carry (5+9*p) 1=p ∧ SevenColumn.carry (5+9*p) s=p ∧
      TenZeroZeroNineSixthHistory (t-1) K p e
    ∧ ∃ f J E, Canonical (orbit 196 ((t-1)-1)) f J ∧
    (t-1)-1<(t-1) ∧ 5≤J ∧ J+1=K ∧
    nextWidth (columnSum f J) J=K ∧
    (∀ i, i<K → nextColumns (columnSum f J) J i=columnSum e K i) ∧
    DecimalDigits.carry (columnSum f J) J=1 ∧
    (E=4 ∨ E=14) ∧ wordPrefix (columnSum f J) 5=[9,10,9,9,E] ∧
    OverflowTail [0,0,9,14] (segment (columnSum f J) 1 4) 9 0 1 ∧
    E=4 ∧ 7≤J ∧
    ∃ U r z, U<19 ∧ r<2 ∧ z<2 ∧
      wordPrefix (columnSum f J) 6=[9,10,9,9,4,U] ∧
      OverflowTail [0,0,9,14,5+9*p] (segment (columnSum f J) 1 5) 9 0 1 ∧
      SevenColumn.carry U z=r ∧
      ((p=0 ∧ U=1+9*r ∧ SevenColumn.carry U 0=r) ∨
       (p=1 ∧ U=9 ∧ r=1 ∧ z=1 ∧ SevenColumn.carry U 0=0))
      ∧ wordPrefix (columnSum f J) 7 ∈ NineSeventhRows H

theorem refine_one_one_vzero_seventh_nine
    (t L H : Nat) (d : Nat → Nat)
    (old : OneOneZeroTenFourTenSixthHistory t L d)
    (hH : H=5 ∨ H=6)
    (hp : wordPrefix (columnSum d L) 7=[1,1,0,10,4,10,H]) :
    OneOneVZeroSeventhNineHistory t L H d := by
  have hL9 : 9≤L := old.2.2.2.1
  obtain ⟨e,K,D,he,heAge,hKL,heWidth,heMap,heMode,hD,he5,heTail,
    hKold,hD14,hTen,p,s,hpbit,hs,hK6,he6,heTail6,hLower,hReverse,hTenSixth⟩ :=
    old.2.2.2.2
  have hK8 : 8≤K := hTenSixth.2.2.2.2.1
  obtain ⟨f,J,E,hf,hfAge,hJold,hJK,hfWidth,hfMap,hfMode,hE,hf5,hfTail,
    hE4,hJ7,U,r,z,hU,hr,hz,hf6,hfTail6,hFinal,hCases⟩ :=
    hTenSixth.2.2.2.2.2
  have heHead : columnSum e K 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) he5
  have hfHead : columnSum f J 0=9 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hf5
  have he5fixed : wordPrefix (columnSum e K) 5=[10,0,0,9,14] := by
    simpa only [hD14] using he5
  have hf5fixed : wordPrefix (columnSum f J) 5=[9,10,9,9,4] := by
    simpa only [hE4] using hf5
  have heMem := same_growing_prefix7 (columnSum e K) K L d 10 _
    (canonical_admissible _ _ _ he) (by omega) (by omega)
    heMode heMap hp heHead
  change wordPrefix (columnSum e K) 7 ∈
    (fastOverflowTailPred [1,0,10,4,10,H] 10 1 1).map
      (fun s => 10 :: s) at heMem
  have heTake : (wordPrefix (columnSum e K) 7).take 5=[10,0,0,9,14] := by
    change wordPrefix (columnSum e K) 5=[10,0,0,9,14]
    exact he5fixed
  have heFiltered : wordPrefix (columnSum e K) 7 ∈
      ((fastOverflowTailPred [1,0,10,4,10,H] 10 1 1).map
        (fun s => 10 :: s)).filter
        (fun s => s.take 5 == [10,0,0,9,14]) :=
    List.mem_filter.mpr ⟨heMem,by simp [heTake]⟩
  have hfMem := same_growing_prefix7 (columnSum f J) J K e 9
    (wordPrefix (columnSum e K) 7) (canonical_admissible _ _ _ hf)
    hJ7 (by omega) hfMode hfMap rfl hfHead
  change wordPrefix (columnSum f J) 7 ∈
    (fastOverflowTailPred (wordPrefix (columnSum e K) 7).tail 9 0 1).map
      (fun s => 9 :: s) at hfMem
  have hfTake : (wordPrefix (columnSum f J) 7).take 5=[9,10,9,9,4] := by
    change wordPrefix (columnSum f J) 5=[9,10,9,9,4]
    exact hf5fixed
  have hfFiltered : wordPrefix (columnSum f J) 7 ∈
      ((fastOverflowTailPred (wordPrefix (columnSum e K) 7).tail 9 0 1).map
        (fun s => 9 :: s)).filter
        (fun s => s.take 5 == [9,10,9,9,4]) :=
    List.mem_filter.mpr ⟨hfMem,by simp [hfTake]⟩
  have hraw : wordPrefix (columnSum f J) 7 ∈ rawNineCandidates H := by
    exact List.mem_flatMap.mpr
      ⟨wordPrefix (columnSum e K) 7,heFiltered,hfFiltered⟩
  have hnot : wordPrefix (columnSum f J) 7 ≠ [9,10,9,9,4,10,0] := by
    intro hbad
    exact actual_nine_ten_nine_nine_four_ten_zero_impossible
      ((t-1)-1) J f hJ7 hf hbad
  have hselected : wordPrefix (columnSum f J) 7 ∈ NineSeventhRows H := by
    unfold NineSeventhRows
    apply List.mem_filter.mpr
    constructor
    · simpa only [computed_nine_rows H hH] using hraw
    · simp [hnot]
  exact ⟨old,hH,hp,e,K,D,he,heAge,hKL,heWidth,heMap,heMode,hD,he5,heTail,
    hKold,hD14,hTen,p,s,hpbit,hs,hK6,he6,heTail6,hLower,hReverse,hTenSixth,
    f,J,E,hf,hfAge,hJold,hJK,hfWidth,hfMap,hfMode,hE,hf5,hfTail,
    hE4,hJ7,U,r,z,hU,hr,hz,hf6,hfTail6,hFinal,hCases,hselected⟩

end Actual196OneOneVZeroSeventhNineHistory

#print axioms Actual196OneOneVZeroSeventhNineHistory.refine_one_one_vzero_seventh_nine
