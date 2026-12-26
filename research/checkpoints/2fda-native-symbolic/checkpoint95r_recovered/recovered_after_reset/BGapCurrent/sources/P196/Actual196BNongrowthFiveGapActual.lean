import P196.Actual196BNongrowthFiveGap
import P196.Actual196BSeventeenShortGaps
import P196.Actual196SmallPairPredecessors
import P196.Agent117P2641.Agent124FastPred

/-!
Original-orbit adapter for the nongrowing gap-five physical obstruction.
The same [1,4,12] row at t-8 supplies its canonical predecessor at t-9.
Only its head10, overflow carry, width, and full image link are retained.
No W3 assumption is introduced. The existing growing branch lower bound
is reused with its original witnesses. Exact imported-API rebinding,
independent review, strict compilation, replay, and dependency audit remain pending.
The four predecessor helpers are exact copies from recovered
FourSixteenHistory78095, inherited from FiveFive16af. The prefix_values
helper is copied from exact BG45 source2345f906. No helper novelty is claimed.
-/
namespace Actual196BNongrowthFiveGapActual
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred
open Actual196BEighteenTwoPredecessors Actual196BNongrowthFiveGap
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem prefix_two (q : Nat → Nat) :
    wordPrefix q 2=[q 0,q 1] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem two_values (q : Nat → Nat) (a b : Nat)
    (hp : wordPrefix q 2=[a,b]) : q 0=a ∧ q 1=b := by
  have h := (prefix_two q).symm.trans hp
  simpa using h

private theorem large_head_carry (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hq : 10≤q 0) : carry q K=1 := by
  have he := (folded_carry_transition q K 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at he
  have hb := carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hq0 := ha.2.2.1 0 ha.1
  omega

private theorem previous_pair (t L A B : Nat) (d : Nat → Nat)
    (ht : 100≤t) (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[A,B]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      28≤K ∧
      wordPrefix (columnSum e K) 2 ∈ pred2 [A,B] ∧
      K+carry (columnSum e K) K=L ∧
      ∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hcan
  have hL := Actual196SmallPairPredecessors.canonical_late_width
    t L d (by omega) hcan
  have hK := Actual196SmallPairPredecessors.canonical_late_width
    (t-1) K e (by omega) he
  have ha := canonical_admissible _ _ _ he
  obtain ⟨h0,h1⟩ := two_values (columnSum d L) A B hp
  have hactual := actual_longCompatible (columnSum e K) K 2 ha
    (by decide) (by omega)
  have himage : wordPrefix (nextColumns (columnSum e K) K) 2=[A,B] := by
    rw [prefix_two,hcols 0 (by omega),hcols 1 (by omega),h0,h1]
  rw [himage] at hactual
  have hmem := longCompatible_mem_pred2 hactual
  have hb := carry_bounded (columnSum e K) K ha.2.2.1 K (Nat.le_refl K)
  have hsum : K+carry (columnSum e K) K=L := by
    by_cases hz : carry (columnSum e K) K=0
    · simpa only [nextWidth,hz,if_true,Nat.add_zero] using hwidth
    · have ho : carry (columnSum e K) K=1 := by omega
      simpa only [nextWidth,ho,Nat.one_ne_zero,if_false] using hwidth
  exact ⟨e,K,he,hK,hmem,hsum,hcols⟩

private theorem prefix_values (q : Nat → Nat) (a b c : Nat)
    (hp : wordPrefix q 3 = [a,b,c]) :
    q 0=a ∧ q 1=b ∧ q 2=c := by
  exact ⟨by simpa using ZeroGapBWhole.prefix_value q 3 _ hp 0 (by decide),
    by simpa using ZeroGapBWhole.prefix_value q 3 _ hp 1 (by decide),
    by simpa using ZeroGapBWhole.prefix_value q 3 _ hp 2 (by decide)⟩

private theorem checked_one_four :
    (pred2 [1,4]).all
      (fun w => decide (w=[0,12] ∨ w=[10,3] ∨ w=[10,12]))=true := by
  decide +kernel

private theorem one_four_previous
    (t M : Nat) (s : Nat → Nat)
    (ht : 100≤t) (hs : Canonical (orbit 196 t) s M)
    (hp : wordPrefix (columnSum s M) 2=[1,4]) :
    ∃ (u : Nat → Nat) (J : Nat),
      Canonical (orbit 196 (t-1)) u J ∧ 28≤J ∧ J+1=M ∧
      carry (columnSum u J) J=1 ∧ columnSum u J 0=10 ∧
      ImageLink (columnSum u J) J (columnSum s M) M := by
  obtain ⟨u,J,hu,hJ,hmem,hwidth,hcols⟩ :=
    previous_pair t M 1 4 s ht hs hp
  have hua := canonical_admissible _ _ _ hu
  have hchoices := of_decide_eq_true
    ((List.all_eq_true.mp checked_one_four) _ hmem)
  have hu0 : columnSum u J 0=10 := by
    rcases hchoices with hz | h3 | h12
    · have hzero := (two_values (columnSum u J) 0 12 hz).1
      have hpos := hua.2.1
      omega
    · exact (two_values (columnSum u J) 10 3 h3).1
    · exact (two_values (columnSum u J) 10 12 h12).1
  have huc := large_head_carry (columnSum u J) J hua (by omega)
  have hJM : J+1=M := by simpa only [huc] using hwidth
  have hlink : ImageLink (columnSum u J) J (columnSum s M) M := by
    refine ⟨?_,hcols⟩
    simpa only [nextWidth,huc,show (1:Nat)≠0 by decide,if_false] using hJM
  exact ⟨u,J,hu,hJ,hJM,huc,hu0,hlink⟩

theorem actual_B11_gap_five_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 108≤t) (hwide : 18≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 9=ZeroGapB.target 5 11) : False := by
  obtain ⟨e,f,g,h,j,k,K,hist,hed,hk,hkj,hcases⟩ :=
    Actual196BSeventeenShortGaps.actual_B11_short_gap_alternatives
      t L 5 d ht (by decide) (by omega) hd hp
  rcases hcases with hnongrow | hgrowing
  · rcases hnongrow with
      ⟨hK,hkc,hkp,hjp,r,s,hr,hs,hrc,hsc,hrp,hsp,hrk,hsr⟩
    have hsv := prefix_values (columnSum s (L-2)) 1 4 12 hsp
    have hsp2 : wordPrefix (columnSum s (L-2)) 2=[1,4] := by
      rw [prefix_two,hsv.1,hsv.2.1]
    obtain ⟨u,J,hu,_hJlarge,hJM,huc,hu0,hus⟩ :=
      one_four_previous (t-8) (L-2) s (by omega) hs hsp2
    have hu' : Canonical (orbit 196 (t-9)) u J := by
      simpa only [show t-8-1=t-9 by omega] using hu
    have hJ : J=L-3 := by omega
    exact nongrowing_five_gap_impossible t L K J d e f g h j k r s u
      hwide hp hist hed hk hK hkc hkp hjp hkj hr hs hrc hsc hrp hsp hrk hsr
      hu' hJ huc hu0 hus
  · rcases hgrowing with ⟨_hK,_hkc,_hkp,_hjp,h6,_hgrowth⟩
    omega

theorem actual_B11_gap_ne_five
    (t L m : Nat) (d : Nat → Nat)
    (ht : 108≤t) (_hm : 4≤m) (hwide : 2*m+8≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m+4)=ZeroGapB.target m 11) :
    m≠5 := by
  intro hm5
  subst m
  exact actual_B11_gap_five_impossible t L d ht (by omega) hd hp

#print axioms actual_B11_gap_five_impossible
#print axioms actual_B11_gap_ne_five
end Actual196BNongrowthFiveGapActual
