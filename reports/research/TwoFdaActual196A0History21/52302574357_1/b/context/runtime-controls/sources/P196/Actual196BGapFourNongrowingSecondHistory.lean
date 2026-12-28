import P196.Actual196BFirstGapFourContinuationHistory
import P196.Actual196BSecondGrowingEightHistory

/-!
Combine the first-history continuation obstruction with both supplied
growing second-history obstructions. The original selector is called
once, and all canonical rows, widths, carries and full image links are
retained. The only remaining twelfth predecessor is nongrowing [1,5,8].
This source claims neither a complete B exclusion nor a decimal196 result.
Independent source review, strict compilation and dependency audit pending.
-/
namespace Actual196BGapFourNongrowingSecondHistory
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow
open Actual196BEighteenTwoPredecessors
open Actual196BSecondGrowingSeventeenHistory (SixteenRows)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The same second-history witnesses with only their nongrowing predecessor. -/
def NongrowingSecondTail (t K : Nat) (s : Nat → Nat) : Prop :=
  ∃ u v w : Nat → Nat,
    Canonical (orbit 196 (t-9)) u (K-1) ∧
    Canonical (orbit 196 (t-10)) v (K-1) ∧
    Canonical (orbit 196 (t-11)) w (K-1) ∧
    carry (columnSum u (K-1)) (K-1)=1 ∧
    carry (columnSum v (K-1)) (K-1)=0 ∧
    carry (columnSum w (K-1)) (K-1)=0 ∧
    wordPrefix (columnSum u (K-1)) 3=[10,3,9] ∧
    wordPrefix (columnSum v (K-1)) 3=[5,1,14] ∧
    wordPrefix (columnSum w (K-1)) 3=[2,10,16] ∧
    Actual196BTwoTenPredecessors.Previous (t-11) (K-1) w 0 [1,5,8] ∧
    ImageLink (columnSum u (K-1)) (K-1) (columnSum s K) K ∧
    ImageLink (columnSum v (K-1)) (K-1) (columnSum u (K-1)) (K-1) ∧
    ImageLink (columnSum w (K-1)) (K-1) (columnSum v (K-1)) (K-1)

theorem actual_B11_gap_four_nongrowing_second_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 108≤t) (hwide : 16≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 8=ZeroGapB.target 4 11) :
    ∃ e f g h j k r s : Nat → Nat,
      Actual196BSourceHistory.FourRows (t-1) L 4 e f g h j ∧
      ImageLink (columnSum e L) L (columnSum d L) L ∧
      Canonical (orbit 196 (t-6)) k (L-2) ∧
      ImageLink (columnSum k (L-2)) (L-2) (columnSum j (L-2)) (L-2) ∧
      carry (columnSum k (L-2)) (L-2)=0 ∧
      wordPrefix (columnSum k (L-2)) 3=[4,18,10] ∧
      wordPrefix (columnSum j (L-2)) 3=[9,17,1] ∧
      Canonical (orbit 196 (t-7)) r (L-2) ∧
      Canonical (orbit 196 (t-8)) s (L-2) ∧
      carry (columnSum r (L-2)) (L-2)=0 ∧
      carry (columnSum s (L-2)) (L-2)=0 ∧
      wordPrefix (columnSum r (L-2)) 3=[2,9,5] ∧
      wordPrefix (columnSum s (L-2)) 3=[1,4,12] ∧
      ImageLink (columnSum r (L-2)) (L-2) (columnSum k (L-2)) (L-2) ∧
      ImageLink (columnSum s (L-2)) (L-2) (columnSum r (L-2)) (L-2) ∧
      NongrowingSecondTail t (L-2) s := by
  obtain ⟨e,f,g,h,j,k,r,s,hist,hed,hk,hkj,hkc,hkp,hjp,
    hr,hs,hrc,hsc,hrp,hsp,hrk,hsr,htail⟩ :=
    Actual196BFirstGapFourContinuationHistory.actual_B11_gap_four_second_history
      t L d ht hwide hd hp
  have hretained : NongrowingSecondTail t (L-2) s := by
    obtain ⟨u,v,w,hu,hv,hw,huc,hvc,hwc,hup,hvp,hwp,hprevious,hus,hvu,hwv⟩ := htail
    have H : SixteenRows t L 4 ((L-2)-1) d e f g h j k r s u v w :=
      { width := by omega
        four := hist
        ed := hed
        k_can := hk
        r_can := hr
        s_can := hs
        u_can := hu
        v_can := hv
        w_can := hw
        k_carry := hkc
        r_carry := hrc
        s_carry := hsc
        u_carry := huc
        v_carry := hvc
        w_carry := hwc
        k_prefix := hkp
        r_prefix := hrp
        s_prefix := hsp
        u_prefix := hup
        v_prefix := hvp
        w_prefix := hwp
        j_prefix := hjp
        kj := hkj
        rk := hrk
        sr := hsr
        us := hus
        vu := hvu
        wv := hwv }
    have hremaining :
        Actual196BTwoTenPredecessors.Previous (t-11) ((L-2)-1) w 0 [1,5,8] := by
      rcases hprevious with hplain | height | hseventeen
      · exact hplain
      · exact False.elim
          (Actual196BSecondGrowingEightHistory.supplied_eight_previous_impossible
            t L ((L-2)-1) d e f g h j k r s u v w
            (by omega) hwide hp H height)
      · exact False.elim
          (Actual196BSecondGrowingSeventeenHistory.supplied_seventeen_previous_impossible
            t L 4 ((L-2)-1) d e f g h j k r s u v w
            (by omega) (by decide) (by omega) hp H hseventeen)
    exact ⟨u,v,w,hu,hv,hw,huc,hvc,hwc,hup,hvp,hwp,hremaining,hus,hvu,hwv⟩
  exact ⟨e,f,g,h,j,k,r,s,hist,hed,hk,hkj,hkc,hkp,hjp,
    hr,hs,hrc,hsc,hrp,hsp,hrk,hsr,hretained⟩

#print axioms actual_B11_gap_four_nongrowing_second_history

end Actual196BGapFourNongrowingSecondHistory
