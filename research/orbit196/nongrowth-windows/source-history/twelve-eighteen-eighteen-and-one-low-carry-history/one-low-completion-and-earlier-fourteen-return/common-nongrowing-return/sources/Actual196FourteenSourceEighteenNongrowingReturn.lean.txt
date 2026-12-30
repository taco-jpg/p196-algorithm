import P196.Actual196FourteenSourceEighteenOneNongrowing
import P196.Actual196FourteenSourceEighteenZeroReturn

/-!
The nongrowing second-predecessor branches of the Eighteen family have an
actual return nine steps earlier, with width smaller by two. The remaining
alternative is the c=1 growing second predecessor. The imported histories
retain the same canonical witnesses and complete forward maps.
No exclusion of the whole Eighteen family or of decimal 196 is asserted.
-/
namespace Actual196FourteenSourceEighteenNongrowingReturn

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenModes
open Actual196FourteenSourceEighteenOneNongrowing
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The c=1 three-step history enters the existing common continuation. -/
theorem one_nongrowing_history_earlier_fourteen
    (t L r z : Nat) (d : Nat → Nat) (hL : 7 ≤ L) (hz : z < 2)
    (history : OneNongrowingToOneTenHistory t L r z d) :
    ∃ e K, Canonical (orbit 196 (t-6)) e K ∧ K+1 = L ∧ 8 ≤ K ∧
      t-6 < t ∧ K < L ∧ wordPrefix (columnSum e K) 4 = [2,14,11,17] := by
  obtain ⟨e,K,hstep1,f,H,hstep2,g,J,hstep3⟩ := history
  obtain ⟨_he,hKL,_hw1,_hcols1,_ho1,_hout1,_hs1,_hno1⟩ := hstep1
  obtain ⟨_hf,hHK,_hw2,_hcols2,_ho2,_hout2,_hs2,_hno2⟩ := hstep2
  obtain ⟨hg,hJH,_hw3,_hcols3,_ho3,_hout3,hs3,_hno3⟩ := hstep3
  obtain ⟨q,Q,hq,hQJ,hQ7,_hw4,_hcols4,_ho4,u,v,hu,hv,huv,hs4,_htail⟩ :=
    actual_one_ten_nine_growing_history (((t-1)-1)-1) J z g (by omega) hz hg hs3
  have hreturn := actual_ten_eighteen_to_fourteen
    ((((t-1)-1)-1)-1) Q z u v q hQ7 hz hu hv huv hq hs4
  obtain ⟨_hu1,_hv1,hQ8,a,A,hstep4,b,B,hstep5⟩ := hreturn
  obtain ⟨_ha,hAQ,_hwa,_hcolsa,_hoa,_houta,_hsa,_hnoa⟩ := hstep4
  obtain ⟨hb,hBA,_hwb,_hcolsb,_hob,_houtb,hsb,_hnob⟩ := hstep5
  have htime : (((((t-1)-1)-1)-1)-1)-1 = t-6 := by omega
  have hb' : Canonical (orbit 196 (t-6)) b B := by simpa only [htime] using hb
  have htpos := actual_width_four_positive (t-6) B b (by omega) hb'
  exact ⟨b,B,hb',by omega,by omega,by omega,by omega,hsb⟩

theorem three_four_nine_one_earlier_fourteen
    (t L r : Nat) (d : Nat → Nat)
    (history : ThreeFourNineOnePrehistory t L r d) :
    ∃ e K, Canonical (orbit 196 (t-7)) e K ∧ K+2 = L ∧ 8 ≤ K ∧
      t-7 < t ∧ K < L ∧ wordPrefix (columnSum e K) 4 = [2,14,11,17] := by
  obtain ⟨e,K,_he,hKL,_hw,_hcols,_a,_b,z,_n,hports,_ha0,_hb1,hK,_hmid,hnext⟩ := history
  have hz := hports.2.2.1
  obtain ⟨f,H,hf,hHK,hH8,ht,hHltK,hprefix⟩ :=
    one_nongrowing_history_earlier_fourteen (t-1) K r z e hK hz hnext
  have htime : (t-1)-6 = t-7 := by omega
  have hf' : Canonical (orbit 196 (t-7)) f H := by simpa only [htime] using hf
  exact ⟨f,H,hf',by omega,hH8,by omega,by omega,hprefix⟩

def EarlierFourteen (t L : Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-9)) e K ∧ K+2 = L ∧ 8 ≤ K ∧
    t-9 < t ∧ K < L ∧ wordPrefix (columnSum e K) 4 = [2,14,11,17]

def OneGrowingResidual (t L r : Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-2)) e K ∧ K+1 = L ∧ 4 ≤ K ∧
    SixNineNineGrowingCases (columnSum e K) K r 1

/-- The c=1 ancestry gives a decreasing return or its genuine growing row. -/
theorem twelve_eighteen_one_earlier_or_growing
    (t L r : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (history : TwelveEighteenOnePrehistory t L r d) :
    EarlierFourteen t L ∨ OneGrowingResidual t L r := by
  obtain ⟨e,K,_he,hKL,_hw,_hcols,_hports,f,H,hf,_hw2,_hcols2,hmodes⟩ := history
  rcases hmodes with hng | hg
  · obtain ⟨hHK,_hfports,hthird⟩ := hng
    obtain ⟨g,J,hg,hJH,hJ8,ht,_hJltH,hprefix⟩ :=
      three_four_nine_one_earlier_fourteen ((t-1)-1) H r f hthird
    have htime : ((t-1)-1)-7 = t-9 := by omega
    have hg' : Canonical (orbit 196 (t-9)) g J := by simpa only [htime] using hg
    exact Or.inl ⟨g,J,hg',by omega,hJ8,by omega,by omega,hprefix⟩
  · have htime : (t-1)-1 = t-2 := by omega
    have hf' : Canonical (orbit 196 (t-2)) f H := by simpa only [htime] using hf
    exact Or.inr ⟨f,H,hf',by omega,by omega,hg.2⟩

/-- Uniform c=0/c=1 reduction with the growing alternative retained. -/
theorem actual_twelve_eighteen_earlier_or_one_growing
    (t L r c : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hr : r < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,18,2+2*r+9*c]) :
    EarlierFourteen t L ∨ (c = 1 ∧ OneGrowingResidual t L r) := by
  have hc01 : c = 0 ∨ c = 1 := by omega
  rcases hc01 with rfl | rfl
  · have hp0 : wordPrefix (columnSum d L) 4 = [12,18,18,2+2*r] := by
      simpa only [Nat.mul_zero,Nat.add_zero] using hp
    exact Or.inl (actual_twelve_eighteen_zero_earlier_fourteen t L r d hL hr hd hp0)
  · have heq : 2+2*r+9*1 = 11+2*r := by omega
    have hp1 : wordPrefix (columnSum d L) 4 = [12,18,18,11+2*r] := by
      simpa only [heq] using hp
    have hpre := actual_twelve_eighteen_one_prehistory t L r d hL hr hd hp1
    rcases twelve_eighteen_one_earlier_or_growing t L r d hL hpre with hreturn | hgrowing
    · exact Or.inl hreturn
    · exact Or.inr ⟨rfl,hgrowing⟩

#print axioms one_nongrowing_history_earlier_fourteen
#print axioms three_four_nine_one_earlier_fourteen
#print axioms twelve_eighteen_one_earlier_or_growing
#print axioms actual_twelve_eighteen_earlier_or_one_growing

end Actual196FourteenSourceEighteenNongrowingReturn
