import P196.Actual196C2BOneFixedReturnOuterCoupling
import P196.Actual196C2BOneFixedLowerSevenObstruction
import P196.GrowingOneReverseNineTailObstruction

/-!
The SAME fixed lower-return history retains H sixth9 and14.
For sixth14, its genuine growing predecessor fixes the source fifth4,
sixth9 and both reverse-sixth carry states. The complete-word dual forces
the H reverse-sixth to0. If the SAME U reverse-sixth were1, the seventh
column of H would lie in4..8, contradicting the new finite certificate.
This removes the two old inner reverse-sixth1 cases and forces originalj0
on the selected inner b0 arm. All original witnesses and other modes remain.
The two private frame utilities below are exact copies from
cc16c9686a7d6448e13e72bfa62dfb94311aa619, with zero separate credit.
Native and external841e custody remain Root-owned and pending.
-/
namespace Actual196C2BOneFixedReturnBitZero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneFifthCoupling Actual196C2BOneGrowingEarlier
open Actual196C2BOneSixthCoupling Actual196C2BOneNongrowingLowFourth
open Actual196C2BOneNongrowingFixedReturn Actual196C2BOneFixedReturnLowerMode
open Actual196C2BOneFixedReturnOuterCoupling
open Actual196C2BOneFixedLowerSevenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem growing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) (hpos : 0 < i)
    (hg : DecimalDigits.carry q K = 1) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q (i-1)) (DecimalDigits.carry q (K-i)) := by
  have he := folded_emission_overflow q K i hi hg
  have hd := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega,show K-1-(i-1)=K-i by omega] at hd
  rw [hd] at he
  exact he

/- Exact private utility from P196.Actual196C2BOneNongrowingFixedReturn, source 3e19d4c4500f78277cd04f4281269afdbcd064f0; zero separate helper credit. -/

private theorem reverse_frame (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

/- Exact private utility from P196.Actual196TwoFourteenOuterOneZeroFiveFamilyFixedSAncestry, source a24da0a41fadc48144365219293339eb771ce687; zero separate helper credit. -/

private theorem fourteen_source_scalar
    (a s r z : Nat)
    (ha : a≤18) (hs : s<2) (hr : r<2) (hz : z<2)
    (hreverse : SevenColumn.carry a z=r)
    (hemit : 14=SevenColumn.lowDigit a s+
      SevenColumn.lowDigit (4+9*s) r) :
    s=0 ∧ a=9 ∧ r=1 ∧ z=1 := by
  have hsCases : s=0 ∨ s=1 := by omega
  have hrCases : r=0 ∨ r=1 := by omega
  rcases hsCases with rfl | rfl <;>
    rcases hrCases with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,
      Nat.mul_one,Nat.add_zero,Nat.zero_add,Nat.reduceAdd,
      Nat.reduceMod] at * <;> omega

private theorem fixed_lower_fourteen_reverse_zero
    (t L : Nat) (d : Nat → Nat)
    (hd : Canonical (orbit 196 t) d L)
    (old : FixedLowerGrowingIncoming t L d)
    (hfourteen : columnSum d L 5=14) :
    DecimalDigits.carry (columnSum d L) (L-6)=0 := by
  obtain ⟨e,K,p,r,s,he,hK,hKL,_hw,hmap,hg,_hp,_hr,hs,hpre,
    _hl1,_hl2,_hl3,_hl4,hl5,_hr1,_hr2,_hr3,_hr4,_hbound⟩ := old
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  have ht : Admissible L (columnSum d L) := canonical_admissible _ _ _ hd
  have hq4 : q 4=4+9*s := congrArg (fun v : List Nat => v.getD 4 0) hpre
  have h5bit := DecimalDigits.carry_bounded q K hq.2.2.1 (K-5) (by omega)
  have h6bit := DecimalDigits.carry_bounded q K hq.2.2.1 (K-6) (by omega)
  have hq5bound := hq.2.2.1 5 (by omega)
  have hrev := reverse_frame q K 5 hq (by omega)
  change SevenColumn.carry (q 5) (DecimalDigits.carry q (K-6))=
    DecimalDigits.carry q (K-5) at hrev
  have hemit := growing_emission q K 5 hq (by omega) (by decide) hg
  rw [hmap 5 (by omega),hfourteen,hl5,hq4] at hemit
  obtain ⟨hs0,hq5,_hr5,hr6⟩ := fourteen_source_scalar
    (q 5) s (DecimalDigits.carry q (K-5)) (DecimalDigits.carry q (K-6))
    hq5bound hs (by omega) (by omega) hrev hemit
  have hl6 : DecimalDigits.carry q 6=0 := by
    change SevenColumn.carry (q 5) (DecimalDigits.carry q 5)=0
    rw [hq5,hl5,hs0]
    rfl
  have htarget := DecimalDigits.carry_bounded (columnSum d L) L ht.2.2.1
    (L-6) (by omega)
  by_cases hz : DecimalDigits.carry (columnSum d L) (L-6)=0
  · exact hz
  · have hone : DecimalDigits.carry (columnSum d L) (L-6)=1 := by omega
    exact False.elim
      (GrowingOneReverseNineTail.growing_one_reverse_nine_tail_impossible
        q (columnSum d L) K L 6 hq ht hKL hmap hg
        (by decide) (by omega) (by simpa only [Nat.reduceSub] using hq5)
        hl6 hr6 hone)

private theorem fourteen_seventh_scalar
    (x v a b : Nat) (ha : a<2) (hb : b<2)
    (hx : SevenColumn.carry x a=0)
    (hv : SevenColumn.carry v b=1)
    (hemit : v=SevenColumn.lowDigit x 1+4) :
    4≤x ∧ x≤8 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

private theorem fixed_lower_fourteen_upper_reverse_impossible
    (t K L : Nat) (d : Nat → Nat) (U : Nat → Nat)
    (hK : 9≤K)
    (hd : Canonical (orbit 196 t) d K)
    (hU : Admissible L U)
    (hcolumns : ∀ i, i<L → nextColumns (columnSum d K) K i=U i)
    (hg : DecimalDigits.carry (columnSum d K) K=1)
    (hp : wordPrefix (columnSum d K) 5=[10,4,7,7,9])
    (hl5 : DecimalDigits.carry (columnSum d K) 5=0)
    (hIncoming : FixedLowerGrowingIncoming t K d)
    (hfourteen : columnSum d K 5=14)
    (hUreverse : DecimalDigits.carry U (L-6)=1)
    (hwidth : K+1=L) : False := by
  let H := columnSum d K
  have hH : Admissible K H := canonical_admissible _ _ _ hd
  have hHreverse : DecimalDigits.carry H (K-6)=0 :=
    fixed_lower_fourteen_reverse_zero t K d hd hIncoming hfourteen
  have hl6 : DecimalDigits.carry H 6=1 := by
    change SevenColumn.carry (H 5) (DecimalDigits.carry H 5)=1
    rw [hfourteen,hl5]
    rfl
  have ha := DecimalDigits.carry_bounded H K hH.2.2.1 (K-7) (by omega)
  have hb := DecimalDigits.carry_bounded U L hU.2.2.1 (L-7) (by omega)
  have hx := reverse_frame H K 6 hH (by omega)
  change SevenColumn.carry (H 6) (DecimalDigits.carry H (K-7))=
    DecimalDigits.carry H (K-6) at hx
  rw [hHreverse] at hx
  have hv := reverse_frame U L 6 hU (by omega)
  change SevenColumn.carry (U 6) (DecimalDigits.carry U (L-7))=
    DecimalDigits.carry U (L-6) at hv
  rw [hUreverse] at hv
  have hemit := growing_emission H K 6 hH (by omega) (by decide) hg
  rw [hcolumns 6 (by omega),hl6,hfourteen,hHreverse] at hemit
  have hemit' : U 6=SevenColumn.lowDigit (H 6) 1+4 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceMod] using hemit
  have hcut := fourteen_seventh_scalar (H 6) (U 6)
    (DecimalDigits.carry H (K-7)) (DecimalDigits.carry U (L-7))
    (by omega) (by omega) hx hv hemit'
  have hprefix : wordPrefix H 7=[10,4,7,7,9,14,H 6] := by
    have hh := congrArg (fun p : List Nat => p++[H 5,H 6]) hp
    change wordPrefix H 7=[10,4,7,7,9,H 5,H 6] at hh
    rw [hfourteen] at hh
    exact hh
  exact actual_ten_four_seven_seven_nine_fourteen_seventh_impossible
    t K (H 6) d (by omega) hcut.1 hcut.2 hd hprefix

private theorem fixed_lower_bit_zero_scalar
    (w h y a z b p k n f j : Nat)
    (hcases : FixedLowerSixthCases w h y a z b p k n f)
    (hcut : OuterReturnSixthCases j n f)
    (hnot : w=14 → a=1 → False) :
    j=0 ∧ (f=1 ∨ f=2) := by
  obtain ⟨_hh,_ha,_hb,hk,_hn0,hcase⟩ := hcases
  have hf : f=1 ∨ f=2 := by
    rcases hcase with h1 | h2 | h3 | h4
    · omega
    · omega
    · exact False.elim (hnot (by omega) (by omega))
    · exact False.elim (hnot (by omega) (by omega))
  have hj : j=0 := by
    rcases hcut.2.2.2 with ⟨hj0,_hf3⟩ | ⟨_hj1,hf4⟩
    · exact hj0
    · omega
  exact ⟨hj,hf⟩

def FixedLowBitZeroGrowingSource
    (t L j n : Nat) (d p q u : Nat → Nat) : Prop :=
  ∃ e K a b, Canonical (orbit 196 (t-1-1-1-1)) e K ∧
    9≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum u L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    a<2 ∧ b<2 ∧ a=0 ∧
    wordPrefix (columnSum e K) 5=[10,4+9*a,7+9*b,7,9] ∧
    DecimalDigits.carry (columnSum e K) 1=1 ∧
    DecimalDigits.carry (columnSum e K) 2=a ∧
    DecimalDigits.carry (columnSum e K) 3=b ∧
    DecimalDigits.carry (columnSum e K) 4=0 ∧
    DecimalDigits.carry (columnSum e K) 5=0 ∧
    DecimalDigits.carry (columnSum e K) (K-1)=a ∧
    DecimalDigits.carry (columnSum e K) (K-2)=b ∧
    DecimalDigits.carry (columnSum e K) (K-3)=0 ∧
    DecimalDigits.carry (columnSum e K) (K-4)=1 ∧
    DecimalDigits.carry (columnSum e K) (K-5)=1 ∧
    (b=0 →
      FixedLowerGrowingIncoming (t-1-1-1-1) K e ∧
      FixedLowerSixthCases
        (columnSum e K 5) (DecimalDigits.carry (columnSum e K) (K-6))
        (columnSum u L 5) (DecimalDigits.carry (columnSum u L) (L-6))
        (columnSum q L 5) (DecimalDigits.carry (columnSum q L) (L-6))
        (columnSum p L 5) (DecimalDigits.carry (columnSum p L) (L-6))
        n (columnSum d L 5) ∧
      OuterReturnSixthCases j n (columnSum d L 5) ∧
      (columnSum e K 5=9 → j=0) ∧
      (j=1 → columnSum e K 5=14 ∧
        DecimalDigits.carry (columnSum u L) (L-6)=1) ∧
      j=0 ∧ (columnSum d L 5=1 ∨ columnSum d L 5=2))

def FixedLowReturnBitZeroHistory (t L j n : Nat) (d : Nat → Nat) : Prop :=
  FixedLowReturnOuterHistory t L j n d ∧
  Canonical (orbit 196 t) d L ∧ 6≤L ∧ n<2 ∧
  wordPrefix (columnSum d L) 5=[10,4,16,3,4+n] ∧
  4≤t ∧ ∃ p q u,
    SameNongrowingFourStep t L d p L [10,4,16,3] [5,2,8,1] ∧
    SameNongrowingFourStep (t-1) L p q L [5,2,8,1] [2,11,3,10] ∧
    SameNongrowingFourStep (t-1-1) L q u L [2,11,3,10] [1,5,11,14] ∧
    columnSum p L 4=12 ∧
    DecimalDigits.carry (columnSum p L) (L-4)=1 ∧
    DecimalDigits.carry (columnSum p L) (L-5)=n ∧
    columnSum q L 4=15 ∧
    DecimalDigits.carry (columnSum q L) (L-4)=1 ∧
    DecimalDigits.carry (columnSum q L) (L-5)=1 ∧
    columnSum u L 4=17 ∧
    DecimalDigits.carry (columnSum u L) (L-4)=1 ∧
    DecimalDigits.carry (columnSum u L) (L-5)=0 ∧
    FixedLowBitZeroGrowingSource t L j n d p q u

def BOneNongrowingUpperFixedReturnBitZero
    (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneNongrowingUpperFixedReturnOuter t L j c n d ∧
  ∃ e K a b r s z,
    Canonical (orbit 196 (t-1)) e K ∧
    6≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    a<2 ∧ b<2 ∧ r<2 ∧ s<2 ∧ z<2 ∧
    wordPrefix (columnSum e K) 5=
      [10,4+9*a,7+9*b,3+c+9*r,4+c+n+c*j*n+9*s] ∧
    DecimalDigits.carry (columnSum e K) 1=1 ∧
    DecimalDigits.carry (columnSum e K) 2=a ∧
    DecimalDigits.carry (columnSum e K) 3=b ∧
    DecimalDigits.carry (columnSum e K) 4=r ∧
    DecimalDigits.carry (columnSum e K) 5=s ∧
    DecimalDigits.carry (columnSum e K) (K-1)=a ∧
    DecimalDigits.carry (columnSum e K) (K-2)=b ∧
    DecimalDigits.carry (columnSum e K) (K-3)=r ∧
    DecimalDigits.carry (columnSum e K) (K-4)=s ∧
    DecimalDigits.carry (columnSum e K) (K-5)=z ∧
    SevenColumn.carry (columnSum e K 4) z=s ∧ a=0 ∧ b+r≤1 ∧ (b=1 → c=0 ∧ s=0) ∧
    (b=1 → FixedLowReturnHistory (t-1) K n e) ∧
    (b=1 → FixedLowReturnLowerHistory (t-1) K n e) ∧
    (b=1 → FixedLowReturnOuterHistory (t-1) K j n e) ∧
    (b=1 → FixedLowReturnBitZeroHistory (t-1) K j n e)

def BOneNongrowingFixedReturnBitZeroEarlierHistory
    (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneNongrowingFixedReturnOuterEarlierHistory t L j c n d ∧
  Canonical (orbit 196 t) d L ∧ 7≤L ∧ j<2 ∧ c<2 ∧ n<2 ∧
  wordPrefix (columnSum d L) 4=[5,2,7,3+5*c] ∧
  BOneNongrowingFifthFrame j c n L (columnSum d L) ∧
  3≤t ∧ ∃ e f,
    SameNongrowingFourStep t L d e L
      [5,2,7,3+5*c] [2,11,3,1+3*c] ∧
    SameNongrowingFourStep (t-1) L e f L
      [2,11,3,1+3*c] [1,5,11,10+c] ∧
    columnSum e L 4+15*c=15+2*n+j*n ∧
    DecimalDigits.carry (columnSum e L) 5+c=1 ∧
    DecimalDigits.carry (columnSum e L) (L-5)+j*n=1 ∧
    columnSum f L 4=7+2*c+n+c*j*n ∧
    DecimalDigits.carry (columnSum f L) 5=c ∧
    DecimalDigits.carry (columnSum f L) (L-5)+2*c*j*n=c+j*n ∧
    BOneNongrowingUpperFixedReturn (t-2) L j c n f ∧
    BOneNongrowingUpperFixedReturnLower (t-2) L j c n f ∧
    BOneNongrowingUpperFixedReturnOuter (t-2) L j c n f ∧
    BOneNongrowingUpperFixedReturnBitZero (t-2) L j c n f

def BOneFixedReturnBitZeroHistory (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneFixedReturnOuterHistory t L j c n d ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 4=[5,2,7,3+5*c] ∧
      BOneNongrowingFifthFrame j c n K (columnSum e K) ∧
      BOneNongrowingFixedReturnEarlierHistory (t-1) K j c n e ∧
      BOneNongrowingFixedReturnLowerEarlierHistory (t-1) K j c n e ∧
      BOneNongrowingFixedReturnOuterEarlierHistory (t-1) K j c n e ∧
      BOneNongrowingFixedReturnBitZeroEarlierHistory (t-1) K j c n e) ∨
     (c=1 ∧ DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[9,14,18,16] ∧
      BOneGrowingEarlierFrame (t-1) K j n e))

private theorem refine_fixed_low_return_bit_zero_history
    (t L j n : Nat) (d : Nat → Nat)
    (old : FixedLowReturnOuterHistory t L j n d) :
    FixedLowReturnBitZeroHistory t L j n d := by
  have hSaved := old
  obtain ⟨_hprevious,hd,hL,hn,hprefix,ht,p,q,u,hP,hT,hU,hP4,hPr4,hPr5,
    hT4,hTr4,hTr5,hU4,hUr4,hUr5,hGrowing⟩ := old
  obtain ⟨e,K,a,b,he,hK,hKL,hw,hmap,hg,ha,hb,ha0,hpre,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,hcoupled⟩ := hGrowing
  refine ⟨hSaved,hd,hL,hn,hprefix,ht,p,q,u,hP,hT,hU,hP4,hPr4,hPr5,
    hT4,hTr4,hTr5,hU4,hUr4,hUr5,
    e,K,a,b,he,hK,hKL,hw,hmap,hg,ha,hb,ha0,hpre,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,?_⟩
  intro hb0
  obtain ⟨hIncoming,hCases,hCut,hzero,hone⟩ := hcoupled hb0
  have hPreH : wordPrefix (columnSum e K) 5=[10,4,7,7,9] := by
    simpa only [ha0,hb0,Nat.mul_zero,Nat.add_zero] using hpre
  have hnot : columnSum e K 5=14 →
      DecimalDigits.carry (columnSum u L) (L-6)=1 → False := by
    intro hw14 hUr6
    exact fixed_lower_fourteen_upper_reverse_impossible
      (t-1-1-1-1) K L e (columnSum u L) hK he
      (canonical_admissible _ _ _ hU.1) hmap hg hPreH hl5
      hIncoming hw14 hUr6 hKL
  have hnew := fixed_lower_bit_zero_scalar
    (columnSum e K 5) (DecimalDigits.carry (columnSum e K) (K-6))
    (columnSum u L 5) (DecimalDigits.carry (columnSum u L) (L-6))
    (columnSum q L 5) (DecimalDigits.carry (columnSum q L) (L-6))
    (columnSum p L 5) (DecimalDigits.carry (columnSum p L) (L-6))
    n (columnSum d L 5) j hCases hCut hnot
  exact ⟨hIncoming,hCases,hCut,hzero,hone,hnew.1,hnew.2⟩

theorem fixed_low_return_bit_zero_preserves_history
    (t L j n : Nat) (d : Nat → Nat)
    (history : FixedLowReturnBitZeroHistory t L j n d) :
    FixedLowReturnOuterHistory t L j n d :=
  history.1

private theorem refine_nongrowing_upper_fixed_return_bit_zero
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneNongrowingUpperFixedReturnOuter t L j c n d) :
    BOneNongrowingUpperFixedReturnBitZero t L j c n d := by
  have hSaved := old
  obtain ⟨_hprevious,e,K,a,b,r,s,z,he,hK,hKL,hw,hcols,hg,
    ha,hb,hr,hs,hz,hpre,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,
    htail,ha0,hbr,hbit,hReturn,hLower,hOuter⟩ := old
  refine ⟨hSaved,e,K,a,b,r,s,z,he,hK,hKL,hw,hcols,hg,
    ha,hb,hr,hs,hz,hpre,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,
    htail,ha0,hbr,hbit,hReturn,hLower,hOuter,?_⟩
  intro hb1
  exact refine_fixed_low_return_bit_zero_history (t-1) K j n e (hOuter hb1)

private theorem refine_nongrowing_fixed_return_bit_zero_earlier
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneNongrowingFixedReturnOuterEarlierHistory t L j c n d) :
    BOneNongrowingFixedReturnBitZeroEarlierHistory t L j c n d := by
  have hSaved := old
  obtain ⟨_hprevious,hd,hL,hj,hc,hn,hprefix,hFrame,ht,e,f,hE,hA,
    hE4,hEl,hEr,hA4,hAl,hAr,hUpperOld,hUpperLower,hUpperOuter⟩ := old
  exact ⟨hSaved,hd,hL,hj,hc,hn,hprefix,hFrame,ht,e,f,hE,hA,
    hE4,hEl,hEr,hA4,hAl,hAr,hUpperOld,hUpperLower,hUpperOuter,
    refine_nongrowing_upper_fixed_return_bit_zero (t-2) L j c n f hUpperOuter⟩

theorem refine_bone_fixed_return_bit_zero_history
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneFixedReturnOuterHistory t L j c n d) :
    BOneFixedReturnBitZeroHistory t L j c n d := by
  have hSaved := old
  obtain ⟨_hprevious,e,K,he,hK,ht,hw,hcols,hmodes⟩ := old
  refine ⟨hSaved,e,K,he,hK,ht,hw,hcols,?_⟩
  rcases hmodes with ⟨hng,hKL,hp,hframe,hearlier,hlower,houter⟩ | hg
  · exact Or.inl ⟨hng,hKL,hp,hframe,hearlier,hlower,houter,
      refine_nongrowing_fixed_return_bit_zero_earlier (t-1) K j c n e houter⟩
  · exact Or.inr hg

theorem bone_fixed_return_bit_zero_preserves_history
    (t L j c n : Nat) (d : Nat → Nat)
    (history : BOneFixedReturnBitZeroHistory t L j c n d) :
    BOneFixedReturnOuterHistory t L j c n d :=
  history.1

#print axioms fixed_low_return_bit_zero_preserves_history
#print axioms refine_bone_fixed_return_bit_zero_history
#print axioms bone_fixed_return_bit_zero_preserves_history

end Actual196C2BOneFixedReturnBitZero
