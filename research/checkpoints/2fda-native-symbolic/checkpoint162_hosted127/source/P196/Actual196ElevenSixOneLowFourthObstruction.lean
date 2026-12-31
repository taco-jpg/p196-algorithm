import Lean
import P196.Actual196OneNineEightSmallFifthObstructions
import P196.Actual196ElevenSixOneThreeObstruction

/-!
The first retained C branch: actual [2,8,7,2,3,11].
The guarded six-column source family is eliminated through SAME
nongrowing predecessors. Two reverse-fifth zero guards are derived
from the actual outgoing maps, not from arbitrary list witnesses.
The fixed three-column preludes below are direct symbolic NoOverflow
decompositions; no prefix inverse table or external enumeration is used.
The two earlier growing-head obstructions are imported by exact private
references, with no copied helper proof.
-/
namespace Actual196ElevenSixOneLowFourthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196OneNineEightSmallFifthObstructions

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "firstCPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196ElevenSixOneThreeObstruction
    (`Actual196ElevenSixOneThreeObstruction ++ n.getId)))

private theorem segment_eq_of_map
    (p q : Nat → Nat) (j n : Nat)
    (h : ∀ i, i<j+n → p i=q i) :
    segment p j n=segment q j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    change p j :: segment p (j+1) n=q j :: segment q (j+1) n
    rw [h j (by omega)]
    have tail := ih (j+1) (by
      intro i hi
      exact h i (by omega))
    rw [tail]

private theorem prefix_eq_of_map
    (p q : Nat → Nat) (L n : Nat)
    (hn : n≤L) (h : ∀ i, i<L → p i=q i) :
    wordPrefix p n=wordPrefix q n := by
  exact segment_eq_of_map p q 0 n (by
    intro i hi
    exact h i (by omega))

private theorem actual_nongrowing_source
    (t L : Nat) (x : Nat → Nat)
    (hL : 7≤L) (hx : Canonical (orbit 196 t) x L)
    (hhead : 10<columnSum x L 0 ∨
      wordPrefix (columnSum x L) 2=[5,17] ∨
      wordPrefix (columnSum x L) 2=[2,18]) :
    ∃ e, Canonical (orbit 196 (t-1)) e L ∧ t-1<t ∧
      nextWidth (columnSum e L) L=L ∧
      (∀ i, i<L → nextColumns (columnSum e L) L i=columnSum x L i) ∧
      DecimalDigits.carry (columnSum e L) L=0 := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L x (by omega) hx
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L x ht hx
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hwidth
  have hmax : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 6≤K := by omega
  have hzero : DecimalDigits.carry q K=0 := by
    rcases hhead with hlarge | hfive | htwo
    · exact Actual196FourteenSourceEighteenZeroReturn.forward_head_gt_ten_nongrowing
        q K ha (by rw [hcols 0 (by omega)]; exact hlarge)
    · by_cases hz : DecimalDigits.carry q K=0
      · exact hz
      · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
        have hg : DecimalDigits.carry q K=1 := by omega
        have hi : wordPrefix (nextColumns q K) 2=[5,17] :=
          (prefix_eq_of_map (nextColumns q K) (columnSum x L) L 2 (by omega) hcols).trans hfive
        have frame := growing_prefix_frame 5 [17] q K ha
          (by change 2≤K; omega) hg hi
        exact False.elim ((firstCPrior% five_seventeen_g_false) [] _ frame.2)
    · by_cases hz : DecimalDigits.carry q K=0
      · exact hz
      · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
        have hg : DecimalDigits.carry q K=1 := by omega
        have hi : wordPrefix (nextColumns q K) 2=[2,18] :=
          (prefix_eq_of_map (nextColumns q K) (columnSum x L) L 2 (by omega) hcols).trans htwo
        have frame := growing_prefix_frame 2 [18] q K ha
          (by change 2≤K; omega) hg hi
        exact False.elim ((firstCPrior% two_eighteen_g_false) [] _ frame.2)
  have hKL : K=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
    rw [if_pos hzero] at hwidth
    exact hwidth
  subst K
  exact ⟨e,he,by omega,hwidth,hcols,hzero⟩

private theorem actual_nongrowing_prefix
    (t L n : Nat) (x : Nat → Nat) (p : List Nat)
    (hL : 7≤L) (hn : n≤L)
    (hx : Canonical (orbit 196 t) x L)
    (hp : wordPrefix (columnSum x L) n=p)
    (hhead : 10<columnSum x L 0 ∨
      wordPrefix (columnSum x L) 2=[5,17] ∨
      wordPrefix (columnSum x L) 2=[2,18]) :
    ∃ e, Canonical (orbit 196 (t-1)) e L ∧ t-1<t ∧
      nextWidth (columnSum e L) L=L ∧
      (∀ i, i<L → nextColumns (columnSum e L) L i=columnSum x L i) ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      NoOverflow p (wordPrefix (columnSum e L) n) 0 0 := by
  obtain ⟨e,he,ht,hw,hcols,hg⟩ := actual_nongrowing_source t L x hL hx hhead
  have hi : wordPrefix (nextColumns (columnSum e L) L) n=p :=
    (prefix_eq_of_map _ _ L n hn hcols).trans hp
  have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    (columnSum e L) L n p (canonical_admissible _ _ _ he) hn hg hi
  exact ⟨e,he,ht,hw,hcols,hg,rel⟩

private theorem ng_eleven_six_one (p s : List Nat)
    (h : NoOverflow (11::6::1::p) s 0 0) :
    ∃ u, s=[5,13,0]++u ∧ NoOverflow p u 0 0 := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hpair0 : a0=5 ∧ z0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨heq0,hrev0⟩
  rw [heq0,hrev0] at tail0
  change NoOverflow (6::1::p) s1 0 1 at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hpair1 : a1=13 ∧ z1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨heq1,hrev1⟩
  rw [heq1,hrev1] at tail1
  change NoOverflow (1::p) s2 1 0 at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hpair2 : a2=0 ∧ z2=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨heq2,hrev2⟩
  rw [heq2,hrev2] at tail2
  change NoOverflow p s3 0 0 at tail2
  refine ⟨s3,?_,tail2⟩
  rw [hs0,hs1,hs2,heq0,heq1,heq2]
  rfl

private theorem ng_eleven_six_ten (p s : List Nat)
    (h : NoOverflow (11::6::10::p) s 0 0) :
    ∃ u, s=[5,13,4]++u ∧ NoOverflow p u 0 1 := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hpair0 : a0=5 ∧ z0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨heq0,hrev0⟩
  rw [heq0,hrev0] at tail0
  change NoOverflow (6::10::p) s1 0 1 at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hpair1 : a1=13 ∧ z1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨heq1,hrev1⟩
  rw [heq1,hrev1] at tail1
  change NoOverflow (10::p) s2 1 0 at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hpair2 : a2=4 ∧ z2=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨heq2,hrev2⟩
  rw [heq2,hrev2] at tail2
  change NoOverflow p s3 0 1 at tail2
  refine ⟨s3,?_,tail2⟩
  rw [hs0,hs1,hs2,heq0,heq1,heq2]
  rfl

private theorem ng_eleven_fifteen_one (p s : List Nat)
    (h : NoOverflow (11::15::1::p) s 0 0) :
    ∃ u, s=[5,17,10]++u ∧ NoOverflow p u 1 0 := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hpair0 : a0=5 ∧ z0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨heq0,hrev0⟩
  rw [heq0,hrev0] at tail0
  change NoOverflow (15::1::p) s1 0 1 at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hpair1 : a1=17 ∧ z1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨heq1,hrev1⟩
  rw [heq1,hrev1] at tail1
  change NoOverflow (1::p) s2 1 1 at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hpair2 : a2=10 ∧ z2=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨heq2,hrev2⟩
  rw [heq2,hrev2] at tail2
  change NoOverflow p s3 1 0 at tail2
  refine ⟨s3,?_,tail2⟩
  rw [hs0,hs1,hs2,heq0,heq1,heq2]
  rfl

private theorem ng_eleven_fifteen_ten (p s : List Nat)
    (h : NoOverflow (11::15::10::p) s 0 0) :
    ∃ u, s=[5,17,14]++u ∧ NoOverflow p u 1 1 := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hpair0 : a0=5 ∧ z0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨heq0,hrev0⟩
  rw [heq0,hrev0] at tail0
  change NoOverflow (15::10::p) s1 0 1 at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hpair1 : a1=17 ∧ z1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨heq1,hrev1⟩
  rw [heq1,hrev1] at tail1
  change NoOverflow (10::p) s2 1 1 at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hpair2 : a2=14 ∧ z2=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨heq2,hrev2⟩
  rw [heq2,hrev2] at tail2
  change NoOverflow p s3 1 1 at tail2
  refine ⟨s3,?_,tail2⟩
  rw [hs0,hs1,hs2,heq0,heq1,heq2]
  rfl

private theorem ng_five_seventeen_fourteen (p s : List Nat)
    (h : NoOverflow (5::17::14::p) s 0 0) :
    ∃ u, s=[2,18,16]++u ∧ NoOverflow p u 1 1 := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hpair0 : a0=2 ∧ z0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨heq0,hrev0⟩
  rw [heq0,hrev0] at tail0
  change NoOverflow (17::14::p) s1 0 1 at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hpair1 : a1=18 ∧ z1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨heq1,hrev1⟩
  rw [heq1,hrev1] at tail1
  change NoOverflow (14::p) s2 1 1 at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hpair2 : a2=16 ∧ z2=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨heq2,hrev2⟩
  rw [heq2,hrev2] at tail2
  change NoOverflow p s3 1 1 at tail2
  refine ⟨s3,?_,tail2⟩
  rw [hs0,hs1,hs2,heq0,heq1,heq2]
  rfl

private theorem ng_two_eighteen_sixteen (p s : List Nat)
    (h : NoOverflow (2::18::16::p) s 0 0) :
    ∃ u, s=[1,9,8]++u ∧ NoOverflow p u 0 0 := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hpair0 : a0=1 ∧ z0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨heq0,hrev0⟩
  rw [heq0,hrev0] at tail0
  change NoOverflow (18::16::p) s1 0 0 at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hpair1 : a1=9 ∧ z1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨heq1,hrev1⟩
  rw [heq1,hrev1] at tail1
  change NoOverflow (16::p) s2 0 0 at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hpair2 : a2=8 ∧ z2=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨heq2,hrev2⟩
  rw [heq2,hrev2] at tail2
  change NoOverflow p s3 0 0 at tail2
  refine ⟨s3,?_,tail2⟩
  rw [hs0,hs1,hs2,heq0,heq1,heq2]
  rfl

private theorem ng_five_seventeen_ten (p s : List Nat)
    (h : NoOverflow (5::17::10::p) s 0 0) :
    ∃ u, s=[2,18,14]++u ∧ NoOverflow p u 1 1 := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hpair0 : a0=2 ∧ z0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨heq0,hrev0⟩
  rw [heq0,hrev0] at tail0
  change NoOverflow (17::10::p) s1 0 1 at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hpair1 : a1=18 ∧ z1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨heq1,hrev1⟩
  rw [heq1,hrev1] at tail1
  change NoOverflow (10::p) s2 1 1 at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hpair2 : a2=14 ∧ z2=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨heq2,hrev2⟩
  rw [heq2,hrev2] at tail2
  change NoOverflow p s3 1 1 at tail2
  refine ⟨s3,?_,tail2⟩
  rw [hs0,hs1,hs2,heq0,heq1,heq2]
  rfl

private theorem ng_two_eighteen_fourteen (p s : List Nat)
    (h : NoOverflow (2::18::14::p) s 0 0) :
    ∃ u, s=[1,9,7]++u ∧ NoOverflow p u 0 0 := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hpair0 : a0=1 ∧ z0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨heq0,hrev0⟩
  rw [heq0,hrev0] at tail0
  change NoOverflow (18::14::p) s1 0 0 at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hpair1 : a1=9 ∧ z1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨heq1,hrev1⟩
  rw [heq1,hrev1] at tail1
  change NoOverflow (14::p) s2 0 0 at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hpair2 : a2=7 ∧ z2=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨heq2,hrev2⟩
  rw [heq2,hrev2] at tail2
  change NoOverflow p s3 0 0 at tail2
  refine ⟨s3,?_,tail2⟩
  rw [hs0,hs1,hs2,heq0,heq1,heq2]
  rfl

private theorem one_nine_seven_small_g_false
    (F : Nat) (hF : F≤5) (s : List Nat)
    (h : OverflowTail [9,7,F] s 10 1 1) : False := by
  obtain ⟨a,p,s1,_hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  obtain ⟨b,q,s2,_hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  obtain ⟨c,r,_s3,_hs2,_hc,hr,hy2,hv2,_tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  obtain ⟨haa,hca⟩ := growing_source_balance
    1 8 1 a p q (by decide) (by decide) (by decide)
    ha hp hq hy0 hv0 hy1
  rw [hca,haa] at hv1
  have hp1 : p=1 := by
    by_cases hp0 : p=0
    · rw [hp0] at hv1
      simp only [SevenColumn.lowDigit,Nat.mul_zero,Nat.add_zero] at hv1
      have hsmall : 8+q<10 := by omega
      rw [Nat.mod_eq_of_lt hsmall] at hv1
      omega
    · omega
  have hb9q0 : b=9 ∧ q=0 := by
    rw [hp1] at hv1
    simp only [SevenColumn.lowDigit,Nat.reduceMul,Nat.reduceAdd] at hv1
    have hmod : (17+q)%10=7+q := by omega
    rw [hmod] at hv1
    omega
  rcases hb9q0 with ⟨hb9,hq0⟩
  rw [hb9,hq0] at hy2
  have hr0 : r=0 := by
    simp only [SevenColumn.carry] at hy2
    omega
  rw [hca,hp1,hb9,hr0] at hv2
  change F=lowDigit c 1+9 at hv2
  omega

private theorem actual_one_nine_seven_small_impossible
    (t L F : Nat) (x : Nat → Nat)
    (hL : 5≤L) (hF : F≤5) (hx : Canonical (orbit 196 t) x L)
    (hp : wordPrefix (columnSum x L) 4=[1,9,7,F]) : False := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L x (by omega) hx
  have hhead : columnSum x L 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  obtain ⟨e,K,he,hwidth,hcols,hg⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t L x ht (by omega) hx hhead
  have hKL : K+1=L := by
    change (if DecimalDigits.carry (columnSum e K) K=0 then K else K+1)=L at hwidth
    rw [if_neg (by omega)] at hwidth
    exact hwidth
  have hip : wordPrefix (nextColumns (columnSum e K) K) 4=[1,9,7,F] :=
    (prefix_eq_of_map _ _ L 4 (by omega) hcols).trans hp
  have frame := growing_prefix_frame 1 [9,7,F] (columnSum e K) K
    (canonical_admissible _ _ _ he) (by change 4≤K; omega) hg hip
  exact one_nine_seven_small_g_false F hF _ frame.2

private theorem eleven_fifteen_one_low_ng
    (c : Nat) (s : List Nat) (hc : c<2)
    (h : NoOverflow [11,15,1,1+9*c] s 0 0) :
    s=[5,17,10,4*c] := by
  obtain ⟨r,hs,tail⟩ := ng_eleven_fifteen_one [1+9*c] s h
  obtain ⟨a,z,r1,hs3,ha,hz,hy,hv,last⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail
  have hap : a=4*c ∧ z=c := by
    have hc01 : c=0 ∨ c=1 := by omega
    rcases hc01 with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,
        Nat.mul_one,Nat.add_zero,Nat.reduceAdd] at hy hv ⊢ <;> omega
  have hnil : r1=[] := by cases last; rfl
  rw [hs,hs3,hnil,hap.1] <;> rfl

private theorem five_seventeen_ten_low_ng
    (c : Nat) (s : List Nat) (hc : c<2)
    (h : NoOverflow [5,17,10,4*c] s 0 0) :
    s=[2,18,14,9+2*c] := by
  obtain ⟨r,hs,tail⟩ := ng_five_seventeen_ten [4*c] s h
  obtain ⟨a,z,r1,hs3,ha,hz,hy,hv,last⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail
  have hap : a=9+2*c ∧ z=1 := by
    have hc01 : c=0 ∨ c=1 := by omega
    rcases hc01 with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,
        Nat.mul_one,Nat.add_zero,Nat.reduceAdd] at hy hv ⊢ <;> omega
  have hnil : r1=[] := by cases last; rfl
  rw [hs,hs3,hnil,hap.1] <;> rfl

private theorem two_eighteen_fourteen_low_ng
    (c : Nat) (s : List Nat) (hc : c<2)
    (h : NoOverflow [2,18,14,9+2*c] s 0 0) :
    s=[1,9,7,4+c] := by
  obtain ⟨r,hs,tail⟩ := ng_two_eighteen_fourteen [9+2*c] s h
  obtain ⟨a,z,r1,hs3,ha,hz,hy,hv,last⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail
  have hap : a=4+c ∧ z=1 := by
    have hc01 : c=0 ∨ c=1 := by omega
    rcases hc01 with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,
        Nat.mul_one,Nat.add_zero,Nat.reduceAdd] at hy hv ⊢ <;> omega
  have hnil : r1=[] := by cases last; rfl
  rw [hs,hs3,hnil,hap.1] <;> rfl

private theorem actual_two_eighteen_fourteen_low_impossible
    (t L c : Nat) (x : Nat → Nat)
    (hL : 7≤L) (hc : c<2) (hx : Canonical (orbit 196 t) x L)
    (hp : wordPrefix (columnSum x L) 4=[2,18,14,9+2*c]) : False := by
  have hh := congrArg (fun xs : List Nat => xs.take 2) hp
  change wordPrefix (columnSum x L) 2=[2,18] at hh
  obtain ⟨e,he,_ht,_hw,_hcols,_hg,rel⟩ :=
    actual_nongrowing_prefix t L 4 x _ hL (by omega) hx hp (Or.inr (Or.inr hh))
  exact actual_one_nine_seven_small_impossible
    (t-1) L (4+c) e (by omega) (by omega) he
    (two_eighteen_fourteen_low_ng c _ hc rel)

private theorem actual_five_seventeen_ten_low_impossible
    (t L c : Nat) (x : Nat → Nat)
    (hL : 7≤L) (hc : c<2) (hx : Canonical (orbit 196 t) x L)
    (hp : wordPrefix (columnSum x L) 4=[5,17,10,4*c]) : False := by
  have hh := congrArg (fun xs : List Nat => xs.take 2) hp
  change wordPrefix (columnSum x L) 2=[5,17] at hh
  obtain ⟨e,he,_ht,_hw,_hcols,_hg,rel⟩ :=
    actual_nongrowing_prefix t L 4 x _ hL (by omega) hx hp (Or.inr (Or.inl hh))
  exact actual_two_eighteen_fourteen_low_impossible
    (t-1) L c e hL hc he (five_seventeen_ten_low_ng c _ hc rel)

private theorem actual_eleven_fifteen_one_low_impossible
    (t L c : Nat) (x : Nat → Nat)
    (hL : 7≤L) (hc : c<2) (hx : Canonical (orbit 196 t) x L)
    (hp : wordPrefix (columnSum x L) 4=[11,15,1,1+9*c]) : False := by
  have hh : columnSum x L 0=11 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  obtain ⟨e,he,_ht,_hw,_hcols,_hg,rel⟩ :=
    actual_nongrowing_prefix t L 4 x _ hL (by omega) hx hp (Or.inl (by omega))
  exact actual_five_seventeen_ten_low_impossible
    (t-1) L c e hL hc he (eleven_fifteen_one_low_ng c _ hc rel)

private theorem eleven_fifteen_ten_low_tail
    (c d : Nat) (p s : List Nat) (hc : c<2) (hd : d<2)
    (h : NoOverflow (11::15::10::(1+9*c)::(2+9*d)::p) s 0 0) :
    ∃ u, s=[5,17,14,10+4*c,10*c+5*d]++u ∧
      NoOverflow p u c (1-d) := by
  obtain ⟨r,hs,tail⟩ := ng_eleven_fifteen_ten ((1+9*c)::(2+9*d)::p) s h
  obtain ⟨a,z,r1,hs3,ha,hz,hy,hv,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail
  have hap : a=10+4*c ∧ z=c := by
    have hc01 : c=0 ∨ c=1 := by omega
    rcases hc01 with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,
        Nat.mul_one,Nat.add_zero,Nat.reduceAdd] at hy hv ⊢ <;> omega
  rw [hap.1,hap.2] at tail3
  have hlo3 : SevenColumn.carry (10+4*c) 1=1 := by
    simp only [SevenColumn.carry]
    omega
  rw [hlo3] at tail3
  obtain ⟨b,n,r2,hs4,hb,hn,hy4,hv4,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  have hbn : b=10*c+5*d ∧ n=1-d := by
    have hc01 : c=0 ∨ c=1 := by omega
    have hd01 : d=0 ∨ d=1 := by omega
    rcases hc01 with rfl | rfl <;> rcases hd01 with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,
        Nat.mul_one,Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceSub] at hy4 hv4 ⊢ <;> omega
  rw [hbn.1,hbn.2] at tail4
  have hlo4 : SevenColumn.carry (10*c+5*d) 1=c := by
    simp only [SevenColumn.carry]
    omega
  rw [hlo4] at tail4
  refine ⟨r2,?_,tail4⟩
  rw [hs,hs3,hs4,hap.1,hbn.1] <;> rfl

private theorem five_seventeen_fourteen_even_tail
    (c d : Nat) (p s : List Nat) (hc : c<2) (hd : d<2)
    (h : NoOverflow (5::17::14::(10+4*c)::(10*c+5*d)::p) s 0 0) :
    ∃ u, s=[2,18,16,14+2*c,9+5*c+3*d]++u ∧
      NoOverflow p u 1 (1-d) := by
  obtain ⟨r,hs,tail⟩ :=
    ng_five_seventeen_fourteen ((10+4*c)::(10*c+5*d)::p) s h
  obtain ⟨a,z,r1,hs3,ha,hz,hy,hv,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail
  have hap : a=14+2*c ∧ z=1 := by
    have hc01 : c=0 ∨ c=1 := by omega
    rcases hc01 with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,
        Nat.mul_one,Nat.add_zero,Nat.reduceAdd] at hy hv ⊢ <;> omega
  rw [hap.1,hap.2] at tail3
  have hlo3 : SevenColumn.carry (14+2*c) 1=1 := by
    simp only [SevenColumn.carry]
    omega
  rw [hlo3] at tail3
  obtain ⟨b,n,r2,hs4,hb,hn,hy4,hv4,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  have hbn : b=9+5*c+3*d ∧ n=1-d := by
    have hc01 : c=0 ∨ c=1 := by omega
    have hd01 : d=0 ∨ d=1 := by omega
    rcases hc01 with rfl | rfl <;> rcases hd01 with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,
        Nat.mul_one,Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceSub] at hy4 hv4 ⊢ <;> omega
  rw [hbn.1,hbn.2] at tail4
  have hlo4 : SevenColumn.carry (9+5*c+3*d) 1=1 := by
    simp only [SevenColumn.carry]
    omega
  rw [hlo4] at tail4
  refine ⟨r2,?_,tail4⟩
  rw [hs,hs3,hs4,hap.1,hbn.1] <;> rfl

private theorem two_eighteen_sixteen_even_tail
    (c : Nat) (p s : List Nat) (hc : c<2)
    (h : NoOverflow (2::18::16::(14+2*c)::p) s 0 0) :
    ∃ u, s=[1,9,8,7+c]++u ∧ NoOverflow p u 0 0 := by
  obtain ⟨r,hs,tail⟩ := ng_two_eighteen_sixteen ((14+2*c)::p) s h
  obtain ⟨a,z,r1,hs3,ha,hz,hy,hv,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail
  have hap : a=7+c ∧ z=0 := by
    have hc01 : c=0 ∨ c=1 := by omega
    rcases hc01 with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,
        Nat.mul_one,Nat.add_zero,Nat.reduceAdd] at hy hv ⊢ <;> omega
  rw [hap.1,hap.2] at tail3
  have hlo3 : SevenColumn.carry (7+c) 0=0 := by
    simp only [SevenColumn.carry,Nat.add_zero]
    omega
  rw [hlo3] at tail3
  refine ⟨r1,?_,tail3⟩
  rw [hs,hs3,hap.1] <;> rfl

private theorem two_eighteen_sixteen_fourteen_nine_ng
    (s : List Nat) (h : NoOverflow [2,18,16,14,9] s 0 0) :
    s=[1,9,8,7,4] := by
  obtain ⟨r,hs,tail⟩ := two_eighteen_sixteen_even_tail 0 [9] s (by decide) h
  obtain ⟨a,z,r1,hs4,ha,hz,hy,hv,last⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail
  have ha4 : a=4 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy hv
    omega
  have hnil : r1=[] := by cases last; rfl
  rw [hs,hs4,hnil,ha4] <;> rfl

private theorem two_eighteen_sixteen_fourteen_twelve_ng
    (s : List Nat) (h : NoOverflow [2,18,16,14,12] s 0 0) :
    s=[1,9,8,7,6] := by
  obtain ⟨r,hs,tail⟩ := two_eighteen_sixteen_even_tail 0 [12] s (by decide) h
  obtain ⟨a,z,r1,hs4,ha,hz,hy,hv,last⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail
  have ha6 : a=6 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy hv
    omega
  have hnil : r1=[] := by cases last; rfl
  rw [hs,hs4,hnil,ha6] <;> rfl

private theorem two_eighteen_sixteen_sixteen_fourteen_ng
    (s : List Nat) (h : NoOverflow [2,18,16,16,14] s 0 0) :
    s=[1,9,8,8,7] := by
  obtain ⟨r,hs,tail⟩ := two_eighteen_sixteen_even_tail 1 [14] s (by decide) h
  obtain ⟨a,z,r1,hs4,ha,hz,hy,hv,last⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail
  have ha7 : a=7 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy hv
    omega
  have hnil : r1=[] := by cases last; rfl
  rw [hs,hs4,hnil,ha7] <;> rfl

private theorem two_eighteen_sixteen_sixteen_seventeen_three_ng
    (s : List Nat) (h : NoOverflow [2,18,16,16,17,3] s 0 0) :
    s=[1,9,8,8,8,11] := by
  obtain ⟨r,hs,tail⟩ := two_eighteen_sixteen_even_tail 1 [17,3] s (by decide) h
  obtain ⟨a,z,r1,hs4,ha,hz,hy,hv,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail
  have hap : a=8 ∧ z=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy hv
    omega
  rw [hap.1,hap.2] at tail4
  change NoOverflow [3] r1 0 1 at tail4
  obtain ⟨b,n,r2,hs5,hb,hn,hy5,hv5,last⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
  have hb11 : b=11 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy5 hv5
    omega
  have hnil : r2=[] := by cases last; rfl
  rw [hs,hs4,hs5,hnil,hap.1,hb11] <;> rfl

private theorem five_seventeen_fourteen_fifteen_eight_ng
    (s : List Nat) (h : NoOverflow [5,17,14,14,15,8] s 0 0) :
    s=[2,18,16,16,17,3] := by
  obtain ⟨r,hs,tail⟩ := five_seventeen_fourteen_even_tail
    1 1 [8] s (by decide) (by decide) h
  change NoOverflow [8] r 1 0 at tail
  obtain ⟨a,z,r1,hs5,ha,hz,hy,hv,last⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail
  have ha3 : a=3 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv
    omega
  have hnil : r1=[] := by cases last; rfl
  rw [hs,hs5,hnil,ha3] <;> rfl

private theorem nongrowing_fifth_reverse_zero
    (p q : Nat → Nat) (L c A : Nat)
    (hL : 7≤L) (hc : c<2) (hA : A≤8)
    (hp : Admissible L p) (hg : DecimalDigits.carry p L=0)
    (hcols : ∀ i, i<L → nextColumns p L i=q i)
    (hpre : wordPrefix p 4=[1,9,8,7+c])
    (hp4 : p 4=A) (hq4 : q 4=2*A) :
    DecimalDigits.carry p (L-5)=0 := by
  have h0 : p 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) hpre
  have h1 : p 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) hpre
  have h2 : p 2=8 := congrArg (fun xs : List Nat => xs.getD 2 0) hpre
  have h3 : p 3=7+c := congrArg (fun xs : List Nat => xs.getD 3 0) hpre
  have hlo4 : DecimalDigits.carry p 4=0 := by
    simp only [DecimalDigits.carry,h0,h1,h2,h3,Nat.reduceAdd,Nat.reduceDiv]
    omega
  have hr := DecimalDigits.carry_bounded p L hp.2.2.1 (L-5) (by omega)
  have hi : L-1-4=L-5 := by omega
  have hem := folded_emission_no_overflow p L 4 (by omega) hp.2.2.2.1 hg
  rw [hcols 4 (by omega),hq4,hp4,hlo4,hi] at hem
  have hm0 : A%10=A := Nat.mod_eq_of_lt (by omega)
  have hmr : (A+DecimalDigits.carry p (L-5))%10=
      A+DecimalDigits.carry p (L-5) := Nat.mod_eq_of_lt (by omega)
  rw [Nat.add_zero,hm0,hmr] at hem
  omega

private theorem actual_two_eighteen_sixteen_low_fifth_impossible
    (t L c d : Nat) (x : Nat → Nat)
    (hL : 7≤L) (hc : c<2) (hd : d<2) (hcd : c=0 ∨ d=0)
    (hx : Canonical (orbit 196 t) x L)
    (hp : wordPrefix (columnSum x L) 5=[2,18,16,14+2*c,9+5*c+3*d]) : False := by
  have hh := congrArg (fun xs : List Nat => xs.take 2) hp
  change wordPrefix (columnSum x L) 2=[2,18] at hh
  obtain ⟨e,he,_ht,_hw,hcols,hg,rel⟩ :=
    actual_nongrowing_prefix t L 5 x _ hL (by omega) hx hp (Or.inr (Or.inr hh))
  have hc01 : c=0 ∨ c=1 := by omega
  have hd01 : d=0 ∨ d=1 := by omega
  rcases hc01 with rfl | rfl
  · rcases hd01 with rfl | rfl
    · change NoOverflow [2,18,16,14,9] (wordPrefix (columnSum e L) 5) 0 0 at rel
      exact actual_one_nine_eight_seven_four_impossible
        (t-1) L e hL he (two_eighteen_sixteen_fourteen_nine_ng _ rel)
    · change NoOverflow [2,18,16,14,12] (wordPrefix (columnSum e L) 5) 0 0 at rel
      have hpre := two_eighteen_sixteen_fourteen_twelve_ng _ rel
      have hpre4 := congrArg (fun xs : List Nat => xs.take 4) hpre
      change wordPrefix (columnSum e L) 4=[1,9,8,7+0] at hpre4
      have he4 : columnSum e L 4=6 :=
        congrArg (fun xs : List Nat => xs.getD 4 0) hpre
      have hx4 : columnSum x L 4=2*6 :=
        congrArg (fun xs : List Nat => xs.getD 4 0) hp
      have hr := nongrowing_fifth_reverse_zero
        (columnSum e L) (columnSum x L) L 0 6 hL (by decide) (by decide)
        (canonical_admissible _ _ _ he) hg hcols hpre4 he4 hx4
      exact actual_one_nine_eight_seven_six_reverse_zero_impossible
        (t-1) L e hL he hpre hr
  · rcases hd01 with rfl | rfl
    · change NoOverflow [2,18,16,16,14] (wordPrefix (columnSum e L) 5) 0 0 at rel
      have hpre := two_eighteen_sixteen_sixteen_fourteen_ng _ rel
      have hpre4 := congrArg (fun xs : List Nat => xs.take 4) hpre
      change wordPrefix (columnSum e L) 4=[1,9,8,7+1] at hpre4
      have he4 : columnSum e L 4=7 :=
        congrArg (fun xs : List Nat => xs.getD 4 0) hpre
      have hx4 : columnSum x L 4=2*7 :=
        congrArg (fun xs : List Nat => xs.getD 4 0) hp
      have hr := nongrowing_fifth_reverse_zero
        (columnSum e L) (columnSum x L) L 1 7 hL (by decide) (by decide)
        (canonical_admissible _ _ _ he) hg hcols hpre4 he4 hx4
      exact actual_one_nine_eight_eight_seven_reverse_zero_impossible
        (t-1) L e hL he hpre hr
    · omega

private theorem actual_two_eighteen_sixteen_high_sixth_impossible
    (t L : Nat) (x : Nat → Nat)
    (hL : 7≤L) (hx : Canonical (orbit 196 t) x L)
    (hp : wordPrefix (columnSum x L) 6=[2,18,16,16,17,3]) : False := by
  have hh := congrArg (fun xs : List Nat => xs.take 2) hp
  change wordPrefix (columnSum x L) 2=[2,18] at hh
  obtain ⟨e,he,_ht,_hw,_hcols,_hg,rel⟩ :=
    actual_nongrowing_prefix t L 6 x _ hL (by omega) hx hp (Or.inr (Or.inr hh))
  exact actual_one_nine_eight_eight_eight_eleven_impossible
    (t-1) L e hL he (two_eighteen_sixteen_sixteen_seventeen_three_ng _ rel)

private theorem actual_five_seventeen_fourteen_low_fifth_impossible
    (t L c d : Nat) (x : Nat → Nat)
    (hL : 7≤L) (hc : c<2) (hd : d<2) (hcd : c=0 ∨ d=0)
    (hx : Canonical (orbit 196 t) x L)
    (hp : wordPrefix (columnSum x L) 5=[5,17,14,10+4*c,10*c+5*d]) : False := by
  have hh := congrArg (fun xs : List Nat => xs.take 2) hp
  change wordPrefix (columnSum x L) 2=[5,17] at hh
  obtain ⟨e,he,_ht,_hw,_hcols,_hg,rel⟩ :=
    actual_nongrowing_prefix t L 5 x _ hL (by omega) hx hp (Or.inr (Or.inl hh))
  obtain ⟨r,hs,tail⟩ := five_seventeen_fourteen_even_tail c d [] _ hc hd rel
  have hnil : r=[] := by cases tail; rfl
  have hpre : wordPrefix (columnSum e L) 5=[2,18,16,14+2*c,9+5*c+3*d] := by
    rw [hs,hnil] <;> rfl
  exact actual_two_eighteen_sixteen_low_fifth_impossible
    (t-1) L c d e hL hc hd hcd he hpre

private theorem actual_five_seventeen_fourteen_high_sixth_impossible
    (t L : Nat) (x : Nat → Nat)
    (hL : 7≤L) (hx : Canonical (orbit 196 t) x L)
    (hp : wordPrefix (columnSum x L) 6=[5,17,14,14,15,8]) : False := by
  have hh := congrArg (fun xs : List Nat => xs.take 2) hp
  change wordPrefix (columnSum x L) 2=[5,17] at hh
  obtain ⟨e,he,_ht,_hw,_hcols,_hg,rel⟩ :=
    actual_nongrowing_prefix t L 6 x _ hL (by omega) hx hp (Or.inr (Or.inl hh))
  exact actual_two_eighteen_sixteen_high_sixth_impossible
    (t-1) L e hL he (five_seventeen_fourteen_fifteen_eight_ng _ rel)

private theorem actual_eleven_fifteen_ten_low_fifth_impossible
    (t L c d : Nat) (x : Nat → Nat)
    (hL : 7≤L) (hc : c<2) (hd : d<2) (hcd : c=0 ∨ d=0)
    (hx : Canonical (orbit 196 t) x L)
    (hp : wordPrefix (columnSum x L) 5=[11,15,10,1+9*c,2+9*d]) : False := by
  have hh : columnSum x L 0=11 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  obtain ⟨e,he,_ht,_hw,_hcols,_hg,rel⟩ :=
    actual_nongrowing_prefix t L 5 x _ hL (by omega) hx hp (Or.inl (by omega))
  obtain ⟨r,hs,tail⟩ := eleven_fifteen_ten_low_tail c d [] _ hc hd rel
  have hnil : r=[] := by cases tail; rfl
  have hpre : wordPrefix (columnSum e L) 5=[5,17,14,10+4*c,10*c+5*d] := by
    rw [hs,hnil] <;> rfl
  exact actual_five_seventeen_fourteen_low_fifth_impossible
    (t-1) L c d e hL hc hd hcd he hpre

private theorem actual_eleven_fifteen_ten_high_sixth_impossible
    (t L : Nat) (x : Nat → Nat)
    (hL : 7≤L) (hx : Canonical (orbit 196 t) x L)
    (hp : wordPrefix (columnSum x L) 6=[11,15,10,10,11,18]) : False := by
  have hh : columnSum x L 0=11 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  obtain ⟨e,he,_ht,_hw,_hcols,_hg,rel⟩ :=
    actual_nongrowing_prefix t L 6 x _ hL (by omega) hx hp (Or.inl (by omega))
  obtain ⟨r,hs,tail⟩ := eleven_fifteen_ten_low_tail 1 1 [18] _
    (by decide) (by decide) rel
  change NoOverflow [18] r 1 0 at tail
  obtain ⟨a,z,r1,hs5,ha,hz,hy,hv,last⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail
  have ha8 : a=8 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv
    omega
  have hnil : r1=[] := by cases last; rfl
  have hpre : wordPrefix (columnSum e L) 6=[5,17,14,14,15,8] := by
    rw [hs,hs5,hnil,ha8] <;> rfl
  exact actual_five_seventeen_fourteen_high_sixth_impossible
    (t-1) L e hL he hpre

private theorem actual_eleven_six_small_third_impossible
    (t L b : Nat) (x : Nat → Nat)
    (hL : 7≤L) (hb : b<2) (hx : Canonical (orbit 196 t) x L)
    (hp : wordPrefix (columnSum x L) 3=[11,6,1+9*b]) : False := by
  have hh : columnSum x L 0=11 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  obtain ⟨e,he,_ht,_hw,_hcols,_hg,rel⟩ :=
    actual_nongrowing_prefix t L 3 x _ hL (by omega) hx hp (Or.inl (by omega))
  have hb01 : b=0 ∨ b=1 := by omega
  rcases hb01 with rfl | rfl
  · obtain ⟨r,hs,tail⟩ := ng_eleven_six_one [] _ rel
    have hnil : r=[] := by cases tail; rfl
    have hpre : wordPrefix (columnSum e L) 3=[5,13,0] := by
      rw [hs,hnil] <;> rfl
    exact Actual196FiveThirteenZeroObstruction.actual_five_thirteen_zero_impossible
      (t-1) L e (by omega) he hpre
  · obtain ⟨r,hs,tail⟩ := ng_eleven_six_ten [] _ rel
    have hnil : r=[] := by cases tail; rfl
    have hpre : wordPrefix (columnSum e L) 3=[5,13,4] := by
      rw [hs,hnil] <;> rfl
    exact Actual196ElevenSixOneHighSixthBits.actual_five_thirteen_four_impossible
      (t-1) L e (by omega) he hpre

theorem actual_eleven_six_one_low_fourth_high_sixth_impossible
    (t L a b c d E : Nat) (x : Nat → Nat)
    (hL : 7≤L) (ha : a<2) (hb : b<2) (hc : c<2) (hd : d<2)
    (hE : E=9 ∨ E=18) (hE9 : E=9 → d=0)
    (hx : Canonical (orbit 196 t) x L)
    (hp : wordPrefix (columnSum x L) 6=[11,6+9*a,1+9*b,1+9*c,2+9*d,E]) :
    False := by
  have ha01 : a=0 ∨ a=1 := by omega
  have hb01 : b=0 ∨ b=1 := by omega
  rcases ha01 with rfl | rfl
  · have hp3 := congrArg (fun xs : List Nat => xs.take 3) hp
    change wordPrefix (columnSum x L) 3=[11,6,1+9*b] at hp3
    exact actual_eleven_six_small_third_impossible t L b x hL hb hx hp3
  · rcases hb01 with rfl | rfl
    · have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
      change wordPrefix (columnSum x L) 4=[11,15,1,1+9*c] at hp4
      exact actual_eleven_fifteen_one_low_impossible t L c x hL hc hx hp4
    · by_cases hcd : c=0 ∨ d=0
      · have hp5 := congrArg (fun xs : List Nat => xs.take 5) hp
        change wordPrefix (columnSum x L) 5=[11,15,10,1+9*c,2+9*d] at hp5
        exact actual_eleven_fifteen_ten_low_fifth_impossible
          t L c d x hL hc hd hcd hx hp5
      · have hc1 : c=1 := by omega
        have hd1 : d=1 := by omega
        have hE18 : E=18 := by
          rcases hE with hEeq | hEeq
          · have hz := hE9 hEeq
            omega
          · exact hEeq
        rw [hc1,hd1,hE18] at hp
        change wordPrefix (columnSum x L) 6=[11,15,10,10,11,18] at hp
        exact actual_eleven_fifteen_ten_high_sixth_impossible t L x hL hx hp

#print axioms actual_eleven_six_one_low_fourth_high_sixth_impossible

end Actual196ElevenSixOneLowFourthObstruction
