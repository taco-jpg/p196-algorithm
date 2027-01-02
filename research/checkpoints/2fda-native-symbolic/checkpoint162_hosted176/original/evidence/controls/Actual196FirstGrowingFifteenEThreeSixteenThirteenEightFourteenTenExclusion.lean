import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenTenNine

/-!
Preserve the complete selected original history and its SAME Q to J to I
growing maps. The prior endpoint retains I23=9 in the I20=14/I21=10 arm.
The new connected obstruction removes that remaining subcase; the public
result retains every prior field and permits I21=9 or11 in the selected
fourteen arm.

The complete base-three/base-four backward scaffold and the earlier
J15=8 adapter are reused from the exact prior EightFourteenTenNine source,
with no duplicate generic arithmetic credit. Every source-nine alternative,
actual map, terminal port and original-time witness is retained. No inverse
search, earlier GrowingLow or global branch closure is asserted.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenTenExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196OneGrowthFirstHitNine
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact
open Actual196FirstGrowingFifteenEThreeSixteenThirteenNextRestriction
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightEvenFourteen
open CapActualFirstHitNineRunTwentySixExitObstruction


set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "eightTenNinePrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenTenNine
    (`Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenTenNine ++ n.getId)))

private theorem nine_eighteen_previous_choices
    (u v w x l m n p a b c z A : Nat)
    (_hu : u<19) (_hv : v<19) (_hw : w<19) (_hx : x<19)
    (_hl : l<2) (_hm : m<2) (_hn : n<2) (_hp : p<2)
    (_ha : a<2) (_hb : b<2) (_hc : c<2) (_hz : z<2)
    (_hnext1 : SevenColumn.carry u l=m)
    (_hnext2 : SevenColumn.carry v m=n)
    (_hnext3 : SevenColumn.carry w n=p)
    (_hreverse1 : SevenColumn.carry v b=a)
    (_hreverse2 : SevenColumn.carry w c=b)
    (_hreverse3 : SevenColumn.carry x z=c)
    (_hA : A=4 ∨ A=13)
    (_he1 : A=SevenColumn.lowDigit v m+SevenColumn.lowDigit u a)
    (_he2 : 9=SevenColumn.lowDigit w n+SevenColumn.lowDigit v b)
    (_he3 : 18=SevenColumn.lowDigit x p+SevenColumn.lowDigit w c) :
    u=3 ∨ u=4 ∨ u=12 ∨ u=13 ∨ u=14 := by
  have hdx : SevenColumn.lowDigit x p<10 := Nat.mod_lt _ (by decide)
  have hdw : SevenColumn.lowDigit w c<10 := Nat.mod_lt _ (by decide)
  have hx9 : SevenColumn.lowDigit x p=9 := by omega
  have hw9 : SevenColumn.lowDigit w c=9 := by omega
  have xcases : (x=9 ∧ p=0) ∨ (x=8 ∧ p=1) ∨ (x=18 ∧ p=1) := by
    unfold SevenColumn.lowDigit at hx9
    omega
  have wcases : (w=9 ∧ c=0) ∨ (w=8 ∧ c=1) ∨ (w=18 ∧ c=1) := by
    unfold SevenColumn.lowDigit at hw9
    omega
  have _hul : 10*m≤u+l ∧ u+l<10*m+10 := by
    have hc := _hnext1
    unfold SevenColumn.carry at hc
    omega
  have _huaBit : SevenColumn.carry u a<2 := by
    unfold SevenColumn.carry
    omega
  have _hua := Nat.mod_add_div (u+a) 10
  change SevenColumn.lowDigit u a+10*SevenColumn.carry u a=u+a at _hua
  have _hvm := Nat.mod_add_div (v+m) 10
  change SevenColumn.lowDigit v m+10*SevenColumn.carry v m=v+m at _hvm
  rw [_hnext2] at _hvm
  have _hvb := Nat.mod_add_div (v+b) 10
  change SevenColumn.lowDigit v b+10*SevenColumn.carry v b=v+b at _hvb
  rw [_hreverse1] at _hvb
  have _hwn := Nat.mod_add_div (w+n) 10
  change SevenColumn.lowDigit w n+10*SevenColumn.carry w n=w+n at _hwn
  rw [_hnext3] at _hwn
  have _hwc : 10*b≤w+c ∧ w+c<10*b+10 := by
    have hc := _hreverse2
    unfold SevenColumn.carry at hc
    omega
  have _hxz : 10*c≤x+z ∧ x+z<10*c+10 := by
    have hc := _hreverse3
    unfold SevenColumn.carry at hc
    omega
  have _hdu : SevenColumn.lowDigit u a<10 := Nat.mod_lt _ (by decide)
  have _hdvm : SevenColumn.lowDigit v m<10 := Nat.mod_lt _ (by decide)
  have _hdvb : SevenColumn.lowDigit v b<10 := Nat.mod_lt _ (by decide)
  have _hdwn : SevenColumn.lowDigit w n<10 := Nat.mod_lt _ (by decide)
  have _hlinearA :
      u+v+m+a=A+10*n+10*SevenColumn.carry u a := by omega
  have _hlinearNine : v+w+n+b=9+10*p+10*a := by omega
  have _huaRange :
      10*SevenColumn.carry u a≤u+a ∧
        u+a<10*SevenColumn.carry u a+10 := by omega
  have _hvmRange : 10*n≤v+m ∧ v+m<10*n+10 := by omega
  have _hvbRange : 10*a≤v+b ∧ v+b<10*a+10 := by omega
  have _hwnRange : 10*p≤w+n ∧ w+n<10*p+10 := by omega
  have hmCases : m=0 ∨ m=1 := by omega
  have hnCases : n=0 ∨ n=1 := by omega
  have haCases : a=0 ∨ a=1 := by omega
  have huaCases :
      SevenColumn.carry u a=0 ∨ SevenColumn.carry u a=1 := by omega
  rcases xcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    rcases wcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals
      rcases _hA with rfl | rfl
      all_goals
        rcases hmCases with rfl | rfl <;>
          rcases hnCases with rfl | rfl <;>
          rcases haCases with rfl | rfl <;>
          rcases huaCases with _hu0 | _hu1 <;>
          omega

private theorem fourteen_output_lt_fifteen
    (u l v : Nat) (_hu : u<19) (_hl : l<2)
    (_he : v=SevenColumn.lowDigit 14 (SevenColumn.carry u l)+
      SevenColumn.lowDigit u 1) : v<15 := by
  have hc : SevenColumn.carry u l<2 := by
    unfold SevenColumn.carry
    omega
  have hleft : SevenColumn.lowDigit 14 (SevenColumn.carry u l)≤5 := by
    unfold SevenColumn.lowDigit
    omega
  have hright : SevenColumn.lowDigit u 1<10 := Nat.mod_lt _ (by decide)
  omega

private theorem three_bit_previous_two_base_five
    (u v p l m n a A B : Nat)
    (_hu : u<19) (_hv : v<19)
    (_hp : p<2) (_hl : l<2) (_hm : m<2) (_hn : n<2) (_ha : a<2)
    (_hnext1 : SevenColumn.carry u l=m)
    (_hnext2 : SevenColumn.carry v m=n)
    (_hreverse : SevenColumn.carry v p=a)
    (_hA : A=5 ∨ A=14) (_hB : B=3 ∨ B=12)
    (_he1 : A=SevenColumn.lowDigit v m+SevenColumn.lowDigit u a)
    (_he2 : B=SevenColumn.lowDigit (3+9*p) n+SevenColumn.lowDigit v p) :
    u=5 ∨ u=14 := by
  have _hul : 10*m≤u+l ∧ u+l<10*m+10 := by
    have hc := _hnext1
    unfold SevenColumn.carry at hc
    omega
  have _huaBit : SevenColumn.carry u a<2 := by
    unfold SevenColumn.carry
    omega
  have _hua := Nat.mod_add_div (u+a) 10
  change SevenColumn.lowDigit u a+10*SevenColumn.carry u a=u+a at _hua
  have _hvm := Nat.mod_add_div (v+m) 10
  change SevenColumn.lowDigit v m+10*SevenColumn.carry v m=v+m at _hvm
  rw [_hnext2] at _hvm
  have _hvp := Nat.mod_add_div (v+p) 10
  change SevenColumn.lowDigit v p+10*SevenColumn.carry v p=v+p at _hvp
  rw [_hreverse] at _hvp
  have _hdu : SevenColumn.lowDigit u a<10 := Nat.mod_lt _ (by decide)
  have _hdvm : SevenColumn.lowDigit v m<10 := Nat.mod_lt _ (by decide)
  have hdvp : SevenColumn.lowDigit v p<10 := Nat.mod_lt _ (by decide)
  have _hfixed : SevenColumn.lowDigit (3+9*p) n=3-p+n := by
    have pcases : p=0 ∨ p=1 := by omega
    rcases pcases with rfl | rfl
    all_goals
      unfold SevenColumn.lowDigit
      simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd,Nat.reduceSub]
      omega
  rw [_hfixed] at _he2
  have _hlinearA :
      u+v+m+a=A+10*n+10*SevenColumn.carry u a := by omega
  have _hlinearB : v+n+3=B+10*a := by omega
  have _huaRange :
      10*SevenColumn.carry u a≤u+a ∧
        u+a<10*SevenColumn.carry u a+10 := by omega
  have _hvmRange : 10*n≤v+m ∧ v+m<10*n+10 := by omega
  have _hvpRange : 10*a≤v+p ∧ v+p<10*a+10 := by omega
  have hmCases : m=0 ∨ m=1 := by omega
  have hnCases : n=0 ∨ n=1 := by omega
  have haCases : a=0 ∨ a=1 := by omega
  have huaCases :
      SevenColumn.carry u a=0 ∨ SevenColumn.carry u a=1 := by omega
  have pcases : p=0 ∨ p=1 := by omega
  rcases pcases with rfl | rfl
  all_goals
    rcases _hA with rfl | rfl
    all_goals
      rcases _hB with rfl | rfl
      all_goals
        rcases hmCases with rfl | rfl <;>
          rcases hnCases with rfl | rfl <;>
          rcases haCases with rfl | rfl <;>
          rcases huaCases with _hu0 | _hu1 <;>
          omega

private theorem same_second_growing_three_four_false
    (K S : Nat) (q j : Nat → Nat)
    (hq : Admissible K q) (hKS : K+1=S)
    (hmap : ∀ i, i<S → nextColumns q K i=j i)
    (hmode : DecimalDigits.carry q K=1) (h22K : 22<K)
    (h14 : j 14=10) (h15 : j 15=8 ∨ j 15=17)
    (h15low : j 15=8 → q 15=1 ∨ q 15=3 ∨ q 15=10 ∨ q 15=12)
    (h16 : j 16=5 ∨ j 16=14)
    (h17 : j 17=3 ∨ j 17=12)
    (h18 : j 18=1 ∨ j 18=10)
    (h19 : j 19=8 ∨ j 19=17)
    (h20 : j 20=6 ∨ j 20=15)
    (hchoices : q 20=3 ∨ q 20=4 ∨ q 20=12 ∨ q 20=13) : False := by
  have hb : ∀ k, k≤22 → DecimalDigits.carry q k<2 := by
    intro k hk
    exact Nat.lt_succ_of_le (DecimalDigits.carry_bounded q K hq.2.2.1 k (by omega))
  have hqBound : ∀ k, k≤22 → q k<19 := by
    intro k hk
    have h := hq.2.2.1 k (by omega)
    omega
  have start :
      (∃ p, p<2 ∧ q 20=3+9*p) ∨ (∃ p, p<2 ∧ q 20=4+9*p) := by
    rcases hchoices with h3 | h4 | h12 | h13
    · exact Or.inl ⟨0,by decide,h3⟩
    · exact Or.inr ⟨0,by decide,h4⟩
    · exact Or.inl ⟨1,by decide,h12⟩
    · exact Or.inr ⟨1,by decide,h13⟩
  rcases start with first | second
  · obtain ⟨p,hp,hq20⟩ := first
    have s20 := (eightTenNinePrior% same_backward_growing_cell) K S 20 3 p q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) hp hq20
    have hj20 : j 20=6 := by have h := s20.1.2; omega
    have hq19 : q 19=3+9*DecimalDigits.carry q 20 :=
      s20.2.1 3 (by decide) (by decide) (by omega)
    have s19 := (eightTenNinePrior% same_backward_growing_cell) K S 19 3
      (DecimalDigits.carry q 20) q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (hb 20 (by decide)) hq19
    have hj19 : j 19=8 := by have h := s19.1.2; omega
    have hq18 : q 18=5+9*DecimalDigits.carry q 19 :=
      s19.2.1 5 (by decide) (by decide) (by omega)
    have s18 := (eightTenNinePrior% same_backward_growing_cell) K S 18 5
      (DecimalDigits.carry q 19) q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (hb 19 (by decide)) hq18
    have hj18 : j 18=10 := by have h := s18.1.1; omega
    have hq17 : q 17=5+9*DecimalDigits.carry q 18 :=
      s18.2.1 5 (by decide) (by decide) (by omega)
    have s17 := (eightTenNinePrior% same_backward_growing_cell) K S 17 5
      (DecimalDigits.carry q 18) q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (hb 18 (by decide)) hq17
    have hj17 : j 17=12 := by have h := s17.1.1; omega
    have hq16 : q 16=7+9*DecimalDigits.carry q 17 :=
      s17.2.1 7 (by decide) (by decide) (by omega)
    have s16 := (eightTenNinePrior% same_backward_growing_cell) K S 16 7
      (DecimalDigits.carry q 17) q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (hb 17 (by decide)) hq16
    have hj16 : j 16=14 := by have h := s16.1.1; omega
    have hq15 : q 15=7+9*DecimalDigits.carry q 16 :=
      s16.2.1 7 (by decide) (by decide) (by omega)
    have s15 := (eightTenNinePrior% same_backward_growing_cell) K S 15 7
      (DecimalDigits.carry q 16) q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (hb 16 (by decide)) hq15
    have hj15 : j 15=17 := by
      rcases h15 with h8 | h17
      · have choices := h15low h8
        have bit := hb 16 (by decide)
        omega
      · exact h17
    have he15 : 17=SevenColumn.lowDigit (7+9*DecimalDigits.carry q 16)
        (SevenColumn.carry (q 14) (DecimalDigits.carry q 14))+
        SevenColumn.lowDigit (q 14) (DecimalDigits.carry q 16) := by
      simpa only [hj15,Nat.reduceSub] using s15.2.2
    obtain ⟨hq14,hl14⟩ := (eightTenNinePrior% seventeen_base_seven_previous_nine)
      (DecimalDigits.carry q 16) (q 14) (DecimalDigits.carry q 14)
      (hb 16 (by decide)) (hqBound 14 (by decide)) (hb 14 (by decide)) he15
    have he14 := (eThreeSevenFolded% growing_emission) q K 14 hq
      (by omega) (by decide) hmode
    simp only [Nat.reduceSub] at he14
    rw [hmap 14 (by omega),h14,hq14,hl14] at he14
    have hzero : SevenColumn.lowDigit 9 1=0 := by decide
    rw [hzero] at he14
    have hright : SevenColumn.lowDigit (q 13) (DecimalDigits.carry q (K-14))<10 :=
      Nat.mod_lt _ (by decide)
    omega
  · obtain ⟨p,hp,hq20⟩ := second
    have s20 := (eightTenNinePrior% same_backward_growing_cell) K S 20 4 p q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) hp hq20
    have hj20 : j 20=6 := by have h := s20.1.2; omega
    have hq19 : q 19=2+9*DecimalDigits.carry q 20 :=
      s20.2.1 2 (by decide) (by decide) (by omega)
    have s19 := (eightTenNinePrior% same_backward_growing_cell) K S 19 2
      (DecimalDigits.carry q 20) q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (hb 20 (by decide)) hq19
    have hj19 : j 19=8 := by have h := s19.1.2; omega
    have hq18 : q 18=6+9*DecimalDigits.carry q 19 :=
      s19.2.1 6 (by decide) (by decide) (by omega)
    have s18 := (eightTenNinePrior% same_backward_growing_cell) K S 18 6
      (DecimalDigits.carry q 19) q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (hb 19 (by decide)) hq18
    have hj18 : j 18=10 := by have h := s18.1.1; omega
    have hq17 : q 17=4+9*DecimalDigits.carry q 18 :=
      s18.2.1 4 (by decide) (by decide) (by omega)
    have s17 := (eightTenNinePrior% same_backward_growing_cell) K S 17 4
      (DecimalDigits.carry q 18) q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (hb 18 (by decide)) hq17
    rcases h17 with hj17 | hj17
    · have he17 : 3=SevenColumn.lowDigit (4+9*DecimalDigits.carry q 18)
          (SevenColumn.carry (q 16) (DecimalDigits.carry q 16))+
          SevenColumn.lowDigit (q 16) (DecimalDigits.carry q 18) := by
        simpa only [hj17,Nat.reduceSub] using s17.2.2
      obtain ⟨hq16,hl16⟩ := (eightTenNinePrior% three_base_four_previous_nine)
        (DecimalDigits.carry q 18) (q 16) (DecimalDigits.carry q 16)
        (hb 18 (by decide)) (hqBound 16 (by decide)) (hb 16 (by decide)) he17
      have he16 := (eThreeSevenFolded% growing_emission) q K 16 hq
        (by omega) (by decide) hmode
      simp only [Nat.reduceSub] at he16
      rw [hmap 16 (by omega),hq16,hl16] at he16
      have hprev : SevenColumn.carry (q 15) (DecimalDigits.carry q 15)=0 := hl16
      have hq15small : 4≤q 15 ∧ q 15≤5 := by
        have hbit := (eThreeSevenFolded% port_bit) q K 16 hq
        unfold SevenColumn.carry at hprev
        unfold SevenColumn.lowDigit at he16
        omega
      have hj15 : j 15=17 := by
        rcases h15 with h8 | h17
        · have choices := h15low h8
          omega
        · exact h17
      have hleft : SevenColumn.lowDigit (q 15) (DecimalDigits.carry q 15)≤6 := by
        have hbit := hb 15 (by decide)
        unfold SevenColumn.lowDigit
        omega
      have he15 := (eThreeSevenFolded% growing_emission) q K 15 hq
        (by omega) (by decide) hmode
      simp only [Nat.reduceSub] at he15
      rw [hmap 15 (by omega),hj15] at he15
      have hright : SevenColumn.lowDigit (q 14) (DecimalDigits.carry q (K-15))<10 :=
        Nat.mod_lt _ (by decide)
      omega
    · have hq16 : q 16=8+9*DecimalDigits.carry q 17 :=
        s17.2.1 8 (by decide) (by decide) (by omega)
      have s16 := (eightTenNinePrior% same_backward_growing_cell) K S 16 8
        (DecimalDigits.carry q 17) q j hq hKS hmap hmode
        (by decide) (by omega) (by decide) (by decide) (hb 17 (by decide)) hq16
      have hj16 : j 16=14 := by have h := s16.1.1; omega
      have hq15 : q 15=6+9*DecimalDigits.carry q 16 :=
        s16.2.1 6 (by decide) (by decide) (by omega)
      have s15 := (eightTenNinePrior% same_backward_growing_cell) K S 15 6
        (DecimalDigits.carry q 16) q j hq hKS hmap hmode
        (by decide) (by omega) (by decide) (by decide) (hb 16 (by decide)) hq15
      have hj15 : j 15=17 := by
        rcases h15 with h8 | h17
        · have choices := h15low h8
          have bit := hb 16 (by decide)
          omega
        · exact h17
      have bound := s15.1.2
      omega

private theorem same_second_growing_nine_eighteen_false
    (K S : Nat) (q j : Nat → Nat)
    (hq : Admissible K q) (hKS : K+1=S)
    (hmap : ∀ i, i<S → nextColumns q K i=j i)
    (hmode : DecimalDigits.carry q K=1) (h23K : 23<K)
    (h14 : j 14=10) (h15 : j 15=8 ∨ j 15=17)
    (h15low : j 15=8 → q 15=1 ∨ q 15=3 ∨ q 15=10 ∨ q 15=12)
    (h16 : j 16=5 ∨ j 16=14)
    (h17 : j 17=3 ∨ j 17=12)
    (h18 : j 18=1 ∨ j 18=10)
    (h19 : j 19=8 ∨ j 19=17)
    (h20 : j 20=6 ∨ j 20=15)
    (h21 : j 21=4 ∨ j 21=13)
    (h22 : j 22=9) (h23 : j 23=18) : False := by
  have hb : ∀ k, k≤23 → DecimalDigits.carry q k<2 := by
    intro k hk
    exact Nat.lt_succ_of_le (DecimalDigits.carry_bounded q K hq.2.2.1 k (by omega))
  have hqBound : ∀ k, k≤23 → q k<19 := by
    intro k hk
    have h := hq.2.2.1 k (by omega)
    omega
  have he21 := (eThreeSevenFolded% growing_emission) q K 21 hq
    (by omega) (by decide) hmode
  have he22 := (eThreeSevenFolded% growing_emission) q K 22 hq
    (by omega) (by decide) hmode
  have he23 := (eThreeSevenFolded% growing_emission) q K 23 hq
    h23K (by decide) hmode
  simp only [Nat.reduceSub] at he21 he22 he23
  rw [hmap 21 (by omega)] at he21
  rw [hmap 22 (by omega),h22] at he22
  rw [hmap 23 (by omega),h23] at he23
  have hr21 := (eThreeSevenFolded% reverse_frame) q K 21 hq (by omega)
  have hr22 := (eThreeSevenFolded% reverse_frame) q K 22 hq (by omega)
  have hr23 := (eThreeSevenFolded% reverse_frame) q K 23 hq h23K
  simp only [Nat.reduceAdd] at hr21 hr22 hr23
  have hchoices := nine_eighteen_previous_choices
    (q 20) (q 21) (q 22) (q 23)
    (DecimalDigits.carry q 20) (DecimalDigits.carry q 21)
    (DecimalDigits.carry q 22) (DecimalDigits.carry q 23)
    (DecimalDigits.carry q (K-21)) (DecimalDigits.carry q (K-22))
    (DecimalDigits.carry q (K-23)) (DecimalDigits.carry q (K-24)) (j 21)
    (hqBound 20 (by decide)) (hqBound 21 (by decide))
    (hqBound 22 (by decide)) (hqBound 23 (by decide))
    (hb 20 (by decide)) (hb 21 (by decide))
    (hb 22 (by decide)) (hb 23 (by decide))
    ((eThreeSevenFolded% port_bit) q K 21 hq)
    ((eThreeSevenFolded% port_bit) q K 22 hq)
    ((eThreeSevenFolded% port_bit) q K 23 hq)
    ((eThreeSevenFolded% port_bit) q K 24 hq)
    rfl rfl rfl hr21 hr22 hr23 h21 he21 he22 he23
  by_cases hq20high : q 20=14
  · have s20 := (eightTenNinePrior% same_backward_growing_cell)
      K S 20 5 1 q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (by decide)
      (by simpa only [Nat.mul_one,Nat.reduceAdd] using hq20high)
    have he20 : j 20=SevenColumn.lowDigit 14
        (SevenColumn.carry (q 19) (DecimalDigits.carry q 19))+
        SevenColumn.lowDigit (q 19) 1 := by
      simpa only [Nat.mul_one,Nat.reduceAdd,Nat.reduceSub] using s20.2.2
    have hj20lt := fourteen_output_lt_fifteen
      (q 19) (DecimalDigits.carry q 19) (j 20)
      (hqBound 19 (by decide)) (hb 19 (by decide)) he20
    have hj20 : j 20=6 := by omega
    have hq19 : q 19=1+9*DecimalDigits.carry q 20 :=
      s20.2.1 1 (by decide) (by decide) (by omega)
    have s19 := (eightTenNinePrior% same_backward_growing_cell)
      K S 19 1 (DecimalDigits.carry q 20) q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (hb 20 (by decide)) hq19
    have hj19 : j 19=8 := by have h := s19.1.2; omega
    have hq18 : q 18=7+9*DecimalDigits.carry q 19 :=
      s19.2.1 7 (by decide) (by decide) (by omega)
    have s18 := (eightTenNinePrior% same_backward_growing_cell)
      K S 18 7 (DecimalDigits.carry q 19) q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (hb 19 (by decide)) hq18
    have hj18 : j 18=10 := by have h := s18.1.1; omega
    have hq17 : q 17=3+9*DecimalDigits.carry q 18 :=
      s18.2.1 3 (by decide) (by decide) (by omega)
    have s17 := (eightTenNinePrior% same_backward_growing_cell)
      K S 17 3 (DecimalDigits.carry q 18) q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (hb 18 (by decide)) hq17
    have hr17 : DecimalDigits.carry q (K-17)=DecimalDigits.carry q 18 := by
      have back := (eThreeSevenFolded% reverse_frame) q K 17 hq (by omega)
      simp only [Nat.reduceAdd] at back
      rw [hq17] at back
      have hp := hb 18 (by decide)
      have hnext := (eThreeSevenFolded% port_bit) q K 18 hq
      unfold SevenColumn.carry at back
      omega
    have hr16 := (eThreeSevenFolded% reverse_frame) q K 16 hq (by omega)
    simp only [Nat.reduceAdd] at hr16
    rw [hr17] at hr16
    have he16 := (eThreeSevenFolded% growing_emission) q K 16 hq
      (by omega) (by decide) hmode
    simp only [Nat.reduceSub] at he16
    rw [hmap 16 (by omega)] at he16
    have he17 : j 17=SevenColumn.lowDigit (3+9*DecimalDigits.carry q 18)
        (DecimalDigits.carry q 17)+
        SevenColumn.lowDigit (q 16) (DecimalDigits.carry q 18) := by
      simpa only [Nat.reduceSub] using s17.2.2
    have hq15cases := three_bit_previous_two_base_five
      (q 15) (q 16) (DecimalDigits.carry q 18)
      (DecimalDigits.carry q 15) (DecimalDigits.carry q 16)
      (DecimalDigits.carry q 17) (DecimalDigits.carry q (K-16))
      (j 16) (j 17)
      (hqBound 15 (by decide)) (hqBound 16 (by decide))
      (hb 18 (by decide)) (hb 15 (by decide))
      (hb 16 (by decide)) (hb 17 (by decide))
      ((eThreeSevenFolded% port_bit) q K 16 hq)
      rfl rfl hr16 h16 h17 he16 he17
    have hq15base : ∃ p, p<2 ∧ q 15=5+9*p := by
      rcases hq15cases with h5 | h14
      · exact ⟨0,by decide,by simpa only [Nat.mul_zero,Nat.add_zero] using h5⟩
      · exact ⟨1,by decide,by simpa only [Nat.mul_one,Nat.reduceAdd] using h14⟩
    obtain ⟨p,hp,hq15⟩ := hq15base
    have s15 := (eightTenNinePrior% same_backward_growing_cell)
      K S 15 5 p q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) hp hq15
    have hj15 : j 15=8 := by have h := s15.1.2; omega
    have low := h15low hj15
    omega
  · have four : q 20=3 ∨ q 20=4 ∨ q 20=12 ∨ q 20=13 := by omega
    exact same_second_growing_three_four_false K S q j hq hKS hmap hmode
      (by omega) h14 h15 h15low h16 h17 h18 h19 h20 four

private theorem same_incoming_fourteen_ten_nine_false
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hwide : 25<L)
    (hi12 : I 12=14) (hi13 : I 13=10) (hi16 : I 16=13)
    (hi17 : I 17=8) (hi19 : I 19=9) (hi20 : I 20=14)
    (hi21 : I 21=10) (hi22 : I 22=4) (hi23 : I 23=9) :
    False := by
  have eleven := history.previous
  have tenth := eleven.previous
  have prior := tenth.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have hSL := incoming.width_ji
  have h23S : 23<S := by omega
  have first := refine_fourteen_ten_nine_run_twelve_contact
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13
  obtain ⟨_saved,_hi14,hj14,_hh14,_hg14,_hf14,_he14,hi15,_tail⟩ := first
  have next := refine_sixteen_thirteen_next
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13 hi16
  obtain ⟨_hh17,_hg17,_hf17,_he17,_hir18,_hhr18,_hgr18,_hfr18,_her18,
    hi18,_following⟩ := next.2.2 hi17
  have hjl15 : DecimalDigits.carry j 15=1 := by
    change SevenColumn.carry (j 14) (DecimalDigits.carry j 14)=1
    rw [hj14]
    have hb := DecimalDigits.carry_bounded j S incoming.j_admissible.2.2.1
      14 (by omega)
    unfold SevenColumn.carry
    omega
  obtain ⟨hj15,hjl16⟩ := (postTenIncoming% tracked_growing_step) S L 15 1 8
    1 j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    hj14 hjl15 hi15
  obtain ⟨hj16,hjl17⟩ := (postTenIncoming% tracked_growing_step) S L 16 8 5
    (DecimalDigits.carry j (S-15)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 15 incoming.j_admissible)
    hj15 hjl16 hi16
  obtain ⟨hj17,hjl18⟩ := (postTenIncoming% tracked_growing_step) S L 17 5 3
    (DecimalDigits.carry j (S-16)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 16 incoming.j_admissible)
    hj16 hjl17 hi17
  obtain ⟨hj18,hjl19⟩ := (postTenIncoming% tracked_growing_step) S L 18 3 1
    (DecimalDigits.carry j (S-17)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 17 incoming.j_admissible)
    hj17 hjl18 hi18
  obtain ⟨hj19,hjl20⟩ := (postTenIncoming% tracked_growing_step) S L 19 1 8
    (DecimalDigits.carry j (S-18)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 18 incoming.j_admissible)
    hj18 hjl19 hi19

  obtain ⟨hj20,hjl21⟩ := (postTenIncoming% tracked_growing_step) S L 20 8 6
    (DecimalDigits.carry j (S-19)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 19 incoming.j_admissible)
    hj19 hjl20 hi20
  obtain ⟨hj21,hjl22⟩ := (postTenIncoming% tracked_growing_step) S L 21 6 4
    (DecimalDigits.carry j (S-20)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 20 incoming.j_admissible)
    hj20 hjl21 hi21
  have h22S : 22<S := by omega
  have hJI22 := (eThreeSevenFolded% growing_emission) j S 22
    incoming.j_admissible h22S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI22
  rw [incoming.map_ji 22 (by omega),hi22,hjl22,hj21] at hJI22
  have hJr21 := (eThreeSevenFolded% reverse_frame) j S 21
    incoming.j_admissible (by omega)
  simp only [Nat.reduceAdd] at hJr21
  rw [hj21] at hJr21
  have hJr22 := (eThreeSevenFolded% reverse_frame) j S 22
    incoming.j_admissible h22S
  simp only [Nat.reduceAdd] at hJr22
  have hj22bound : j 22<19 := by
    have hb := incoming.j_admissible.2.2.1 22 h22S
    omega
  have hb21 := (eThreeSevenFolded% port_bit) j S 21 incoming.j_admissible
  have hb22 := (eThreeSevenFolded% port_bit) j S 22 incoming.j_admissible
  have hb23 := (eThreeSevenFolded% port_bit) j S 23 incoming.j_admissible
  obtain ⟨hj22,hj22carry⟩ :=
    Actual196BSecondNongrowingRootOneLowReturnObstruction.growing_zero_balance
      4 (DecimalDigits.carry j (S-21)) (j 22)
      (DecimalDigits.carry j (S-22)) (DecimalDigits.carry j (S-23))
      hb21 hj22bound hb22 hb23 hJr21 hJI22 hJr22
  have hjl23 : DecimalDigits.carry j 23=DecimalDigits.carry j (S-22) := by
    change SevenColumn.carry (j 22) (DecimalDigits.carry j 22)=_
    rw [hjl22]
    exact hj22carry
  have hKS := incoming.width_qj
  have h22K : 22<K := by omega
  have h23K : 23<K := by omega
  have hj11 : j 11=8 := eleven.incoming_eleventh.1
  have hjl12 : DecimalDigits.carry j 12=0 := by
    change SevenColumn.carry (j 11) (DecimalDigits.carry j 11)=0
    rw [hj11]
    have hb := DecimalDigits.carry_bounded j S incoming.j_admissible.2.2.1
      11 (by omega)
    unfold SevenColumn.carry
    omega
  obtain ⟨hj12,hjl13⟩ := (postTenIncoming% tracked_growing_step)
    S L 12 8 6 0 j I incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    (by decide) hj11 hjl12 hi12
  obtain ⟨hj13,_hjl14⟩ := (postTenIncoming% tracked_growing_step)
    S L 13 6 4 (DecimalDigits.carry j (S-12)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 12 incoming.j_admissible)
    hj12 hjl13 hi13
  have hj12cases : j 12=6 ∨ j 12=15 := by
    have hb := (eThreeSevenFolded% port_bit) j S 12 incoming.j_admissible
    omega
  have hj13cases : j 13=4 ∨ j 13=13 := by
    have hb := (eThreeSevenFolded% port_bit) j S 13 incoming.j_admissible
    omega
  have hj15cases : j 15=8 ∨ j 15=17 := by
    have hb := (eThreeSevenFolded% port_bit) j S 15 incoming.j_admissible
    omega
  have hq15low : j 15=8 → q 15=1 ∨ q 15=3 ∨ q 15=10 ∨ q 15=12 := by
    intro hj15low
    exact (eightTenNinePrior% same_earlier_growing_fifteen_low) K S q j incoming.q_admissible hKS
      incoming.map_qj incoming.grow_q h22K
      (DecimalDigits.carry q (K-11))
      ((eThreeSevenFolded% port_bit) q K 11 incoming.q_admissible)
      eleven.source_eleventh.1 eleven.source_eleventh.2
      hj12cases hj13cases hj14 hj15low
  have finish_zero : j 22=0 → False := by
    intro hj22zero
    exact (eightTenNinePrior% same_second_growing_zero_tail_false) K S q j incoming.q_admissible hKS
      incoming.map_qj incoming.grow_q h22K hj14 hj15cases hq15low
      (by
        have hb := (eThreeSevenFolded% port_bit) j S 16 incoming.j_admissible
        omega)
      (by
        have hb := (eThreeSevenFolded% port_bit) j S 17 incoming.j_admissible
        omega)
      (by
        have hb := (eThreeSevenFolded% port_bit) j S 18 incoming.j_admissible
        omega)
      (by
        have hb := (eThreeSevenFolded% port_bit) j S 19 incoming.j_admissible
        omega)
      (by
        have hb := (eThreeSevenFolded% port_bit) j S 20 incoming.j_admissible
        omega)
      (by
        have hb := (eThreeSevenFolded% port_bit) j S 21 incoming.j_admissible
        omega)
      hj22zero
  have hr22one : DecimalDigits.carry j (S-22)=1 := by
    have choices : DecimalDigits.carry j (S-22)=0 ∨
        DecimalDigits.carry j (S-22)=1 := by omega
    rcases choices with hz0 | hz1
    · have hj22zero : j 22=0 := by
        simpa only [hz0,Nat.mul_zero,Nat.add_zero] using hj22
      exact False.elim (finish_zero hj22zero)
    · exact hz1
  have hj22nine : j 22=9 := by
    simpa only [hr22one,Nat.mul_one,Nat.zero_add] using hj22
  have hr23one : DecimalDigits.carry j (S-23)=1 := by
    rw [hj22nine,hr22one] at hJr22
    unfold SevenColumn.carry at hJr22
    omega
  have hJI23 := (eThreeSevenFolded% growing_emission) j S 23
    incoming.j_admissible h23S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI23
  rw [incoming.map_ji 23 (by omega),hi23,hjl23,hr22one,hj22nine,hr23one] at hJI23
  have hzero : SevenColumn.lowDigit 9 1=0 := by decide
  rw [hzero] at hJI23
  simp only [Nat.add_zero] at hJI23
  have hJr23 := (eThreeSevenFolded% reverse_frame) j S 23
    incoming.j_admissible h23S
  simp only [Nat.reduceAdd] at hJr23
  rw [hr23one] at hJr23
  have hj23bound : j 23<19 := by
    have h := incoming.j_admissible.2.2.1 23 h23S
    omega
  have hb24 := (eThreeSevenFolded% port_bit) j S 24 incoming.j_admissible
  have hj23 : j 23=18 := by
    unfold SevenColumn.lowDigit at hJI23
    unfold SevenColumn.carry at hJr23
    omega
  exact same_second_growing_nine_eighteen_false K S q j incoming.q_admissible hKS
    incoming.map_qj incoming.grow_q h23K hj14 hj15cases hq15low
    (by
      have hb := (eThreeSevenFolded% port_bit) j S 16 incoming.j_admissible
      omega)
    (by
      have hb := (eThreeSevenFolded% port_bit) j S 17 incoming.j_admissible
      omega)
    (by
      have hb := (eThreeSevenFolded% port_bit) j S 18 incoming.j_admissible
      omega)
    (by
      have hb := (eThreeSevenFolded% port_bit) j S 19 incoming.j_admissible
      omega)
    (by
      have hb := (eThreeSevenFolded% port_bit) j S 20 incoming.j_admissible
      omega)
    (by
      have hb := (eThreeSevenFolded% port_bit) j S 21 incoming.j_admissible
      omega)
    hj22nine hj23

theorem original_sixteen_thirteen_eight_fourteen_ten_excluded
    (tau W F t tI L N M V K0 W0 v : Nat)
    (gFinal final i h g f e a p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (frame : FirstGrowingActualFrame t L N M V v e a p c)
    (time0 : t+21=tau)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hi16 : columnSum i L 16=13)
    (hi17 : columnSum i L 17=8) :
    OriginalNineRunTwentySixExcludedHistory W t tI L N M V K0 W0 v
      i h g f e a p c s ∧
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum e L 16=9 ∧ columnSum e L 17=9 ∧ columnSum e L 18=9 ∧
    ∃ k, 19≤k ∧ k≤22 ∧ k+1<L ∧
      (columnSum i L k=10 ∨ columnSum i L k=14) ∧
      DecimalDigits.carry (columnSum i L) k=0 ∧
      DecimalDigits.carry (columnSum h L) k=1 ∧
      DecimalDigits.carry (columnSum g L) k=1 ∧
      DecimalDigits.carry (columnSum f L) k=1 ∧
      DecimalDigits.carry (columnSum i L) (L-k)=1 ∧
      DecimalDigits.carry (columnSum h L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
      (∀ m, 19≤m → m<k →
        columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
        columnSum f L m=9 ∧ columnSum e L m=9 ∧
        DecimalDigits.carry (columnSum e L) (L-m)=0)
      ∧ (columnSum i L k=14 → k≤22)
      ∧ (columnSum i L k=14 → k=20 ∨ k=22)
      ∧ (columnSum i L k=14 → k=20)
      ∧ (k=22 →
        columnSum i L 22=10 ∧ columnSum h L 22=0 ∧ columnSum g L 22=1 ∧
        columnSum f L 22≤4 ∧
        DecimalDigits.carry (columnSum i L) (L-23)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-23)=0 ∧
        columnSum i L 23≤4)
      ∧ (columnSum i L k=14 →
        9≤columnSum i L 21 ∧ columnSum i L 21≤11)
      ∧ (columnSum i L k=14 → columnSum i L 21=10 →
        columnSum i L 22=4 ∧
          (columnSum i L 23=9 ∨ columnSum i L 23=10))
      ∧ (columnSum i L k=14 → columnSum i L 21=10 →
        columnSum i L 23=9)
      ∧ (columnSum i L k=14 →
        columnSum i L 21=9 ∨ columnSum i L 21=11) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenTenNine.original_sixteen_thirteen_eight_fourteen_ten_nine
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16 hi17
  obtain ⟨bounded,kept,he16,he17,he18,k,hk19,hk22,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run,
    hfourteenBefore,heven,hfourteenTwenty,last,nextBound,previousSharpen,nineSharpen⟩ := old
  have sharpen : columnSum i L k=14 →
      columnSum i L 21=9 ∨ columnSum i L 21=11 := by
    intro hi20
    have next := nextBound hi20
    by_cases hi21 : columnSum i L 21=10
    · have hk20 := hfourteenTwenty hi20
      obtain ⟨hi22,_choices⟩ := previousSharpen hi20 hi21
      have hi23 := nineSharpen hi20 hi21
      subst k
      have witnesses := kept.2
      obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
        _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
        _hmapj,_hmapq,_hgrowj,_hgrowq,_incoming,_extension,ports,
        r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
        _head,_hguard,_ninth,_following,_hnext,_nextIncoming,_tenth,eleven⟩ := witnesses
      have base := ports.previous_remaining.previous.previous.1
      have twelve := refine_fifteen_e_three_twelve_seven_twelfth R K S L N M V v
        (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
        (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
        (columnSum a N) (columnSum p M) (columnSum c V)
        ba bb bc bd be bf bg bh x y z v0 w n (eleven hi7 hi8 hi9)
      have h21L : 21<L := hkL
      have hL22 : L≠22 := by
        intro hL
        have reflected := base.admissible_I.2.2.2.1 8 (by omega)
        have hindex : L-1-8=13 := by omega
        rw [hindex,hi8,hi13] at reflected
        omega
      have hL23 : L≠23 := by
        intro hL
        have reflected := base.admissible_I.2.2.2.1 9 (by omega)
        have hindex : L-1-9=13 := by omega
        rw [hindex,hi9,hi13] at reflected
        omega
      have hI11 : columnSum i L 11=9 :=
        (eleven hi7 hi8 hi9).incoming_eleventh.2.1
      have hL24 : L≠24 := by
        intro hL
        have reflected := base.admissible_I.2.2.2.1 11 (by omega)
        have hindex : L-1-11=12 := by omega
        rw [hindex,hI11,hi12] at reflected
        omega
      have hL25 : L≠25 := by
        intro hL
        have reflected := base.admissible_I.2.2.2.1 11 (by omega)
        have hindex : L-1-11=13 := by omega
        rw [hindex,hI11,hi13] at reflected
        omega
      have h25L : 25<L := by omega
      exact False.elim (same_incoming_fourteen_ten_nine_false R K S L N M V v
        (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
        (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
        (columnSum a N) (columnSum p M) (columnSum c V)
        ba bb bc bd be bf bg bh x y z v0 w n twelve h25L
        hi12 hi13 hi16 hi17 (run 19 (by decide) (by decide)).1
        hi20 hi21 hi22 hi23)
    · omega
  exact ⟨bounded,kept,he16,he17,he18,k,hk19,hk22,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run,
    hfourteenBefore,heven,hfourteenTwenty,last,nextBound,previousSharpen,nineSharpen,sharpen⟩

#print axioms original_sixteen_thirteen_eight_fourteen_ten_excluded

end Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenTenExclusion
