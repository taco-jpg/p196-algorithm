import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenTenRestriction

/-!
Use the two already retained SAME growing maps Q to J to I. In the selected
I20=14, I21=10 continuation, the prior theorem retains I22=4 and I23=9 or10.
The new obstruction removes only I23=10. All previous records, the selected
exit witness, source-nine alternatives and actual maps remain unchanged.

The scalar backward port adapter reuses the accepted growing_source_balance
and growing_output_bounds APIs. The J15 through J22 tracking is the exact
prior tracked_growing_step scaffold, with no new generic arithmetic credit.
No new inverse search, earlier GrowingLow, shifted FirstHit or native result
is asserted by this source.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenTenNine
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

private theorem backward_growing_cell
    (A p u l v : Nat)
    (hA1 : 1≤A) (hA8 : A≤8) (hp : p<2)
    (hu : u<19) (hl : l<2)
    (he : v=SevenColumn.lowDigit (A+9*p) (SevenColumn.carry u l)+
      SevenColumn.lowDigit u p) :
    (A≤v+1 ∧ v≤A+10) ∧
      (∀ B, 1≤B → B≤8 → v=A+B →
        u=B+9*SevenColumn.carry u l) := by
  have hz : SevenColumn.carry u l<2 := by
    unfold SevenColumn.carry
    omega
  have hy : SevenColumn.carry (A+9*p) (SevenColumn.carry u l)=p := by
    unfold SevenColumn.carry
    omega
  have he' : v=SevenColumn.lowDigit u p+
      SevenColumn.lowDigit (A+9*p) (SevenColumn.carry u l) := by omega
  refine ⟨Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
    A p v u (SevenColumn.carry u l) hp hz hy he',?_⟩
  intro B hB1 hB8 hv
  have hvalue : A+B=SevenColumn.lowDigit u p+
      SevenColumn.lowDigit (A+9*p) (SevenColumn.carry u l) := by omega
  exact (Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
    A B p u (SevenColumn.carry u l) l hB1 hB8 hp hu hz hl
    hy hvalue rfl).1

private theorem same_backward_growing_cell
    (K S k A p : Nat) (q j : Nat → Nat)
    (hq : Admissible K q) (hKS : K+1=S)
    (hmap : ∀ i, i<S → nextColumns q K i=j i)
    (hmode : DecimalDigits.carry q K=1)
    (hk0 : 0<k) (hk : k<K)
    (hA1 : 1≤A) (hA8 : A≤8) (hp : p<2)
    (hvalue : q k=A+9*p) :
    (A≤j k+1 ∧ j k≤A+10) ∧
      (∀ B, 1≤B → B≤8 → j k=A+B →
        q (k-1)=B+9*DecimalDigits.carry q k) ∧
      j k=SevenColumn.lowDigit (A+9*p)
        (SevenColumn.carry (q (k-1)) (DecimalDigits.carry q (k-1)))+
        SevenColumn.lowDigit (q (k-1)) p := by
  have hbNext := (eThreeSevenFolded% port_bit) q K (k+1) hq
  have hreverse := (eThreeSevenFolded% reverse_frame) q K k hq hk
  rw [hvalue] at hreverse
  have hback : DecimalDigits.carry q (K-k)=p := by
    unfold SevenColumn.carry at hreverse
    omega
  have hlower : DecimalDigits.carry q k=
      SevenColumn.carry (q (k-1)) (DecimalDigits.carry q (k-1)) := by
    have hstep : DecimalDigits.carry q (k-1+1)=
        SevenColumn.carry (q (k-1)) (DecimalDigits.carry q (k-1)) := rfl
    simpa only [show k-1+1=k by omega] using hstep
  have he := (eThreeSevenFolded% growing_emission) q K k hq hk hk0 hmode
  rw [hmap k (by omega),hvalue,hback,hlower] at he
  have hu : q (k-1)<19 := by
    have hb := hq.2.2.1 (k-1) (by omega)
    omega
  have hl : DecimalDigits.carry q (k-1)<2 :=
    Nat.lt_succ_of_le (DecimalDigits.carry_bounded q K hq.2.2.1 (k-1) (by omega))
  obtain ⟨bounds,shape⟩ := backward_growing_cell A p (q (k-1))
    (DecimalDigits.carry q (k-1)) (j k) hA1 hA8 hp hu hl he
  refine ⟨bounds,?_,he⟩
  intro B hB1 hB8 hv
  simpa only [hlower] using shape B hB1 hB8 hv

private theorem zero_output_previous_two
    (u v w l m n p z r j : Nat)
    (hu : u<19) (hv : v<19) (_hw : w<19)
    (hl : l<2) (hm : m<2) (hn : n<2)
    (_hp : p<2) (hz : z<2) (_hr : r<2)
    (hnext1 : SevenColumn.carry u l=m)
    (hnext2 : SevenColumn.carry v m=n)
    (hreverse1 : SevenColumn.carry v z=p)
    (hreverse2 : SevenColumn.carry w r=z)
    (hj : j=4 ∨ j=13)
    (he1 : j=SevenColumn.lowDigit v m+SevenColumn.lowDigit u p)
    (he2 : 0=SevenColumn.lowDigit w n+SevenColumn.lowDigit v z) :
    u=3 ∨ u=4 ∨ u=12 ∨ u=13 := by
  have hzero : SevenColumn.lowDigit v z=0 := by omega
  have reverse_zero_balance : v+z=10*p := by
    have hs := Nat.mod_add_div (v+z) 10
    change SevenColumn.lowDigit v z+10*SevenColumn.carry v z=v+z at hs
    simpa only [hzero,hreverse1,Nat.zero_add] using hs.symm
  have hcases : v=0 ∨ v=9 ∨ v=10 := by
    unfold SevenColumn.lowDigit at hzero
    omega
  have carry_bounds (x b c : Nat) (hc : SevenColumn.carry x b=c) :
      10*c≤x+b ∧ x+b<10*c+10 := by
    have hdiv : (x+b)/10=c := hc
    have hsplit := Nat.mod_add_div (x+b) 10
    rw [hdiv] at hsplit
    have hmod : (x+b)%10<10 := Nat.mod_lt _ (by decide)
    clear hc hdiv
    omega
  have hn1 := carry_bounds u l m hnext1
  have hn2 := carry_bounds v m n hnext2
  have hr1 := carry_bounds v z p hreverse1
  have hr2 := carry_bounds w r z hreverse2
  have hlowu : SevenColumn.lowDigit u p<10 := Nat.mod_lt _ (by decide)
  have hsplitu : SevenColumn.lowDigit u p+10*((u+p)/10)=u+p :=
    Nat.mod_add_div (u+p) 10
  have hsplitv : SevenColumn.lowDigit v m+10*n=v+m := by
    have hs := Nat.mod_add_div (v+m) 10
    change SevenColumn.lowDigit v m+10*SevenColumn.carry v m=v+m at hs
    rw [hnext2] at hs
    exact hs
  have huq : (u+p)/10=0 ∨ (u+p)/10=1 := by omega
  have hm01 : m=0 ∨ m=1 := by omega
  clear hnext1 hnext2 hreverse1 hreverse2 carry_bounds
  rcases hcases with rfl | rfl | rfl <;>
    rcases hm01 with rfl | rfl <;>
    rcases hj with hj | hj <;>
    rcases huq with huq | huq <;>
    rw [huq] at hsplitu <;>
    omega

private theorem seventeen_base_seven_previous_nine
    (p u l : Nat) (hp : p<2) (hu : u<19) (hl : l<2)
    (he : 17=SevenColumn.lowDigit (7+9*p) (SevenColumn.carry u l)+
      SevenColumn.lowDigit u p) :
    u=9 ∧ l=1 := by
  have hq : SevenColumn.carry u l<2 := by
    unfold SevenColumn.carry
    omega
  have hhead :
      SevenColumn.lowDigit (7+9*p) (SevenColumn.carry u l)+p=
        7+SevenColumn.carry u l := by
    unfold SevenColumn.lowDigit
    omega
  have htail : SevenColumn.lowDigit u p<10 := Nat.mod_lt _ (by decide)
  have hp0 : p=0 := by omega
  have hq1 : SevenColumn.carry u l=1 := by omega
  have hlow : SevenColumn.lowDigit u p=9 := by omega
  rw [hp0] at hlow
  have hu9 : u=9 := by
    unfold SevenColumn.lowDigit at hlow
    omega
  have hl1 : l=1 := by
    rw [hu9] at hq1
    unfold SevenColumn.carry at hq1
    omega
  exact ⟨hu9,hl1⟩

private theorem three_base_four_previous_nine
    (p u l : Nat) (hp : p<2) (hu : u<19) (hl : l<2)
    (he : 3=SevenColumn.lowDigit (4+9*p) (SevenColumn.carry u l)+
      SevenColumn.lowDigit u p) :
    u=9 ∧ l=0 := by
  have hq : SevenColumn.carry u l<2 := by
    unfold SevenColumn.carry
    omega
  have hhead :
      SevenColumn.lowDigit (4+9*p) (SevenColumn.carry u l)+p=
        4+SevenColumn.carry u l := by
    unfold SevenColumn.lowDigit
    omega
  have hp1 : p=1 := by omega
  have hq0 : SevenColumn.carry u l=0 := by omega
  have hlow : SevenColumn.lowDigit u p=0 := by omega
  rw [hp1] at hlow
  have hu9 : u=9 := by
    unfold SevenColumn.lowDigit at hlow
    omega
  have hl0 : l=0 := by
    rw [hu9] at hq0
    unfold SevenColumn.carry at hq0
    omega
  exact ⟨hu9,hl0⟩

private theorem fifteen_after_five_source_nine
    (p u z r : Nat) (hp : p<2) (hu : u<19) (hz : z<2) (hr : r<2)
    (he : 15=SevenColumn.lowDigit u p+SevenColumn.lowDigit (5+9*p) z)
    (hreverse : SevenColumn.carry u r=z) :
    u=9 ∧ p=0 ∧ z=1 ∧ r=1 := by
  have hhead : SevenColumn.lowDigit (5+9*p) z+p=5+z := by
    unfold SevenColumn.lowDigit
    omega
  have htail : SevenColumn.lowDigit u p<10 := Nat.mod_lt _ (by decide)
  have hp0 : p=0 := by omega
  have hz1 : z=1 := by omega
  have hlow : SevenColumn.lowDigit u p=9 := by omega
  rw [hp0] at hlow
  have hu9 : u=9 := by
    unfold SevenColumn.lowDigit at hlow
    omega
  have hr1 : r=1 := by
    rw [hu9,hz1] at hreverse
    unfold SevenColumn.carry at hreverse
    omega
  exact ⟨hu9,hp0,hz1,hr1⟩

private theorem same_earlier_growing_fifteen_low
    (K S : Nat) (q j : Nat → Nat)
    (hq : Admissible K q) (hKS : K+1=S)
    (hmap : ∀ i, i<S → nextColumns q K i=j i)
    (hmode : DecimalDigits.carry q K=1) (h22K : 22<K)
    (p : Nat) (hp : p<2)
    (hq11 : q 11=5+9*p) (hl12 : DecimalDigits.carry q 12=p)
    (h12 : j 12=6 ∨ j 12=15) (h13 : j 13=4 ∨ j 13=13)
    (h14 : j 14=10) (h15 : j 15=8) :
    q 15=1 ∨ q 15=3 ∨ q 15=10 ∨ q 15=12 := by
  have hb15 := (eThreeSevenFolded% port_bit) q K 15 hq
  rcases h12 with hj12 | hj12
  · obtain ⟨hq12,hl13⟩ := (postTenIncoming% tracked_growing_step)
      K S 12 5 1 p q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
      hp hq11 hl12 hj12
    have he13 := (eThreeSevenFolded% growing_emission) q K 13 hq
      (by omega) (by decide) hmode
    simp only [Nat.reduceSub] at he13
    rw [hmap 13 (by omega),hq12,hl13] at he13
    have hr12 := (eThreeSevenFolded% reverse_frame) q K 12 hq (by omega)
    simp only [Nat.reduceAdd] at hr12
    rw [hq12] at hr12
    have bounds := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      1 (DecimalDigits.carry q (K-12)) (j 13) (q 13)
      (DecimalDigits.carry q (K-13))
      ((eThreeSevenFolded% port_bit) q K 12 hq)
      ((eThreeSevenFolded% port_bit) q K 13 hq) hr12 he13
    have hj13 : j 13=4 := by omega
    obtain ⟨hq13,hl14⟩ := (postTenIncoming% tracked_growing_step)
      K S 13 1 3 (DecimalDigits.carry q (K-12)) q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
      ((eThreeSevenFolded% port_bit) q K 12 hq) hq12 hl13 hj13
    obtain ⟨hq14,hl15⟩ := (postTenIncoming% tracked_growing_step)
      K S 14 3 7 (DecimalDigits.carry q (K-13)) q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
      ((eThreeSevenFolded% port_bit) q K 13 hq) hq13 hl14 h14
    obtain ⟨hq15,_hl16⟩ := (postTenIncoming% tracked_growing_step)
      K S 15 7 1 (DecimalDigits.carry q (K-14)) q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
      ((eThreeSevenFolded% port_bit) q K 14 hq) hq14 hl15 h15
    omega
  · have he12 := (eThreeSevenFolded% growing_emission) q K 12 hq
      (by omega) (by decide) hmode
    simp only [Nat.reduceSub] at he12
    rw [hmap 12 (by omega),hj12,hq11,hl12] at he12
    have hr12 := (eThreeSevenFolded% reverse_frame) q K 12 hq (by omega)
    simp only [Nat.reduceAdd] at hr12
    have hq12bound : q 12<19 := by
      have h := hq.2.2.1 12 (by omega)
      omega
    obtain ⟨hq12,hp0,_hr12,hr13⟩ := fifteen_after_five_source_nine
      p (q 12) (DecimalDigits.carry q (K-12)) (DecimalDigits.carry q (K-13))
      hp hq12bound ((eThreeSevenFolded% port_bit) q K 12 hq)
      ((eThreeSevenFolded% port_bit) q K 13 hq) he12 hr12
    have hl13 : DecimalDigits.carry q 13=0 := by
      change SevenColumn.carry (q 12) (DecimalDigits.carry q 12)=0
      rw [hq12,hl12,hp0]
      decide
    have he13 := (eThreeSevenFolded% growing_emission) q K 13 hq
      (by omega) (by decide) hmode
    simp only [Nat.reduceSub] at he13
    rw [hmap 13 (by omega),hq12,hl13,hr13] at he13
    simp only [show SevenColumn.lowDigit 9 1=0 by decide,Nat.add_zero] at he13
    have hsmall : SevenColumn.lowDigit (q 13) 0<10 := Nat.mod_lt _ (by decide)
    have hj13 : j 13=4 := by omega
    have hrev13 := (eThreeSevenFolded% reverse_frame) q K 13 hq (by omega)
    simp only [Nat.reduceAdd] at hrev13
    rw [hr13] at hrev13
    have hq13 : q 13=14 := by
      have bound := hq.2.2.1 13 (by omega)
      have bit := (eThreeSevenFolded% port_bit) q K 14 hq
      rw [hj13] at he13
      unfold SevenColumn.lowDigit at he13
      unfold SevenColumn.carry at hrev13
      omega
    have hl14 : DecimalDigits.carry q 14=1 := by
      change SevenColumn.carry (q 13) (DecimalDigits.carry q 13)=1
      rw [hq13,hl13]
      decide
    obtain ⟨hq14,hl15⟩ := (postTenIncoming% tracked_growing_step)
      K S 14 5 5 1 q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) hq13 hl14 h14
    obtain ⟨hq15,_hl16⟩ := (postTenIncoming% tracked_growing_step)
      K S 15 5 3 (DecimalDigits.carry q (K-14)) q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
      ((eThreeSevenFolded% port_bit) q K 14 hq) hq14 hl15 h15
    omega

private theorem same_second_growing_zero_tail_false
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
    (h21 : j 21=4 ∨ j 21=13)
    (h22 : j 22=0) : False := by
  have hb : ∀ k, k≤22 → DecimalDigits.carry q k<2 := by
    intro k hk
    exact Nat.lt_succ_of_le (DecimalDigits.carry_bounded q K hq.2.2.1 k (by omega))
  have hqBound : ∀ k, k≤22 → q k<19 := by
    intro k hk
    have h := hq.2.2.1 k (by omega)
    omega
  have he21 := (eThreeSevenFolded% growing_emission) q K 21 hq
    (by omega) (by decide) hmode
  simp only [Nat.reduceSub] at he21
  rw [hmap 21 (by omega)] at he21
  have he22 := (eThreeSevenFolded% growing_emission) q K 22 hq
    h22K (by decide) hmode
  simp only [Nat.reduceSub] at he22
  rw [hmap 22 (by omega),h22] at he22
  have hr21 := (eThreeSevenFolded% reverse_frame) q K 21 hq (by omega)
  have hr22 := (eThreeSevenFolded% reverse_frame) q K 22 hq h22K
  simp only [Nat.reduceAdd] at hr21 hr22
  have hchoices := zero_output_previous_two
    (q 20) (q 21) (q 22)
    (DecimalDigits.carry q 20) (DecimalDigits.carry q 21)
    (DecimalDigits.carry q 22) (DecimalDigits.carry q (K-21))
    (DecimalDigits.carry q (K-22)) (DecimalDigits.carry q (K-23)) (j 21)
    (hqBound 20 (by decide)) (hqBound 21 (by decide)) (hqBound 22 (by decide))
    (hb 20 (by decide)) (hb 21 (by decide)) (hb 22 (by decide))
    ((eThreeSevenFolded% port_bit) q K 21 hq)
    ((eThreeSevenFolded% port_bit) q K 22 hq)
    ((eThreeSevenFolded% port_bit) q K 23 hq)
    rfl rfl hr21 hr22 h21 he21 he22
  have start :
      (∃ p, p<2 ∧ q 20=3+9*p) ∨ (∃ p, p<2 ∧ q 20=4+9*p) := by
    rcases hchoices with h3 | h4 | h12 | h13
    · exact Or.inl ⟨0,by decide,h3⟩
    · exact Or.inr ⟨0,by decide,h4⟩
    · exact Or.inl ⟨1,by decide,h12⟩
    · exact Or.inr ⟨1,by decide,h13⟩
  rcases start with first | second
  · obtain ⟨p,hp,hq20⟩ := first
    have s20 := same_backward_growing_cell K S 20 3 p q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) hp hq20
    have hj20 : j 20=6 := by have h := s20.1.2; omega
    have hq19 : q 19=3+9*DecimalDigits.carry q 20 :=
      s20.2.1 3 (by decide) (by decide) (by omega)
    have s19 := same_backward_growing_cell K S 19 3
      (DecimalDigits.carry q 20) q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (hb 20 (by decide)) hq19
    have hj19 : j 19=8 := by have h := s19.1.2; omega
    have hq18 : q 18=5+9*DecimalDigits.carry q 19 :=
      s19.2.1 5 (by decide) (by decide) (by omega)
    have s18 := same_backward_growing_cell K S 18 5
      (DecimalDigits.carry q 19) q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (hb 19 (by decide)) hq18
    have hj18 : j 18=10 := by have h := s18.1.1; omega
    have hq17 : q 17=5+9*DecimalDigits.carry q 18 :=
      s18.2.1 5 (by decide) (by decide) (by omega)
    have s17 := same_backward_growing_cell K S 17 5
      (DecimalDigits.carry q 18) q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (hb 18 (by decide)) hq17
    have hj17 : j 17=12 := by have h := s17.1.1; omega
    have hq16 : q 16=7+9*DecimalDigits.carry q 17 :=
      s17.2.1 7 (by decide) (by decide) (by omega)
    have s16 := same_backward_growing_cell K S 16 7
      (DecimalDigits.carry q 17) q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (hb 17 (by decide)) hq16
    have hj16 : j 16=14 := by have h := s16.1.1; omega
    have hq15 : q 15=7+9*DecimalDigits.carry q 16 :=
      s16.2.1 7 (by decide) (by decide) (by omega)
    have s15 := same_backward_growing_cell K S 15 7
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
    obtain ⟨hq14,hl14⟩ := seventeen_base_seven_previous_nine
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
    have s20 := same_backward_growing_cell K S 20 4 p q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) hp hq20
    have hj20 : j 20=6 := by have h := s20.1.2; omega
    have hq19 : q 19=2+9*DecimalDigits.carry q 20 :=
      s20.2.1 2 (by decide) (by decide) (by omega)
    have s19 := same_backward_growing_cell K S 19 2
      (DecimalDigits.carry q 20) q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (hb 20 (by decide)) hq19
    have hj19 : j 19=8 := by have h := s19.1.2; omega
    have hq18 : q 18=6+9*DecimalDigits.carry q 19 :=
      s19.2.1 6 (by decide) (by decide) (by omega)
    have s18 := same_backward_growing_cell K S 18 6
      (DecimalDigits.carry q 19) q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (hb 19 (by decide)) hq18
    have hj18 : j 18=10 := by have h := s18.1.1; omega
    have hq17 : q 17=4+9*DecimalDigits.carry q 18 :=
      s18.2.1 4 (by decide) (by decide) (by omega)
    have s17 := same_backward_growing_cell K S 17 4
      (DecimalDigits.carry q 18) q j hq hKS hmap hmode
      (by decide) (by omega) (by decide) (by decide) (hb 18 (by decide)) hq17
    rcases h17 with hj17 | hj17
    · have he17 : 3=SevenColumn.lowDigit (4+9*DecimalDigits.carry q 18)
          (SevenColumn.carry (q 16) (DecimalDigits.carry q 16))+
          SevenColumn.lowDigit (q 16) (DecimalDigits.carry q 18) := by
        simpa only [hj17,Nat.reduceSub] using s17.2.2
      obtain ⟨hq16,hl16⟩ := three_base_four_previous_nine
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
      have s16 := same_backward_growing_cell K S 16 8
        (DecimalDigits.carry q 17) q j hq hKS hmap hmode
        (by decide) (by omega) (by decide) (by decide) (hb 17 (by decide)) hq16
      have hj16 : j 16=14 := by have h := s16.1.1; omega
      have hq15 : q 15=6+9*DecimalDigits.carry q 16 :=
        s16.2.1 6 (by decide) (by decide) (by omega)
      have s15 := same_backward_growing_cell K S 15 6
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

private theorem same_incoming_fourteen_ten_ten_false
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hwide : 24<L)
    (hi12 : I 12=14) (hi13 : I 13=10) (hi16 : I 16=13)
    (hi17 : I 17=8) (hi19 : I 19=9) (hi20 : I 20=14)
    (hi21 : I 21=10) (hi22 : I 22=4) (hi23 : I 23=10) :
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
  have hJI23 := (eThreeSevenFolded% growing_emission) j S 23
    incoming.j_admissible h23S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI23
  rw [incoming.map_ji 23 (by omega),hjl23,hj22] at hJI23
  rw [hj22] at hJr22
  rw [hi23] at hJI23
  have hr22zero : DecimalDigits.carry j (S-22)=0 := by
    have cases : DecimalDigits.carry j (S-22)=0 ∨
        DecimalDigits.carry j (S-22)=1 := by omega
    rcases cases with hz0 | hz1
    · exact hz0
    · rw [hz1] at hJI23 hJr22
      have hr23one : DecimalDigits.carry j (S-23)=1 := by
        unfold SevenColumn.carry at hJr22
        omega
      rw [hr23one] at hJI23
      have hz : SevenColumn.lowDigit (0+9*1) 1=0 := by decide
      rw [hz] at hJI23
      have hmod : SevenColumn.lowDigit (j 23) 1<10 := Nat.mod_lt _ (by decide)
      omega
  have hj22zero : j 22=0 := by
    simpa only [hr22zero,Nat.mul_zero,Nat.add_zero] using hj22
  have hKS := incoming.width_qj
  have h22K : 22<K := by omega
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
    exact same_earlier_growing_fifteen_low K S q j incoming.q_admissible hKS
      incoming.map_qj incoming.grow_q h22K
      (DecimalDigits.carry q (K-11))
      ((eThreeSevenFolded% port_bit) q K 11 incoming.q_admissible)
      eleven.source_eleventh.1 eleven.source_eleventh.2
      hj12cases hj13cases hj14 hj15low
  exact same_second_growing_zero_tail_false K S q j incoming.q_admissible hKS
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

theorem original_sixteen_thirteen_eight_fourteen_ten_nine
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
        columnSum i L 23=9) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenTenRestriction.original_sixteen_thirteen_eight_fourteen_ten
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16 hi17
  obtain ⟨bounded,kept,he16,he17,he18,k,hk19,hk22,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run,
    hfourteenBefore,heven,hfourteenTwenty,last,nextBound,previousSharpen⟩ := old
  have sharpen : columnSum i L k=14 → columnSum i L 21=10 →
      columnSum i L 23=9 := by
    intro hi20 hi21
    have hk20 := hfourteenTwenty hi20
    obtain ⟨hi22,choices⟩ := previousSharpen hi20 hi21
    rcases choices with nine | ten
    · exact nine
    · subst k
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
      have h24L : 24<L := by omega
      exact False.elim (same_incoming_fourteen_ten_ten_false R K S L N M V v
        (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
        (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
        (columnSum a N) (columnSum p M) (columnSum c V)
        ba bb bc bd be bf bg bh x y z v0 w n twelve h24L
        hi12 hi13 hi16 hi17 (run 19 (by decide) (by decide)).1
        hi20 hi21 hi22 ten)
  exact ⟨bounded,kept,he16,he17,he18,k,hk19,hk22,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run,
    hfourteenBefore,heven,hfourteenTwenty,last,nextBound,previousSharpen,sharpen⟩

end Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenTenNine

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenTenNine.original_sixteen_thirteen_eight_fourteen_ten_nine
