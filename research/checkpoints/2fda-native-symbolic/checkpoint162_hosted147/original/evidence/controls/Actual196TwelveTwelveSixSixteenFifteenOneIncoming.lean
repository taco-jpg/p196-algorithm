import Lean
import P196.Actual196FifteenZeroTwelveFivePositiveObstruction
import P196.CapActualThreeSevenSixNineSeventeenObstruction

/-!
The first surviving six-prefix [12,12,6,16,15,1] has two SAME actual
predecessors. The lower incoming first bit is excluded using the existing
[15,0,3] and [15,0,12,14] obstructions plus the positive-fifth extension.
The remaining source [15,9,12,5+9*c,2+9*x,8+9*y] is retained, not excluded.
-/
namespace Actual196TwelveTwelveSixSixteenFifteenOneIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FirstFamilyZeroSixthThirdRestriction
open Actual196FifteenZeroTwelveFivePositiveObstruction
open CapActualThreeSevenSixNineSeventeenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "firstPCapAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualThreeSevenSixNineSeventeenObstruction
    (`CapActualThreeSevenSixNineSeventeenObstruction ++ n.getId)))

private theorem image_six
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hmap : ∀ i, i<L → nextColumns q K i=columnSum d L i) :
    wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d L) 6 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
    [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5]
  rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
    hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega)]

private theorem first_prefix_nongrowing_source
    (s : List Nat) (h : NoOverflow [12,12,6,16,15,1] s 0 0) :
    s=[6,6,3,8,7,10] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=6 ∧ z0=0 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 12 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=6 ∧ z1=0 ∧ SevenColumn.carry A1 0=0 := by
    simpa using nongrowing_inverse_unique 12 A1 0 0 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=3 ∧ z2=0 ∧ SevenColumn.carry A2 0=0 := by
    simpa using nongrowing_inverse_unique 6 A2 0 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=8 ∧ z3=0 ∧ SevenColumn.carry A3 0=0 := by
    simpa using nongrowing_inverse_unique 16 A3 0 0 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨A4,z4,s5,hs4,hA4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 : A4=7 ∧ z4=1 ∧ SevenColumn.carry A4 0=0 := by
    simpa using nongrowing_inverse_unique 15 A4 0 0 z4
      (by decide) (by decide) (by decide) hA4 (by decide) hz4 hy4 he4
  rw [h4.2.2,h4.2.1] at tail4
  obtain ⟨A5,z5,s6,hs5,hA5,hz5,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  have h5 : A5=10 :=
    (nongrowing_inverse_unique 1 A5 0 1 z5
      (by decide) (by decide) (by decide) hA5 (by decide) hz5 hy5 he5).1
  have hs6 : s6=[] := by cases tail5 <;> rfl
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,h0.1,h1.1,h2.1,h3.1,h4.1,h5]
  all_goals rfl

private theorem six_six_three_nongrowing_source
    (s : List Nat) (h : NoOverflow [6,6,3] s 0 0) :
    s=[3,3,1] := by
  obtain ⟨A,z,s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=3 ∧ z=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 6 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,u,s2,hs1,hB,hu,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=3 ∧ u=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 6 B 0 0 u
      (by decide) (by decide) (by decide) hB (by decide) hu hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,v,s3,hs2,hC,hv,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=1 :=
    (nongrowing_inverse_unique 3 C 0 0 v
      (by decide) (by decide) (by decide) hC (by decide) hv hy2 he2).1
  have hs3 : s3=[] := by cases tail2 <;> rfl
  rw [hs0,hs1,hs2,hs3,h0.1,h1.1,h2]
  all_goals rfl

private theorem six_six_three_eight_seven_ten_growing_tail
    (s : List Nat)
    (h : OverflowTail [6,3,8,7,10] s 15 1 1) :
    ∃ a b c x y n,
      a<2 ∧ b<2 ∧ c<2 ∧ x<2 ∧ y<2 ∧ n<2 ∧ a≤b ∧
      s=[9*a,3+9*b,5+9*c,2+9*x,8+9*y] ∧
      SevenColumn.carry (8+9*y) n=y := by
  obtain ⟨A0,a,s1,hs0,hA0,ha,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨A1,b,s2,hs1,hA1,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  have h15 : SevenColumn.lowDigit 15 a=5+a := by
    unfold SevenColumn.lowDigit
    omega
  rw [h15] at he0
  have hres : 1=SevenColumn.lowDigit A0 1+a := by omega
  have h0 := (firstPCapAccepted% zero_residue_source) A0 a b hA0 ha hb hy1 hres
  have hab : a≤b := by
    by_cases ha0 : a=0
    · omega
    · have ha1 : a=1 := by omega
      have hy := hy1
      rw [h0.1,ha1] at hy
      unfold SevenColumn.carry at hy
      omega
  rw [h0.2,h0.1] at he1
  rw [h0.1] at hy1
  rw [h0.2] at tail1
  obtain ⟨A2,c,s3,hs2,hA2,hc,hy2,he2,tail2⟩ := overflow_uncons tail1
  have hyA : SevenColumn.carry (0+9*a) b=a := by
    simpa only [Nat.zero_add] using hy1
  have heA : 0+3=SevenColumn.lowDigit A1 a+SevenColumn.lowDigit (0+9*a) b := by
    simpa only [Nat.zero_add] using he1
  have h1 := growing_source_balance 0 3 a A1 b c
    (by decide) (by decide) ha hA1 hb hc hyA heA hy2
  rw [h1.2,h1.1] at he2
  rw [h1.1] at hy2
  rw [h1.2] at tail2
  obtain ⟨A3,x,s4,hs3,hA3,hx,hy3,he3,tail3⟩ := overflow_uncons tail2
  have h2 := growing_source_balance 3 5 b A2 c x
    (by decide) (by decide) hb hA2 hc hx hy2 he2 hy3
  rw [h2.2,h2.1] at he3
  rw [h2.1] at hy3
  rw [h2.2] at tail3
  obtain ⟨A4,y,s5,hs4,hA4,hy,hy4,he4,tail4⟩ := overflow_uncons tail3
  have h3 := growing_source_balance 5 2 c A3 x y
    (by decide) (by decide) hc hA3 hx hy hy3 he3 hy4
  rw [h3.2,h3.1] at he4
  rw [h3.1] at hy4
  have hnil : s5=[] := by cases tail4 <;> rfl
  have terminal : ∃ n, n<2 ∧ SevenColumn.carry A4 n=y := by
    cases tail4 with
    | nil hn => exact hn
  obtain ⟨n,hn,hy5⟩ := terminal
  have h4 := growing_source_balance 2 8 x A4 y n
    (by decide) (by decide) hx hA4 hy hn hy4 he4 hy5
  have hlast : SevenColumn.carry (8+9*y) n=y := by
    simpa only [h4.1] using hy5
  refine ⟨a,b,c,x,y,n,ha,hb,hc,hx,hy,hn,hab,?_,hlast⟩
  rw [hs0,hs1,hs2,hs3,hs4,hnil,h0.1,h1.1,h2.1,h3.1,h4.1]
  all_goals rfl

def FirstPIncomingHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 8≤L ∧
  wordPrefix (columnSum d L) 6=[12,12,6,16,15,1] ∧
  ∃ z K r J c x y n,
    Canonical (orbit 196 (t-1)) z K ∧ K=L ∧
    Canonical (orbit 196 ((t-1)-1)) r J ∧ 7≤J ∧ J+1=K ∧
    nextWidth (columnSum z K) K=L ∧
    nextWidth (columnSum r J) J=K ∧
    (∀ i, i<L → nextColumns (columnSum z K) K i=columnSum d L i) ∧
    (∀ i, i<K → nextColumns (columnSum r J) J i=columnSum z K i) ∧
    DecimalDigits.carry (columnSum z K) K=0 ∧
    DecimalDigits.carry (columnSum r J) J=1 ∧
    c<2 ∧ x<2 ∧ y<2 ∧ n<2 ∧
    wordPrefix (columnSum z K) 6=[6,6,3,8,7,10] ∧
    wordPrefix (columnSum r J) 6=[15,9,12,5+9*c,2+9*x,8+9*y] ∧
    NoOverflow [12,12,6,16,15,1] (wordPrefix (columnSum z K) 6) 0 0 ∧
    OverflowTail [6,3,8,7,10] (segment (columnSum r J) 1 5) 15 1 1 ∧
    SevenColumn.carry (columnSum r J 5) n=y ∧
    t-1<t ∧ (t-1)-1<t-1

theorem actual_first_p_incoming_history
    (t L : Nat) (d : Nat → Nat) (hL : 8≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[12,12,6,16,15,1]) :
    FirstPIncomingHistory t L d := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  obtain ⟨z,K,hz,hnextZ,hmapZ⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum z K
  have hqa : Admissible K q := canonical_admissible _ _ _ hz
  change nextWidth q K=L at hnextZ
  have hipZ := (image_six q K L d (by omega) hmapZ).trans hp
  have hheadZ : nextColumns q K 0=12 :=
    congrArg (fun xs : List Nat => xs.headD 0) hipZ
  have hng : DecimalDigits.carry q K=0 :=
    forward_head_gt_ten_nongrowing q K hqa (by omega)
  have hKL : K=L := by
    have hw := hnextZ
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
    rw [if_pos hng] at hw
    exact hw
  have hK8 : 8≤K := by omega
  have hno := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    q K 6 [12,12,6,16,15,1] hqa (by omega) hng hipZ
  have hpZ := first_prefix_nongrowing_source _ hno
  have htZ := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    (t-1) K z (by omega) hz
  obtain ⟨r,J,hr,hnextR,hmapR⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns (t-1) K z htZ hz
  let p := columnSum r J
  have hpa : Admissible J p := canonical_admissible _ _ _ hr
  change nextWidth p J=K at hnextR
  have hmaxR : K≤J+1 := by
    rw [←hnextR]
    unfold nextWidth
    split <;> omega
  have hJ : 7≤J := by omega
  have hipR := (image_six p J K z (by omega) hmapR).trans hpZ
  have hgrow : DecimalDigits.carry p J=1 := by
    by_cases hzero : DecimalDigits.carry p J=0
    · have hp3 : wordPrefix (nextColumns p J) 3=[6,6,3] :=
        congrArg (fun xs : List Nat => xs.take 3) hipR
      have hlocal := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
        p J 3 [6,6,3] hpa (by omega) hzero hp3
      have hbad := six_six_three_nongrowing_source _ hlocal
      exact False.elim ((firstPCapAccepted% actual_three_three_small_impossible)
        ((t-1)-1) J 1 r (by omega) (by decide) (by decide) hr hbad)
    · have hb := DecimalDigits.carry_bounded p J hpa.2.2.1 J (Nat.le_refl J)
      omega
  have hJK : J+1=K := by
    have hw := hnextR
    change (if DecimalDigits.carry p J=0 then J else J+1)=K at hw
    rw [if_neg (by omega)] at hw
    exact hw
  have hip4 : wordPrefix (nextColumns p J) 4=[6,6,3,8] :=
    congrArg (fun xs : List Nat => xs.take 4) hipR
  have hframe := growing_four_frame 6 6 3 8
    (by decide) (by decide) p J hpa (by omega) hgrow hip4
  have htail := actual_overflowTail p J 1 5 hpa (by decide) (by omega) hgrow
  have hidx : J-1+1=J := by omega
  rw [Nat.sub_self,hidx,hgrow] at htail
  change OverflowTail (segment (nextColumns p J) 1 5) (segment p 1 5)
    (p 0) (SevenColumn.carry (p 0) 0) 1 at htail
  have hrest := congrArg List.tail hipR
  change segment (nextColumns p J) 1 5=[6,3,8,7,10] at hrest
  have hhead : p 0=15 := hframe.1
  have hlow : SevenColumn.carry 15 0=1 := by decide
  rw [hrest,hhead,hlow] at htail
  obtain ⟨a,b,c,x,y,n,ha,hb,hc,hx,hy,hn,hab,hs,hlast⟩ :=
    six_six_three_eight_seven_ten_growing_tail _ htail
  have hpR : wordPrefix p 6=[15,9*a,3+9*b,5+9*c,2+9*x,8+9*y] := by
    change p 0::segment p 1 5=_
    rw [hhead,hs]
  have ha1 : a=1 := by
    by_cases ha0 : a=0
    · by_cases hb0 : b=0
      · have hbad : wordPrefix p 3=[15,0,3] := by
          have hp3 := congrArg (fun xs : List Nat => xs.take 3) hpR
          simpa only [ha0,hb0,Nat.mul_zero,Nat.add_zero] using hp3
        exact False.elim (actual_fifteen_zero_three_impossible
          ((t-1)-1) J r (by omega) hr hbad)
      · have hb1 : b=1 := by omega
        by_cases hc0 : c=0
        · have hbad : wordPrefix p 5=[15,0,12,5,2+9*x] := by
            have hp5 := congrArg (fun xs : List Nat => xs.take 5) hpR
            simpa only [ha0,hb1,hc0,Nat.mul_zero,Nat.mul_one,Nat.add_zero] using hp5
          exact False.elim (actual_fifteen_zero_twelve_five_positive_impossible
            ((t-1)-1) J (2+9*x) r (by omega) (by omega) hr hbad)
        · have hc1 : c=1 := by omega
          have hbad : wordPrefix p 4=[15,0,12,14] := by
            have hp4 := congrArg (fun xs : List Nat => xs.take 4) hpR
            simpa only [ha0,hb1,hc1,Nat.mul_zero,Nat.mul_one,Nat.add_zero] using hp4
          exact False.elim (actual_fifteen_zero_twelve_fourteen_impossible
            ((t-1)-1) J r (by omega) hr hbad)
    · omega
  have hb1 : b=1 := by omega
  have hfinal : wordPrefix p 6=[15,9,12,5+9*c,2+9*x,8+9*y] := by
    simpa only [ha1,hb1,Nat.mul_one] using hpR
  have hlastColumn : p 5=8+9*y :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hs
  have hterminal : SevenColumn.carry (p 5) n=y := by
    rw [hlastColumn]
    exact hlast
  exact ⟨hd,hL,hp,z,K,r,J,c,x,y,n,hz,hKL,hr,hJ,hJK,hnextZ,hnextR,
    hmapZ,hmapR,hng,hgrow,hc,hx,hy,hn,hpZ,hfinal,hno,htail,hterminal,
    (by omega),(by omega)⟩

end Actual196TwelveTwelveSixSixteenFifteenOneIncoming

#print axioms Actual196TwelveTwelveSixSixteenFifteenOneIncoming.actual_first_p_incoming_history
