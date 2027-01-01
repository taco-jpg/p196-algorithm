import Lean
import P196.Actual196FourZeroEightOneSixteenThreeObstruction
import P196.Actual196TwelveTwelveLowerBitUpperFifthAncestry

/-!
The same actual head-fifteen source has two further actual predecessors.
The third-column lower alternative is excluded using those same maps.
Every old upper-fifth witness, source-nine alternative, and age is retained.
-/
namespace Actual196TwelveTwelveUpperFifthThirdOneAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196ThreeLargeSecondObstruction
open Actual196FourZeroEightOneSixteenThreeObstruction
open Actual196TwelveTwelveLowerBitUpperFifthAncestry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "upperThirdAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwelveTwelveLowFifthRestriction
    (`Actual196TwelveTwelveLowFifthRestriction ++ n.getId)))

macro "upperThirdPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwelveTwelveLowerBitUpperFifthAncestry
    (`Actual196TwelveTwelveLowerBitUpperFifthAncestry ++ n.getId)))

private theorem seven_ten_nongrowing_head
    (v w : Nat) (s : List Nat)
    (h : NoOverflow [7,10,v,w] s 0 0) :
    ∃ rest, s=3::15::rest := by
  obtain ⟨A,z,s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=3 ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 7 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,u,s2,hs1,hB,hu,hy1,he1,_tail1⟩ := nongrowing_uncons tail0
  have h1 : B=15 ∧ u=0 ∧ SevenColumn.carry B 0=1 := by
    simpa using nongrowing_inverse_unique 10 B 0 1 u
      (by decide) (by decide) (by decide) hB (by decide) hu hy1 he1
  refine ⟨s2,?_⟩
  rw [hs0,hs1,h0.1,h1.1]

theorem actual_seven_ten_growing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[7,10]) :
    ∃ e K,
      Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 2=[16,12] ∧ t-1<t := by
  have h0 : columnSum d L 0=7 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 : columnSum d L 1=10 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hp4 : wordPrefix (columnSum d L) 4=
      [7,10,columnSum d L 2,columnSum d L 3] := by
    rw [prefix_four,h0,h1]
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hK : 5≤K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp4
  have ho : DecimalDigits.carry q K=1 := by
    by_cases hz : DecimalDigits.carry q K=0
    · have hno := nongrowing_prefix q K 4
        [7,10,columnSum d L 2,columnSum d L 3] ha (by omega) hz hip
      obtain ⟨rest,hs⟩ := seven_ten_nongrowing_head
        (columnSum d L 2) (columnSum d L 3) (wordPrefix q 4) hno
      have hp2 := congrArg (fun xs : List Nat => xs.take 2) hs
      change wordPrefix (columnSum e K) 2=[3,15] at hp2
      exact False.elim (actual_three_large_second_impossible
        (t-1) K 15 e (by omega) (by decide) he hp2)
    · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  have hKL : K+1=L := by simpa [nextWidth,ho] using hw
  have hframe := growing_four_frame 7 10
    (columnSum d L 2) (columnSum d L 3)
    (by decide) (by decide) q K ha (by omega) ho hip
  obtain ⟨A,z,_s1,hs0,hA,hz,hy,hemit,tail0⟩ := overflow_uncons hframe.2
  obtain ⟨r,hr,hreverse⟩ := tail0.outer_carry
  have hbal := growing_source_balance 7 3 1 A z r
    (by decide) (by decide) (by decide) hA hz hr hy hemit hreverse
  have hq1 : q 1=A :=
    congrArg (fun xs : List Nat => xs.headD 0) hs0
  have hsource : wordPrefix q 2=[16,3+9*z] := by
    change [q 0,q 1]=_
    rw [hframe.1,hq1,hbal.1]
  have hz1 : z=1 := by
    by_cases hz0 : z=0
    · have hpbad : wordPrefix (columnSum e K) 2=[16,3] := by
        simpa only [hz0,Nat.mul_zero,Nat.add_zero] using hsource
      exact False.elim (actual_sixteen_three_width_five_impossible
        (t-1) K e hK he hpbad)
    · omega
  have hfinal : wordPrefix (columnSum e K) 2=[16,12] := by
    simpa only [hz1,Nat.mul_one] using hsource
  exact ⟨e,K,he,hK,hKL,hw,hcols,ho,hfinal,(by omega)⟩

private theorem fifteen_zero_nongrowing_head
    (v w : Nat) (s : List Nat)
    (h : NoOverflow [15,0,v,w] s 0 0) :
    ∃ rest, s=7::10::rest := by
  obtain ⟨A,z,s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=7 ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 15 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,u,s2,hs1,hB,hu,hy1,he1,_tail1⟩ := nongrowing_uncons tail0
  have h1 := (upperThirdAccepted% nongrowing_zero_reverse_one) B u hB hu hy1 he1
  refine ⟨s2,?_⟩
  rw [hs0,hs1,h0.1,h1.1]

def FifteenZeroTwoPredecessorHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 6≤L ∧
  wordPrefix (columnSum d L) 2=[15,0] ∧
  ∃ u K e J,
    Canonical (orbit 196 (t-1)) u K ∧
    Canonical (orbit 196 ((t-1)-1)) e J ∧
    K=L ∧ J+1=K ∧ 5≤J ∧
    nextWidth (columnSum u K) K=L ∧
    nextWidth (columnSum e J) J=K ∧
    (∀ i, i<L → nextColumns (columnSum u K) K i=columnSum d L i) ∧
    (∀ i, i<K → nextColumns (columnSum e J) J i=columnSum u K i) ∧
    DecimalDigits.carry (columnSum u K) K=0 ∧
    DecimalDigits.carry (columnSum e J) J=1 ∧
    wordPrefix (columnSum u K) 2=[7,10] ∧
    wordPrefix (columnSum e J) 2=[16,12] ∧
    t-1<t ∧ (t-1)-1<t-1

theorem actual_fifteen_zero_two_predecessor_history
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[15,0]) :
    FifteenZeroTwoPredecessorHistory t L d := by
  have h0 : columnSum d L 0=15 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 : columnSum d L 1=0 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hp4 : wordPrefix (columnSum d L) 4=
      [15,0,columnSum d L 2,columnSum d L 3] := by
    rw [prefix_four,h0,h1]
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨u,K,hu,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum u K
  have ha : Admissible K q := canonical_admissible _ _ _ hu
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hK : 4≤K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp4
  have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
  change nextColumns q K 0=15 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K=L := by simpa [nextWidth,ho] using hw
  have hno := nongrowing_prefix q K 4
    [15,0,columnSum d L 2,columnSum d L 3] ha hK ho hip
  obtain ⟨rest,hs⟩ := fifteen_zero_nongrowing_head
    (columnSum d L 2) (columnSum d L 3) (wordPrefix q 4) hno
  have hup := congrArg (fun xs : List Nat => xs.take 2) hs
  change wordPrefix (columnSum u K) 2=[7,10] at hup
  obtain ⟨e,J,he,hJ,hJK,hwe,hcolse,hgrow,hep,hagee⟩ :=
    actual_seven_ten_growing_predecessor (t-1) K u (by omega) hu hup
  exact ⟨hd,hL,hp,u,K,e,J,hu,he,hKL,hJK,hJ,hw,hwe,hcols,hcolse,
    ho,hgrow,hup,hep,(by omega),hagee⟩

private theorem nongrowing_nine_zero_zero_source
    (A z : Nat) (hz : z<2)
    (hy : SevenColumn.carry A z=0)
    (he : 9=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    A=4 ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
  have hsum : A+z<10 := by
    unfold SevenColumn.carry at hy
    omega
  have hA : A<10 := by omega
  have hm0 : SevenColumn.lowDigit A 0=A := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero] using Nat.mod_eq_of_lt hA
  have hmz : SevenColumn.lowDigit A z=A+z :=
    Nat.mod_eq_of_lt hsum
  rw [hm0,hmz] at he
  have hA4 : A=4 := by omega
  have hz1 : z=1 := by omega
  refine ⟨hA4,hz1,?_⟩
  rw [hA4]
  all_goals decide +kernel

private theorem nongrowing_high_reverse_one_source
    (B A z : Nat) (hB : 12≤B) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=1)
    (he : B=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    16≤A := by
  have hbalz := (upperThirdAccepted% low_carry_sum) A z
  rw [hy] at hbalz
  have hA10 : 10≤A := by
    by_cases hsmall : A<10
    · have hm0 : SevenColumn.lowDigit A 0=A := by
        simpa only [SevenColumn.lowDigit,Nat.add_zero] using Nat.mod_eq_of_lt hsmall
      rw [hm0] at he
      omega
    · omega
  have hcarry : SevenColumn.carry A 0=1 := by
    unfold SevenColumn.carry
    omega
  have hbal0 := (upperThirdAccepted% low_carry_sum) A 0
  rw [hcarry] at hbal0
  omega

private theorem fifteen_zero_lower_third_nongrowing_source
    (B : Nat) (hB : 12≤B) (s : List Nat)
    (h : NoOverflow [15,0,7,6,9,B] s 0 0) :
    ∃ C, 16≤C ∧ s=[7,10,3,3,4,C] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=7 ∧ z0=1 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 15 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := (upperThirdAccepted% nongrowing_zero_reverse_one) A1 z1 hA1 hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=3 ∧ z2=0 ∧ SevenColumn.carry A2 1=0 := by
    simpa using nongrowing_inverse_unique 7 A2 1 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=3 ∧ z3=0 ∧ SevenColumn.carry A3 0=0 := by
    simpa using nongrowing_inverse_unique 6 A3 0 0 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨A4,z4,s5,hs4,_hA4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 := nongrowing_nine_zero_zero_source A4 z4 hz4 hy4 he4
  rw [h4.2.2,h4.2.1] at tail4
  obtain ⟨A5,z5,s6,hs5,hA5,hz5,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  have h5 := nongrowing_high_reverse_one_source B A5 z5 hB hA5 hz5 hy5 he5
  have hs6 : s6=[] := by cases tail5 <;> rfl
  refine ⟨A5,h5,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,h0.1,h1.1,h2.1,h3.1,h4.1]

private theorem seven_ten_three_three_four_growing_upper
    (C : Nat) (s : List Nat)
    (h : OverflowTail [10,3,3,4,C] s 16 1 1)
    (hs : s.headD 0=12) :
    C≤11 := by
  obtain ⟨A,_z,s1,hs0,_hA,_hz,_hy0,_he0,tail0⟩ := overflow_uncons h
  have hA12 : A=12 :=
    (congrArg (fun xs : List Nat => xs.headD 0) hs0).symm.trans hs
  obtain ⟨B,u,s2,_hs1,hB,hu,_hy1,he1,tail1⟩ := overflow_uncons tail0
  have hlowA : SevenColumn.carry A 1=1 := by
    rw [hA12]
    all_goals decide +kernel
  rw [hlowA,hA12] at he1
  rw [hlowA] at tail1
  obtain ⟨D,v,s3,_hs2,hD,hv,hy2,he2,tail2⟩ := overflow_uncons tail1
  have hBform := (upperThirdAccepted% three_after_twelve_source) B u v hB hu hv hy2 he1
  rw [hBform.2.1,hBform.1] at he2
  rw [hBform.2.1] at tail2
  obtain ⟨E,w,s4,_hs3,hE,hw,hy3,he3,tail3⟩ := overflow_uncons tail2
  have hDform := (upperThirdAccepted% three_seven_after_zero_nine_source)
    0 D u v w (by decide) hD hu hv hw hBform.2.2 hy3 he2
  have hDvalue : D=3+9*v := by
    simpa only [Nat.mul_zero,Nat.add_zero] using hDform.1
  rw [hDform.2,hDvalue] at he3
  rw [hDform.2] at tail3
  rw [hDvalue] at hy3
  obtain ⟨F,n,_s5,_hs4,_hF,hn,hy4,he4,_tail4⟩ := overflow_uncons tail3
  have hEform := growing_source_balance 3 1 v E w n
    (by decide) (by decide) hv hE hw hn hy3 he3 hy4
  rw [hEform.2,hEform.1] at he4
  rw [hEform.1] at hy4
  have hbound := growing_output_bounds 1 w C F n hw hn hy4 he4
  exact hbound.2

theorem actual_fifteen_zero_seven_six_nine_high_impossible
    (t L B : Nat) (d : Nat → Nat) (hL : 6≤L) (hB : 12≤B)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,6,9,B]) :
    False := by
  have hL7 : 7≤L := by
    by_cases hlarge : 7≤L
    · exact hlarge
    · have hLeq : L=6 := by omega
      have hreflection := columnSum_symmetric d L 1 (by omega)
      have hindex : L-1-1=4 := by omega
      rw [hindex] at hreflection
      have h1 : columnSum d L 1=0 :=
        congrArg (fun xs : List Nat => xs.getD 1 0) hp
      have h4 : columnSum d L 4=9 :=
        congrArg (fun xs : List Nat => xs.getD 4 0) hp
      omega
  have hp2 : wordPrefix (columnSum d L) 2=[15,0] :=
    congrArg (fun xs : List Nat => xs.take 2) hp
  have history := actual_fifteen_zero_two_predecessor_history t L d hL hd hp2
  obtain ⟨u,K,e,J,hu,he,hKL,hJK,_hJ,_hnextu,_hnexte,hmapu,hmape,
    hng,hgrow,_hup,hep,_hageu,_hagee⟩ := history.2.2.2
  let q := columnSum u K
  have hqa : Admissible K q := canonical_admissible _ _ _ hu
  have hip := ((upperThirdPrior% image_six) q K L d hL hmapu).trans hp
  have hno := nongrowing_prefix q K 6 [15,0,7,6,9,B]
    hqa (by omega) hng hip
  obtain ⟨C,hC,hup6⟩ := fifteen_zero_lower_third_nongrowing_source
    B hB (wordPrefix q 6) hno
  let z := columnSum e J
  have hza : Admissible J z := canonical_admissible _ _ _ he
  have hJ6 : 6≤J := by omega
  have hip1 := ((upperThirdPrior% image_six) z J K u (by omega) hmape).trans hup6
  have htail := actual_overflowTail z J 1 5 hza (by decide) hJ6 hgrow
  have hidx : J-1+1=J := by omega
  rw [Nat.sub_self,hidx,hgrow] at htail
  change OverflowTail (segment (nextColumns z J) 1 5) (segment z 1 5)
    (z 0) (SevenColumn.carry (z 0) 0) 1 at htail
  have hhead : z 0=16 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hep
  have hsecond : z 1=12 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hep
  have hrest := congrArg List.tail hip1
  change segment (nextColumns z J) 1 5=[10,3,3,4,C] at hrest
  have hlow : SevenColumn.carry 16 0=1 := by decide
  rw [hrest,hhead,hlow] at htail
  have hsource : (segment z 1 5).headD 0=12 := hsecond
  have hupper := seven_ten_three_three_four_growing_upper C (segment z 1 5) htail hsource
  omega

def UpperFifthActualThirdOneHistory
    (t L b n : Nat) (d : Nat → Nat) : Prop :=
  UpperFifthActualIncomingHistory t L b n d ∧
  Canonical (orbit 196 t) d L ∧ 7≤L ∧ b<2 ∧ n<2 ∧
  wordPrefix (columnSum d L) 6=[12,12,15,7,13,6+2*b+9*n] ∧
  ∃ u K w J k,
    Canonical (orbit 196 (t-1)) u K ∧
    Canonical (orbit 196 ((t-1)-1)) w J ∧
    K=L ∧ J+1=K ∧ 6≤J ∧
    nextWidth (columnSum u K) K=L ∧
    nextWidth (columnSum w J) J=K ∧
    (∀ i, i<L → nextColumns (columnSum u K) K i=columnSum d L i) ∧
    (∀ i, i<K → nextColumns (columnSum w J) J i=columnSum u K i) ∧
    DecimalDigits.carry (columnSum u K) K=0 ∧
    DecimalDigits.carry (columnSum w J) J=1 ∧ k<2 ∧
    wordPrefix (columnSum u K) 6=[6,6,7,13,16,2+b+5*n] ∧
    wordPrefix (columnSum w J) 6=[15,0,7+9*k,6,9,12+b+5*n] ∧
    t-1<t ∧ (t-1)-1<t-1 ∧
    k=1 ∧
    FifteenZeroTwoPredecessorHistory ((t-1)-1) J w

theorem refine_upper_fifth_actual_third_one
    (t L b n : Nat) (d : Nat → Nat)
    (old : UpperFifthActualIncomingHistory t L b n d) :
    UpperFifthActualThirdOneHistory t L b n d := by
  obtain ⟨u,K,w,J,k,hu,hw,hKL,hJK,hJ,hnextu,hnextw,hmapu,hmapw,
    hng,hgrow,hk,hup,hwp,hageu,hagew⟩ := old.2.2.2.2.2
  have hk1 : k=1 := by
    by_cases hk0 : k=0
    · have hpbad : wordPrefix (columnSum w J) 6=
          [15,0,7,6,9,12+b+5*n] := by
        simpa only [hk0,Nat.mul_zero,Nat.add_zero] using hwp
      exact False.elim (actual_fifteen_zero_seven_six_nine_high_impossible
        ((t-1)-1) J (12+b+5*n) w hJ (by omega) hw hpbad)
    · omega
  have hwp2 : wordPrefix (columnSum w J) 2=[15,0] :=
    congrArg (fun xs : List Nat => xs.take 2) hwp
  have hnew := actual_fifteen_zero_two_predecessor_history
    ((t-1)-1) J w hJ hw hwp2
  exact ⟨old,old.1,old.2.1,old.2.2.1,old.2.2.2.1,old.2.2.2.2.1,
    u,K,w,J,k,hu,hw,hKL,hJK,hJ,hnextu,hnextw,hmapu,hmapw,
    hng,hgrow,hk,hup,hwp,hageu,hagew,hk1,hnew⟩

#print axioms Actual196TwelveTwelveUpperFifthThirdOneAncestry.actual_seven_ten_growing_predecessor
#print axioms Actual196TwelveTwelveUpperFifthThirdOneAncestry.actual_fifteen_zero_two_predecessor_history
#print axioms Actual196TwelveTwelveUpperFifthThirdOneAncestry.actual_fifteen_zero_seven_six_nine_high_impossible
#print axioms Actual196TwelveTwelveUpperFifthThirdOneAncestry.refine_upper_fifth_actual_third_one

end Actual196TwelveTwelveUpperFifthThirdOneAncestry
