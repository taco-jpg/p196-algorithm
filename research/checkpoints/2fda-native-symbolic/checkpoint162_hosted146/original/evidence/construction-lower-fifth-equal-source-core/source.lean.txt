import Lean
import P196.Actual196TwelveTwelveLowerFifthSixthBound
import P196.Actual196TwelveTwelveUpperFifthThirdOneAncestry

/-!
The SAME lower-fifth sixth history retains its next two actual ancestors.
The unequal first two growing-source bits are excluded through the already
retained actual [7,10] growing predecessor. Both equal-bit cases remain.
Prefix transport, the first growing balances and their exact private APIs
are reused with zero new arithmetic credit. No whole original closure follows.
-/
namespace Actual196TwelveTwelveLowerFifthEqualSourceAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwelveTwelveLowFifthRestriction
open Actual196TwelveTwelveLowerFifthSixthBound
open Actual196TwelveTwelveUpperFifthThirdOneAncestry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "lowerEqualAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwelveTwelveLowFifthRestriction
    (`Actual196TwelveTwelveLowFifthRestriction ++ n.getId)))

macro "lowerEqualSixth%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwelveTwelveLowerFifthSixthBound
    (`Actual196TwelveTwelveLowerFifthSixthBound ++ n.getId)))

private theorem even_sixth_source
    (b F r : Nat) (hF : F<19) (hr : r<2)
    (hy : SevenColumn.carry F r=1)
    (he : 6+2*b=SevenColumn.lowDigit F 1+SevenColumn.lowDigit F r) :
    F=12+b ∧ r=1 := by
  have hlow : 9≤F := by
    unfold SevenColumn.carry at hy
    omega
  have hforward : SevenColumn.carry F 1=1 := by
    unfold SevenColumn.carry
    omega
  have hs1 := (lowerEqualAccepted% low_carry_sum) F 1
  have hsr := (lowerEqualAccepted% low_carry_sum) F r
  rw [hforward] at hs1
  rw [hy] at hsr
  omega

private theorem four_thirteen_source
    (A p q r : Nat) (hA : A<19) (hp : p<2) (hq : q<2) (hr : r<2)
    (hprev : SevenColumn.carry (4+9*p) q=p)
    (hy : SevenColumn.carry A r=q)
    (he : 13=SevenColumn.lowDigit A p+SevenColumn.lowDigit (4+9*p) q) :
    A=9+9*q ∧ SevenColumn.carry A p=q ∧ p≤q ∧
      (q=0 → r=0) := by
  have _bits_preserved := And.intro hp (And.intro hq hr)
  have hsPrev := (lowerEqualAccepted% low_carry_sum) (4+9*p) q
  have hsA := (lowerEqualAccepted% low_carry_sum) A p
  have hsR := (lowerEqualAccepted% low_carry_sum) A r
  rw [hprev] at hsPrev
  rw [hy] at hsR
  have hsmallA : SevenColumn.lowDigit A p<10 := by
    change (A+p)%10<10
    exact Nat.mod_lt _ (by decide)
  have hsmallR : SevenColumn.lowDigit A r<10 := by
    change (A+r)%10<10
    exact Nat.mod_lt _ (by decide)
  have hcarry : SevenColumn.carry A p<2 := by
    unfold SevenColumn.carry
    omega
  omega

private theorem fifteen_zero_selected_nongrowing_source
    (w z : Nat) (hw : w<2) (hz : z<2) (s : List Nat)
    (h : NoOverflow [15,0,16,6+9*w,5+9*z] s 0 0) :
    ∃ F r, s=[7,10,7,13+4*w,F] ∧ F<19 ∧ r<2 ∧
      SevenColumn.carry F r=w ∧
      5+9*z=SevenColumn.lowDigit F 1+SevenColumn.lowDigit F r := by
  have _hz_preserved := hz
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=7 ∧ z0=1 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 15 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := (lowerEqualAccepted% nongrowing_zero_reverse_one)
    A1 z1 hA1 hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=7 ∧ z2=1 ∧ SevenColumn.carry A2 1=0 := by
    simpa using nongrowing_inverse_unique 16 A2 1 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=13+4*w ∧ z3=w ∧ SevenColumn.carry A3 0=1 := by
    have hw01 : w=0 ∨ w=1 := by omega
    rcases hw01 with rfl|rfl
    · simpa using nongrowing_inverse_unique 6 A3 0 1 z3
        (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
    · simpa using nongrowing_inverse_unique 15 A3 0 1 z3
        (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨F,r,s5,hs4,hF,hr,hy,he,tail4⟩ := nongrowing_uncons tail3
  have hs5 : s5=[] := by cases tail4 <;> rfl
  refine ⟨F,r,?_,hF,hr,hy,he⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,h0.1,h1.1,h2.1,h3.1]

private theorem seven_ten_selected_growing_lower
    (w F : Nat) (hw : w<2) (s : List Nat)
    (h : OverflowTail [10,7,13+4*w,F] s 16 1 1)
    (hs : s.headD 0=12) : w=0 ∧ 8≤F := by
  have _hw_preserved := hw
  obtain ⟨A,u,s1,hs0,_hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  have hA12 : A=12 :=
    (congrArg (fun xs : List Nat => xs.headD 0) hs0).symm.trans hs
  have hu1 : u=1 := by
    by_cases hu0 : u=0
    · have hbad : 10=9 := by
        simpa only [hA12,hu0,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod]
          using he0
      omega
    · omega
  rw [hA12,hu1] at tail0
  change OverflowTail [7,13+4*w,F] s1 12 1 1 at tail0
  obtain ⟨B,v,s2,_hs1,hB,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,r,s3,_hs2,hC,hr,hy2,he2,tail2⟩ := overflow_uncons tail1
  have hBshape := growing_source_balance 3 4 1 B v r
    (by decide) (by decide) (by decide) hB hv hr hy1 he1 hy2
  rw [hBshape.2,hBshape.1] at he2
  rw [hBshape.1] at hy2
  rw [hBshape.2] at tail2
  have hbound := growing_output_bounds 4 v (13+4*w) C r hv hr hy2 he2
  have hw0 : w=0 := by omega
  have he13 : 13=SevenColumn.lowDigit C v+SevenColumn.lowDigit (4+9*v) r := by
    simpa only [hw0,Nat.mul_zero,Nat.add_zero] using he2
  obtain ⟨E,z,_s4,_hs3,_hE,hz,hy3,he3,_tail3⟩ := overflow_uncons tail2
  have hCshape := four_thirteen_source C v r z hC hv hr hz hy2 hy3 he13
  rw [hCshape.2.1,hCshape.1] at he3
  rw [hCshape.1] at hy3
  have hlast := growing_output_bounds 9 r F E z hr hz hy3 he3
  exact ⟨hw0,(by omega)⟩

theorem actual_fifteen_zero_sixteen_selected_impossible
    (t L w z : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hw : w<2) (hz : z<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[15,0,16,6+9*w,5+9*z]) : False := by
  have hp2 := congrArg (fun xs : List Nat => xs.take 2) hp
  change wordPrefix (columnSum d L) 2=[15,0] at hp2
  have history := actual_fifteen_zero_two_predecessor_history t L d hL hd hp2
  obtain ⟨u,K,e,J,hu,he,hKL,_hJK,hJ,_hnextu,_hnexte,hmapu,hmape,
    hng,hgrow,_hup,hep,_hageu,_hagee⟩ := history.2.2.2
  let q := columnSum u K
  have ha : Admissible K q := canonical_admissible _ _ _ hu
  have hip := ((lowerEqualAccepted% image_five) q K L d (by omega) hmapu).trans hp
  have hno := nongrowing_prefix q K 5 [15,0,16,6+9*w,5+9*z]
    ha (by omega) hng hip
  obtain ⟨F,r,hprefix,hF,hr,hreverse,hemit⟩ :=
    fifteen_zero_selected_nongrowing_source w z hw hz (wordPrefix q 5) hno
  let a := columnSum e J
  have haa : Admissible J a := canonical_admissible _ _ _ he
  have hip2 := ((lowerEqualAccepted% image_five) a J K u (by omega) hmape).trans hprefix
  have htail := actual_overflowTail a J 1 4 haa (by decide) hJ hgrow
  have hidx : J-1+1=J := by omega
  rw [Nat.sub_self,hidx,hgrow] at htail
  change OverflowTail (segment (nextColumns a J) 1 4) (segment a 1 4)
    (a 0) (SevenColumn.carry (a 0) 0) 1 at htail
  have hrest := congrArg List.tail hip2
  change segment (nextColumns a J) 1 4=[10,7,13+4*w,F] at hrest
  have ha0 : a 0=16 := congrArg (fun xs : List Nat => xs.getD 0 0) hep
  have ha1 : a 1=12 := congrArg (fun xs : List Nat => xs.getD 1 0) hep
  have hlow : SevenColumn.carry 16 0=1 := by decide
  rw [hrest,ha0,hlow] at htail
  have hhead : (segment a 1 4).headD 0=12 := by
    change a 1=12
    exact ha1
  obtain ⟨hw0,hFlow⟩ := seven_ten_selected_growing_lower
    w F hw (segment a 1 4) htail hhead
  rw [hw0] at hreverse
  have hFshape : F=2+4*z := by
    have hz01 : z=0 ∨ z=1 := by omega
    rcases hz01 with rfl|rfl
    · have hlast := nongrowing_inverse_unique 5 F 1 0 r
        (by decide) (by decide) (by decide) hF (by decide) hr hreverse hemit
      simpa using hlast.1
    · have hlast := nongrowing_inverse_unique 14 F 1 0 r
        (by decide) (by decide) (by decide) hF (by decide) hr hreverse hemit
      simpa using hlast.1
  omega

private theorem six_six_seven_thirteen_eleven_source_frame
    (b : Nat) (hb : b<2) (s : List Nat)
    (h : OverflowTail [6,7,13,11,12+b] s 15 1 1) :
    ∃ u v w z p,
      u<2 ∧ v<2 ∧ w<2 ∧ z<2 ∧ p<2 ∧ u≤v ∧
      s=[9*u,7+9*v,6+9*w,5+9*z,7+b+9*p] := by
  obtain ⟨A,u,s1,hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,s2,hs1,hB,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hshift : SevenColumn.lowDigit 15 u=SevenColumn.lowDigit 12 u+3 := by
    have hu01 : u=0 ∨ u=1 := by omega
    rcases hu01 with rfl|rfl <;> decide +kernel
  have hthree : 3=SevenColumn.lowDigit A 1+SevenColumn.lowDigit 12 u := by
    rw [hshift] at he0
    omega
  have hfirst := (lowerEqualAccepted% three_after_twelve_source)
    A u v hA hu hv hy1 hthree
  rw [hfirst.2.1,hfirst.1] at he1
  rw [hfirst.2.1] at tail1
  obtain ⟨C,w,s3,hs2,hC,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  have hsecond := (lowerEqualAccepted% three_seven_after_zero_nine_source)
    1 B u v w (by decide) hB hu hv hw hfirst.2.2 hy2 he1
  have hBshape : B=7+9*v := by simpa using hsecond.1
  rw [hsecond.2,hBshape] at he2
  rw [hBshape] at hy2
  rw [hsecond.2] at tail2
  obtain ⟨E,z,s4,hs3,hE,hz,hy3,he3,tail3⟩ := overflow_uncons tail2
  have hthird := growing_source_balance 7 6 v C w z
    (by decide) (by decide) hv hC hw hz hy2 he2 hy3
  rw [hthird.2,hthird.1] at he3
  rw [hthird.1] at hy3
  rw [hthird.2] at tail3
  obtain ⟨F,p,s5,hs4,hF,hp,hy4,he4,tail4⟩ := overflow_uncons tail3
  have hfourth := growing_source_balance 6 5 w E z p
    (by decide) (by decide) hw hE hz hp hy3 he3 hy4
  rw [hfourth.2,hfourth.1] at he4
  rw [hfourth.1] at hy4
  rw [hfourth.2] at tail4
  obtain ⟨r,hr,hy5⟩ := tail4.outer_carry
  have hsum : 5+(7+b)=SevenColumn.lowDigit F z+
      SevenColumn.lowDigit (5+9*z) p := by omega
  have hlast := growing_source_balance 5 (7+b) z F p r
    (by omega) (by omega) hz hF hp hr hy4 hsum hy5
  have hs5 : s5=[] := by cases tail4 <;> rfl
  refine ⟨u,v,w,z,p,hu,hv,hw,hz,hp,hfirst.2.2,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hfirst.1,hBshape,
    hthird.1,hfourth.1,hlast.1]

def LowerFifthEqualSourceActualHistory
    (t L b : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 7≤L ∧ b<2 ∧
  wordPrefix (columnSum d L) 6=[12,12,15,7,4,6+2*b] ∧
  ∃ u K e J a c w z p,
    Canonical (orbit 196 (t-1)) u K ∧
    Canonical (orbit 196 ((t-1)-1)) e J ∧
    K=L ∧ J+1=K ∧ 6≤J ∧
    nextWidth (columnSum u K) K=L ∧
    nextWidth (columnSum e J) J=K ∧
    (∀ i, i<L → nextColumns (columnSum u K) K i=columnSum d L i) ∧
    (∀ i, i<K → nextColumns (columnSum e J) J i=columnSum u K i) ∧
    DecimalDigits.carry (columnSum u K) K=0 ∧
    DecimalDigits.carry (columnSum e J) J=1 ∧
    wordPrefix (columnSum u K) 6=[6,6,7,13,11,12+b] ∧
    a<2 ∧ c<2 ∧ w<2 ∧ z<2 ∧ p<2 ∧ a≤c ∧ a=c ∧
    wordPrefix (columnSum e J) 6=
      [15,9*a,7+9*c,6+9*w,5+9*z,7+b+9*p] ∧
    t-1<t ∧ (t-1)-1<t-1

theorem actual_lower_fifth_equal_source_history
    (t L b : Nat) (d : Nat → Nat) (hL : 7≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[12,12,15,7,4,6+2*b]) :
    LowerFifthEqualSourceActualHistory t L b d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨u,K,hu,hnextu,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum u K
  have ha : Admissible K q := canonical_admissible _ _ _ hu
  change nextWidth q K=L at hnextu
  have hmax : L≤K+1 := by
    rw [←hnextu]
    unfold nextWidth
    split <;> omega
  have hK : 6≤K := by omega
  have hip := ((gZeroSixthPrior% image_six) q K L d (by omega) hcols).trans hp
  have hh := congrArg (fun xs : List Nat => xs.headD 0) hip
  change nextColumns q K 0=12 at hh
  have hng := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K=L := by simpa [nextWidth,hng] using hnextu
  have hno := nongrowing_prefix q K 6 [12,12,15,7,4,6+2*b] ha hK hng hip
  obtain ⟨F,r,hprefix,hF,hr,hreverse,hemit⟩ :=
    (lowerEqualSixth% twelve_lower_fifth_nongrowing_source)
      (6+2*b) (wordPrefix q 6) hno
  have hFr := even_sixth_source b F r hF hr hreverse hemit
  have hup : wordPrefix (columnSum u K) 6=[6,6,7,13,11,12+b] := by
    simpa only [hFr.1] using hprefix
  have hup4 := congrArg (fun xs : List Nat => xs.take 4) hup
  change wordPrefix (columnSum u K) 4=[6,6,7,13] at hup4
  obtain ⟨e,J,he,_hJ,hJK,hnexte,hcols2,hgrow,hagee⟩ :=
    actual_six_six_selected_growing_predecessor (t-1) K 1 0 u
      (by omega) (by decide) (by decide) hu hup4
  let q2 := columnSum e J
  have hqa : Admissible J q2 := canonical_admissible _ _ _ he
  have hJ : 6≤J := by omega
  have hip2 := ((gZeroSixthPrior% image_six) q2 J K u (by omega) hcols2).trans hup
  have htail := (lowerEqualSixth% six_six_seven_thirteen_eleven_tail)
    (12+b) J q2 hqa hJ hgrow hip2
  obtain ⟨a,c,w,z,p,ha2,hc2,hw2,hz2,hp2,hac,hsegment⟩ :=
    six_six_seven_thirteen_eleven_source_frame b hb (segment q2 1 5) htail
  have hip4 := congrArg (fun xs : List Nat => xs.take 4) hip2
  change wordPrefix (nextColumns q2 J) 4=[6,6,7,13] at hip4
  have hq0 : q2 0=15 :=
    (growing_four_frame 6 6 7 13 (by decide) (by decide)
      q2 J hqa (by omega) hgrow hip4).1
  have heprefix : wordPrefix (columnSum e J) 6=
      [15,9*a,7+9*c,6+9*w,5+9*z,7+b+9*p] := by
    change q2 0 :: segment q2 1 5=_
    rw [hq0,hsegment]
  have hac_eq : a=c := by
    by_cases heq : a=c
    · exact heq
    · have ha0 : a=0 := by omega
      have hc1 : c=1 := by omega
      have hbad := congrArg (fun xs : List Nat => xs.take 5) heprefix
      change wordPrefix (columnSum e J) 5=
        [15,9*a,7+9*c,6+9*w,5+9*z] at hbad
      have hbad0 : wordPrefix (columnSum e J) 5=
          [15,0,16,6+9*w,5+9*z] := by
        simpa only [ha0,hc1,Nat.mul_zero,Nat.mul_one,Nat.add_zero] using hbad
      exact False.elim (actual_fifteen_zero_sixteen_selected_impossible
        ((t-1)-1) J w z e hJ hw2 hz2 he hbad0)
  exact ⟨hd,hL,hb,hp,u,K,e,J,a,c,w,z,p,hu,he,hKL,hJK,hJ,
    hnextu,hnexte,hcols,hcols2,hng,hgrow,hup,
    ha2,hc2,hw2,hz2,hp2,hac,hac_eq,heprefix,(by omega),hagee⟩

end Actual196TwelveTwelveLowerFifthEqualSourceAncestry

#print axioms Actual196TwelveTwelveLowerFifthEqualSourceAncestry.actual_fifteen_zero_sixteen_selected_impossible
#print axioms Actual196TwelveTwelveLowerFifthEqualSourceAncestry.actual_lower_fifth_equal_source_history
