import Lean
import P196.Actual196SixThirteenNineSevenSelectedSeventh
import P196.Actual196TwelveThreeLowFifthObstruction
import P196.Actual196TwelveTwelveSixteenZeroSeventh

/-!
SAME actual two-step classification of the retained first selected family.
The accepted da72 head/tail transport and scalar balances are reused.
All actual words, exact widths, full maps and strict earlier times remain.
The first family is not claimed closed.
-/
namespace Actual196SixThirteenOneNineFirstFamily

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwelveTwelveLowFifthRestriction
open Actual196TwelveThreeLowFifthObstruction
open Actual196TwelveTwelveSixteenZeroSeventh

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "firstFamilySelected%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196SixThirteenNineSevenSelectedSeventh
    (`Actual196SixThirteenNineSevenSelectedSeventh ++ n.getId)))

private theorem growing_initial_full_tail
    (a B C : Nat) (ha1 : 1≤a) (ha8 : a≤8) (s : List Nat)
    (h : OverflowTail [6,9,13,7+a,B,C] s 12 1 1) :
    ∃ p q r u rest, p<2 ∧ q<2 ∧ r<2 ∧ u<2 ∧
      s=[3+9*p,6+9*q,7+9*r,a+9*u]++rest ∧
      OverflowTail [B,C] rest (a+9*u) u u := by
  obtain ⟨A0,p,s1,hs0,hA0,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨A1,q,s2,hs1,hA1,hq,hy1,he1,tail1⟩ := overflow_uncons tail0
  have h0 := growing_source_balance 3 3 1 A0 p q
    (by decide) (by decide) (by decide) hA0 hp hq hy0 he0 hy1
  rw [h0.2,h0.1] at he1
  rw [h0.1] at hy1
  rw [h0.2] at tail1
  obtain ⟨A2,r,s3,hs2,hA2,hr,hy2,he2,tail2⟩ := overflow_uncons tail1
  have h1 := growing_source_balance 3 6 p A1 q r
    (by decide) (by decide) hp hA1 hq hr hy1 he1 hy2
  rw [h1.2,h1.1] at he2
  rw [h1.1] at hy2
  rw [h1.2] at tail2
  obtain ⟨A3,u,s4,hs3,hA3,hu,hy3,he3,tail3⟩ := overflow_uncons tail2
  have h2 := growing_source_balance 6 7 q A2 r u
    (by decide) (by decide) hq hA2 hr hu hy2 he2 hy3
  rw [h2.2,h2.1] at he3
  rw [h2.1] at hy3
  rw [h2.2] at tail3
  obtain ⟨_A4,v,_s5,_hs4,_hA4,hv,hy4,_he4,_tail4⟩ := overflow_uncons tail3
  have h3 := growing_source_balance 7 a r A3 u v
    ha1 ha8 hr hA3 hu hv hy3 he3 hy4
  rw [h3.2,h3.1] at tail3
  refine ⟨p,q,r,u,s4,hp,hq,hr,hu,?_,tail3⟩
  rw [hs0,hs1,hs2,hs3,h0.1,h1.1,h2.1,h3.1]
  all_goals rfl

private theorem nine_lower_one_zero_reverse_source
    (B w : Nat) (_hB : B<19) (hw : w<2)
    (hy : SevenColumn.carry B w=0)
    (he : 9=SevenColumn.lowDigit B 1+SevenColumn.lowDigit B w) :
    (B=4 ∧ w=0 ∧ SevenColumn.carry B 1=0) ∨
    (B=9 ∧ w=0 ∧ SevenColumn.carry B 1=1) := by
  have hsum : B+w<10 := by
    change (B+w)/10=0 at hy
    omega
  by_cases hB9 : B=9
  · have hw0 : w=0 := by omega
    right
    refine ⟨hB9,hw0,?_⟩
    rw [hB9]
    all_goals decide +kernel
  · have hB8 : B≤8 := by omega
    have hm1 : SevenColumn.lowDigit B 1=B+1 := by
      unfold SevenColumn.lowDigit
      omega
    have hmw : SevenColumn.lowDigit B w=B+w := by
      unfold SevenColumn.lowDigit
      omega
    rw [hm1,hmw] at he
    have hB4 : B=4 := by omega
    have hw0 : w=0 := by omega
    left
    refine ⟨hB4,hw0,?_⟩
    rw [hB4]
    all_goals decide +kernel

private theorem one_nine_nongrowing_tail
    (n : Nat) (hn : n<2) (s : List Nat)
    (h : NoOverflow [1,9,13+n] s 1 1) :
    s=[10,4,6+n] ∨ s=[10,9,6] := by
  obtain ⟨A,z,s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=10 ∧ z=0 ∧ SevenColumn.carry A 1=1 := by
    simpa using nongrowing_inverse_unique 1 A 1 1 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,w,s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hBcases :
      (B=4 ∧ w=0 ∧ SevenColumn.carry B 1=0) ∨
      (B=9 ∧ w=0 ∧ SevenColumn.carry B 1=1) := by
    exact nine_lower_one_zero_reverse_source B w hB hw hy1 he1
  rcases hBcases with ⟨hB4,hw0,hlow⟩ | ⟨hB9,hw0,hlow⟩
  · rw [hlow,hw0] at tail1
    obtain ⟨C,v,s3,hs2,hC,hv,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have hCval : C=6+n := by
      have hn01 : n=0 ∨ n=1 := by omega
      rcases hn01 with rfl|rfl
      · have hc : C=6 ∧ v=1 ∧ SevenColumn.carry C 0=0 := by
          simpa using nongrowing_inverse_unique 13 C 0 0 v
            (by decide) (by decide) (by decide) hC (by decide) hv hy2 he2
        exact hc.1
      · have hc : C=7 ∧ v=0 ∧ SevenColumn.carry C 0=0 := by
          simpa using nongrowing_inverse_unique 14 C 0 0 v
            (by decide) (by decide) (by decide) hC (by decide) hv hy2 he2
        exact hc.1
    have hs3 : s3=[] := by cases tail2 <;> rfl
    left
    rw [hs0,hs1,hs2,hs3,h0.1,hB4,hCval]
  · rw [hlow,hw0] at tail1
    obtain ⟨C,v,s3,hs2,hC,hv,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have hCval : C=6 := by
      have hn01 : n=0 ∨ n=1 := by omega
      rcases hn01 with rfl|rfl
      · have hc : C=6 ∧ v=0 ∧ SevenColumn.carry C 1=0 := by
          simpa using nongrowing_inverse_unique 13 C 1 0 v
            (by decide) (by decide) (by decide) hC (by decide) hv hy2 he2
        exact hc.1
      · have hc : C=6 ∧ v=1 ∧ SevenColumn.carry C 1=0 := by
          simpa using nongrowing_inverse_unique 14 C 1 0 v
            (by decide) (by decide) (by decide) hC (by decide) hv hy2 he2
        exact hc.1
    have hs3 : s3=[] := by cases tail2 <;> rfl
    right
    rw [hs0,hs1,hs2,hs3,h0.1,hB9,hCval]

private theorem growing_four_six_source
    (n u : Nat) (hn : n<2) (hu : u<2) (s : List Nat)
    (h : OverflowTail [4,6+n] s (3+9*u) u u) :
    ∃ b c, b<2 ∧ c<2 ∧ s=[1+9*b,5+n+9*c] := by
  obtain ⟨A,b,s1,hs0,hA,hb,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,c,s2,hs1,hB,hc,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hfirst := growing_source_balance 3 1 u A b c
    (by decide) (by decide) hu hA hb hc hy0 he0 hy1
  rw [hfirst.2,hfirst.1] at he1
  rw [hfirst.1] at hy1
  have hterminal : ∃ z, z<2 ∧ SevenColumn.carry B z=c := by
    cases tail1 with
    | nil hterm => exact hterm
  obtain ⟨z,hz,hy2⟩ := hterminal
  have he1' : 1+(5+n)=SevenColumn.lowDigit B b+
      SevenColumn.lowDigit (1+9*b) c := by omega
  have hlast := growing_source_balance 1 (5+n) b B c z
    (by omega) (by omega) hb hB hc hz hy1 he1' hy2
  have hs2 : s2=[] := by cases tail1 <;> rfl
  refine ⟨b,c,hb,hc,?_⟩
  rw [hs0,hs1,hs2,hfirst.1,hlast.1]

private theorem six_after_six_zero_source
    (b A c z : Nat) (hb : b<2) (hA : A<19) (hc : c<2) (hz : z<2)
    (hy : SevenColumn.carry A z=c)
    (he : 6=SevenColumn.lowDigit A b+
      SevenColumn.lowDigit (6+9*b) c) :
    A=9*c ∧ c≤b := by
  have hb01 : b=0 ∨ b=1 := by omega
  have hc01 : c=0 ∨ c=1 := by omega
  have hz01 : z=0 ∨ z=1 := by omega
  rcases hb01 with rfl|rfl <;> rcases hc01 with rfl|rfl <;>
    rcases hz01 with rfl|rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;>
    constructor <;> omega

private theorem growing_nine_six_source
    (u : Nat) (hu : u<2) (s : List Nat)
    (h : OverflowTail [9,6] s (3+9*u) u u) :
    ∃ b c, b<2 ∧ c<2 ∧ s=[6+9*b,9*c] ∧ c≤b := by
  obtain ⟨A,b,s1,hs0,hA,hb,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,c,s2,hs1,hB,hc,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hfirst := growing_source_balance 3 6 u A b c
    (by decide) (by decide) hu hA hb hc hy0 he0 hy1
  rw [hfirst.2,hfirst.1] at he1
  rw [hfirst.1] at hy1
  have hterminal : ∃ z, z<2 ∧ SevenColumn.carry B z=c := by
    cases tail1 with
    | nil hterm => exact hterm
  obtain ⟨z,hz,hy2⟩ := hterminal
  have hlast := six_after_six_zero_source b B c z hb hB hc hz hy2 he1
  have hs2 : s2=[] := by cases tail1 <;> rfl
  refine ⟨b,c,hb,hc,?_,hlast.2⟩
  rw [hs0,hs1,hs2,hfirst.1,hlast.1]

def FirstFamilyGrowingIncoming
    (t L n B C : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 9≤L ∧ n<2 ∧
  wordPrefix (columnSum d L) 7=[3,6,9,13,10,B,C] ∧
  ((B=4 ∧ C=6+n) ∨ (B=9 ∧ C=6)) ∧
  ∃ e J q r v b c,
    Canonical (orbit 196 (t-1)) e J ∧ J+1=L ∧ 8≤J ∧
    nextWidth (columnSum e J) J=L ∧
    (∀ j, j<L → nextColumns (columnSum e J) J j=columnSum d L j) ∧
    DecimalDigits.carry (columnSum e J) J=1 ∧
    q<2 ∧ r<2 ∧ v<2 ∧ b<2 ∧ c<2 ∧
    ((q=0 ∧ r=1 ∧ v=1) ∨ (q=1 ∧ r=0)) ∧
    ((B=4 ∧ C=6+n ∧
        wordPrefix (columnSum e J) 7=
          [12,12,6+9*q,7+9*r,3+9*v,1+9*b,5+n+9*c]) ∨
     (B=9 ∧ C=6 ∧
        wordPrefix (columnSum e J) 7=
          [12,12,6+9*q,7+9*r,3+9*v,6+9*b,9*c] ∧
        c≤b ∧ (q=0 → b=1))) ∧
    OverflowTail [6,9,13,10,B,C] (segment (columnSum e J) 1 6) 12 1 1 ∧
    t-1<t

theorem actual_three_six_ten_first_family_incoming
    (t L n B C : Nat) (d : Nat → Nat) (hL : 9≤L) (hn : n<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[3,6,9,13,10,B,C])
    (hcase : (B=4 ∧ C=6+n) ∨ (B=9 ∧ C=6)) :
    FirstFamilyGrowingIncoming t L n B C d := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (columnSum d L) 4=[3,6,9,13] at hp4
  obtain ⟨e,J,he,_hJ,hJL,hw,hcols,hgrow,hage⟩ :=
    (firstFamilySelected% actual_three_six_growing_predecessor)
      t L d (by omega) hd hp4
  let z := columnSum e J
  have hza : Admissible J z := canonical_admissible _ _ _ he
  have hJ : 8≤J := by omega
  have hip := ((firstFamilySelected% image_seven)
    z J L d (by omega) hcols).trans hp
  have htail := (firstFamilySelected% three_six_growing_seven_tail)
    10 B C J z hza (by omega) hgrow hip
  obtain ⟨a,q,r,v,rest,ha,hq,hr,hv,hrest0,htail2⟩ :=
    growing_initial_full_tail 3 B C (by decide) (by decide)
      (segment z 1 6) htail
  have hhead := (growing_four_frame 3 6 9 13 (by decide) (by decide)
    z J hza (by omega) hgrow
    (by
      have hh := congrArg (fun xs : List Nat => xs.take 4) hip
      exact hh)).1
  have hwhole : wordPrefix z 7=
      12::([3+9*a,6+9*q,7+9*r,3+9*v]++rest) := by
    change z 0::segment z 1 6=_
    rw [hhead,hrest0]
  have hp5 := congrArg (fun xs : List Nat => xs.take 5) hwhole
  change wordPrefix z 5=[12,3+9*a,6+9*q,7+9*r,3+9*v] at hp5
  have ha1 : a=1 := by
    by_cases ha0 : a=0
    · have hpzero : wordPrefix z 5=[12,3,6+9*q,7+9*r,3+9*v] := by
        simpa only [ha0,Nat.mul_zero,Nat.add_zero] using hp5
      exact False.elim (actual_twelve_three_low_fifth_impossible
        (t-1) J q r (3+9*v) e (by omega) hq hr
        (by omega) (by omega) he hpzero)
    · omega
  have hp12 : wordPrefix z 5=[12,12,6+9*q,7+9*r,3+9*v] := by
    simpa only [ha1,Nat.mul_one] using hp5
  have hqr : (q=0 ∧ r=1 ∧ v=1) ∨ (q=1 ∧ r=0) := by
    have hc := actual_twelve_twelve_low_fifth_restriction
      (t-1) J q r (3+9*v) e (by omega) hq hr
      (by omega) (by omega) he hp12
    rcases hc with ⟨hq0,hr1,hlarge⟩ | ⟨hq1,hr0,_hsmall⟩
    · exact Or.inl ⟨hq0,hr1,by omega⟩
    · exact Or.inr ⟨hq1,hr0⟩
  refine ⟨hd,hL,hn,hp,hcase,?_⟩
  rcases hcase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨b,c,hb,hc,hrest⟩ :=
      growing_four_six_source n v hn hv rest htail2
    rw [hrest] at hwhole
    have hE7 : wordPrefix z 7=
        [12,12,6+9*q,7+9*r,3+9*v,1+9*b,5+n+9*c] := by
      simpa only [ha1,Nat.mul_one,List.cons_append,List.nil_append] using hwhole
    refine ⟨e,J,q,r,v,b,c,he,hJL,hJ,hw,hcols,hgrow,
      hq,hr,hv,hb,hc,hqr,?_,htail,hage⟩
    exact Or.inl ⟨rfl,rfl,hE7⟩
  · obtain ⟨b,c,hb,hc,hrest,hcb⟩ :=
      growing_nine_six_source v hv rest htail2
    rw [hrest] at hwhole
    have hE7 : wordPrefix z 7=
        [12,12,6+9*q,7+9*r,3+9*v,6+9*b,9*c] := by
      simpa only [ha1,Nat.mul_one,List.cons_append,List.nil_append] using hwhole
    have hpositive : q=0 → b=1 := by
      intro hq0
      by_cases hb0 : b=0
      · have hc0 : c=0 := by omega
        have hrv : r=1 ∧ v=1 := by
          rcases hqr with hzero | hone <;> omega
        have hbad : wordPrefix z 7=[12,12,6,16,12,6,0] := by
          simpa only [hq0,hrv.1,hrv.2,hb0,hc0,Nat.mul_zero,
            Nat.mul_one,Nat.add_zero] using hE7
        exact False.elim
          (actual_twelve_twelve_six_sixteen_twelve_six_zero_impossible
            (t-1) J e hJ he hbad)
      · omega
    refine ⟨e,J,q,r,v,b,c,he,hJL,hJ,hw,hcols,hgrow,
      hq,hr,hv,hb,hc,hqr,?_,htail,hage⟩
    exact Or.inr ⟨rfl,rfl,hE7,hcb,hpositive⟩

def FirstFamilyTwoStepActualHistory
    (t L n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 9≤L ∧ n<2 ∧
  wordPrefix (columnSum d L) 7=[6,13,9,7,1,9,13+n] ∧
  ∃ u K B C,
    Canonical (orbit 196 (t-1)) u K ∧ K=L ∧
    nextWidth (columnSum u K) K=L ∧
    (∀ j, j<L → nextColumns (columnSum u K) K j=columnSum d L j) ∧
    DecimalDigits.carry (columnSum u K) K=0 ∧
    NoOverflow [6,13,9,7,1,9,13+n] (wordPrefix (columnSum u K) 7) 0 0 ∧
    wordPrefix (columnSum u K) 7=[3,6,9,13,10,B,C] ∧
    ((B=4 ∧ C=6+n) ∨ (B=9 ∧ C=6)) ∧
    FirstFamilyGrowingIncoming (t-1) K n B C u ∧ t-1<t

theorem actual_six_thirteen_one_nine_first_family_incoming
    (t L n : Nat) (d : Nat → Nat) (hL : 9≤L) (hn : n<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[6,13,9,7,1,9,13+n]) :
    FirstFamilyTwoStepActualHistory t L n d := by
  obtain ⟨u,K,hu,hKL,hng,hcols,hno,hprefix4,hage⟩ :=
    (firstFamilySelected% actual_low_fifth_nongrowing_seven)
      t L 1 9 (13+n) d (by omega) (by decide) hd hp
  obtain ⟨rest,hs,htail⟩ :=
    (firstFamilySelected% selected_nongrowing_tail)
      (columnSum u K) [1,9,13+n] hno hprefix4
  have hrest := one_nine_nongrowing_tail n hn rest htail
  have hw : nextWidth (columnSum u K) K=L := by
    simpa [nextWidth,hng] using hKL
  refine ⟨hd,hL,hn,hp,?_⟩
  rcases hrest with hfour | hnine
  · rw [hfour] at hs
    have hpU : wordPrefix (columnSum u K) 7=[3,6,9,13,10,4,6+n] := hs
    have hc : (4=4 ∧ 6+n=6+n) ∨ (4=9 ∧ 6+n=6) :=
      Or.inl ⟨rfl,rfl⟩
    refine ⟨u,K,4,6+n,hu,hKL,hw,hcols,hng,hno,hpU,hc,?_,hage⟩
    exact actual_three_six_ten_first_family_incoming
      (t-1) K n 4 (6+n) u (by omega) hn hu hpU hc
  · rw [hnine] at hs
    have hpU : wordPrefix (columnSum u K) 7=[3,6,9,13,10,9,6] := hs
    have hc : (9=4 ∧ 6=6+n) ∨ (9=9 ∧ 6=6) :=
      Or.inr ⟨rfl,rfl⟩
    refine ⟨u,K,9,6,hu,hKL,hw,hcols,hng,hno,hpU,hc,?_,hage⟩
    exact actual_three_six_ten_first_family_incoming
      (t-1) K n 9 6 u (by omega) hn hu hpU hc

end Actual196SixThirteenOneNineFirstFamily

#print axioms Actual196SixThirteenOneNineFirstFamily.actual_three_six_ten_first_family_incoming
#print axioms Actual196SixThirteenOneNineFirstFamily.actual_six_thirteen_one_nine_first_family_incoming
