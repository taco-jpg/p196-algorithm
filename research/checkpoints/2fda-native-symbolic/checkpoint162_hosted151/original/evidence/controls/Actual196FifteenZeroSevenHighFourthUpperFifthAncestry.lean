import Lean
import P196.Actual196FifteenZeroSixteenSixNineObstruction
import P196.Actual196SixThirteenNineSevenSelectedSeventh
import P196.Actual196OneEightNineTwelveObstruction

/-!
SAME actual-ancestor continuation for the selected high-fourth, upper-fifth
case. The complete earlier maps, widths, growth modes and strict ages are
retained. This source does not claim an original-family obstruction. Existing
predecessor and carry utilities are exact imported reuse.
-/
namespace Actual196FifteenZeroSevenHighFourthUpperFifthAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwelveTwelveUpperFifthThirdOneAncestry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "upperFifthKOneAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FifteenZeroSixteenSixNineObstruction
    (`Actual196FifteenZeroSixteenSixNineObstruction ++ n.getId)))

macro "upperFifthSelectedAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196SixThirteenNineSevenSelectedSeventh
    (`Actual196SixThirteenNineSevenSelectedSeventh ++ n.getId)))

private theorem selected_sixth_quotient_cases
    (b p F : Nat) (hb : b<2) (hp : p<2)
    (hquot : F=(7+b+9*p-1)/2) :
    (p=0 ∧ F=3) ∨ (p=1 ∧ b=0 ∧ F=7) ∨ (p=1 ∧ b=1 ∧ F=8) := by
  by_cases hp0 : p=0
  · have hF3 : F=3 := by omega
    exact Or.inl ⟨hp0,hF3⟩
  · have hp1 : p=1 := by omega
    by_cases hb0 : b=0
    · have hF7 : F=7 := by omega
      exact Or.inr (Or.inl ⟨hp1,hb0,hF7⟩)
    · have hb1 : b=1 := by omega
      have hF8 : F=8 := by omega
      exact Or.inr (Or.inr ⟨hp1,hb1,hF8⟩)

private theorem selected_nongrowing_six_source
    (b p : Nat) (hb : b<2) (hp : p<2) (s : List Nat)
    (h : NoOverflow [15,0,7,15,14,7+b+9*p] s 0 0) :
    ∃ F,
      ((p=0 ∧ F=3) ∨ (p=1 ∧ b=0 ∧ F=7) ∨ (p=1 ∧ b=1 ∧ F=8)) ∧
      s=[7,10,3,7,17,F] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=7 ∧ a=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 15 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,c,s2,hs1,hB,hc,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := (kOneReturnAccepted% nongrowing_zero_reverse_one) B c hB hc hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,w,s3,hs2,hC,hw,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=3 ∧ w=0 ∧ SevenColumn.carry C 1=0 := by
    simpa using nongrowing_inverse_unique 7 C 1 0 w
      (by decide) (by decide) (by decide) hC (by decide) hw hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z,s4,hs3,hD,hz,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=7 ∧ z=1 ∧ SevenColumn.carry D 0=0 := by
    simpa using nongrowing_inverse_unique 15 D 0 0 z
      (by decide) (by decide) (by decide) hD (by decide) hz hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨E,n,s5,hs4,hE,hn,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 : E=17 ∧ n=0 ∧ SevenColumn.carry E 0=1 := by
    simpa using nongrowing_inverse_unique 14 E 0 1 n
      (by decide) (by decide) (by decide) hE (by decide) hn hy4 he4
  rw [h4.2.2,h4.2.1] at tail4
  obtain ⟨F,r,s6,hs5,hF,hr,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  have h5 := nongrowing_inverse_unique (7+b+9*p) F 1 0 r
    (by omega) (by omega) (by omega) hF (by decide) hr hy5 he5
  have hquot : F=(7+b+9*p-1)/2 := by
    simpa only [Nat.mul_zero,Nat.zero_add] using h5.1
  have hcase := selected_sixth_quotient_cases b p F hb hp hquot
  have hs6 : s6=[] := by cases tail5 <;> rfl
  refine ⟨F,hcase,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,h0.1,h1.1,h2.1,h3.1,h4.1]

private theorem selected_growing_six_source
    (F : Nat) (hF1 : 1≤F) (hF8 : F≤8) (s : List Nat)
    (h : OverflowTail [10,3,7,17,F] s 16 1 1)
    (hfirst : s.headD 0=12) :
    s=[12,0,7,9,F+10] := by
  obtain ⟨A,u,s1,hs0,_hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  have hA12 : A=12 := by
    rw [hs0] at hfirst
    exact hfirst
  have hAlow : SevenColumn.carry A 1=1 := by
    rw [hA12]
    all_goals decide +kernel
  obtain ⟨B,v,s2,hs1,hB,hv,_hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,w,s3,hs2,hC,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,z,s4,hs3,hD,hz,hy3,he3,tail3⟩ := overflow_uncons tail2
  obtain ⟨E,n,s5,hs4,hE,hn,hy4,he4,tail4⟩ := overflow_uncons tail3
  obtain ⟨r,hr,hy5⟩ := tail4.outer_carry
  have hu1 : u=1 := by
    rw [hA12] at he0
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at he0
    omega
  rw [hAlow,hA12] at he1
  obtain ⟨hBzero,hBlow,hvw⟩ :=
    (kOneReturnAccepted% three_after_twelve_source) B v w hB hv hw hy2 he1
  rw [hAlow,hBlow,hBzero] at he2
  obtain ⟨hCeq,hClow⟩ :=
    (kOneReturnAccepted% small_after_zero_nine_source)
      7 C v w z (by decide) (by decide) hC hv hw hz hvw hy3 he2
  rw [hAlow,hBlow,hClow,hCeq] at he3
  have htop := (nineTwelveHead% growing_top_source_nine)
    7 w D z n (by decide) (by decide) hw hD hz hn he3 hy4
  have hw0 : w=0 := htop.1
  have hD9 : D=9 := htop.2.2.1
  have hn1 : n=1 := htop.2.2.2.1
  have hDlow : SevenColumn.carry D w=0 := htop.2.2.2.2
  have hv0 : v=0 := by omega
  have hB0 : B=0 := by simpa only [hv0,Nat.mul_zero] using hBzero
  have hC7 : C=7 := by simpa only [hw0,Nat.mul_zero,Nat.add_zero] using hCeq
  have hdigit : SevenColumn.lowDigit 9 1=0 := by decide
  rw [hAlow,hBlow,hClow,hDlow,hD9,hn1,hdigit,Nat.add_zero] at he4
  rw [hn1] at hy5
  have hEvalue : E=F+10 := by
    simp only [SevenColumn.lowDigit,Nat.add_zero] at he4
    simp only [SevenColumn.carry] at hy5
    omega
  have hs5 : s5=[] := by cases tail4 <;> rfl
  have _initial_reverse_preserved := And.intro hu hu1
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hA12,hB0,hC7,hD9,hEvalue]

private theorem actual_high_upper_two_predecessors
    (t L b p : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hpbit : p<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,14,7+b+9*p]) :
    ∃ u K e J F,
      Canonical (orbit 196 (t-1)) u K ∧
      Canonical (orbit 196 ((t-1)-1)) e J ∧
      9≤L ∧ K=L ∧ J+1=K ∧ 8≤J ∧
      nextWidth (columnSum u K) K=L ∧
      nextWidth (columnSum e J) J=K ∧
      (∀ i, i<L → nextColumns (columnSum u K) K i=columnSum d L i) ∧
      (∀ i, i<K → nextColumns (columnSum e J) J i=columnSum u K i) ∧
      DecimalDigits.carry (columnSum u K) K=0 ∧
      DecimalDigits.carry (columnSum e J) J=1 ∧
      wordPrefix (columnSum u K) 6=[7,10,3,7,17,F] ∧
      wordPrefix (columnSum e J) 6=[16,12,0,7,9,F+10] ∧
      ((p=0 ∧ F=3) ∨ (p=1 ∧ b=0 ∧ F=7) ∨ (p=1 ∧ b=1 ∧ F=8)) ∧
      t-1<t ∧ (t-1)-1<t-1 := by
  have h1 : columnSum d L 1=0 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h3 : columnSum d L 3=15 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have h4 : columnSum d L 4=14 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have h5 : columnSum d L 5=7+b+9*p :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hp
  have hL9 : 9≤L := by
    by_cases hlarge : 9≤L
    · exact hlarge
    · have hcases : L=6 ∨ L=7 ∨ L=8 := by omega
      rcases hcases with h6 | h7 | h8
      · have hreflection := columnSum_symmetric d L 1 (by omega)
        have hi : L-1-1=4 := by omega
        rw [hi] at hreflection
        omega
      · have hreflection := columnSum_symmetric d L 1 (by omega)
        have hi : L-1-1=5 := by omega
        rw [hi] at hreflection
        omega
      · have hreflection := columnSum_symmetric d L 3 (by omega)
        have hi : L-1-3=4 := by omega
        rw [hi] at hreflection
        omega
  have hp2 : wordPrefix (columnSum d L) 2=[15,0] :=
    congrArg (fun xs : List Nat => xs.take 2) hp
  have old := actual_fifteen_zero_two_predecessor_history t L d hL hd hp2
  obtain ⟨u,K,e,J,hu,he,hKL,hJK,_hJ,hnextu,hnexte,hmapu,hmape,
    hng,hgrow,_hup2,hep2,hageu,hagee⟩ := old.2.2.2
  let q := columnSum u K
  let r := columnSum e J
  have hqa : Admissible K q := canonical_admissible _ _ _ hu
  have hra : Admissible J r := canonical_admissible _ _ _ he
  have hJ8 : 8≤J := by omega
  have hip := ((upperThirdPrior% image_six) q K L d hL hmapu).trans hp
  have hno := nongrowing_prefix q K 6 [15,0,7,15,14,7+b+9*p]
    hqa (by omega) hng hip
  obtain ⟨F,hFcases,hup6⟩ := selected_nongrowing_six_source b p hb hpbit _ hno
  have hF1 : 1≤F := by omega
  have hF8 : F≤8 := by omega
  have hip1 := ((upperThirdPrior% image_six) r J K u (by omega) hmape).trans hup6
  have htail := actual_overflowTail r J 1 5 hra (by decide) (by omega) hgrow
  have hidx : J-1+1=J := by omega
  rw [Nat.sub_self,hidx,hgrow] at htail
  change OverflowTail (segment (nextColumns r J) 1 5) (segment r 1 5)
    (r 0) (SevenColumn.carry (r 0) 0) 1 at htail
  have hhead : r 0=16 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hep2
  have hsecond : r 1=12 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hep2
  have hrest := congrArg List.tail hip1
  change segment (nextColumns r J) 1 5=[10,3,7,17,F] at hrest
  have hl : SevenColumn.carry 16 0=1 := by decide
  rw [hrest,hhead,hl] at htail
  have hsource : (segment r 1 5).headD 0=12 := hsecond
  have hs := selected_growing_six_source F hF1 hF8 _ htail hsource
  have hep6 : wordPrefix r 6=[16,12,0,7,9,F+10] := by
    change r 0 :: segment r 1 5=[16,12,0,7,9,F+10]
    rw [hhead,hs]
  exact ⟨u,K,e,J,F,hu,he,hL9,hKL,hJK,hJ8,hnextu,hnexte,hmapu,hmape,
    hng,hgrow,hup6,hep6,hFcases,hageu,hagee⟩

private theorem five_fourteen_nine_nine_nongrowing_cases
    (s : List Nat) (h : NoOverflow [5,14,9,9] s 0 0) :
    s=[2,17,4,4] ∨ s=[2,17,9,4] ∨ s=[2,17,9,9] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=2 ∧ a=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 5 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=17 ∧ b=0 ∧ SevenColumn.carry B 0=1 := by
    simpa using nongrowing_inverse_unique 14 B 0 1 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,_hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hc0,hCcases⟩ :=
    (upperFifthKOneAccepted% nongrowing_nine_lower_one) C c hc hy2 he2
  rw [hc0] at tail2
  rcases hCcases with ⟨hC4,hClow⟩ | ⟨hC9,hClow⟩
  · rw [hClow] at tail2
    obtain ⟨D,n,s4,hs3,_hD,hn,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have h3 := (kOneReturnPrior% nongrowing_nine_zero_zero_source) D n hn hy3 he3
    have hs4 : s4=[] := by cases tail3 <;> rfl
    left
    rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,hC4,h3.1]
  · rw [hClow] at tail2
    obtain ⟨D,n,s4,hs3,_hD,hn,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨_hn0,hDcases⟩ :=
      (upperFifthKOneAccepted% nongrowing_nine_lower_one) D n hn hy3 he3
    have hs4 : s4=[] := by cases tail3 <;> rfl
    rcases hDcases with ⟨hD4,_hDlow⟩ | ⟨hD9,_hDlow⟩
    · right; left
      rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,hC9,hD4]
    · right; right
      rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,hC9,hD9]

private theorem two_seventeen_nongrowing_head
    (A B : Nat) (s : List Nat) (h : NoOverflow [2,17,A,B] s 0 0) :
    ∃ r, s=1::8::r ∧ NoOverflow [A,B] r 0 1 := by
  obtain ⟨C,c,s1,hs0,hC,hc,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : C=1 ∧ c=0 ∧ SevenColumn.carry C 0=0 := by
    simpa using nongrowing_inverse_unique 2 C 0 0 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨D,d,s2,hs1,hD,hd,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : D=8 ∧ d=1 ∧ SevenColumn.carry D 0=0 := by
    simpa using nongrowing_inverse_unique 17 D 0 0 d
      (by decide) (by decide) (by decide) hD (by decide) hd hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  refine ⟨s2,?_,tail1⟩
  rw [hs0,hs1,h0.1,h1.1]

private theorem two_seventeen_four_four_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,17,4,4] s 0 0) :
    s=[1,8,12,1] := by
  obtain ⟨r,hs,tail⟩ := two_seventeen_nongrowing_head 4 4 s h
  obtain ⟨A,a,r1,hr0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons tail
  have h0 : A=12 ∧ a=0 ∧ SevenColumn.carry A 0=1 := by
    simpa using nongrowing_inverse_unique 4 A 0 1 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,r2,hr1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=1 ∧ b=1 ∧ SevenColumn.carry B 1=0 := by
    simpa using nongrowing_inverse_unique 4 B 1 0 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  have hr2 : r2=[] := by cases tail1 <;> rfl
  rw [hs,hr0,hr1,hr2,h0.1,h1.1]

private theorem two_seventeen_nine_four_nongrowing_sources
    (s : List Nat) (h : NoOverflow [2,17,9,4] s 0 0) :
    s=[1,8,9,12] ∨ s=[1,8,14,11] := by
  obtain ⟨r,hs,tail⟩ := two_seventeen_nongrowing_head 9 4 s h
  obtain ⟨A,a,r1,hr0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons tail
  have hcases := (upperThirdPrior% nongrowing_nine_zero_one) A a hA ha hy0 he0
  rcases hcases with ⟨hA9,ha1,hAlow⟩ | ⟨hA14,ha1,hAlow⟩
  · rw [hAlow,ha1] at tail0
    obtain ⟨B,b,r2,hr1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
    have h1 : B=12 ∧ b=0 ∧ SevenColumn.carry B 0=1 := by
      simpa using nongrowing_inverse_unique 4 B 0 1 b
        (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
    have hr2 : r2=[] := by cases tail1 <;> rfl
    left
    rw [hs,hr0,hr1,hr2,hA9,h1.1]
  · rw [hAlow,ha1] at tail0
    obtain ⟨B,b,r2,hr1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
    have h1 : B=11 ∧ b=1 ∧ SevenColumn.carry B 1=1 := by
      simpa using nongrowing_inverse_unique 4 B 1 1 b
        (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
    have hr2 : r2=[] := by cases tail1 <;> rfl
    right
    rw [hs,hr0,hr1,hr2,hA14,h1.1]

private theorem two_seventeen_nine_nine_nongrowing_sources
    (s : List Nat) (h : NoOverflow [2,17,9,9] s 0 0) :
    s=[1,8,9,9] ∨ s=[1,8,9,14] ∨ s=[1,8,14,14] := by
  obtain ⟨r,hs,tail⟩ := two_seventeen_nongrowing_head 9 9 s h
  obtain ⟨A,a,r1,hr0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons tail
  have hcases := (upperThirdPrior% nongrowing_nine_zero_one) A a hA ha hy0 he0
  rcases hcases with ⟨hA9,ha1,hAlow⟩ | ⟨hA14,ha1,hAlow⟩
  · rw [hAlow,ha1] at tail0
    obtain ⟨B,b,r2,hr1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
    have hBcases := (upperThirdPrior% nongrowing_nine_zero_one) B b hB hb hy1 he1
    have hr2 : r2=[] := by cases tail1 <;> rfl
    rcases hBcases with ⟨hB9,_hb1,_hBlow⟩ | ⟨hB14,_hb1,_hBlow⟩
    · left
      rw [hs,hr0,hr1,hr2,hA9,hB9]
    · right; left
      rw [hs,hr0,hr1,hr2,hA9,hB14]
  · rw [hAlow,ha1] at tail0
    obtain ⟨B,b,r2,hr1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
    have h1 := (upperFifthSelectedAccepted% nongrowing_nine_one_one) B b hB hb hy1 he1
    have hr2 : r2=[] := by cases tail1 <;> rfl
    right; right
    rw [hs,hr0,hr1,hr2,hA14,h1.1]

private theorem one_eight_delayed_output_bounds
    (B F : Nat) (hB1 : 1≤B) (hB8 : B≤8) (s : List Nat)
    (h : OverflowTail [8,7+B,F] s 10 1 1) :
    B≤F+1 ∧ F≤B+10 := by
  obtain ⟨A,u,s1,_hs0,hA,hu,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨C,v,s2,_hs1,hC,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨D,w,_s3,_hs2,_hD,hw,hy2,he2,_tail2⟩ := overflow_uncons tail1
  obtain ⟨hAeq,hAlow⟩ := growing_source_balance 1 7 1 A u v
    (by decide) (by decide) (by decide) hA hu hv hy0 he0 hy1
  rw [hAeq] at hy1
  rw [hAlow,hAeq] at he1
  obtain ⟨hCeq,hClow⟩ := growing_source_balance 7 B u C v w
    hB1 hB8 hu hC hv hw hy1 he1 hy2
  rw [hCeq] at hy2
  rw [hAlow,hClow,hCeq] at he2
  exact growing_output_bounds B v F D w hv hw hy2 he2

private theorem two_seventeen_growing_false
    (A B : Nat) (s : List Nat) (h : OverflowTail [17,A,B] s 11 1 1) : False := by
  obtain ⟨C,u,_r,_hs,_hC,hu,hy,he,_tail⟩ := overflow_uncons h
  have hbound := growing_output_bounds 2 1 17 C u (by decide) hu hy he
  omega

private theorem actual_two_seventeen_selected_predecessor
    (t L A B : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,17,A,B])
    (hcases : (A=4 ∧ B=4) ∨ (A=9 ∧ B=4) ∨ (A=9 ∧ B=9)) :
    ∃ e K,
      Canonical (orbit 196 (t-1)) e K ∧ K=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=0 ∧
      (wordPrefix (columnSum e K) 4=[1,8,9,9] ∨
       wordPrefix (columnSum e K) 4=[1,8,14,11] ∨
       wordPrefix (columnSum e K) 4=[1,8,14,14]) ∧
      t-1<t := by
  obtain ⟨e,K,he,hKL,hw,hmap,ho,hno⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.actual_nongrowing_four_relation
      t L 2 17 A B d hL hd hp (by
        intro q K ha hK hip
        exact short_forward_nongrowing 2 [17,A,B] (by decide) (by decide)
          (two_seventeen_growing_false A B) q K ha hK hip)
  have hK5 : 5≤K := by omega
  have hfinal :
      wordPrefix (columnSum e K) 4=[1,8,9,9] ∨
      wordPrefix (columnSum e K) 4=[1,8,14,11] ∨
      wordPrefix (columnSum e K) 4=[1,8,14,14] := by
    rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have hs := two_seventeen_four_four_nongrowing_source _ hno
      exact False.elim ((nineTwelveReturn% actual_one_four_dead)
        8 12 1 (by
          intro s h
          have hb := one_eight_delayed_output_bounds 5 1 (by decide) (by decide) s h
          omega) (t-1) K e hK5 he hs)
    · have hs := two_seventeen_nine_four_nongrowing_sources _ hno
      rcases hs with hbad | hgood
      · exact False.elim
          (Actual196OneEightNineTwelveObstruction.actual_one_eight_nine_twelve_impossible
            (t-1) K e hK5 he hbad)
      · exact Or.inr (Or.inl hgood)
    · have hs := two_seventeen_nine_nine_nongrowing_sources _ hno
      rcases hs with hgood | hbad | hgood
      · exact Or.inl hgood
      · exact False.elim ((nineTwelveReturn% actual_one_four_dead)
          8 9 14 (by
            intro s h
            have hb := one_eight_delayed_output_bounds 2 14 (by decide) (by decide) s h
            omega) (t-1) K e hK5 he hbad)
      · exact Or.inr (Or.inr hgood)
  have ht := actual_width_four_positive t L d (by omega) hd
  exact ⟨e,K,he,hKL,hw,hmap,ho,hfinal,(by omega)⟩

private theorem actual_five_fourteen_predecessor_alternatives
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,14,9,9]) :
    ∃ e K,
      Canonical (orbit 196 (t-1)) e K ∧ 4≤K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      t-1<t ∧
      (DecimalDigits.carry (columnSum e K) K=1 ∨
       (DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
        (wordPrefix (columnSum e K) 4=[2,17,4,4] ∨
         wordPrefix (columnSum e K) 4=[2,17,9,4] ∨
         wordPrefix (columnSum e K) 4=[2,17,9,9]) ∧
        ∃ r J,
          Canonical (orbit 196 ((t-1)-1)) r J ∧ J=K ∧
          nextWidth (columnSum r J) J=K ∧
          (∀ i, i<K → nextColumns (columnSum r J) J i=columnSum e K i) ∧
          DecimalDigits.carry (columnSum r J) J=0 ∧
          (wordPrefix (columnSum r J) 4=[1,8,9,9] ∨
           wordPrefix (columnSum r J) 4=[1,8,14,11] ∨
           wordPrefix (columnSum r J) 4=[1,8,14,14]) ∧
          (t-1)-1<t-1)) := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hK4 : 4≤K := by omega
  refine ⟨e,K,he,hK4,hw,hmap,(by omega),?_⟩
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by simpa [nextWidth,ho] using hw
    have hip := ((kOneReturnAccepted% image_four) q K L d (by omega) hmap).trans hp
    have hno := nongrowing_prefix q K 4 [5,14,9,9] ha hK4 ho hip
    have hsource := five_fourteen_nine_nine_nongrowing_cases _ hno
    have hselected : ∃ A B,
        wordPrefix q 4=[2,17,A,B] ∧
        ((A=4 ∧ B=4) ∨ (A=9 ∧ B=4) ∨ (A=9 ∧ B=9)) := by
      rcases hsource with h44 | h94 | h99
      · exact ⟨4,4,h44,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨9,4,h94,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
      · exact ⟨9,9,h99,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
    obtain ⟨A,B,hpq,hcases⟩ := hselected
    obtain ⟨r,J,hr,hJK,hwr,hmapr,hngr,hfinal,hager⟩ :=
      actual_two_seventeen_selected_predecessor (t-1) K A B e (by omega) he hpq hcases
    exact Or.inr ⟨ho,hKL,hsource,r,J,hr,hJK,hwr,hmapr,hngr,hfinal,hager⟩
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    apply Or.inl
    change DecimalDigits.carry q K=1
    omega


private theorem sixteen_twelve_zero_seven_nongrowing_source
    (s : List Nat) (h : NoOverflow [16,12,0,7] s 0 0) :
    s=[8,6,0,3] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=8 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 16 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=6 ∧ b=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 12 B 0 0 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,_hC,_hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 := (kOneReturnAccepted% nongrowing_zero_zero) C c hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,n,s4,hs3,hD,hn,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=3 ∧ n=1 ∧ SevenColumn.carry D 0=0 := by
    simpa using nongrowing_inverse_unique 7 D 0 0 n
      (by decide) (by decide) (by decide) hD (by decide) hn hy3 he3
  have hs4 : s4=[] := by cases tail3 <;> rfl
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1,h3.1]

private theorem eight_six_zero_three_nongrowing_source
    (s : List Nat) (h : NoOverflow [8,6,0,3] s 0 0) :
    s=[4,3,0,1] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=4 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 8 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=3 ∧ b=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 6 B 0 0 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,_hC,_hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 := (kOneReturnAccepted% nongrowing_zero_zero) C c hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,n,s4,hs3,hD,hn,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=1 ∧ n=1 ∧ SevenColumn.carry D 0=0 := by
    simpa using nongrowing_inverse_unique 3 D 0 0 n
      (by decide) (by decide) (by decide) hD (by decide) hn hy3 he3
  have hs4 : s4=[] := by cases tail3 <;> rfl
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1,h3.1]

private theorem four_three_zero_one_nongrowing_source
    (s : List Nat) (h : NoOverflow [4,3,0,1] s 0 0) :
    s=[2,1,10,0] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=2 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 4 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=1 ∧ b=1 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 3 B 0 0 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 := (kOneReturnAccepted% nongrowing_zero_reverse_one) C c hC hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,n,s4,hs3,hD,hn,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=0 ∧ n=0 ∧ SevenColumn.carry D 1=0 := by
    simpa using nongrowing_inverse_unique 1 D 1 0 n
      (by decide) (by decide) (by decide) hD (by decide) hn hy3 he3
  have hs4 : s4=[] := by cases tail3 <;> rfl
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1,h3.1]

private theorem four_three_zero_one_growing_false
    (s : List Nat) (h : OverflowTail [3,0,1] s 13 1 1) : False := by
  obtain ⟨A,u,s1,_hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,_s2,_hs1,_hB,hv,hy1,he1,_tail1⟩ := overflow_uncons tail0
  have hdigit : SevenColumn.lowDigit 13 u=3+u := by
    simp only [SevenColumn.lowDigit]
    omega
  rw [hdigit] at he0
  have hu0 : u=0 := by omega
  have hAzero : SevenColumn.lowDigit A 1=0 := by omega
  rw [hu0] at hy1
  have hAvalue := (nineTwelveReturn% low_one_zero_reverse_zero) A v hA hv hy1 hAzero
  rw [hAvalue.2.2,hAvalue.1,hAvalue.2.1] at he1
  simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at he1
  omega

private theorem two_one_ten_zero_nongrowing_false
    (s : List Nat) (h : NoOverflow [2,1,10,0] s 0 0) : False := by
  obtain ⟨A,a,s1,_hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=1 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 2 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,_hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=0 ∧ b=1 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 1 B 0 0 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,_hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=15 ∧ c=0 ∧ SevenColumn.carry C 0=1 := by
    simpa using nongrowing_inverse_unique 10 C 0 1 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,n,_s4,_hs3,_hD,_hn,hy3,he3,_tail3⟩ := nongrowing_uncons tail2
  exact (kOneReturnAccepted% nongrowing_zero_lower_one_impossible) D n hy3 he3

private theorem two_one_ten_zero_growing_source
    (s : List Nat) (h : OverflowTail [1,10,0] s 11 1 1) :
    s=[9,0,0] := by
  obtain ⟨A,u,s1,hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,s2,hs1,hB,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,w,s3,hs2,hC,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r,hr,hy3⟩ := tail2.outer_carry
  have hdigit : SevenColumn.lowDigit 11 u=1+u := by
    simp only [SevenColumn.lowDigit]
    omega
  rw [hdigit] at he0
  have hu0 : u=0 := by omega
  have hAzero : SevenColumn.lowDigit A 1=0 := by omega
  rw [hu0] at hy1
  have hAvalue := (nineTwelveReturn% low_one_zero_reverse_zero) A v hA hv hy1 hAzero
  rw [hAvalue.2.2,hAvalue.1,hAvalue.2.1] at he1
  have hBone : SevenColumn.lowDigit B 1=1 := by
    have hnine : SevenColumn.lowDigit 9 0=9 := by decide
    rw [hnine] at he1
    omega
  rw [hAvalue.2.1] at hy2
  have hBvalue := (nineTwelveReturn% low_one_one_reverse_zero) B w hB hw hy2 hBone
  rw [hAvalue.2.2,hBvalue.2,hBvalue.1] at he2
  have hCzero : C=0 := by
    simp only [SevenColumn.lowDigit,SevenColumn.carry,Nat.zero_add,Nat.add_zero] at he2 hy3
    omega
  have hs3 : s3=[] := by cases tail2 <;> rfl
  rw [hs0,hs1,hs2,hs3,hAvalue.1,hBvalue.1,hCzero]

private theorem eleven_nine_zero_zero_nongrowing_source
    (s : List Nat) (h : NoOverflow [11,9,0,0] s 0 0) :
    s=[5,14,9,9] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=5 ∧ a=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 11 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := (upperThirdPrior% nongrowing_nine_zero_one) B b hB hb hy1 he1
  rcases h1 with ⟨hB9,hb1,hBlow⟩ | ⟨hB14,hb1,hBlow⟩
  · rw [hBlow,hb1] at tail1
    obtain ⟨C,c,s3,_hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 := (kOneReturnAccepted% nongrowing_zero_reverse_one) C c hC hc hy2 he2
    rw [h2.2.2,h2.2.1] at tail2
    obtain ⟨D,n,_s4,_hs3,_hD,_hn,hy3,he3,_tail3⟩ := nongrowing_uncons tail2
    exact False.elim
      ((kOneReturnAccepted% nongrowing_zero_lower_one_impossible) D n hy3 he3)
  · rw [hBlow,hb1] at tail1
    obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 := (nineTwelveReturn% zero_lower_one_reverse_one) C c hC hc hy2 he2
    rw [h2.2.2,h2.2.1] at tail2
    obtain ⟨D,n,s4,hs3,hD,hn,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have h3 := (nineTwelveReturn% zero_lower_one_reverse_one) D n hD hn hy3 he3
    have hs4 : s4=[] := by cases tail3 <;> rfl
    rw [hs0,hs1,hs2,hs3,hs4,h0.1,hB14,h2.1,h3.1]

private theorem actual_nongrowing_four_exact
    (t L u v w x : Nat) (d : Nat → Nat) (s : List Nat)
    (hL : 5≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[u,v,w,x])
    (hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[u,v,w,x] →
      DecimalDigits.carry q K=0)
    (hsource : ∀ a, NoOverflow [u,v,w,x] a 0 0 → a=s) :
    ∃ e, SameNongrowingFourStep t L d e L [u,v,w,x] s ∧ t-1<t := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hKL,hw,hmap,hng,hno⟩ :=
    actual_nongrowing_four_relation t L u v w x d hL hd hp hmode
  subst K
  have hs := hsource _ hno
  exact ⟨e,⟨he,rfl,hw,hmap,hng,hp,hs,hno⟩,(by omega)⟩

private theorem actual_two_one_ten_zero_growing
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,1,10,0]) :
    ∃ e K,
      Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 4=[11,9,0,0] ∧
      OverflowTail [1,10,0] (segment (columnSum e K) 1 3) 11 1 1 ∧
      t-1<t := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hK5 : 5≤K := by omega
  have hip := (image_four q K L d (by omega) hmap).trans hp
  have hgrow : DecimalDigits.carry q K=1 := by
    by_cases hng : DecimalDigits.carry q K=0
    · have hno := nongrowing_prefix q K 4 [2,1,10,0] ha (by omega) hng hip
      exact False.elim (two_one_ten_zero_nongrowing_false _ hno)
    · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  have hKL : K+1=L := by simpa [nextWidth,hgrow] using hw
  obtain ⟨hhead,htail⟩ :=
    growing_four_frame 2 1 10 0 (by decide) (by decide) q K ha (by omega) hgrow hip
  have hs := two_one_ten_zero_growing_source _ htail
  have hep : wordPrefix q 4=[11,9,0,0] := by
    change q 0 :: segment q 1 3=[11,9,0,0]
    rw [hhead,hs]
  exact ⟨e,K,he,hK5,hKL,hw,hmap,hgrow,hep,htail,(by omega)⟩

def FiveFourteenIncomingHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K,
    Canonical (orbit 196 (t-1)) e K ∧ 4≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    t-1<t ∧
    (DecimalDigits.carry (columnSum e K) K=1 ∨
     (DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      (wordPrefix (columnSum e K) 4=[2,17,4,4] ∨
       wordPrefix (columnSum e K) 4=[2,17,9,4] ∨
       wordPrefix (columnSum e K) 4=[2,17,9,9]) ∧
      ∃ r J,
        Canonical (orbit 196 ((t-1)-1)) r J ∧ J=K ∧
        nextWidth (columnSum r J) J=K ∧
        (∀ i, i<K → nextColumns (columnSum r J) J i=columnSum e K i) ∧
        DecimalDigits.carry (columnSum r J) J=0 ∧
        (wordPrefix (columnSum r J) 4=[1,8,9,9] ∨
         wordPrefix (columnSum r J) 4=[1,8,14,11] ∨
         wordPrefix (columnSum r J) 4=[1,8,14,14]) ∧
        (t-1)-1<t-1))

def SixteenTwelveZeroSevenActualAncestors
    (t L : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 6≤L ∧
  wordPrefix (columnSum d L) 4=[16,12,0,7] ∧
  ∃ a b c e K f,
    SameNongrowingFourStep t L d a L [16,12,0,7] [8,6,0,3] ∧
    SameNongrowingFourStep (t-1) L a b L [8,6,0,3] [4,3,0,1] ∧
    SameNongrowingFourStep (t-1-1) L b c L [4,3,0,1] [2,1,10,0] ∧
    Canonical (orbit 196 (t-1-1-1-1)) e K ∧ 5≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum c L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    wordPrefix (columnSum e K) 4=[11,9,0,0] ∧
    OverflowTail [1,10,0] (segment (columnSum e K) 1 3) 11 1 1 ∧
    SameNongrowingFourStep (t-1-1-1-1) K e f K [11,9,0,0] [5,14,9,9] ∧
    FiveFourteenIncomingHistory (t-1-1-1-1-1) K f ∧
    t-1<t ∧ t-1-1<t-1 ∧ t-1-1-1<t-1-1 ∧
    t-1-1-1-1<t-1-1-1 ∧ t-1-1-1-1-1<t-1-1-1-1

theorem actual_sixteen_twelve_zero_seven_ancestry
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[16,12,0,7]) :
    SixteenTwelveZeroSevenActualAncestors t L d := by
  have hmode16 : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[16,12,0,7] →
      DecimalDigits.carry q K=0 := by
    intro q K ha _hK hip
    have hhead : nextColumns q K 0=16 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) hip
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨a,hstepa,hagea⟩ :=
    actual_nongrowing_four_exact t L 16 12 0 7 d [8,6,0,3]
      (by omega) hd hp hmode16 sixteen_twelve_zero_seven_nongrowing_source
  have ha := hstepa.1
  have hpa : wordPrefix (columnSum a L) 4=[8,6,0,3] :=
    hstepa.2.2.2.2.2.2.1
  have hmode8 : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[8,6,0,3] →
      DecimalDigits.carry q K=0 := by
    intro q K hq hK hip
    exact (kOneReturnAccepted% forward_small_second_nongrowing)
      8 6 [0,3] (by decide) (by decide) (by decide) q K hq hK hip
  obtain ⟨b,hstepb,hageb⟩ :=
    actual_nongrowing_four_exact (t-1) L 8 6 0 3 a [4,3,0,1]
      (by omega) ha hpa hmode8 eight_six_zero_three_nongrowing_source
  have hb := hstepb.1
  have hpb : wordPrefix (columnSum b L) 4=[4,3,0,1] :=
    hstepb.2.2.2.2.2.2.1
  have hmode4 : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[4,3,0,1] →
      DecimalDigits.carry q K=0 := by
    intro q K hq hK hip
    exact short_forward_nongrowing 4 [3,0,1] (by decide) (by decide)
      four_three_zero_one_growing_false q K hq hK hip
  obtain ⟨c,hstepc,hagec⟩ :=
    actual_nongrowing_four_exact (t-1-1) L 4 3 0 1 b [2,1,10,0]
      (by omega) hb hpb hmode4 four_three_zero_one_nongrowing_source
  have hc := hstepc.1
  have hpc : wordPrefix (columnSum c L) 4=[2,1,10,0] :=
    hstepc.2.2.2.2.2.2.1
  obtain ⟨e,K,he,hK,hKL,hw,hmap,hgrow,hep,htail,hagee⟩ :=
    actual_two_one_ten_zero_growing (t-1-1-1) L c hL hc hpc
  have hmode11 : ∀ q J, Admissible J q → 4≤J →
      wordPrefix (nextColumns q J) 4=[11,9,0,0] →
      DecimalDigits.carry q J=0 := by
    intro q J hq _hJ hip
    have hhead : nextColumns q J 0=11 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) hip
    exact forward_head_gt_ten_nongrowing q J hq (by omega)
  obtain ⟨f,hstepf,hagef⟩ :=
    actual_nongrowing_four_exact (t-1-1-1-1) K 11 9 0 0 e [5,14,9,9]
      hK he hep hmode11 eleven_nine_zero_zero_nongrowing_source
  have hf := hstepf.1
  have hpf : wordPrefix (columnSum f K) 4=[5,14,9,9] :=
    hstepf.2.2.2.2.2.2.1
  have hfuture : FiveFourteenIncomingHistory (t-1-1-1-1-1) K f :=
    actual_five_fourteen_predecessor_alternatives (t-1-1-1-1-1) K f hK hf hpf
  exact ⟨hd,hL,hp,a,b,c,e,K,f,hstepa,hstepb,hstepc,he,hK,hKL,hw,hmap,
    hgrow,hep,htail,hstepf,hfuture,hagea,hageb,hagec,hagee,hagef⟩

def HighFourthUpperFifthActualAncestry
    (t L b p : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 6≤L ∧ b<2 ∧ p<2 ∧
  wordPrefix (columnSum d L) 6=[15,0,7,15,14,7+b+9*p] ∧
  ∃ u K e J F,
    Canonical (orbit 196 (t-1)) u K ∧
    Canonical (orbit 196 ((t-1)-1)) e J ∧
    9≤L ∧ K=L ∧ J+1=K ∧ 8≤J ∧
    nextWidth (columnSum u K) K=L ∧
    nextWidth (columnSum e J) J=K ∧
    (∀ i, i<L → nextColumns (columnSum u K) K i=columnSum d L i) ∧
    (∀ i, i<K → nextColumns (columnSum e J) J i=columnSum u K i) ∧
    DecimalDigits.carry (columnSum u K) K=0 ∧
    DecimalDigits.carry (columnSum e J) J=1 ∧
    wordPrefix (columnSum u K) 6=[7,10,3,7,17,F] ∧
    wordPrefix (columnSum e J) 6=[16,12,0,7,9,F+10] ∧
    ((p=0 ∧ F=3) ∨ (p=1 ∧ b=0 ∧ F=7) ∨ (p=1 ∧ b=1 ∧ F=8)) ∧
    t-1<t ∧ (t-1)-1<t-1 ∧
    SixteenTwelveZeroSevenActualAncestors ((t-1)-1) J e

theorem actual_fifteen_zero_seven_high_fourth_upper_fifth_ancestry
    (t L b p : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hpbit : p<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,14,7+b+9*p]) :
    HighFourthUpperFifthActualAncestry t L b p d := by
  obtain ⟨u,K,e,J,F,hu,he,hL9,hKL,hJK,hJ,hwu,hwe,hmapu,hmape,
    hng,hgrow,hup,hep,hcases,hageu,hagee⟩ :=
    actual_high_upper_two_predecessors t L b p d hL hb hpbit hd hp
  have hep4 : wordPrefix (columnSum e J) 4=[16,12,0,7] :=
    congrArg (fun xs : List Nat => xs.take 4) hep
  have hanc := actual_sixteen_twelve_zero_seven_ancestry ((t-1)-1) J e
    (by omega) he hep4
  exact ⟨hd,hL,hb,hpbit,hp,u,K,e,J,F,hu,he,hL9,hKL,hJK,hJ,hwu,hwe,hmapu,
    hmape,hng,hgrow,hup,hep,hcases,hageu,hagee,hanc⟩

end Actual196FifteenZeroSevenHighFourthUpperFifthAncestry
#print axioms Actual196FifteenZeroSevenHighFourthUpperFifthAncestry.actual_sixteen_twelve_zero_seven_ancestry
#print axioms Actual196FifteenZeroSevenHighFourthUpperFifthAncestry.actual_fifteen_zero_seven_high_fourth_upper_fifth_ancestry
