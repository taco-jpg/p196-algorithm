import Lean
import P196.Actual196ThreeLargeSecondObstruction
import P196.Actual196TwelveTwelveLowFifthRestriction

/-!
Actual ancestry of the retained lower-bit, upper-fifth branch.
The head-fifteen exclusion is applied to the SAME growing predecessor.
The zero second-source alternative and all remaining bits are retained.
-/
namespace Actual196TwelveTwelveLowerBitUpperFifthAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwelveTwelveLowFifthRestriction
open Actual196ThreeLargeSecondObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "lowerBitUpperAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwelveTwelveLowFifthRestriction
    (`Actual196TwelveTwelveLowFifthRestriction ++ n.getId)))

private theorem prefix_four (q : Nat → Nat) :
    wordPrefix q 4=[q 0,q 1,q 2,q 3] := by
  rfl

private theorem prefix_six (q : Nat → Nat) :
    wordPrefix q 6=[q 0,q 1,q 2,q 3,q 4,q 5] := by
  rfl

private theorem image_four (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 4≤L)
    (hcols : ∀ i, i<L → nextColumns q K i=columnSum d L i) :
    wordPrefix (nextColumns q K) 4=wordPrefix (columnSum d L) 4 := by
  rw [prefix_four,prefix_four,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega)]

private theorem image_six (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 6≤L)
    (hcols : ∀ i, i<L → nextColumns q K i=columnSum d L i) :
    wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d L) 6 := by
  rw [prefix_six,prefix_six,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega),
    hcols 5 (by omega)]

private theorem nongrowing_nine_zero_one
    (A z : Nat) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=1)
    (he : 9=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    (A=9 ∧ z=1 ∧ SevenColumn.carry A 0=0) ∨
    (A=14 ∧ z=1 ∧ SevenColumn.carry A 0=1) := by
  have hz01 : z=0 ∨ z=1 := by omega
  rcases hz01 with rfl|rfl
  · have he' : 9=A%10+A%10 := by
      simpa only [SevenColumn.lowDigit,Nat.add_zero] using he
    omega
  · have hport : (A+1)/10=1 := by
      simpa only [SevenColumn.carry] using hy
    by_cases hsmall : A<10
    · have h9 : A=9 := by omega
      subst A
      exact Or.inl ⟨rfl,rfl,by decide⟩
    · have hmod0 : A%10=A-10 := by omega
      have hmod1 : (A+1)%10=A-9 := by omega
      have he' : 9=(A-10)+(A-9) := by
        simpa only [SevenColumn.lowDigit,Nat.add_zero,hmod0,hmod1] using he
      have h14 : A=14 := by omega
      subst A
      exact Or.inr ⟨rfl,rfl,by decide⟩

private theorem growing_maximum_forces_nine
    (v A x y z : Nat) (hv : 1≤v) (hV : v≤8) (hA : A<19)
    (hx : x<2) (hy : y<2) (hz : z<2)
    (hport : SevenColumn.carry A z=y)
    (he : v+10=SevenColumn.lowDigit A x+
      SevenColumn.lowDigit (v+9*x) y) :
    x=0 ∧ y=1 ∧ A=9 ∧ z=1 ∧ SevenColumn.carry A x=0 := by
  have hx01 : x=0 ∨ x=1 := by omega
  have hy01 : y=0 ∨ y=1 := by omega
  rcases hx01 with rfl|rfl <;> rcases hy01 with rfl|rfl
  · have hvmod : v%10=v := Nat.mod_eq_of_lt (by omega)
    have he' : v+10=A%10+v := by
      simpa only [SevenColumn.lowDigit,Nat.mul_zero,Nat.add_zero,hvmod] using he
    have hmod := Nat.mod_lt A (by decide : 0<10)
    omega
  · have hvmod : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
    have he' : v+10=A%10+(v+1) := by
      simpa only [SevenColumn.lowDigit,Nat.mul_zero,Nat.add_zero,hvmod] using he
    have h9 : A=9 := by omega
    subst A
    have hz1 : z=1 := by
      simp only [SevenColumn.carry] at hport
      omega
    exact ⟨rfl,rfl,rfl,hz1,by decide⟩
  · have hvmod : (v+9)%10=v-1 := by omega
    have he' : v+10=(A+1)%10+(v-1) := by
      simpa only [SevenColumn.lowDigit,Nat.mul_one,Nat.add_zero,hvmod] using he
    have hmod := Nat.mod_lt (A+1) (by decide : 0<10)
    omega
  · have hvmod : (v+9+1)%10=v := by omega
    have he' : v+10=(A+1)%10+v := by
      simpa only [SevenColumn.lowDigit,Nat.mul_one,hvmod] using he
    have hmod := Nat.mod_lt (A+1) (by decide : 0<10)
    omega

private theorem seven_nine_eighteen_nongrowing_source
    (C : Nat) (s : List Nat) (h : NoOverflow [7,9,18,C] s 0 0) :
    ∃ rest, s=3::14::rest := by
  obtain ⟨A,z,s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=3 ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 7 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,w,s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  rcases nongrowing_nine_zero_one B w hB hw hy1 he1 with h9|h14
  · rw [h9.2.2,h9.2.1] at tail1
    obtain ⟨D,u,_s3,_hs2,hD,hu,hy2,he2,_tail2⟩ := nongrowing_uncons tail1
    have hup := (lowerBitUpperAccepted% nongrowing_reverse_one_upper)
      D u hD hu hy2
    omega
  · refine ⟨s2,?_⟩
    rw [hs0,hs1,h0.1,h14.1]

private theorem seven_nine_eighteen_growing_impossible
    (C : Nat) (s : List Nat)
    (h : OverflowTail [9,18,C] s 16 1 1) : False := by
  obtain ⟨A,a,s1,_hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,_hs1,_hB,hb,hy1,he1,_tail1⟩ := overflow_uncons tail0
  have hfirst := growing_source_balance 7 2 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy0 he0 hy1
  rw [hfirst.2,hfirst.1] at he1
  rw [hfirst.1] at hy1
  have hup := (growing_output_bounds 2 a 18 B b ha hb hy1 he1).2
  omega

private theorem actual_seven_nine_eighteen_impossible
    (t L C : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[7,9,18,C]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨u,K,hu,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum u K
  have hqa : Admissible K q := canonical_admissible _ _ _ hu
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hK : 4≤K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by simpa [nextWidth,ho] using hw
    have hno := nongrowing_prefix q K 4 [7,9,18,C] hqa hK ho hip
    obtain ⟨rest,hs⟩ := seven_nine_eighteen_nongrowing_source C (wordPrefix q 4) hno
    have hp2 := congrArg (fun xs : List Nat => xs.take 2) hs
    change wordPrefix (columnSum u K) 2=[3,14] at hp2
    exact actual_three_large_second_impossible (t-1) K 14 u
      (by omega) (by decide) hu hp2
  · have hc := DecimalDigits.carry_bounded q K hqa.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have htail := (growing_four_frame 7 9 18 C
      (by decide) (by decide) q K hqa hK ho1 hip).2
    exact seven_nine_eighteen_growing_impossible C (segment q 1 3) htail

private theorem seven_fourteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [7,14,17,12] s 0 0) :
    ∃ rest, s=3::17::rest := by
  obtain ⟨A,z,s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=3 ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 7 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,w,s2,hs1,hB,hw,hy1,he1,_tail1⟩ := nongrowing_uncons tail0
  have h1 : B=17 ∧ w=0 ∧ SevenColumn.carry B 0=1 := by
    simpa using nongrowing_inverse_unique 14 B 0 1 w
      (by decide) (by decide) (by decide) hB (by decide) hw hy1 he1
  refine ⟨s2,?_⟩
  rw [hs0,hs1,h0.1,h1.1]

private theorem seven_fourteen_growing_impossible
    (s : List Nat) (h : OverflowTail [14,17,12] s 16 1 1) : False := by
  obtain ⟨A,a,s1,_hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,s2,_hs1,hB,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hfirst := growing_source_balance 7 7 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy0 he0 hy1
  rw [hfirst.2,hfirst.1] at he1
  rw [hfirst.2] at tail1
  obtain ⟨C,c,_s3,_hs2,_hC,hc,hy2,he2,_tail2⟩ := overflow_uncons tail1
  obtain ⟨_ha0,_hb1,hB9,hc1,hcarry⟩ :=
    growing_maximum_forces_nine 7 B a b c
      (by decide) (by decide) hB ha hb hc hy2 he1
  rw [hcarry,hB9,hc1] at he2
  have he2' : 12=C%10 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero] using he2
  have hmod := Nat.mod_lt C (by decide : 0<10)
  omega

private theorem actual_seven_fourteen_seventeen_twelve_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[7,14,17,12]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨u,K,hu,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum u K
  have hqa : Admissible K q := canonical_admissible _ _ _ hu
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hK : 4≤K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by simpa [nextWidth,ho] using hw
    have hno := nongrowing_prefix q K 4 [7,14,17,12] hqa hK ho hip
    obtain ⟨rest,hs⟩ := seven_fourteen_nongrowing_source (wordPrefix q 4) hno
    have hp2 := congrArg (fun xs : List Nat => xs.take 2) hs
    change wordPrefix (columnSum u K) 2=[3,17] at hp2
    exact actual_three_large_second_impossible (t-1) K 17 u
      (by omega) (by decide) hu hp2
  · have hc := DecimalDigits.carry_bounded q K hqa.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have htail := (growing_four_frame 7 14 17 12
      (by decide) (by decide) q K hqa hK ho1 hip).2
    exact seven_fourteen_growing_impossible (segment q 1 3) htail

private theorem fifteen_nine_nongrowing_source
    (s : List Nat) (h : NoOverflow [15,9,16,6] s 0 0) :
    (∃ C, s=[7,9,18,C]) ∨ s=[7,14,17,12] := by
  obtain ⟨A,z,s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=7 ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 15 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,w,s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  rcases nongrowing_nine_zero_one B w hB hw hy1 he1 with h9|h14
  · rw [h9.2.2,h9.2.1] at tail1
    obtain ⟨C,u,s3,hs2,hC,hu,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 : C=18 ∧ u=0 ∧ SevenColumn.carry C 0=1 := by
      simpa using nongrowing_inverse_unique 16 C 0 1 u
        (by decide) (by decide) (by decide) hC (by decide) hu hy2 he2
    obtain ⟨D,_v,s4,hs3,_hD,_hv,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
    have hs4 : s4=[] := by cases tail3 <;> rfl
    apply Or.inl
    refine ⟨D,?_⟩
    rw [hs0,hs1,hs2,hs3,hs4,h0.1,h9.1,h2.1]
  · rw [h14.2.2,h14.2.1] at tail1
    obtain ⟨C,u,s3,hs2,hC,hu,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 : C=17 ∧ u=1 ∧ SevenColumn.carry C 1=1 := by
      simpa using nongrowing_inverse_unique 16 C 1 1 u
        (by decide) (by decide) (by decide) hC (by decide) hu hy2 he2
    rw [h2.2.2,h2.2.1] at tail2
    obtain ⟨D,v,s4,hs3,hD,hv,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have h3 : D=12 ∧ v=1 ∧ SevenColumn.carry D 1=1 := by
      simpa using nongrowing_inverse_unique 6 D 1 1 v
        (by decide) (by decide) (by decide) hD (by decide) hv hy3 he3
    have hs4 : s4=[] := by cases tail3 <;> rfl
    apply Or.inr
    rw [hs0,hs1,hs2,hs3,hs4,h0.1,h14.1,h2.1,h3.1]

theorem actual_fifteen_nine_sixteen_six_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[15,9,16,6]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨u,K,hu,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum u K
  have hqa : Admissible K q := canonical_admissible _ _ _ hu
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hK : 4≤K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hh := congrArg (fun xs : List Nat => xs.headD 0) hip
  change nextColumns q K 0=15 at hh
  have ho := forward_head_gt_ten_nongrowing q K hqa (by omega)
  have hKL : K=L := by simpa [nextWidth,ho] using hw
  have hno := nongrowing_prefix q K 4 [15,9,16,6] hqa hK ho hip
  rcases fifteen_nine_nongrowing_source (wordPrefix q 4) hno with hfirst|hsecond
  · obtain ⟨C,hpC⟩ := hfirst
    exact actual_seven_nine_eighteen_impossible (t-1) K C u (by omega) hu hpC
  · exact actual_seven_fourteen_seventeen_twelve_impossible
      (t-1) K u (by omega) hu hsecond

private theorem lower_upper_fifth_nongrowing_source
    (b n : Nat) (hb : b<2) (hn : n<2) (s : List Nat)
    (h : NoOverflow [12,12,15,7,13,6+2*b+9*n] s 0 0) :
    s=[6,6,7,13,16,2+b+5*n] := by
  obtain ⟨A,z,s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=6 ∧ z=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 12 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,w,s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=6 ∧ w=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 12 B 0 0 w
      (by decide) (by decide) (by decide) hB (by decide) hw hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,u,s3,hs2,hC,hu,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=7 ∧ u=1 ∧ SevenColumn.carry C 0=0 := by
    simpa using nongrowing_inverse_unique 15 C 0 0 u
      (by decide) (by decide) (by decide) hC (by decide) hu hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,v,s4,hs3,hD,hv,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=13 ∧ v=1 ∧ SevenColumn.carry D 0=1 := by
    simpa using nongrowing_inverse_unique 7 D 0 1 v
      (by decide) (by decide) (by decide) hD (by decide) hv hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨E,r,s5,hs4,hE,hr,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 : E=16 ∧ r=0 ∧ SevenColumn.carry E 1=1 := by
    simpa using nongrowing_inverse_unique 13 E 1 1 r
      (by decide) (by decide) (by decide) hE (by decide) hr hy4 he4
  rw [h4.2.2,h4.2.1] at tail4
  obtain ⟨F,zf,s6,hs5,hF,hzf,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  have hlast := nongrowing_inverse_unique (6+2*b+9*n) F 1 0 zf
    (by omega) (by omega) (by omega) hF (by decide) hzf hy5 he5
  have h5 : F=2+b+5*n := by
    have hb01 : b=0 ∨ b=1 := by omega
    have hn01 : n=0 ∨ n=1 := by omega
    rcases hb01 with rfl|rfl <;> rcases hn01 with rfl|rfl <;>
      simpa using hlast.1
  have hs6 : s6=[] := by cases tail5 <;> rfl
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,h0.1,h1.1,h2.1,h3.1,h4.1,h5]

private theorem six_after_fifteen_source
    (A a k : Nat) (hA : A<19) (ha : a<2) (hk : k<2)
    (hy : SevenColumn.carry A k=a)
    (he : 6=SevenColumn.lowDigit A 1+SevenColumn.lowDigit 15 a) :
    A=9*a ∧ SevenColumn.carry A 1=a ∧ a≤k := by
  have he' : 3=SevenColumn.lowDigit A 1+SevenColumn.lowDigit 12 a := by
    have ha01 : a=0 ∨ a=1 := by omega
    rcases ha01 with rfl|rfl <;>
      simp_all only [SevenColumn.lowDigit] <;> omega
  exact (lowerBitUpperAccepted% three_after_twelve_source) A a k hA ha hk hy he'

private theorem lower_upper_fifth_growing_tail
    (b n K : Nat) (q : Nat → Nat) (ha : Admissible K q)
    (hK : 6≤K) (ho : DecimalDigits.carry q K=1)
    (hp : wordPrefix (nextColumns q K) 6=[6,6,7,13,16,2+b+5*n]) :
    OverflowTail [6,7,13,16,2+b+5*n] (segment q 1 5) 15 1 1 := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (nextColumns q K) 4=[6,6,7,13] at hp4
  have hzero := (growing_four_frame 6 6 7 13 (by decide) (by decide)
    q K ha (by omega) ho hp4).1
  have htail := actual_overflowTail q K 1 5 ha (by decide) hK ho
  have hidx : K-1+1=K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 5) (segment q 1 5)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 5=[6,7,13,16,2+b+5*n] at hrest
  have hlow : SevenColumn.carry 15 0=1 := by decide
  rw [hrest,hzero,hlow] at htail
  exact htail

private theorem lower_upper_fifth_growing_source
    (b n : Nat) (hb : b<2) (hn : n<2) (s : List Nat)
    (h : OverflowTail [6,7,13,16,2+b+5*n] s 15 1 1) :
    ∃ a k, a<2 ∧ k<2 ∧ a≤k ∧
      s=[9*a,7+9*k,6,9,12+b+5*n] := by
  have _hn_preserved : n<2 := hn
  obtain ⟨A,a,s1,hs0,hA,ha,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,k,s2,hs1,hB,hk,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hfirst := six_after_fifteen_source A a k hA ha hk hy1 he0
  rw [hfirst.2.1,hfirst.1] at he1
  rw [hfirst.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := overflow_uncons tail1
  have hsecond : B=7+9*k ∧ SevenColumn.carry B a=k := by
    simpa using (lowerBitUpperAccepted% three_seven_after_zero_nine_source)
      1 B a k c (by decide) hB ha hk hc hfirst.2.2 hy2 he1
  rw [hsecond.2,hsecond.1] at he2
  rw [hsecond.1] at hy2
  rw [hsecond.2] at tail2
  obtain ⟨D,d,s4,hs3,hD,hd,hy3,he3,tail3⟩ := overflow_uncons tail2
  have hthird := growing_source_balance 7 6 k C c d
    (by decide) (by decide) hk hC hc hd hy2 he2 hy3
  rw [hthird.2,hthird.1] at he3
  rw [hthird.2] at tail3
  obtain ⟨E,e,s5,hs4,hE,he,hy4,he4,tail4⟩ := overflow_uncons tail3
  obtain ⟨hc0,_hd1,hD9,he_one,hcarry⟩ :=
    growing_maximum_forces_nine 6 D c d e
      (by decide) (by decide) hD hc hd he hy4 he3
  rw [hcarry,hD9,he_one] at he4
  have hlast_digit : 2+b+5*n=E%10 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero] using he4
  have hs5 : s5=[] := by cases tail4 <;> rfl
  have hterminal : ∃ z, z<2 ∧ SevenColumn.carry E z=e := by
    cases tail4 with
    | nil hterm => exact hterm
  obtain ⟨z,hz,hterm⟩ := hterminal
  have hterm1 : SevenColumn.carry E z=1 := by
    simpa only [he_one] using hterm
  have hEge : 9≤E := by
    simp only [SevenColumn.carry] at hterm1
    omega
  have hEne : E≠9 := by
    intro h9
    have hh : 2+b+5*n=9 := by simpa only [h9] using hlast_digit
    omega
  have hEmod : E%10=E-10 := by omega
  have hEout : E=12+b+5*n := by
    rw [hEmod] at hlast_digit
    omega
  refine ⟨a,k,ha,hk,hfirst.2.2,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hfirst.1,hsecond.1,hthird.1,hD9,hEout,hc0]
  all_goals rfl

def UpperFifthActualIncomingHistory
    (t L b n : Nat) (d : Nat → Nat) : Prop :=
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
    t-1<t ∧ (t-1)-1<t-1

theorem actual_lower_bit_upper_fifth_incoming
    (t L b n : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hb : b<2) (hn : n<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[12,12,15,7,13,6+2*b+9*n]) :
    UpperFifthActualIncomingHistory t L b n d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨u,K,hu,hw0,hcols0⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum u K
  have hqa : Admissible K q := canonical_admissible _ _ _ hu
  change nextWidth q K=L at hw0
  have hmax : L≤K+1 := by
    rw [←hw0]
    unfold nextWidth
    split <;> omega
  have hK : 6≤K := by omega
  have hip := (image_six q K L d (by omega) hcols0).trans hp
  have hh := congrArg (fun xs : List Nat => xs.headD 0) hip
  change nextColumns q K 0=12 at hh
  have ho := forward_head_gt_ten_nongrowing q K hqa (by omega)
  have hKL : K=L := by simpa [nextWidth,ho] using hw0
  have hno := nongrowing_prefix q K 6 [12,12,15,7,13,6+2*b+9*n]
    hqa hK ho hip
  have hu_prefix := lower_upper_fifth_nongrowing_source b n hb hn (wordPrefix q 6) hno
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hu_prefix
  change wordPrefix (columnSum u K) 4=[6,6,7,13] at hp4
  obtain ⟨w,J,hw,_hJ,hJK,hw1,hcols1,hgrow,hage⟩ :=
    actual_six_six_selected_growing_predecessor (t-1) K 1 0 u
      (by omega) (by decide) (by decide) hu hp4
  let z := columnSum w J
  have hza : Admissible J z := canonical_admissible _ _ _ hw
  have hJ : 6≤J := by omega
  have hip1 := (image_six z J K u (by omega) hcols1).trans hu_prefix
  have htail := lower_upper_fifth_growing_tail b n J z hza hJ hgrow hip1
  obtain ⟨a,k,ha,hk,hak,hs⟩ :=
    lower_upper_fifth_growing_source b n hb hn (segment z 1 5) htail
  have hip4 := congrArg (fun xs : List Nat => xs.take 4) hip1
  change wordPrefix (nextColumns z J) 4=[6,6,7,13] at hip4
  have hhead := (growing_four_frame 6 6 7 13
    (by decide) (by decide) z J hza (by omega) hgrow hip4).1
  have hw_prefix : wordPrefix z 6=[15,9*a,7+9*k,6,9,12+b+5*n] := by
    change z 0::segment z 1 5=_
    rw [hhead,hs]
  have ha0 : a=0 := by
    by_cases heq : a=0
    · exact heq
    · have ha1 : a=1 := by omega
      have hk1 : k=1 := by omega
      have hpbad := congrArg (fun xs : List Nat => xs.take 4) hw_prefix
      have hp4bad : wordPrefix (columnSum w J) 4=[15,9,16,6] := by
        simpa only [ha1,hk1,Nat.mul_one] using hpbad
      exact False.elim (actual_fifteen_nine_sixteen_six_impossible
        ((t-1)-1) J w (by omega) hw hp4bad)
  have hw_final : wordPrefix (columnSum w J) 6=[15,0,7+9*k,6,9,12+b+5*n] := by
    simpa only [ha0,Nat.mul_zero] using hw_prefix
  exact ⟨hd,hL,hb,hn,hp,u,K,w,J,k,hu,hw,hKL,hJK,hJ,
    hw0,hw1,hcols0,hcols1,ho,hgrow,hk,hu_prefix,hw_final,(by omega),hage⟩

end Actual196TwelveTwelveLowerBitUpperFifthAncestry

#print axioms Actual196TwelveTwelveLowerBitUpperFifthAncestry.actual_fifteen_nine_sixteen_six_impossible
#print axioms Actual196TwelveTwelveLowerBitUpperFifthAncestry.actual_lower_bit_upper_fifth_incoming
