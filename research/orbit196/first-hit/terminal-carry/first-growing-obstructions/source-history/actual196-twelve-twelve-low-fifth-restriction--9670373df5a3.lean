import P196.Actual196FourteenSourceEighteenZeroReturnStructure

/-!
A same-ancestor mode and bit restriction for the source-second-twelve arm.
The first reused helpers are exact attributed text from the closed source/API
packet Actual196TwelveThreeLowFifthObstruction; they receive no new credit.
All actual predecessors, true widths and carry directions are retained.
The two surviving bit alternatives are not excluded here.
-/
namespace Actual196TwelveTwelveLowFifthRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5=[q 0,q 1,q 2,q 3,q 4] := by
  rfl

private theorem image_five
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 5≤L)
    (hcols : ∀ i, i<L → nextColumns q K i=columnSum d L i) :
    wordPrefix (nextColumns q K) 5=wordPrefix (columnSum d L) 5 := by
  rw [prefix_five,prefix_five,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega)]

private theorem growing_five_frame
    (v a b c d : Nat) (hv1 : 1≤v) (hv9 : v≤9)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5≤K)
    (ho : DecimalDigits.carry q K=1)
    (hp : wordPrefix (nextColumns q K) 5=[v,a,b,c,d]) :
    q 0=v+9 ∧ OverflowTail [a,b,c,d] (segment q 1 4) (v+9) 1 1 := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (nextColumns q K) 4=[v,a,b,c] at hp4
  have hzero := (growing_four_frame v a b c hv1 hv9 q K ha
    (by omega) ho hp4).1
  have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho
  have hidx : K-1+1=K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 4=[a,b,c,d] at hrest
  have hlow : SevenColumn.carry (v+9) 0=1 := by
    simp only [SevenColumn.carry]
    omega
  rw [hrest,hzero,hlow] at htail
  exact ⟨hzero,htail⟩

private theorem actual_nongrowing_five_relation
    (t L a b c d e : Nat) (f : Nat → Nat) (hL : 6≤L)
    (hf : Canonical (orbit 196 t) f L)
    (hp : wordPrefix (columnSum f L) 5=[a,b,c,d,e])
    (hmode : ∀ q K, Admissible K q → 5≤K →
      wordPrefix (nextColumns q K) 5=[a,b,c,d,e] →
      DecimalDigits.carry q K=0) :
    ∃ g K, Canonical (orbit 196 (t-1)) g K ∧ K=L ∧
      NoOverflow [a,b,c,d,e] (wordPrefix (columnSum g K) 5) 0 0 := by
  have ht := actual_width_four_positive t L f (by omega) hf
  obtain ⟨g,K,hg,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L f ht hf
  let q := columnSum g K
  have ha : Admissible K q := canonical_admissible _ _ _ hg
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [← hw]
    unfold nextWidth
    split <;> omega
  have hK : 5≤K := by omega
  have hip := (image_five q K L f (by omega) hcols).trans hp
  have ho := hmode q K ha hK hip
  have hKL : K=L := by simpa [nextWidth,ho] using hw
  exact ⟨g,K,hg,hKL,nongrowing_prefix q K 5 [a,b,c,d,e] ha hK ho hip⟩

private theorem forward_small_second_nongrowing
    (v w : Nat) (p : List Nat) (hv1 : 1≤v) (hv9 : v≤9)
    (hgap : w+1<v) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : p.length+2≤K)
    (hp : wordPrefix (nextColumns q K) (p.length+2)=v::w::p) :
    DecimalDigits.carry q K=0 := by
  apply short_forward_nongrowing v (w::p) hv1 hv9 ?_ q K ha hK hp
  intro s hs
  obtain ⟨A,z,_rest,_hshape,_hA,hz,hy,he,_tail⟩ := overflow_uncons hs
  have hb := growing_output_bounds v 1 w A z (by decide) hz hy he
  omega

private theorem nongrowing_zero_reverse_one
    (A z : Nat) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=1)
    (he : 0=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    A=10 ∧ z=0 ∧ SevenColumn.carry A 0=1 := by
  have _hA_preserved := hA
  have hvalues : A=10 ∧ z=0 := by
    unfold SevenColumn.lowDigit at he
    unfold SevenColumn.carry at hy
    omega
  refine ⟨hvalues.1,hvalues.2,?_⟩
  rw [hvalues.1]
  all_goals decide +kernel

private theorem nongrowing_reverse_one_upper
    (A z : Nat) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=1) :
    SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z≤17 := by
  have hsum : 10≤A+z := by
    unfold SevenColumn.carry at hy
    omega
  have hAlo : 9≤A := by omega
  by_cases h9 : A=9
  · have hz1 : z=1 := by omega
    subst A
    subst z
    decide +kernel
  · have hten : 10≤A := by omega
    unfold SevenColumn.lowDigit
    omega

private theorem prefix_four (q : Nat → Nat) :
    wordPrefix q 4=[q 0,q 1,q 2,q 3] := rfl

private theorem image_four
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hcols : ∀ i, i<L → nextColumns q K i=columnSum d L i) :
    wordPrefix (nextColumns q K) 4=wordPrefix (columnSum d L) 4 := by
  simp only [prefix_four]
  rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
    hcols 3 (by omega)]

private theorem actual_nongrowing_four_relation
    (t L a b c d : Nat) (f : Nat → Nat) (hL : 5≤L)
    (hf : Canonical (orbit 196 t) f L)
    (hp : wordPrefix (columnSum f L) 4=[a,b,c,d])
    (hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[a,b,c,d] →
      DecimalDigits.carry q K=0) :
    ∃ g K, Canonical (orbit 196 (t-1)) g K ∧ K=L ∧
      NoOverflow [a,b,c,d] (wordPrefix (columnSum g K) 4) 0 0 := by
  have ht := actual_width_four_positive t L f (by omega) hf
  obtain ⟨g,K,hg,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L f ht hf
  let q := columnSum g K
  have ha : Admissible K q := canonical_admissible _ _ _ hg
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [← hw]
    unfold nextWidth
    split <;> omega
  have hK : 4≤K := by omega
  have hip := (image_four q K L f (by omega) hcols).trans hp
  have ho := hmode q K ha hK hip
  have hKL : K=L := by simpa [nextWidth,ho] using hw
  exact ⟨g,K,hg,hKL,nongrowing_prefix q K 4 [a,b,c,d] ha hK ho hip⟩

private theorem nongrowing_zero_zero
    (A z : Nat) (hy : SevenColumn.carry A z=0)
    (he : 0=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    A=0 ∧ z=0 ∧ SevenColumn.carry A 0=0 := by
  have hsum : A+z<10 := by
    unfold SevenColumn.carry at hy
    omega
  have hA : A<10 := by omega
  have hm0 : SevenColumn.lowDigit A 0=A := by
    simpa [SevenColumn.lowDigit] using Nat.mod_eq_of_lt hA
  have hmz : SevenColumn.lowDigit A z=A+z :=
    Nat.mod_eq_of_lt hsum
  rw [hm0,hmz] at he
  have hA0 : A=0 := by omega
  have hz0 : z=0 := by omega
  refine ⟨hA0,hz0,?_⟩
  rw [hA0]
  all_goals decide +kernel

private theorem nongrowing_zero_lower_one_impossible
    (A z : Nat) (hy : SevenColumn.carry A z=0)
    (he : 0=SevenColumn.lowDigit A 1+SevenColumn.lowDigit A z) : False := by
  have hsum : A+z<10 := by
    unfold SevenColumn.carry at hy
    omega
  have hmz : SevenColumn.lowDigit A z=A+z :=
    Nat.mod_eq_of_lt hsum
  have hAzero : A=0 := by
    rw [hmz] at he
    omega
  have hz0 : z=0 := by omega
  subst A
  subst z
  exact (by decide +kernel :
    ¬ (0=SevenColumn.lowDigit 0 1+SevenColumn.lowDigit 0 0)) he


private theorem actual_three_zero_zero_impossible
    (t L F : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[3,0,0,F]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[3,0,0,F] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hip
    exact forward_small_second_nongrowing 3 0 [0,F]
      (by decide) (by decide) (by decide) q K ha hK hip
  obtain ⟨u,U,_hu,_hUL,hrel⟩ :=
    actual_nongrowing_four_relation t L 3 0 0 F d hL hd hp hmode
  obtain ⟨A,z,_s1,_hs0,hA,hz,hy,he,tail0⟩ := nongrowing_uncons hrel
  have h0 : A=1 ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 3 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy he
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,w,_s2,_hs1,hB,hw,hyB,heB,tail1⟩ := nongrowing_uncons tail0
  have h1 := nongrowing_zero_reverse_one B w hB hw hyB heB
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,v,_s3,_hs2,_hC,_hv,hyC,heC,_tail2⟩ := nongrowing_uncons tail1
  exact nongrowing_zero_lower_one_impossible C v hyC heC

private theorem actual_six_zero_zero_impossible
    (t L F : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[6,0,0,F]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[6,0,0,F] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hip
    exact forward_small_second_nongrowing 6 0 [0,F]
      (by decide) (by decide) (by decide) q K ha hK hip
  obtain ⟨u,U,hu,hUL,hrel⟩ :=
    actual_nongrowing_four_relation t L 6 0 0 F d hL hd hp hmode
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hrel
  have h0 : A0=3 ∧ z0=0 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 6 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,_hA1,_hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := nongrowing_zero_zero A1 z1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,_hA2,_hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 := nongrowing_zero_zero A2 z2 hy2 he2
  obtain ⟨A3,_z3,_s4,hs3,_hA3,_hz3,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  cases tail3
  have hup : wordPrefix (columnSum u U) 4=[3,0,0,A3] := by
    rw [hs0,hs1,hs2,hs3,h0.1,h1.1,h2.1]
  exact actual_three_zero_zero_impossible (t-1) U A3 u (by omega) hu hup

private theorem actual_twelve_zero_one_impossible
    (t L F : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[12,0,1,F]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[12,0,1,F] →
      DecimalDigits.carry q K=0 := by
    intro q K ha _hK hip
    have hh := congrArg (fun xs : List Nat => xs.headD 0) hip
    change nextColumns q K 0=12 at hh
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨u,U,hu,hUL,hrel⟩ :=
    actual_nongrowing_four_relation t L 12 0 1 F d hL hd hp hmode
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hrel
  have h0 : A0=6 ∧ z0=0 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 12 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,_hA1,_hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := nongrowing_zero_zero A1 z1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=0 ∧ z2=1 ∧ SevenColumn.carry A2 0=0 := by
    simpa using nongrowing_inverse_unique 1 A2 0 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  obtain ⟨A3,_z3,_s4,hs3,_hA3,_hz3,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  cases tail3
  have hup : wordPrefix (columnSum u U) 4=[6,0,0,A3] := by
    rw [hs0,hs1,hs2,hs3,h0.1,h1.1,h2.1]
  exact actual_six_zero_zero_impossible (t-1) U A3 u (by omega) hu hup

private theorem actual_one_large_second_impossible
    (t L A B C : Nat) (d : Nat → Nat) (hL : 5≤L) (hA : 11≤A)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,A,B,C]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead := congrArg (fun xs : List Nat => xs.headD 0) hp
  change columnSum d L 0=1 at hhead
  obtain ⟨e,K,he,hw,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  change DecimalDigits.carry q K=1 at ho
  have hKL : K+1=L := by simpa [nextWidth,ho] using hw
  have hK : 4≤K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hframe := growing_four_frame 1 A B C (by decide) (by decide)
    q K ha hK ho hip
  obtain ⟨u,z,_s,_hs,_hu,hz,_hy,hv,_tail⟩ := overflow_uncons hframe.2
  have hz10 : z<10 := by omega
  have hm : SevenColumn.lowDigit 10 z=z := by
    simp [SevenColumn.lowDigit,Nat.add_mod,Nat.mod_eq_of_lt hz10]
  have hlow : SevenColumn.lowDigit u 1<10 :=
    Nat.mod_lt _ (by decide)
  rw [hm] at hv
  omega

private theorem three_three_nongrowing_source
    (A B : Nat) (s : List Nat)
    (h : NoOverflow [3,3,A,B] s 0 0) :
    ∃ C D, s=[1,11,C,D] := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : a0=1 ∧ z0=1 ∧ SevenColumn.carry a0 0=0 := by
    simpa using nongrowing_inverse_unique 3 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : a1=11 ∧ z1=1 ∧ SevenColumn.carry a1 0=1 := by
    simpa using nongrowing_inverse_unique 3 a1 0 1 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  obtain ⟨C,_z2,s3,hs2,_ha2,_hz2,_hy2,_he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨D,_z3,_s4,hs3,_ha3,_hz3,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  cases tail3
  refine ⟨C,D,?_⟩
  rw [hs0,hs1,hs2,hs3,h0.1,h1.1]


private theorem low_carry_sum
    (A z : Nat) :
    SevenColumn.lowDigit A z+10*SevenColumn.carry A z=A+z := by
  change (A+z)%10+10*((A+z)/10)=A+z
  exact Nat.mod_add_div (A+z) 10

private theorem small_carry_upper_one
    (A z : Nat) (hA : A<19) (hz : z<2) :
    SevenColumn.carry A z≤1 := by
  unfold SevenColumn.carry
  omega

private theorem small_after_zero_nine_source
    (m B u v w : Nat) (hm1 : 1≤m) (hm8 : m≤8)
    (hB : B<19) (hu : u<2) (hv : v<2) (hw : w<2) (huv : u≤v)
    (hy : SevenColumn.carry B w=v)
    (he : m=SevenColumn.lowDigit B u+SevenColumn.lowDigit (9*u) v) :
    B=m+9*v ∧ SevenColumn.carry B u=v := by
  have _bounds_preserved : 1≤m ∧ m≤8 ∧ B<19 ∧ u<2 ∧ v<2 ∧ w<2 ∧ u≤v :=
    ⟨hm1,hm8,hB,hu,hv,hw,huv⟩
  have hdelay : SevenColumn.lowDigit (9*u) v+u=v := by
    by_cases hu0 : u=0
    · have hv10 : v<10 := by omega
      simpa [hu0,SevenColumn.lowDigit] using Nat.mod_eq_of_lt hv10
    · have hu1 : u=1 := by omega
      have hv1 : v=1 := by omega
      simp [hu1,hv1,SevenColumn.lowDigit]
  have hbu := low_carry_sum B u
  have hbw := low_carry_sum B w
  rw [hy] at hbw
  have hrem : SevenColumn.lowDigit B w<10 :=
    Nat.mod_lt _ (by decide)
  have hupper := small_carry_upper_one B u hB hu
  have hlinear : B+v=m+10*SevenColumn.carry B u := by omega
  have hcarry : SevenColumn.carry B u=v := by omega
  have hvalue : B=m+9*v := by omega
  exact ⟨hvalue,hcarry⟩

private theorem three_after_twelve_source
    (A u v : Nat) (hA : A<19) (hu : u<2) (hv : v<2)
    (hy : SevenColumn.carry A v=u)
    (he : 3=SevenColumn.lowDigit A 1+SevenColumn.lowDigit 12 u) :
    A=9*u ∧ SevenColumn.carry A 1=u ∧ u≤v := by
  have _bounds_preserved : A<19 ∧ u<2 ∧ v<2 := ⟨hA,hu,hv⟩
  have hdelay : SevenColumn.lowDigit 12 u=2+u := by
    unfold SevenColumn.lowDigit
    omega
  have hbal1 := low_carry_sum A 1
  have hbalv := low_carry_sum A v
  rw [hy] at hbalv
  have hrem : SevenColumn.lowDigit A v<10 :=
    Nat.mod_lt _ (by decide)
  have hupper := small_carry_upper_one A 1 hA (by decide)
  have hlinear : A+u=10*SevenColumn.carry A 1 := by omega
  have hcarry : SevenColumn.carry A 1=u := by omega
  have hvalue : A=9*u := by omega
  have horder : u≤v := by omega
  exact ⟨hvalue,hcarry,horder⟩

private theorem one_three_after_zero_nine_source
    (q B u v w : Nat) (hq : q<2) (hB : B<19)
    (hu : u<2) (hv : v<2) (hw : w<2) (huv : u≤v)
    (hy : SevenColumn.carry B w=v)
    (he : 1+2*q=SevenColumn.lowDigit B u+SevenColumn.lowDigit (9*u) v) :
    B=1+2*q+9*v ∧ SevenColumn.carry B u=v := by
  exact small_after_zero_nine_source (1+2*q) B u v w
    (by omega) (by omega) hB hu hv hw huv hy he

private theorem three_three_selected_growing_source
    (q r : Nat) (hq : q<2) (hr : r<2) (s : List Nat)
    (h : OverflowTail [3,1+2*q,11+3*r+5*q] s 12 1 1) :
    ∃ C, s=[0,1,C] := by
  have _hr_preserved := hr
  obtain ⟨A,u,s1,hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,s2,hs1,hB,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,w,_s3,hs2,_hC,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  cases tail2
  have hfirst := three_after_twelve_source A u v hA hu hv hy1 he0
  rw [hfirst.2.1,hfirst.1] at he1
  have hsecond := one_three_after_zero_nine_source q B u v w
    hq hB hu hv hw hfirst.2.2 hy2 he1
  rw [hfirst.2.1,hsecond.2] at he2
  have hdel : SevenColumn.lowDigit B w+v=1+2*q+w := by
    rw [hsecond.1]
    have hvc : v=0 ∨ v=1 := by omega
    rcases hvc with rfl|rfl <;>
      simp only [SevenColumn.lowDigit] <;> omega
  have hlow : SevenColumn.lowDigit C v<10 :=
    Nat.mod_lt _ (by decide)
  have hzero : q=0 ∧ r=0 ∧ v=0 := by omega
  have hu0 : u=0 := by omega
  refine ⟨C,?_⟩
  rw [hs0,hs1,hs2,hfirst.1,hsecond.1,hzero.1,hzero.2.2,hu0]

private theorem actual_three_three_selected_impossible
    (t L q r : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hq : q<2) (hr : r<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[3,3,1+2*q,11+3*r+5*q]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let z := columnSum e K
  have ha : Admissible K z := canonical_admissible _ _ _ he
  change nextWidth z K=L at hw
  have hmax : L≤K+1 := by
    rw [← hw]
    unfold nextWidth
    split <;> omega
  have hK : 5≤K := by omega
  have hip := (image_four z K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry z K=0
  · have hno := nongrowing_prefix z K 4 [3,3,1+2*q,11+3*r+5*q]
      ha (by omega) ho hip
    obtain ⟨A,B,hs⟩ := three_three_nongrowing_source
      (1+2*q) (11+3*r+5*q) (wordPrefix z 4) hno
    exact actual_one_large_second_impossible (t-1) K 11 A B e
      hK (by decide) he hs
  · have hb := DecimalDigits.carry_bounded z K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry z K=1 := by omega
    have hframe := growing_four_frame 3 3 (1+2*q) (11+3*r+5*q)
      (by decide) (by decide) z K ha (by omega) ho1 hip
    obtain ⟨C,hs⟩ := three_three_selected_growing_source q r hq hr
      (segment z 1 3) hframe.2
    have hpre : wordPrefix z 4=[12,0,1,C] := by
      change z 0::segment z 1 3=[12,0,1,C]
      rw [hframe.1,hs]
    exact actual_twelve_zero_one_impossible (t-1) K C e hK he hpre


private theorem nongrowing_three_four_bit
    (q A z : Nat) (hq : q<2) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=0)
    (he : 3+4*q=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    A=1+2*q ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
  obtain ⟨ha,hzv,hlow⟩ := nongrowing_inverse_unique (3+4*q) A 0 0 z
    (by omega) (by omega) (by omega) hA (by decide) hz hy he
  have ha' : A=1+2*q := by omega
  have hz' : z=1 := by omega
  exact ⟨ha',hz',hlow⟩

private theorem nongrowing_three_five_ten_bits
    (q r A z : Nat) (hq : q<2) (hr : r<2) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=1)
    (he : 3+5*r+10*q=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    A=11+3*r+5*q := by
  have _hq_preserved := hq
  have hupper := nongrowing_reverse_one_upper A z hA hz hy
  have hv : 3+5*r+10*q≤17 := by omega
  obtain ⟨ha,_hzv,_hlow⟩ := nongrowing_inverse_unique (3+5*r+10*q) A 0 1 z
    (by omega) hv (by omega) hA (by decide) hz hy he
  omega

private theorem six_six_nongrowing_source
    (q r : Nat) (hq : q<2) (hr : r<2) (s : List Nat)
    (h : NoOverflow [6,6,3+4*q,3+5*r+10*q] s 0 0) :
    s=[3,3,1+2*q,11+3*r+5*q] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=3 ∧ z0=0 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 6 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=3 ∧ z1=0 ∧ SevenColumn.carry A1 0=0 := by
    simpa using nongrowing_inverse_unique 6 A1 0 0 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 := nongrowing_three_four_bit q A2 z2 hq hA2 hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,_s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  cases tail3
  have h3 := nongrowing_three_five_ten_bits q r A3 z3 hq hr hA3 hz3 hy3 he3
  rw [hs0,hs1,hs2,hs3,h0.1,h1.1,h2.1,h3]

theorem actual_six_six_selected_growing_predecessor
    (t L q r : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hq : q<2) (hr : r<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[6,6,3+4*q,3+5*r+10*q]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧ t-1<t := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let z := columnSum e K
  have ha : Admissible K z := canonical_admissible _ _ _ he
  change nextWidth z K=L at hw
  have hmax : L≤K+1 := by
    rw [← hw]
    unfold nextWidth
    split <;> omega
  have hK : 5≤K := by omega
  have hip := (image_four z K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry z K=0
  · have hKL : K=L := by simpa [nextWidth,ho] using hw
    have hno := nongrowing_prefix z K 4 [6,6,3+4*q,3+5*r+10*q]
      ha (by omega) ho hip
    have hs := six_six_nongrowing_source q r hq hr (wordPrefix z 4) hno
    exact False.elim (actual_three_three_selected_impossible (t-1) K q r e
      (by omega) hq hr he hs)
  · have hb := DecimalDigits.carry_bounded z K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry z K=1 := by omega
    have hKL : K+1=L := by simpa [nextWidth,ho1] using hw
    exact ⟨e,K,he,hK,hKL,hw,hcols,ho1,by omega⟩


private theorem three_seven_after_zero_nine_source
    (q B u v w : Nat) (hq : q<2) (hB : B<19)
    (hu : u<2) (hv : v<2) (hw : w<2) (huv : u≤v)
    (hy : SevenColumn.carry B w=v)
    (he : 3+4*q=SevenColumn.lowDigit B u+SevenColumn.lowDigit (9*u) v) :
    B=3+4*q+9*v ∧ SevenColumn.carry B u=v := by
  exact small_after_zero_nine_source (3+4*q) B u v w
    (by omega) (by omega) hB hu hv hw huv hy he

private theorem zero_bit_delay_small
    (C v w n : Nat) (hC : C<19) (hv : v<2) (hw : w<2) (hn : n<2)
    (hy : SevenColumn.carry C n=w)
    (he : SevenColumn.lowDigit C v+w=v) :
    SevenColumn.lowDigit C n≤1 := by
  have _bounds_preserved : C<19 ∧ v<2 ∧ w<2 ∧ n<2 := ⟨hC,hv,hw,hn⟩
  have hbalv := low_carry_sum C v
  have hbaln := low_carry_sum C n
  rw [hy] at hbaln
  have hrem : SevenColumn.lowDigit C n<10 :=
    Nat.mod_lt _ (by decide)
  have hupper := small_carry_upper_one C v hC hv
  have hlinear : C+w=10*SevenColumn.carry C v := by omega
  have hvc : SevenColumn.carry C v=0 ∨ SevenColumn.carry C v=1 := by omega
  rcases hvc with hvc0|hvc1
  · rw [hvc0] at hlinear
    omega
  · rw [hvc1] at hlinear
    have hwc : w=0 ∨ w=1 := by omega
    rcases hwc with hw0|hw1
    · rw [hw0] at hlinear hbaln
      omega
    · rw [hw1] at hlinear hbaln
      omega


private theorem middle_bit_delay_balance
    (x C v w n : Nat) (hx5 : 5≤x) (hx6 : x≤6)
    (hC : C<19) (hv : v<2) (hw : w<2) (hn : n<2)
    (hy : SevenColumn.carry C n=w)
    (he : SevenColumn.lowDigit C v+w=x+v) :
    SevenColumn.lowDigit C n+w=x+n := by
  have _bounds_preserved : 5≤x ∧ x≤6 ∧ C<19 ∧ v<2 ∧ w<2 ∧ n<2 :=
    ⟨hx5,hx6,hC,hv,hw,hn⟩
  have hbalv := low_carry_sum C v
  have hbaln := low_carry_sum C n
  rw [hy] at hbaln
  have hrem : SevenColumn.lowDigit C n<10 :=
    Nat.mod_lt _ (by decide)
  have hupper := small_carry_upper_one C v hC hv
  have hlinear : C+w=x+10*SevenColumn.carry C v := by omega
  have hcarry : SevenColumn.carry C v=w := by omega
  omega

private theorem six_six_growing_fifth_restriction
    (q r F : Nat) (hq : q<2) (hr : r<2) (s : List Nat)
    (h : OverflowTail [6,3+4*q,3+5*r+10*q,F] s 15 1 1) :
    q+r≤1 ∧ (q=0 → r=0 → F≤10) ∧
      (q=0 → r=1 → 4≤F) ∧ (q=1 → r=0 → F≤16) := by
  obtain ⟨A,u,s1,_hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,s2,_hs1,hB,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,w,s3,_hs2,hC,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨E,n,_s4,_hs3,_hE,hn,hy3,he3,_tail3⟩ := overflow_uncons tail2
  have hthree : 3=SevenColumn.lowDigit A 1+SevenColumn.lowDigit 12 u := by
    unfold SevenColumn.lowDigit at he0 ⊢
    omega
  have hfirst := three_after_twelve_source A u v hA hu hv hy1 hthree
  rw [hfirst.2.1,hfirst.1] at he1
  have hsecond := three_seven_after_zero_nine_source q B u v w
    hq hB hu hv hw hfirst.2.2 hy2 he1
  rw [hfirst.2.1,hsecond.2] at he2
  have hdel : SevenColumn.lowDigit B w+v=3+4*q+w := by
    rw [hsecond.1]
    have hvc : v=0 ∨ v=1 := by omega
    rcases hvc with rfl|rfl <;>
      simp only [SevenColumn.lowDigit] <;> omega
  have hlow : SevenColumn.lowDigit C v<10 :=
    Nat.mod_lt _ (by decide)
  have hsum : q+r≤1 := by omega
  have hlast : SevenColumn.lowDigit E
      (SevenColumn.carry C (SevenColumn.carry B (SevenColumn.carry A 1)))<10 :=
    Nat.mod_lt _ (by decide)
  refine ⟨hsum,?_,?_,?_⟩
  · intro hq0 hr0
    have hbalance : SevenColumn.lowDigit C v+w=v := by
      rw [hq0,hr0] at he2
      rw [hq0] at hdel
      omega
    have hdelay := zero_bit_delay_small C v w n hC hv hw hn hy3 hbalance
    omega
  · intro hq0 hr1
    have hbalance : SevenColumn.lowDigit C v+w=5+v := by
      rw [hq0,hr1] at he2
      rw [hq0] at hdel
      omega
    have hdelay := middle_bit_delay_balance 5 C v w n
      (by decide) (by decide) hC hv hw hn hy3 hbalance
    omega
  · intro hq1 hr0
    have hbalance : SevenColumn.lowDigit C v+w=6+v := by
      rw [hq1,hr0] at he2
      rw [hq1] at hdel
      omega
    have hdelay := middle_bit_delay_balance 6 C v w n
      (by decide) (by decide) hC hv hw hn hy3 hbalance
    omega

private theorem nongrowing_six_low_bit
    (q A z : Nat) (hq : q<2) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=0)
    (he : 6+9*q=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    A=3+4*q ∧ z=q ∧ SevenColumn.carry A 0=0 := by
  obtain ⟨ha,hzv,hlow⟩ := nongrowing_inverse_unique (6+9*q) A 0 0 z
    (by omega) (by omega) (by omega) hA (by decide) hz hy he
  have ha' : A=3+4*q := by omega
  have hz' : z=q := by omega
  exact ⟨ha',hz',hlow⟩

private theorem nongrowing_seven_low_bit
    (q r A z : Nat) (hq : q<2) (hr : r<2) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=q)
    (he : 7+9*r=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    A=3+5*r+10*q ∧ z=1-r ∧ SevenColumn.carry A 0=q := by
  have _hq_preserved := hq
  obtain ⟨ha,hzv,hlow⟩ := nongrowing_inverse_unique (7+9*r) A 0 q z
    (by omega) (by omega) (by omega) hA (by decide) hz hy he
  have ha' : A=3+5*r+10*q := by omega
  have hz' : z=1-r := by omega
  exact ⟨ha',hz',hlow⟩

private theorem twelve_twelve_nongrowing_source
    (q r D : Nat) (hq : q<2) (hr : r<2) (s : List Nat)
    (h : NoOverflow [12,12,6+9*q,7+9*r,D] s 0 0) :
    ∃ A z, s=[6,6,3+4*q,3+5*r+10*q,A] ∧ A<19 ∧ z<2 ∧
      SevenColumn.carry A z=1-r ∧
      D=SevenColumn.lowDigit A q+SevenColumn.lowDigit A z := by
  obtain ⟨A0,p0,s1,hs0,hA0,hp0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=6 ∧ p0=0 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 12 A0 0 0 p0
      (by decide) (by decide) (by decide) hA0 (by decide) hp0 hy0 hv0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,p1,s2,hs1,hA1,hp1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=6 ∧ p1=0 ∧ SevenColumn.carry A1 0=0 := by
    simpa using nongrowing_inverse_unique 12 A1 0 0 p1
      (by decide) (by decide) (by decide) hA1 (by decide) hp1 hy1 hv1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,p2,s3,hs2,hA2,hp2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 := nongrowing_six_low_bit q A2 p2 hq hA2 hp2 hy2 hv2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,p3,s4,hs3,hA3,hp3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 := nongrowing_seven_low_bit q r A3 p3 hq hr hA3 hp3 hy3 hv3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨A,z,_s5,hs4,hA,hz,hy,hv,tail4⟩ := nongrowing_uncons tail3
  cases tail4
  refine ⟨A,z,?_,hA,hz,hy,hv⟩
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1,h3.1]

private theorem nongrowing_positive_reverse_one_lower
    (D A z : Nat) (hD : 2≤D) (hDne : D≠9) (hz : z<2)
    (hy : SevenColumn.carry A z=1)
    (he : D=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    11≤A := by
  have hsum : 10≤A+z := by
    unfold SevenColumn.carry at hy
    omega
  have hAlo : 9≤A := by omega
  by_cases hA9 : A=9
  · have hz1 : z=1 := by omega
    subst A
    subst z
    have hval : D=9 := by simpa [SevenColumn.lowDigit] using he
    exact False.elim (hDne hval)
  · by_cases hA10 : A=10
    · subst A
      have hz10 : z<10 := by omega
      have hval : D=z := by
        simpa [SevenColumn.lowDigit,Nat.add_mod,Nat.mod_eq_of_lt hz10] using he
      omega
    · omega

private theorem nongrowing_zero_lower_balance
    (D A z : Nat) (hy : SevenColumn.carry A z=0)
    (he : D=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    D=2*A+z := by
  have hsum : A+z<10 := by
    unfold SevenColumn.carry at hy
    omega
  have hA : A<10 := by omega
  have hm0 : SevenColumn.lowDigit A 0=A := by
    simpa [SevenColumn.lowDigit] using Nat.mod_eq_of_lt hA
  have hmz : SevenColumn.lowDigit A z=A+z :=
    Nat.mod_eq_of_lt hsum
  rw [hm0,hmz] at he
  omega

private theorem nongrowing_one_lower_upper
    (D A z : Nat) (hA : A≤16) (hz : z<2)
    (hy : SevenColumn.carry A z=1)
    (he : D=SevenColumn.lowDigit A 1+SevenColumn.lowDigit A z) :
    D≤14 := by
  have hsum : 10≤A+z := by
    unfold SevenColumn.carry at hy
    omega
  have hlo : 9≤A := by omega
  by_cases h9 : A=9
  · have hz1 : z=1 := by omega
    subst A
    subst z
    have hD0 : D=0 := by simpa [SevenColumn.lowDigit] using he
    omega
  · have hten : 10≤A := by omega
    unfold SevenColumn.lowDigit at he
    omega


theorem actual_twelve_twelve_low_fifth_restriction
    (t L q r D : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hq : q<2) (hr : r<2) (hD : 2≤D) (hDne : D≠9)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[12,12,6+9*q,7+9*r,D]) :
    (q=0 ∧ r=1 ∧ 8≤D) ∨ (q=1 ∧ r=0 ∧ D≤14) := by
  have hmodeT : ∀ z K, Admissible K z → 5≤K →
      wordPrefix (nextColumns z K) 5=[12,12,6+9*q,7+9*r,D] →
      DecimalDigits.carry z K=0 := by
    intro z K ha _hK hip
    have hh := congrArg (fun xs : List Nat => xs.headD 0) hip
    change nextColumns z K 0=12 at hh
    exact forward_head_gt_ten_nongrowing z K ha (by omega)
  obtain ⟨u,U,hu,hUL,hTU⟩ := actual_nongrowing_five_relation t L
    12 12 (6+9*q) (7+9*r) D d hL hd hp hmodeT
  obtain ⟨A,z,hup,_hA,hz,hyA,heA⟩ :=
    twelve_twelve_nongrowing_source q r D hq hr
      (wordPrefix (columnSum u U) 5) hTU
  have hU : 6≤U := by omega
  have hup4 := congrArg (fun xs : List Nat => xs.take 4) hup
  change wordPrefix (columnSum u U) 4=[6,6,3+4*q,3+5*r+10*q] at hup4
  obtain ⟨e,K,he,hK,_hKU,_hw,hcols,ho,_ht⟩ :=
    actual_six_six_selected_growing_predecessor (t-1) U q r u hU hq hr hu hup4
  let w := columnSum e K
  have ha : Admissible K w := canonical_admissible _ _ _ he
  change DecimalDigits.carry w K=1 at ho
  have hip := (image_five w K U u (by omega) hcols).trans hup
  have hframe := growing_five_frame 6 6 (3+4*q) (3+5*r+10*q) A
    (by decide) (by decide) w K ha hK ho hip
  have hres := six_six_growing_fifth_restriction q r A hq hr
    (segment w 1 4) hframe.2
  have hsum_le : q+r≤1 := hres.1
  have hsum : q+r=1 := by
    by_cases hs : q+r=1
    · exact hs
    · have hq0 : q=0 := by omega
      have hr0 : r=0 := by omega
      have hsmall : A≤10 := hres.2.1 hq0 hr0
      have hy1 : SevenColumn.carry A z=1 := by simpa [hr0] using hyA
      have he0 : D=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z := by
        simpa [hq0] using heA
      have hlarge := nongrowing_positive_reverse_one_lower D A z hD hDne hz hy1 he0
      omega
  by_cases hq0 : q=0
  · have hr1 : r=1 := by omega
    have hAlower : 4≤A := hres.2.2.1 hq0 hr1
    have hy0 : SevenColumn.carry A z=0 := by simpa [hr1] using hyA
    have he0 : D=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z := by
      simpa [hq0] using heA
    have hbalance := nongrowing_zero_lower_balance D A z hy0 he0
    exact Or.inl ⟨hq0,hr1,by omega⟩
  · have hq1 : q=1 := by omega
    have hr0 : r=0 := by omega
    have hAupper : A≤16 := hres.2.2.2 hq1 hr0
    have hy1 : SevenColumn.carry A z=1 := by simpa [hr0] using hyA
    have he1 : D=SevenColumn.lowDigit A 1+SevenColumn.lowDigit A z := by
      simpa [hq1] using heA
    exact Or.inr ⟨hq1,hr0,nongrowing_one_lower_upper D A z hAupper hz hy1 he1⟩

end Actual196TwelveTwelveLowFifthRestriction

#print axioms Actual196TwelveTwelveLowFifthRestriction.actual_six_six_selected_growing_predecessor
#print axioms Actual196TwelveTwelveLowFifthRestriction.actual_twelve_twelve_low_fifth_restriction
