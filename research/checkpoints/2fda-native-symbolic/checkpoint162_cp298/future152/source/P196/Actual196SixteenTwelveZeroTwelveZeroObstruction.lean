import Lean
import P196.Actual196FifteenZeroSixteenSixNineObstruction

/-!
A connected actual obstruction for the zero-fifth branch of the six-six
ancestry. Every predecessor below is the SAME canonical orbit predecessor.
The accepted inverse and zero-cell lemmas are reused; the genuine growing
source-nine case is retained until its last-column contradiction.
-/
namespace Actual196SixteenTwelveZeroTwelveZeroObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FifteenZeroSixteenSixNineObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem zero_reverse_last_bound
    (B F a M : Nat) (hB : B≤M)
    (hy : SevenColumn.carry F a=0)
    (he : B=SevenColumn.lowDigit F 0+SevenColumn.lowDigit F a) :
    2*F≤M := by
  have hzero : SevenColumn.carry F 0=0 := by
    unfold SevenColumn.carry at hy ⊢
    omega
  have hsum0 := (kOneMainAccepted% low_carry_sum) F 0
  have hsuma := (kOneMainAccepted% low_carry_sum) F a
  rw [hzero] at hsum0
  rw [hy] at hsuma
  omega

private theorem actual_nongrowing_six_relation
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=p)
    (hmode : ∀ q K, Admissible K q → 6≤K →
      wordPrefix (nextColumns q K) 6=p → DecimalDigits.carry q K=0) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=0 ∧
      NoOverflow p (wordPrefix (columnSum e K) 6) 0 0 := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hmap⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hwidth
  have hmax : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 6≤K := by omega
  have hip : wordPrefix (nextColumns q K) 6=p := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=p
    rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
      hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega)]
    exact hp
  have ho := hmode q K ha hK hip
  have hKL : K=L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 6 p ha hK ho hip
  exact ⟨e,K,he,hKL,hwidth,hmap,ho,hno⟩

private theorem one_zero_fifteen_low_growing_false
    (B : Nat) (hB : B≤4) (s : List Nat)
    (h : OverflowTail [0,15,B] s 10 1 1) : False := by
  obtain ⟨A,u,s1,_hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨C,v,s2,_hs1,hC,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨D,w,_s3,_hs2,_hD,hw,hy2,he2,_tail2⟩ := overflow_uncons tail1
  obtain ⟨hA9,_hu0,hv0,hlA⟩ :=
    (kOneMainReturn% ten_zero_cell) A u v hA hu hv hy1 he0
  have hlC : SevenColumn.lowDigit C 1=6 := by
    rw [hlA,hA9,hv0] at he1
    change 15=SevenColumn.lowDigit C 1+9 at he1
    omega
  have hyr : SevenColumn.carry C w=0 := hy2.trans hv0
  obtain ⟨hC5,hlowC⟩ :=
    (kOneMainReturn% low_one_six_reverse_zero) C w hC hw hyr hlC
  have hl_nested : SevenColumn.carry C (SevenColumn.carry A 1)=0 := by
    rw [hlA]
    exact hlowC
  rw [hl_nested,hC5] at he2
  have hm : SevenColumn.lowDigit 5 w=5+w := Nat.mod_eq_of_lt (by omega)
  rw [hm] at he2
  omega

private theorem actual_one_zero_fifteen_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,0,15,0]) : False := by
  exact (kOneMainReturn% actual_one_four_dead) 0 15 0
    (one_zero_fifteen_low_growing_false 0 (by decide)) t L d hL hd hp

private theorem two_one_ten_one_zero_low_growing_false
    (H : Nat) (hH : H≤2) (s : List Nat)
    (h : OverflowTail [1,10,1,0,H] s 11 1 1) : False := by
  obtain ⟨A,u,s1,_hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,s2,_hs1,hB,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,w,s3,_hs2,hC,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,z,s4,_hs3,hD,hz,hy3,he3,tail3⟩ := overflow_uncons tail2
  obtain ⟨E,n,_s5,_hs4,_hE,hn,hy4,he4,_tail4⟩ := overflow_uncons tail3
  have hdigit11 : SevenColumn.lowDigit 11 u=1+u := by
    change (11+u)%10=1+u
    omega
  have hdigit10 : SevenColumn.lowDigit 10 u=u := by
    change (10+u)%10=u
    omega
  have hezero : 0=SevenColumn.lowDigit A 1+SevenColumn.lowDigit 10 u := by
    rw [hdigit11] at he0
    rw [hdigit10]
    omega
  obtain ⟨hA9,_hu0,hv0,hlA⟩ :=
    (kOneMainReturn% ten_zero_cell) A u v hA hu hv hy1 hezero
  rw [hlA] at he1 he2 he3 he4
  rw [hA9,hv0] at he1
  have hlB1 : SevenColumn.lowDigit B 1=1 := by
    change 10=SevenColumn.lowDigit B 1+9 at he1
    omega
  have hyB : SevenColumn.carry B w=0 := hy2.trans hv0
  obtain ⟨hB0,hlB⟩ :=
    (kOneMainReturn% low_one_one_reverse_zero) B w hB hw hyB hlB1
  rw [hlB] at he2 he3 he4
  rw [hB0] at he2
  have hyzero : SevenColumn.carry (0+9*0) w=0 := by
    unfold SevenColumn.carry
    omega
  obtain ⟨hCvalue,hlC⟩ :=
    growing_source_balance 0 1 0 C w z
      (by decide) (by decide) (by decide) hC hw hz hyzero he2 hy3
  rw [hlC] at he3 he4
  rw [hCvalue] at he3
  have hw1 : w=1 := by
    by_cases hw0 : w=0
    · rw [hw0] at he3
      change 0=SevenColumn.lowDigit D 0+SevenColumn.lowDigit 1 z at he3
      have hm : SevenColumn.lowDigit 1 z=1+z := Nat.mod_eq_of_lt (by omega)
      rw [hm] at he3
      omega
    · omega
  rw [hw1] at he3 he4
  have hdigit : SevenColumn.lowDigit (1+9*1) z=z := by
    change (10+z)%10=z
    omega
  rw [hdigit] at he3
  have hz0 : z=0 := by omega
  have hlD1 : SevenColumn.lowDigit D 1=0 := by omega
  have hyD : SevenColumn.carry D n=0 := hy4.trans hz0
  obtain ⟨hD9,hn0,hlD⟩ :=
    (kOneMainReturn% low_one_zero_reverse_zero) D n hD hn hyD hlD1
  rw [hlD,hD9,hn0] at he4
  change H=SevenColumn.lowDigit E 1+9 at he4
  omega

private theorem two_one_ten_one_nongrowing_head
    (H : Nat) (s : List Nat)
    (h : NoOverflow [2,1,10,1,0,H] s 0 0) :
    ∃ rest, s=[1,0,15,0]++rest := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=1 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 2 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=0 ∧ b=1 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 1 B 0 0 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=15 ∧ c=0 ∧ SevenColumn.carry C 0=1 := by
    simpa using nongrowing_inverse_unique 10 C 0 1 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,n,rest,hs3,hD,hn,hy3,he3,_tail3⟩ := nongrowing_uncons tail2
  have h3 : D=0 ∧ n=0 ∧ SevenColumn.carry D 1=0 := by
    simpa using nongrowing_inverse_unique 1 D 1 0 n
      (by decide) (by decide) (by decide) hD (by decide) hn hy3 he3
  refine ⟨rest,?_⟩
  rw [hs0,hs1,hs2,hs3,h0.1,h1.1,h2.1,h3.1]
  all_goals rfl

private theorem actual_two_one_ten_one_zero_low_impossible
    (t L H : Nat) (d : Nat → Nat) (hL : 7≤L) (hH : H≤2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[2,1,10,1,0,H]) : False := by
  obtain ⟨e,K,he,hKL,_hnext,_hmap,_hmode,hno⟩ :=
    actual_nongrowing_six_relation t L d [2,1,10,1,0,H] hL hd hp (by
      intro q K ha hK hip
      exact short_forward_nongrowing 2 [1,10,1,0,H] (by decide) (by decide)
        (two_one_ten_one_zero_low_growing_false H hH) q K ha
        (by change 6≤K; exact hK) hip)
  obtain ⟨rest,hs⟩ := two_one_ten_one_nongrowing_head H _ hno
  have hp4 : wordPrefix (columnSum e K) 4=[1,0,15,0] :=
    congrArg (fun xs : List Nat => xs.take 4) hs
  exact actual_one_zero_fifteen_zero_impossible (t-1) K e (by omega) he hp4

private theorem four_three_zero_growing_false
    (p s : List Nat) (h : OverflowTail (3::0::p) s 13 1 1) : False := by
  obtain ⟨A,u,s1,_hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨_B,v,_s2,_hs1,_hB,hv,hy1,he1,_tail1⟩ := overflow_uncons tail0
  have hdigit : SevenColumn.lowDigit 13 u=3+u := by
    change (13+u)%10=3+u
    omega
  rw [hdigit] at he0
  have hu0 : u=0 := by omega
  have hAzero : SevenColumn.lowDigit A 1=0 := by omega
  rw [hu0] at hy1
  have hAvalue :=
    (kOneMainReturn% low_one_zero_reverse_zero) A v hA hv hy1 hAzero
  have hprevious : SevenColumn.lowDigit A v=9 := by
    rw [hAvalue.1,hAvalue.2.1]
    all_goals rfl
  rw [hprevious] at he1
  omega

private theorem sixteen_twelve_zero_twelve_zero_source
    (B : Nat) (s : List Nat)
    (h : NoOverflow [16,12,0,12,0,B] s 0 0) :
    ∃ F a, F<19 ∧ a<2 ∧ SevenColumn.carry F a=0 ∧
      B=SevenColumn.lowDigit F 0+SevenColumn.lowDigit F a ∧
      s=[8,6,0,6,0,F] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=8 ∧ z0=0 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 16 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=6 ∧ z1=0 ∧ SevenColumn.carry A1 0=0 := by
    simpa using nongrowing_inverse_unique 12 A1 0 0 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,_hA2,_hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 := (kOneMainAccepted% nongrowing_zero_zero) A2 z2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=6 ∧ z3=0 ∧ SevenColumn.carry A3 0=0 := by
    simpa using nongrowing_inverse_unique 12 A3 0 0 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨A4,z4,s5,hs4,_hA4,_hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 := (kOneMainAccepted% nongrowing_zero_zero) A4 z4 hy4 he4
  rw [h4.2.2,h4.2.1] at tail4
  obtain ⟨F,a,s6,hs5,hF,ha,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  have hs6 : s6=[] := by cases tail5 <;> rfl
  refine ⟨F,a,hF,ha,hy5,he5,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,h0.1,h1.1,h2.1,h3.1,h4.1]
  all_goals rfl

private theorem eight_six_zero_six_zero_source
    (B : Nat) (s : List Nat)
    (h : NoOverflow [8,6,0,6,0,B] s 0 0) :
    ∃ F a, F<19 ∧ a<2 ∧ SevenColumn.carry F a=0 ∧
      B=SevenColumn.lowDigit F 0+SevenColumn.lowDigit F a ∧
      s=[4,3,0,3,0,F] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=4 ∧ z0=0 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 8 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=3 ∧ z1=0 ∧ SevenColumn.carry A1 0=0 := by
    simpa using nongrowing_inverse_unique 6 A1 0 0 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,_hA2,_hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 := (kOneMainAccepted% nongrowing_zero_zero) A2 z2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=3 ∧ z3=0 ∧ SevenColumn.carry A3 0=0 := by
    simpa using nongrowing_inverse_unique 6 A3 0 0 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨A4,z4,s5,hs4,_hA4,_hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 := (kOneMainAccepted% nongrowing_zero_zero) A4 z4 hy4 he4
  rw [h4.2.2,h4.2.1] at tail4
  obtain ⟨F,a,s6,hs5,hF,ha,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  have hs6 : s6=[] := by cases tail5 <;> rfl
  refine ⟨F,a,hF,ha,hy5,he5,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,h0.1,h1.1,h2.1,h3.1,h4.1]
  all_goals rfl

private theorem four_three_zero_three_zero_source
    (B : Nat) (s : List Nat)
    (h : NoOverflow [4,3,0,3,0,B] s 0 0) :
    ∃ F a, F<19 ∧ a<2 ∧ SevenColumn.carry F a=0 ∧
      B=SevenColumn.lowDigit F 0+SevenColumn.lowDigit F a ∧
      s=[2,1,10,1,0,F] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=2 ∧ z0=0 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 4 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=1 ∧ z1=1 ∧ SevenColumn.carry A1 0=0 := by
    simpa using nongrowing_inverse_unique 3 A1 0 0 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 := (kOneMainAccepted% nongrowing_zero_reverse_one)
    A2 z2 hA2 hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=1 ∧ z3=0 ∧ SevenColumn.carry A3 1=0 := by
    simpa using nongrowing_inverse_unique 3 A3 1 0 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨A4,z4,s5,hs4,_hA4,_hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 := (kOneMainAccepted% nongrowing_zero_zero) A4 z4 hy4 he4
  rw [h4.2.2,h4.2.1] at tail4
  obtain ⟨F,a,s6,hs5,hF,ha,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  have hs6 : s6=[] := by cases tail5 <;> rfl
  refine ⟨F,a,hF,ha,hy5,he5,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,h0.1,h1.1,h2.1,h3.1,h4.1]
  all_goals rfl

private theorem actual_four_three_zero_three_zero_low_impossible
    (t L B : Nat) (d : Nat → Nat) (hL : 7≤L) (hB : B≤4)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[4,3,0,3,0,B]) : False := by
  obtain ⟨e,K,he,hKL,_hnext,_hmap,_hmode,hno⟩ :=
    actual_nongrowing_six_relation t L d [4,3,0,3,0,B] hL hd hp (by
      intro q K ha hK hip
      exact short_forward_nongrowing 4 [3,0,3,0,B] (by decide) (by decide)
        (four_three_zero_growing_false [3,0,B]) q K ha
        (by change 6≤K; exact hK) hip)
  obtain ⟨F,a,_hF,_ha,hyF,heF,hep⟩ := four_three_zero_three_zero_source B _ hno
  have hbound := zero_reverse_last_bound B F a 4 hB hyF heF
  exact actual_two_one_ten_one_zero_low_impossible
    (t-1) K F e (by omega) (by omega) he hep

private theorem actual_eight_six_zero_six_zero_low_impossible
    (t L B : Nat) (d : Nat → Nat) (hL : 7≤L) (hB : B≤9)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[8,6,0,6,0,B]) : False := by
  obtain ⟨e,K,he,hKL,_hnext,_hmap,_hmode,hno⟩ :=
    actual_nongrowing_six_relation t L d [8,6,0,6,0,B] hL hd hp (by
      intro q K ha hK hip
      exact (kOneMainAccepted% forward_small_second_nongrowing)
        8 6 [0,6,0,B] (by decide) (by decide) (by decide) q K ha
        (by change 6≤K; exact hK) hip)
  obtain ⟨F,a,_hF,_ha,hyF,heF,hep⟩ := eight_six_zero_six_zero_source B _ hno
  have hbound := zero_reverse_last_bound B F a 9 hB hyF heF
  exact actual_four_three_zero_three_zero_low_impossible
    (t-1) K F e (by omega) (by omega) he hep

theorem actual_sixteen_twelve_zero_twelve_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[16,12,0,12,0]) : False := by
  have hL7 : 7≤L := by
    have hfirst : columnSum d L 1=12 :=
      congrArg (fun xs : List Nat => xs.getD 1 0) hp
    have hfourth : columnSum d L 4=0 :=
      congrArg (fun xs : List Nat => xs.getD 4 0) hp
    by_cases hL6 : L=6
    · have hsym := columnSum_symmetric d L 1 (by omega)
      have hindex : L-1-1=4 := by omega
      rw [hindex,hfirst,hfourth] at hsym
      omega
    · omega
  let B := columnSum d L 5
  have hB : B≤18 := (canonical_admissible _ _ _ hd).2.2.1 5 (by omega)
  have hp6 : wordPrefix (columnSum d L) 6=[16,12,0,12,0,B] := by
    change wordPrefix (columnSum d L) 5++[B]=[16,12,0,12,0,B]
    rw [hp]
    all_goals rfl
  obtain ⟨e,K,he,hKL,_hnext,_hmap,_hmode,hno⟩ :=
    actual_nongrowing_six_relation t L d [16,12,0,12,0,B] hL7 hd hp6 (by
      intro q K ha _hK hip
      have hhead : nextColumns q K 0=16 :=
        congrArg (fun xs : List Nat => xs.headD 0) hip
      exact forward_head_gt_ten_nongrowing q K ha (by omega))
  obtain ⟨F,a,_hF,_ha,hyF,heF,hep⟩ := sixteen_twelve_zero_twelve_zero_source B _ hno
  have hbound := zero_reverse_last_bound B F a 18 hB hyF heF
  exact actual_eight_six_zero_six_zero_low_impossible
    (t-1) K F e (by omega) (by omega) he hep

end Actual196SixteenTwelveZeroTwelveZeroObstruction

#print axioms Actual196SixteenTwelveZeroTwelveZeroObstruction.actual_sixteen_twelve_zero_twelve_zero_impossible
