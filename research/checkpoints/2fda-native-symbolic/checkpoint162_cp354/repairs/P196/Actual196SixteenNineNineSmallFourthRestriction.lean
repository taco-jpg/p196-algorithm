import P196.Actual196TwoFourteenPZeroAOneSixteenNine
import P196.Actual196TwelveTwelveUpperFifthThirdOneAncestry

/-!
Connected refinement of the SAME actual [16,9,9,2*b] predecessor family.
The alternative [8,4,14,9+b] is excluded through its actual nongrowing
predecessors and the actual head-one growing guard. The surviving
[8,4,9,10+b] predecessor retains its complete map and width.
The scalar inverse and below-head mode lemmas are existing accepted APIs.
-/
namespace Actual196SixteenNineNineSmallFourthRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "smallNineAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwoFourteenPZeroAOneSixteenNine
    (`Actual196TwoFourteenPZeroAOne ++ n.getId)))

private theorem one_zero_eleven_fifteen_growing_impossible
    (s : List Nat) (h : OverflowTail [0,11,15] s 10 1 1) : False := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,q,_s2,_hs1,_hB,hq,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hdivA := Nat.mod_add_div (A+1) 10
  change 0=(A+1)%10+(10+p)%10 at he0
  have hp0 : p=0 := by omega
  have hA9 : A=9 := by omega
  change (A+q)/10=p at hy1
  have hq0 : q=0 := by omega
  rw [hA9,hq0] at he1 tail1
  change 11=(B+1)%10+9 at he1
  obtain ⟨C,r,_s3,_hs2,_hC,hr,hy2,he2,_tail2⟩ := overflow_uncons tail1
  change (B+r)/10=0 at hy2
  have hdivB := Nat.mod_add_div (B+1) 10
  have hB1 : B=1 := by omega
  have hBlow : SevenColumn.carry B 1=0 := by rw [hB1]; rfl
  change 15=SevenColumn.lowDigit C (SevenColumn.carry B 1)+
    SevenColumn.lowDigit B r at he2
  rw [hBlow,hB1] at he2
  change 15=C%10+(1+r)%10 at he2
  have hmod : (1+r)%10=1+r := Nat.mod_eq_of_lt (by omega)
  rw [hmod] at he2
  have hbound := Nat.mod_lt C (by decide : 0<10)
  omega

private theorem actual_one_zero_eleven_fifteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,0,11,15]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead := congrArg (fun s : List Nat => s.getD 0 0) hp
  change columnSum d L 0=1 at hhead
  obtain ⟨e,K,he,hw,hmap,ho⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hKL : K+1=L := by simpa [nextWidth,ho] using hw
  have hip := (image_four q K L d (by omega) hmap).trans hp
  obtain ⟨_hzero,htail⟩ := growing_four_frame 1 0 11 15
    (by decide) (by decide) q K ha (by omega) ho hip
  exact one_zero_eleven_fifteen_growing_impossible _ htail

private theorem two_one_three_growing_impossible
    (s : List Nat) (h : OverflowTail [1,3,12] s 11 1 1) : False := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,q,_s2,_hs1,_hB,hq,hy1,he1,_tail1⟩ := overflow_uncons tail0
  have hdivA := Nat.mod_add_div (A+1) 10
  change 1=(A+1)%10+(11+p)%10 at he0
  have hp0 : p=0 := by omega
  have hA9 : A=9 := by omega
  change (A+q)/10=p at hy1
  have hq0 : q=0 := by omega
  rw [hA9,hq0] at he1
  change 3=(B+1)%10+9 at he1
  omega

private theorem two_one_three_twelve_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,1,3,12] s 0 0) :
    s=[1,0,11,15] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=1 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 2 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z,s2,hs1,hB,hz,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=0 ∧ z=1 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 1 B 0 0 z
      (by decide) (by decide) (by decide) hB (by decide) hz hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=11 ∧ c=1 ∧ SevenColumn.carry C 0=1 := by
    simpa using nongrowing_inverse_unique 3 C 0 1 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,n,s4,hs3,hD,hn,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=15 ∧ n=1 ∧ SevenColumn.carry D 1=1 := by
    simpa using nongrowing_inverse_unique 12 D 1 1 n
      (by decide) (by decide) (by decide) hD (by decide) hn hy3 he3
  have hnil : s4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,h2.1,h3.1]

private theorem actual_two_one_three_twelve_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,1,3,12]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[2,1,3,12] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hip
    exact short_forward_nongrowing 2 [1,3,12] (by decide) (by decide)
      two_one_three_growing_impossible q K ha (by change 4≤K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 2 1 3 12 d hL hd hp hmode
  exact actual_one_zero_eleven_fifteen_impossible (t-1) K e (by omega) he
    (two_one_three_twelve_nongrowing_source _ hno)

private theorem four_two_seven_nongrowing_source
    (b : Nat) (hb : b<2) (s : List Nat)
    (h : NoOverflow [4,2,7,4+b] s 0 0) : s=[2,1,3,12] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=2 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 4 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z,s2,hs1,hB,hz,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=1 ∧ z=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 2 B 0 0 z
      (by decide) (by decide) (by decide) hB (by decide) hz hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=3 ∧ c=1 ∧ SevenColumn.carry C 0=0 := by
    simpa using nongrowing_inverse_unique 7 C 0 0 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,n,s4,hs3,hD,hn,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 := nongrowing_inverse_unique (4+b) D 0 1 n
    (by omega) (by omega) (by omega) hD (by decide) hn hy3 he3
  have hDval : D=12 := by omega
  have hnil : s4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,h2.1,hDval]

private theorem actual_four_two_seven_impossible
    (t L b : Nat) (d : Nat → Nat) (hL : 5≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[4,2,7,4+b]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[4,2,7,4+b] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hip
    apply short_forward_nongrowing 4 [2,7,4+b] (by decide) (by decide)
      (q:=q) (K:=K) (ha:=ha) (hK:=by change 4≤K; exact hK) (hp:=hip)
    intro s h
    exact (smallNineAccepted% growing_second_below_head_impossible)
      4 2 [7,4+b] s (by decide) (by decide) (by decide) h
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 4 2 7 (4+b) d hL hd hp hmode
  exact actual_two_one_three_twelve_impossible (t-1) K e (by omega) he
    (four_two_seven_nongrowing_source b hb _ hno)

private theorem eight_four_fourteen_nongrowing_source
    (b : Nat) (hb : b<2) (s : List Nat)
    (h : NoOverflow [8,4,14,9+b] s 0 0) : s=[4,2,7,4+b] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=4 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 8 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z,s2,hs1,hB,hz,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=2 ∧ z=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 4 B 0 0 z
      (by decide) (by decide) (by decide) hB (by decide) hz hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=7 ∧ c=0 ∧ SevenColumn.carry C 0=0 := by
    simpa using nongrowing_inverse_unique 14 C 0 0 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,n,s4,hs3,hD,hn,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have hDval : D=4+b := by
    by_cases hb0 : b=0
    · have he9 : 9=SevenColumn.lowDigit D 0+SevenColumn.lowDigit D n := by
        simpa only [hb0] using he3
      have h9 := nine_zero_ports D n hD hn hy3 he9
      omega
    · have hb1 : b=1 := by omega
      have he10 : 10=SevenColumn.lowDigit D 0+SevenColumn.lowDigit D n := by
        simpa only [hb1] using he3
      have h10 := nongrowing_inverse_unique 10 D 0 0 n
        (by decide) (by decide) (by decide) hD (by decide) hn hy3 he10
      omega
  have hnil : s4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,h2.1,hDval]

private theorem actual_eight_four_fourteen_impossible
    (t L b : Nat) (d : Nat → Nat) (hL : 5≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[8,4,14,9+b]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[8,4,14,9+b] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hip
    apply short_forward_nongrowing 8 [4,14,9+b] (by decide) (by decide)
      (q:=q) (K:=K) (ha:=ha) (hK:=by change 4≤K; exact hK) (hp:=hip)
    intro s h
    exact (smallNineAccepted% growing_second_below_head_impossible)
      8 4 [14,9+b] s (by decide) (by decide) (by decide) h
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 8 4 14 (9+b) d hL hd hp hmode
  exact actual_four_two_seven_impossible (t-1) K b e (by omega) hb he
    (eight_four_fourteen_nongrowing_source b hb _ hno)

private theorem sixteen_nine_nine_nongrowing_source
    (b : Nat) (hb : b<2) (s : List Nat)
    (h : NoOverflow [16,9,9,2*b] s 0 0) :
    s=[8,4,9,10+b] ∨ s=[8,4,14,9+b] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=8 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 16 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z,s2,hs1,hB,hz,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := nine_zero_ports B z hB hz hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  rcases (upperThirdPrior% nongrowing_nine_zero_one) C c hC hc hy2 he2
    with hC9 | hC14
  · rw [hC9.2.2,hC9.2.1] at tail2
    obtain ⟨D,n,s4,hs3,hD,hn,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have hDval : D=10+b := by
      by_cases hb0 : b=0
      · have he0 : 0=SevenColumn.lowDigit D 0+SevenColumn.lowDigit D n := by
          simpa only [hb0] using he3
        have hz := (upperThirdAccepted% nongrowing_zero_reverse_one) D n hD hn hy3 he0
        omega
      · have hb1 : b=1 := by omega
        have he2 : 2=SevenColumn.lowDigit D 0+SevenColumn.lowDigit D n := by
          simpa only [hb1] using he3
        have hv := nongrowing_inverse_unique 2 D 0 1 n
          (by decide) (by decide) (by decide) hD (by decide) hn hy3 he2
        omega
    have hnil : s4=[] := by cases tail3; rfl
    left
    rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,hC9.1,hDval]
  · rw [hC14.2.2,hC14.2.1] at tail2
    obtain ⟨D,n,s4,hs3,hD,hn,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have hDval : D=9+b := by
      have hdiv := Nat.mod_add_div (D+1) 10
      change (D+n)/10=1 at hy3
      change 2*b=(D+1)%10+(D+n)%10 at he3
      omega
    have hnil : s4=[] := by cases tail3; rfl
    right
    rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,hC14.1,hDval]

theorem actual_sixteen_nine_nine_small_fourth_predecessor
    (t L b : Nat) (d : Nat → Nat) (hL : 5≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[16,9,9,2*b]) :
    ∃ e K, SameNongrowingFourStep t L d e K
      [16,9,9,2*b] [8,4,9,10+b] := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[16,9,9,2*b] →
      DecimalDigits.carry q K=0 := by
    intro q K ha _hK hip
    have hhead := congrArg (fun s : List Nat => s.getD 0 0) hip
    change nextColumns q K 0=16 at hhead
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨e,K,he,hKL,hw,hmap,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 16 9 9 (2*b) d hL hd hp hmode
  rcases sixteen_nine_nine_nongrowing_source b hb _ hno with hgood | hbad
  · exact ⟨e,K,he,hKL,hw,hmap,ho,hp,hgood,hno⟩
  · exact False.elim
      (actual_eight_four_fourteen_impossible (t-1) K b e (by omega) hb he hbad)

end Actual196SixteenNineNineSmallFourthRestriction

#print axioms Actual196SixteenNineNineSmallFourthRestriction.actual_sixteen_nine_nine_small_fourth_predecessor
