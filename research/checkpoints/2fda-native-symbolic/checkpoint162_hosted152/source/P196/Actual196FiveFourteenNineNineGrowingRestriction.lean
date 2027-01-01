import Lean
import P196.Actual196OneEightNineTwelveObstruction
import P196.Actual196ThreeLargeSecondObstruction

/-!
A connected restriction on the SAME actual growing predecessor of
[5,14,9,9]. Both emitted-nine alternatives are retained until their
actual predecessor obstructions apply. Existing inverse, prefix transport,
head-one and growing-balance APIs are exact imported reuse.
-/
namespace Actual196FiveFourteenNineNineGrowingRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196ThreeLargeSecondObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "growingTailAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196OneEightNineTwelveObstruction
    (`Actual196OneEightNineTwelveObstruction ++ n.getId)))

private theorem growing_one_nine_fifteen_zero_false
    (s : List Nat) (h : OverflowTail [9,15,0] s 10 1 1) : False := by
  obtain ⟨A,a,s1,_hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,s2,_hs1,hB,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  have h0 := growing_source_balance 1 8 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy0 he0 hy1
  rw [h0.2] at he1 tail1
  rw [h0.1] at hy1 he1
  obtain ⟨C,c,_s3,_hs2,_hC,hc,hy2,he2,_tail2⟩ := overflow_uncons tail1
  have h1 := growing_source_balance 8 7 a B b c
    (by decide) (by decide) ha hB hb hc hy1 he1 hy2
  rw [h1.2] at he2
  rw [h1.1] at hy2 he2
  have hbnd := growing_output_bounds 7 b 0 C c hb hc hy2 he2
  omega

private theorem growing_three_nine_ten_one_false
    (s : List Nat) (h : OverflowTail [9,10,1] s 12 1 1) : False := by
  obtain ⟨A,a,s1,_hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,s2,_hs1,hB,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  have h0 := growing_source_balance 3 6 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy0 he0 hy1
  rw [h0.2] at he1 tail1
  rw [h0.1] at hy1 he1
  obtain ⟨C,c,_s3,_hs2,_hC,hc,hy2,he2,_tail2⟩ := overflow_uncons tail1
  have h1 := growing_source_balance 6 4 a B b c
    (by decide) (by decide) ha hB hb hc hy1 he1 hy2
  rw [h1.2] at he2
  rw [h1.1] at hy2 he2
  have hbnd := growing_output_bounds 4 b 1 C c hb hc hy2 he2
  omega

private theorem nongrowing_three_nine_ten_one_source
    (s : List Nat) (h : NoOverflow [3,9,10,1] s 0 0) :
    s=[1,9,15,0] ∨ ∃ r, s=1::14::r := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=1 ∧ a=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 3 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := (upperThirdPrior% nongrowing_nine_zero_one) B b hB hb hy1 he1
  rcases h1 with ⟨hB9,hb1,hBlow⟩ | ⟨hB14,_hb1,_hBlow⟩
  · rw [hBlow,hb1] at tail1
    obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 : C=15 ∧ c=0 ∧ SevenColumn.carry C 0=1 := by
      simpa using nongrowing_inverse_unique 10 C 0 1 c
        (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
    rw [h2.2.2,h2.2.1] at tail2
    obtain ⟨D,n,s4,hs3,hD,hn,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have h3 : D=0 ∧ n=0 ∧ SevenColumn.carry D 1=0 := by
      simpa using nongrowing_inverse_unique 1 D 1 0 n
        (by decide) (by decide) (by decide) hD (by decide) hn hy3 he3
    have hs4 : s4=[] := by cases tail3 <;> rfl
    rw [hs1,hs2,hs3,hs4,h0.1,hB9,h2.1,h3.1] at hs0
    exact Or.inl hs0
  · rw [hs1,h0.1,hB14] at hs0
    exact Or.inr ⟨s2,hs0⟩

private theorem actual_three_nine_ten_one_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[3,9,10,1]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hmap,_hn,hno⟩ :=
    actual_nongrowing_four_relation t L 3 9 10 1 d hL hd hp (by
      intro q K ha hK hip
      exact short_forward_nongrowing 3 [9,10,1]
        (by decide) (by decide) growing_three_nine_ten_one_false
        q K ha hK hip)
  subst K
  have hs := nongrowing_three_nine_ten_one_source _ hno
  rcases hs with hsmall | ⟨r,hlarge⟩
  · exact (nineTwelveReturn% actual_one_four_dead)
      9 15 0 growing_one_nine_fifteen_zero_false (t-1) L e hL he hsmall
  · have h0 : columnSum e L 0=1 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) hlarge
    have h1 : columnSum e L 1=14 :=
      congrArg (fun xs : List Nat => xs.getD 1 0) hlarge
    have hfour : wordPrefix (columnSum e L) 4=
        [1,14,columnSum e L 2,columnSum e L 3] := by
      rw [prefix_four,h0,h1]
    exact (kOneReturnAccepted% actual_one_large_second_impossible)
      (t-1) L 14 (columnSum e L 2) (columnSum e L 3) e hL
      (by decide) he hfour

private theorem growing_seven_nine_zero_false
    (D : Nat) (s : List Nat)
    (h : OverflowTail [9,0,D] s 16 1 1) : False := by
  obtain ⟨A,a,s1,_hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,_hs1,_hB,hb,hy1,he1,_tail1⟩ := overflow_uncons tail0
  have h0 := growing_source_balance 7 2 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy0 he0 hy1
  rw [h0.2] at he1
  rw [h0.1] at hy1 he1
  have hbnd := growing_output_bounds 2 a 0 B b ha hb hy1 he1
  omega

private theorem nongrowing_seven_nine_zero_four_source
    (s : List Nat) (h : NoOverflow [7,9,0,4] s 0 0) :
    s=[3,9,10,1] ∨ ∃ r, s=3::14::r := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=3 ∧ a=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 7 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := (upperThirdPrior% nongrowing_nine_zero_one) B b hB hb hy1 he1
  rcases h1 with ⟨hB9,hb1,hBlow⟩ | ⟨hB14,_hb1,_hBlow⟩
  · rw [hBlow,hb1] at tail1
    obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 := (kOneReturnAccepted% nongrowing_zero_reverse_one)
      C c hC hc hy2 he2
    rw [h2.2.2,h2.2.1] at tail2
    obtain ⟨D,n,s4,hs3,hD,hn,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have h3 : D=1 ∧ n=1 ∧ SevenColumn.carry D 1=0 := by
      simpa using nongrowing_inverse_unique 4 D 1 0 n
        (by decide) (by decide) (by decide) hD (by decide) hn hy3 he3
    have hs4 : s4=[] := by cases tail3 <;> rfl
    rw [hs1,hs2,hs3,hs4,h0.1,hB9,h2.1,h3.1] at hs0
    exact Or.inl hs0
  · rw [hs1,h0.1,hB14] at hs0
    exact Or.inr ⟨s2,hs0⟩

private theorem actual_seven_nine_zero_four_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[7,9,0,4]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hmap,_hn,hno⟩ :=
    actual_nongrowing_four_relation t L 7 9 0 4 d hL hd hp (by
      intro q K ha hK hip
      exact short_forward_nongrowing 7 [9,0,4]
        (by decide) (by decide) (growing_seven_nine_zero_false 4)
        q K ha hK hip)
  subst K
  rcases nongrowing_seven_nine_zero_four_source _ hno with hsmall | ⟨r,hlarge⟩
  · exact actual_three_nine_ten_one_impossible (t-1) L e hL he hsmall
  · have h0 : columnSum e L 0=3 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) hlarge
    have h1 : columnSum e L 1=14 :=
      congrArg (fun xs : List Nat => xs.getD 1 0) hlarge
    have htwo : wordPrefix (columnSum e L) 2=[3,14] := by
      change [columnSum e L 0,columnSum e L 1]=[3,14]
      rw [h0,h1]
    exact actual_three_large_second_impossible (t-1) L 14 e hL
      (by decide) he htwo

private theorem nongrowing_eighteen_zero_zero_source
    (A z : Nat) (hz : z<2) (hy : SevenColumn.carry A z=0)
    (he : 18=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    A=9 ∧ z=0 ∧ SevenColumn.carry A 0=0 := by
  have hquot : (A+z)/10=0 := hy
  have hsmall : A+z<10 := by omega
  have hA : A<10 := by omega
  have hlow0 : SevenColumn.lowDigit A 0=A := by
    simpa only [Nat.add_zero] using Nat.mod_eq_of_lt hA
  have hlowz : SevenColumn.lowDigit A z=A+z :=
    Nat.mod_eq_of_lt hsmall
  rw [hlow0,hlowz] at he
  have h9 : A=9 := by omega
  have hz0 : z=0 := by omega
  exact ⟨h9,hz0,by rw [h9]; all_goals decide +kernel⟩

private theorem actual_fourteen_eighteen_nine_bits
    (t L p q : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hpbit : p<2) (hqbit : q<2) (hpq : p≤q)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[14,18,9*p,9+9*q]) :
    p=0 ∧ q=1 := by
  obtain ⟨e,K,he,hKL,_hw,_hmap,_hn,hno⟩ :=
    actual_nongrowing_four_relation t L 14 18 (9*p) (9+9*q) d hL hd hp (by
      intro r J ha _hJ hip
      have hh : nextColumns r J 0=14 :=
        congrArg (fun xs : List Nat => xs.headD 0) hip
      exact forward_head_gt_ten_nongrowing r J ha (by omega))
  subst K
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=7 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 14 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,_hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := nongrowing_eighteen_zero_zero_source B b hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  have hp0 : p=0 := by
    by_cases hzero : p=0
    · exact hzero
    · have hp1 : p=1 := by omega
      have hq1 : q=1 := by omega
      rw [hp1,hq1] at tail1
      change NoOverflow [9,18] s2 0 0 at tail1
      obtain ⟨C,c,s3,_hs2,_hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
      have h2 := (kOneReturnPrior% nongrowing_nine_zero_zero_source)
        C c hc hy2 he2
      rw [h2.2.2,h2.2.1] at tail2
      obtain ⟨D,n,_s4,_hs3,hD,hn,hy3,he3,_tail3⟩ := nongrowing_uncons tail2
      exact False.elim ((growingTailAccepted% nongrowing_eighteen_reverse_one_false)
        D n hD hn hy3 he3)
  refine ⟨hp0,?_⟩
  by_cases hq1 : q=1
  · exact hq1
  · have hq0 : q=0 := by omega
    rw [hp0,hq0] at tail1
    change NoOverflow [0,9] s2 0 0 at tail1
    obtain ⟨C,c,s3,hs2,_hC,_hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 := (kOneReturnAccepted% nongrowing_zero_zero) C c hy2 he2
    rw [h2.2.2,h2.2.1] at tail2
    obtain ⟨D,n,s4,hs3,_hD,hn,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have h3 := (kOneReturnPrior% nongrowing_nine_zero_zero_source)
      D n hn hy3 he3
    have hs4 : s4=[] := by cases tail3 <;> rfl
    rw [hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1,h3.1] at hs0
    exact False.elim
      (actual_seven_nine_zero_four_impossible (t-1) L e hL he hs0)

private theorem growing_five_fourteen_nine_nine_source
    (s : List Nat) (h : OverflowTail [14,9,9] s 14 1 1) :
    ∃ p q, p<2 ∧ q<2 ∧ p≤q ∧ s=[18,9*p,9+9*q] := by
  obtain ⟨A,a,s1,hs0,hA,ha,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hlowA : SevenColumn.lowDigit A 1<10 := Nat.mod_lt _ (by decide)
  have ha1 : a=1 := by
    by_cases ha0 : a=0
    · rw [ha0] at he0
      change 14=SevenColumn.lowDigit A 1+4 at he0
      omega
    · omega
  have hAval : SevenColumn.lowDigit A 1=9 := by
    rw [ha1] at he0
    change 14=SevenColumn.lowDigit A 1+5 at he0
    omega
  rw [ha1] at hy1
  have hfirst := (nineTwelveReturn% low_one_nine_reverse_one)
    A b hA hb hy1 hAval
  rw [hfirst.2] at he1 tail1
  rw [hfirst.1] at he1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := overflow_uncons tail1
  have hterminal : ∃ r, r<2 ∧ SevenColumn.carry C r=c := by
    cases tail2 with
    | nil terminal => exact terminal
  have hs3 : s3=[] := by cases tail2 <;> rfl
  obtain ⟨r,hr,hreverse⟩ := hterminal
  by_cases hb0 : b=0
  · rw [hb0] at he1 hy2
    change 9=SevenColumn.lowDigit B 1+8 at he1
    have hBval : SevenColumn.lowDigit B 1=1 := by omega
    have hsecond := (nineTwelveReturn% low_one_one_reverse_zero)
      B c hB hc hy2 hBval
    rw [hsecond.2] at he2
    rw [hsecond.1] at he2
    by_cases hc0 : c=0
    · rw [hc0] at he2
      change 9=SevenColumn.lowDigit C 0 at he2
      have hthird := (nineTwelveReturn% low_zero_nine) C hC he2.symm
      rw [hs1,hs2,hs3,hfirst.1,hsecond.1,hthird.1] at hs0
      exact ⟨0,0,by decide,by decide,by decide,hs0⟩
    · have hc1 : c=1 := by omega
      rw [hc1] at he2 hreverse
      change 9=SevenColumn.lowDigit C 0+1 at he2
      have hCval : C%10=8 := by
        change 9=C%10+1 at he2
        omega
      have hcases : C=8 ∨ C=18 := by omega
      have hC18 : C=18 := by
        rcases hcases with h8 | h18
        · rw [h8] at hreverse
          change (8+r)/10=1 at hreverse
          omega
        · exact h18
      rw [hs1,hs2,hs3,hfirst.1,hsecond.1,hC18] at hs0
      exact ⟨0,1,by decide,by decide,by decide,hs0⟩
  · have hb1 : b=1 := by omega
    rw [hb1] at he1 hy2
    change 9=SevenColumn.lowDigit B 1+9 at he1
    have hBval : (B+1)%10=0 := by
      change 9=(B+1)%10+9 at he1
      omega
    have hB9 : B=9 := by omega
    have hc1 : c=1 := by
      rw [hB9] at hy2
      change (9+c)/10=1 at hy2
      omega
    have hBlow : SevenColumn.carry B 1=1 := by
      rw [hB9]
      all_goals decide +kernel
    rw [hBlow,hB9,hc1] at he2
    change 9=SevenColumn.lowDigit C 1 at he2
    rw [hc1] at hreverse
    have hthird := (nineTwelveReturn% low_one_nine_reverse_one)
      C r hC hr hreverse he2.symm
    rw [hs1,hs2,hs3,hfirst.1,hB9,hthird.1] at hs0
    exact ⟨1,1,by decide,by decide,by decide,hs0⟩

theorem same_actual_five_fourteen_growing_prefix
    (t L K : Nat) (d e : Nat → Nat)
    (hL : 6≤L)
    (he : Canonical (orbit 196 (t-1)) e K)
    (hw : nextWidth (columnSum e K) K=L)
    (hmap : ∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i)
    (hg : DecimalDigits.carry (columnSum e K) K=1)
    (hp : wordPrefix (columnSum d L) 4=[5,14,9,9]) :
    5≤K ∧ K+1=L ∧ wordPrefix (columnSum e K) 4=[14,18,0,18] := by
  have hKL : K+1=L := by simpa only [nextWidth,hg] using hw
  have hK : 5≤K := by omega
  have ha : Admissible K (columnSum e K) := canonical_admissible _ _ _ he
  have hip := (image_four (columnSum e K) K L d (by omega) hmap).trans hp
  have hf := growing_four_frame 5 14 9 9 (by decide) (by decide)
    (columnSum e K) K ha (by omega) hg hip
  obtain ⟨p,q,hpbit,hqbit,hpq,hs⟩ :=
    growing_five_fourteen_nine_nine_source _ hf.2
  have h1 : columnSum e K 1=18 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hs
  have h2 : columnSum e K 2=9*p :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hs
  have h3 : columnSum e K 3=9+9*q :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hs
  have hep : wordPrefix (columnSum e K) 4=[14,18,9*p,9+9*q] := by
    rw [prefix_four,hf.1,h1,h2,h3]
  have hbits := actual_fourteen_eighteen_nine_bits
    (t-1) K p q e hK hpbit hqbit hpq he hep
  rw [hbits.1,hbits.2] at hep
  exact ⟨hK,hKL,hep⟩

end Actual196FiveFourteenNineNineGrowingRestriction

#print axioms Actual196FiveFourteenNineNineGrowingRestriction.same_actual_five_fourteen_growing_prefix
