import Lean
import P196.Actual196FifteenZeroSixteenLowReturnObstruction

/-!
A connected actual obstruction for the retained upper-third branch.
All actual predecessors are the supplied orbit predecessors. Both emitted-nine
alternatives are preserved, and all extra width inequalities are derived.
The low-return support and the existing seven-ten entrance are imported.
-/
namespace Actual196FifteenZeroSixteenSixNineObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwelveTwelveUpperFifthThirdOneAncestry
open Actual196TwelveTwelveLowerBitUpperFifthAncestry
open Actual196FifteenZeroSixteenLowReturnObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "kOneMainAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwelveTwelveLowFifthRestriction
    (`Actual196TwelveTwelveLowFifthRestriction ++ n.getId)))

macro "kOneMainPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwelveTwelveUpperFifthThirdOneAncestry
    (`Actual196TwelveTwelveUpperFifthThirdOneAncestry ++ n.getId)))

macro "kOneMainReturn%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FifteenZeroSixteenLowReturnObstruction
    (`Actual196FifteenZeroSixteenLowReturnObstruction ++ n.getId)))

private theorem bit_cases (n : Nat) (hn : n<2) : n=0 ∨ n=1 := by
  omega

private theorem nongrowing_nine_lower_one
    (A z : Nat) (hz : z<2)
    (hy : SevenColumn.carry A z=0)
    (he : 9=SevenColumn.lowDigit A 1+SevenColumn.lowDigit A z) :
    z=0 ∧ ((A=4 ∧ SevenColumn.carry A 1=0) ∨
      (A=9 ∧ SevenColumn.carry A 1=1)) := by
  have hAz : A+z<10 := by
    simp only [SevenColumn.carry] at hy
    omega
  by_cases hA9 : A=9
  · have hz0 : z=0 := by omega
    refine ⟨hz0,Or.inr ⟨hA9,?_⟩⟩
    rw [hA9]
    all_goals decide +kernel
  · have hA8 : A≤8 := by omega
    have h1 : SevenColumn.lowDigit A 1=A+1 := Nat.mod_eq_of_lt (by omega)
    have hz' : SevenColumn.lowDigit A z=A+z := Nat.mod_eq_of_lt hAz
    rw [h1,hz'] at he
    have hA4 : A=4 := by omega
    have hz0 : z=0 := by omega
    refine ⟨hz0,Or.inl ⟨hA4,?_⟩⟩
    rw [hA4]
    all_goals decide +kernel

private theorem nongrowing_eighteen_zero
    (A z : Nat) (hz : z<2)
    (hy : SevenColumn.carry A z=0)
    (he : 18=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    A=9 ∧ z=0 ∧ SevenColumn.carry A 0=0 := by
  have hb := (kOneMainAccepted% nongrowing_zero_lower_balance) 18 A z hy he
  have hA9 : A=9 := by omega
  have hz0 : z=0 := by omega
  refine ⟨hA9,hz0,?_⟩
  rw [hA9]
  all_goals decide +kernel

private theorem nongrowing_zero_nine_bit
    (u A z : Nat) (hu : u<2) (hz : z<2)
    (hy : SevenColumn.carry A z=0)
    (he : 9*u=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    A=4*u ∧ z=u ∧ SevenColumn.carry A 0=0 := by
  rcases bit_cases u hu with rfl | rfl
  · simpa using (kOneMainAccepted% nongrowing_zero_zero) A z hy he
  · simpa using (kOneMainPrior% nongrowing_nine_zero_zero_source) A z hz hy he

private theorem nongrowing_zero_four_bit
    (u A z : Nat) (hu : u<2) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=1)
    (he : 4*u=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    A=10+2*u ∧ z=0 ∧ SevenColumn.carry A 0=1 := by
  rcases bit_cases u hu with rfl | rfl
  · simpa using (kOneMainAccepted% nongrowing_zero_reverse_one) A z hA hz hy he
  · simpa using nongrowing_inverse_unique 4 A 0 1 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy he

private theorem nongrowing_ten_twelve_bit
    (u A z : Nat) (hu : u<2) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=1)
    (he : 10+2*u=SevenColumn.lowDigit A 1+SevenColumn.lowDigit A z) :
    A=14+u ∧ z=1 ∧ SevenColumn.carry A 1=1 := by
  rcases bit_cases u hu with rfl | rfl
  · simpa using nongrowing_inverse_unique 10 A 1 1 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy he
  · simpa using nongrowing_inverse_unique 12 A 1 1 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy he

private theorem nongrowing_fourteen_fifteen_bit
    (u A z : Nat) (hu : u<2) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=0)
    (he : 14+u=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    A=7 ∧ z=u ∧ SevenColumn.carry A 0=0 := by
  rcases bit_cases u hu with rfl | rfl
  · simpa using nongrowing_inverse_unique 14 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy he
  · simpa using nongrowing_inverse_unique 15 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy he

private theorem four_three_one_growing_false
    (D E : Nat) (s : List Nat)
    (h : OverflowTail [3,1,D,E] s 13 1 1) : False := by
  obtain ⟨A,u,s1,_hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,_s2,_hs1,_hB,hv,hy1,he1,_tail1⟩ := overflow_uncons tail0
  have hm : SevenColumn.lowDigit 13 u=3+u := by
    change (13+u)%10=3+u
    omega
  rw [hm] at he0
  have hu0 : u=0 := by omega
  have hlo : SevenColumn.lowDigit A 1=0 := by omega
  have hyr : SevenColumn.carry A v=0 := hy1.trans hu0
  obtain ⟨hA9,hv0,hlA⟩ :=
    (kOneMainReturn% low_one_zero_reverse_zero) A v hA hv hyr hlo
  rw [hlA,hA9,hv0] at he1
  simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at he1
  omega

private theorem two_one_ten_growing_bounds
    (D E : Nat) (s : List Nat)
    (h : OverflowTail [1,10,D,E] s 11 1 1) :
    D≤10 ∧ (D=10 → E≤9) := by
  obtain ⟨A,u,s1,_hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,s2,_hs1,hB,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,w,s3,_hs2,hC,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨F,n,_s4,_hs3,_hF,hn,hy3,he3,_tail3⟩ := overflow_uncons tail2
  have hm : SevenColumn.lowDigit 11 u=1+u := by
    change (11+u)%10=1+u
    omega
  rw [hm] at he0
  have hu0 : u=0 := by omega
  have hlo : SevenColumn.lowDigit A 1=0 := by omega
  have hyr : SevenColumn.carry A v=0 := hy1.trans hu0
  obtain ⟨hA9,hv0,hlA⟩ :=
    (kOneMainReturn% low_one_zero_reverse_zero) A v hA hv hyr hlo
  have hlB : SevenColumn.lowDigit B 1=1 := by
    rw [hlA,hA9,hv0] at he1
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at he1
    change (B+1)%10=1
    omega
  have hyrB : SevenColumn.carry B w=0 := hy2.trans hv0
  obtain ⟨hB0,hlB0⟩ :=
    (kOneMainReturn% low_one_one_reverse_zero) B w hB hw hyrB hlB
  have hlBn : SevenColumn.carry B (SevenColumn.carry A 1)=0 := by
    rw [hlA]
    exact hlB0
  rw [hlBn,hB0] at he2
  have hmw : SevenColumn.lowDigit 0 w=w := by
    simpa only [SevenColumn.lowDigit,Nat.zero_add] using
      (Nat.mod_eq_of_lt (by omega : w<10))
  rw [hmw] at he2
  have hClo : SevenColumn.lowDigit C 0<10 := Nat.mod_lt _ (by decide)
  refine ⟨by omega,?_⟩
  intro hD10
  have hw1 : w=1 := by omega
  have hlC9 : SevenColumn.lowDigit C 0=9 := by omega
  obtain ⟨hC9,hlC0⟩ := (kOneMainReturn% low_zero_nine) C hC hlC9
  have hn1 : n=1 := by
    rw [hC9,hw1] at hy3
    simp only [SevenColumn.carry] at hy3
    omega
  have hlCn :
      SevenColumn.carry C (SevenColumn.carry B (SevenColumn.carry A 1))=0 := by
    rw [hlBn]
    exact hlC0
  rw [hlCn,hC9,hn1] at he3
  have hFlo : SevenColumn.lowDigit F 0<10 := Nat.mod_lt _ (by decide)
  simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at he3 hFlo
  omega

private theorem two_one_ten_ten_twelve_nongrowing_source
    (s : List Nat)
    (h : NoOverflow [2,1,10,10,12] s 0 0) :
    s=[1,0,15,4,16] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=1 ∧ z0=0 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 2 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=0 ∧ z1=1 ∧ SevenColumn.carry A1 0=0 := by
    simpa using nongrowing_inverse_unique 1 A1 0 0 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=15 ∧ z2=0 ∧ SevenColumn.carry A2 0=1 := by
    simpa using nongrowing_inverse_unique 10 A2 0 1 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=4 ∧ z3=1 ∧ SevenColumn.carry A3 1=0 := by
    simpa using nongrowing_inverse_unique 10 A3 1 0 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨A4,z4,s5,hs4,hA4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 : A4=16 ∧ z4=0 ∧ SevenColumn.carry A4 0=1 := by
    simpa using nongrowing_inverse_unique 12 A4 0 1 z4
      (by decide) (by decide) (by decide) hA4 (by decide) hz4 hy4 he4
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1,h3.1,h4.1]

private theorem two_one_ten_eleven_bit_nongrowing_source
    (u : Nat) (hu : u<2) (s : List Nat)
    (h : NoOverflow [2,1,10,11,14+u] s 0 0) :
    s=[1,0,15,5,7] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=1 ∧ z0=0 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 2 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=0 ∧ z1=1 ∧ SevenColumn.carry A1 0=0 := by
    simpa using nongrowing_inverse_unique 1 A1 0 0 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=15 ∧ z2=0 ∧ SevenColumn.carry A2 0=1 := by
    simpa using nongrowing_inverse_unique 10 A2 0 1 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=5 ∧ z3=0 ∧ SevenColumn.carry A3 1=0 := by
    simpa using nongrowing_inverse_unique 11 A3 1 0 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨A4,z4,s5,hs4,hA4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 : A4=7 ∧ z4=u ∧ SevenColumn.carry A4 0=0 := by
    exact nongrowing_fourteen_fifteen_bit u A4 z4 hu hA4 hz4 hy4 he4
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1,h3.1,h4.1]

private theorem four_three_one_two_five_nongrowing_source
    (s : List Nat)
    (h : NoOverflow [4,3,1,2,5] s 0 0) :
    s=[2,1,10,10,12] := by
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
  have h2 : A2=10 ∧ z2=1 ∧ SevenColumn.carry A2 0=1 := by
    simpa using nongrowing_inverse_unique 1 A2 0 1 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=10 ∧ z3=1 ∧ SevenColumn.carry A3 1=1 := by
    simpa using nongrowing_inverse_unique 2 A3 1 1 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨A4,z4,s5,hs4,hA4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 : A4=12 ∧ z4=0 ∧ SevenColumn.carry A4 1=1 := by
    simpa using nongrowing_inverse_unique 5 A4 1 1 z4
      (by decide) (by decide) (by decide) hA4 (by decide) hz4 hy4 he4
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1,h3.1,h4.1]

private theorem four_three_one_four_bit_nongrowing_source
    (u : Nat) (hu : u<2) (s : List Nat)
    (h : NoOverflow [4,3,1,4,10+2*u] s 0 0) :
    s=[2,1,10,11,14+u] := by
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
  have h2 : A2=10 ∧ z2=1 ∧ SevenColumn.carry A2 0=1 := by
    simpa using nongrowing_inverse_unique 1 A2 0 1 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=11 ∧ z3=1 ∧ SevenColumn.carry A3 1=1 := by
    simpa using nongrowing_inverse_unique 4 A3 1 1 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨A4,z4,s5,hs4,hA4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 : A4=14+u ∧ z4=1 ∧ SevenColumn.carry A4 1=1 := by
    exact nongrowing_ten_twelve_bit u A4 z4 hu hA4 hz4 hy4 he4
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1,h3.1,h4.1]

private theorem eight_six_two_four_ten_nongrowing_source
    (s : List Nat)
    (h : NoOverflow [8,6,2,4,10] s 0 0) :
    s=[4,3,1,2,5] := by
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
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=1 ∧ z2=0 ∧ SevenColumn.carry A2 0=0 := by
    simpa using nongrowing_inverse_unique 2 A2 0 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=2 ∧ z3=0 ∧ SevenColumn.carry A3 0=0 := by
    simpa using nongrowing_inverse_unique 4 A3 0 0 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨A4,z4,s5,hs4,hA4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 : A4=5 ∧ z4=0 ∧ SevenColumn.carry A4 0=0 := by
    simpa using nongrowing_inverse_unique 10 A4 0 0 z4
      (by decide) (by decide) (by decide) hA4 (by decide) hz4 hy4 he4
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1,h3.1,h4.1]

private theorem eight_six_two_nine_bit_nongrowing_source
    (u : Nat) (hu : u<2) (s : List Nat)
    (h : NoOverflow [8,6,2,9,4*u] s 0 0) :
    s=[4,3,1,4,10+2*u] := by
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
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=1 ∧ z2=0 ∧ SevenColumn.carry A2 0=0 := by
    simpa using nongrowing_inverse_unique 2 A2 0 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,_hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=4 ∧ z3=1 ∧ SevenColumn.carry A3 0=0 := by
    exact (kOneMainPrior% nongrowing_nine_zero_zero_source) A3 z3 hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨A4,z4,s5,hs4,hA4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 : A4=10+2*u ∧ z4=0 ∧ SevenColumn.carry A4 0=1 := by
    exact nongrowing_zero_four_bit u A4 z4 hu hA4 hz4 hy4 he4
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1,h3.1,h4.1]

private theorem sixteen_twelve_four_nine_zero_nongrowing_source
    (s : List Nat)
    (h : NoOverflow [16,12,4,9,0] s 0 0) :
    s=[8,6,2,4,10] := by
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
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=2 ∧ z2=0 ∧ SevenColumn.carry A2 0=0 := by
    simpa using nongrowing_inverse_unique 4 A2 0 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,_hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=4 ∧ z3=1 ∧ SevenColumn.carry A3 0=0 := by
    exact (kOneMainPrior% nongrowing_nine_zero_zero_source) A3 z3 hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨A4,z4,s5,hs4,hA4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 : A4=10 ∧ z4=0 ∧ SevenColumn.carry A4 0=1 := by
    exact (kOneMainAccepted% nongrowing_zero_reverse_one) A4 z4 hA4 hz4 hy4 he4
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1,h3.1,h4.1]

private theorem sixteen_twelve_four_eighteen_bit_nongrowing_source
    (u : Nat) (hu : u<2) (s : List Nat)
    (h : NoOverflow [16,12,4,18,9*u] s 0 0) :
    s=[8,6,2,9,4*u] := by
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
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=2 ∧ z2=0 ∧ SevenColumn.carry A2 0=0 := by
    simpa using nongrowing_inverse_unique 4 A2 0 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,_hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=9 ∧ z3=0 ∧ SevenColumn.carry A3 0=0 := by
    exact nongrowing_eighteen_zero A3 z3 hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨A4,z4,s5,hs4,_hA4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 : A4=4*u ∧ z4=u ∧ SevenColumn.carry A4 0=0 := by
    exact nongrowing_zero_nine_bit u A4 z4 hu hz4 hy4 he4
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1,h3.1,h4.1]


private theorem sixteen_twelve_thirteen_eighteen_nongrowing_false
    (s : List Nat) (h : NoOverflow [16,12,13,18] s 0 0) : False := by
  obtain ⟨A0,z0,_s1,_hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=8 ∧ z0=0 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 16 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,_s2,_hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=6 ∧ z1=0 ∧ SevenColumn.carry A1 0=0 := by
    simpa using nongrowing_inverse_unique 12 A1 0 0 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,_s3,_hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=6 ∧ z2=1 ∧ SevenColumn.carry A2 0=0 := by
    simpa using nongrowing_inverse_unique 13 A2 0 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,_s4,_hs3,hA3,hz3,hy3,he3,_tail3⟩ := nongrowing_uncons tail2
  have hb := (kOneMainAccepted% nongrowing_reverse_one_upper) A3 z3 hA3 hz3 hy3
  omega

private theorem fifteen_zero_sixteen_six_nine_nongrowing_source
    (s : List Nat) (h : NoOverflow [15,0,16,6,9] s 0 0) :
    ∃ E, (E=4 ∨ E=9) ∧ s=[7,10,7,13,E] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=7 ∧ z0=1 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 15 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := (kOneMainAccepted% nongrowing_zero_reverse_one) A1 z1 hA1 hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=7 ∧ z2=1 ∧ SevenColumn.carry A2 1=0 := by
    simpa using nongrowing_inverse_unique 16 A2 1 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=13 ∧ z3=0 ∧ SevenColumn.carry A3 0=1 := by
    simpa using nongrowing_inverse_unique 6 A3 0 1 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨E,z4,_s5,hs4,_hE,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 := nongrowing_nine_lower_one E z4 hz4 hy4 he4
  have hE : E=4 ∨ E=9 := by
    rcases h4.2 with ha | hb
    · exact Or.inl ha.1
    · exact Or.inr hb.1
  cases tail4
  refine ⟨E,hE,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1,h3.1]

private theorem thirteen_after_four_source
    (C p r w : Nat) (hC : C<19) (hp : p<2) (hr : r<2) (hw : w<2)
    (hy : SevenColumn.carry C w=r)
    (he : 13=SevenColumn.lowDigit C p+SevenColumn.lowDigit (4+9*p) r) :
    p≤r ∧ C=9+9*r ∧ SevenColumn.carry C p=r := by
  have _bounds_preserved := And.intro hC hw
  rcases bit_cases p hp with rfl | rfl <;>
    rcases bit_cases r hr with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.reduceMul,
      Nat.reduceAdd,Nat.reduceMod] at * <;> omega

private theorem small_after_nine_or_eighteen_source
    (D E r u v : Nat) (hD : D<19) (hE : E=4 ∨ E=9)
    (hr : r<2) (hu : u<2) (hv : v<2)
    (hy : SevenColumn.carry (9+9*r) u=r)
    (hyr : SevenColumn.carry D v=u)
    (he : E=SevenColumn.lowDigit D r+SevenColumn.lowDigit (9+9*r) u) :
    (r=0 ∧ D=0) ∨ ∃ n, n<2 ∧ r=1 ∧ D=9*n := by
  have _ports_preserved := And.intro hy hyr
  have hE9 : E≤9 := by rcases hE with h | h <;> omega
  rcases bit_cases r hr with hr0 | hr1
  · have hu0 : u=0 := by
      rw [hr0] at hy
      simp only [SevenColumn.carry,Nat.mul_zero,Nat.add_zero] at hy
      omega
    have hl : SevenColumn.lowDigit D 0=0 := by
      rw [hr0,hu0] at he
      simp only [SevenColumn.lowDigit,Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] at he
      change D%10=0
      omega
    have hy0 : SevenColumn.carry D v=0 := hyr.trans hu0
    have hD0 := ((kOneMainReturn% low_zero_zero_reverse_zero) D v hD hv hy0 hl).1
    exact Or.inl ⟨hr0,hD0⟩
  · have hm : SevenColumn.lowDigit (9+9*r) u=8+u := by
      rw [hr1]
      change (18+u)%10=8+u
      omega
    rw [hm,hr1] at he
    rcases bit_cases u hu with hu0 | hu1
    · have hl : SevenColumn.lowDigit D 1=1 := by
        rw [hu0] at he
        rcases hE with h | h <;> omega
      have hy0 : SevenColumn.carry D v=0 := hyr.trans hu0
      have hD0 := ((kOneMainReturn% low_one_one_reverse_zero) D v hD hv hy0 hl).1
      refine Or.inr ⟨0,by decide,hr1,?_⟩
      simpa using hD0
    · have hl : SevenColumn.lowDigit D 1=0 := by
        rw [hu1] at he
        omega
      have hD9 : D=9 := by
        simp only [SevenColumn.lowDigit] at hl
        omega
      refine Or.inr ⟨1,by decide,hr1,?_⟩
      simpa using hD9

private theorem seven_ten_seven_thirteen_growing_source
    (E : Nat) (hE : E=4 ∨ E=9)
    (s : List Nat) (h : OverflowTail [10,7,13,E] s 16 1 1)
    (hs : s.headD 0=12) :
    ∃ p r D, p<2 ∧ r<2 ∧ p≤r ∧
      s=[12,4+9*p,9+9*r,D] ∧
      ((r=0 ∧ D=0) ∨ ∃ n, n<2 ∧ r=1 ∧ D=9*n) := by
  obtain ⟨A,_u,s1,hs0,_hA,_hu,_hy0,_he0,tail0⟩ := overflow_uncons h
  have hA12 : A=12 :=
    (congrArg (fun xs : List Nat => xs.headD 0) hs0).symm.trans hs
  have hlA : SevenColumn.carry A 1=1 := by
    rw [hA12]
    all_goals decide +kernel
  rw [hlA,hA12] at tail0
  obtain ⟨B,p,s2,hs1,hB,hp,_hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,r,s3,hs2,hC,hr,hy2,he2,tail2⟩ := overflow_uncons tail1
  have hyA : SevenColumn.carry 12 p=1 := by
    change (12+p)/10=1
    omega
  obtain ⟨hBform,hlB⟩ := growing_source_balance 3 4 1 B p r
    (by decide) (by decide) (by decide) hB hp hr hyA he1 hy2
  rw [hlB,hBform] at he2
  rw [hlB] at tail2
  obtain ⟨D,w,s4,hs3,hD,hw,hy3,he3,tail3⟩ := overflow_uncons tail2
  obtain ⟨v,hv,hy4⟩ := tail3.outer_carry
  have hCform := thirteen_after_four_source C p r w hC hp hr hw hy3 he2
  rw [hCform.2.2,hCform.2.1] at he3
  rw [hCform.2.1] at hy3
  have hsmall := small_after_nine_or_eighteen_source
    D E r w v hD hE hr hw hv hy3 hy4 he3
  have hs4 : s4=[] := by cases tail3 <;> rfl
  refine ⟨p,r,D,hp,hr,hCform.1,?_,hsmall⟩
  rw [hs0,hs1,hs2,hs3,hs4,hA12,hBform,hCform.2.1]

private theorem actual_two_one_ten_ten_twelve_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[2,1,10,10,12]) : False := by
  obtain ⟨e,K,he,hKL,hno⟩ :=
    (kOneMainAccepted% actual_nongrowing_five_relation)
      t L 2 1 10 10 12 d hL hd hp (by
        intro q K ha hK hip
        exact short_forward_nongrowing 2 [1,10,10,12] (by decide) (by decide)
          (by
            intro s hs
            have hb := two_one_ten_growing_bounds 10 12 s hs
            have hh := hb.2 rfl
            omega) q K ha hK hip)
  have hs := two_one_ten_ten_twelve_nongrowing_source _ hno
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hs
  change wordPrefix (columnSum e K) 4=[1,0,15,4] at hp4
  exact actual_one_zero_fifteen_four_impossible (t-1) K e (by omega) he hp4

private theorem actual_two_one_ten_eleven_bit_impossible
    (t L u : Nat) (d : Nat → Nat) (hL : 6≤L) (hu : u<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[2,1,10,11,14+u]) : False := by
  obtain ⟨e,K,he,hKL,hno⟩ :=
    (kOneMainAccepted% actual_nongrowing_five_relation)
      t L 2 1 10 11 (14+u) d hL hd hp (by
        intro q K ha hK hip
        exact short_forward_nongrowing 2 [1,10,11,14+u] (by decide) (by decide)
          (by
            intro s hs
            have hb := (two_one_ten_growing_bounds 11 (14+u) s hs).1
            omega) q K ha hK hip)
  have hs := two_one_ten_eleven_bit_nongrowing_source u hu _ hno
  exact actual_one_zero_fifteen_five_seven_impossible (t-1) K e (by omega) he hs

private theorem actual_four_three_one_two_five_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[4,3,1,2,5]) : False := by
  obtain ⟨e,K,he,hKL,hno⟩ :=
    (kOneMainAccepted% actual_nongrowing_five_relation)
      t L 4 3 1 2 5 d hL hd hp (by
        intro q K ha hK hip
        exact short_forward_nongrowing 4 [3,1,2,5] (by decide) (by decide)
          (four_three_one_growing_false 2 5) q K ha hK hip)
  have hs := four_three_one_two_five_nongrowing_source _ hno
  exact actual_two_one_ten_ten_twelve_impossible (t-1) K e (by omega) he hs

private theorem actual_four_three_one_four_bit_impossible
    (t L u : Nat) (d : Nat → Nat) (hL : 6≤L) (hu : u<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[4,3,1,4,10+2*u]) : False := by
  obtain ⟨e,K,he,hKL,hno⟩ :=
    (kOneMainAccepted% actual_nongrowing_five_relation)
      t L 4 3 1 4 (10+2*u) d hL hd hp (by
        intro q K ha hK hip
        exact short_forward_nongrowing 4 [3,1,4,10+2*u] (by decide) (by decide)
          (four_three_one_growing_false 4 (10+2*u)) q K ha hK hip)
  have hs := four_three_one_four_bit_nongrowing_source u hu _ hno
  exact actual_two_one_ten_eleven_bit_impossible (t-1) K u e (by omega) hu he hs

private theorem actual_eight_six_two_four_ten_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[8,6,2,4,10]) : False := by
  obtain ⟨e,K,he,hKL,hno⟩ :=
    (kOneMainAccepted% actual_nongrowing_five_relation)
      t L 8 6 2 4 10 d hL hd hp (by
        intro q K ha hK hip
        exact (kOneMainAccepted% forward_small_second_nongrowing)
          8 6 [2,4,10] (by decide) (by decide) (by decide) q K ha hK hip)
  have hs := eight_six_two_four_ten_nongrowing_source _ hno
  exact actual_four_three_one_two_five_impossible (t-1) K e (by omega) he hs

private theorem actual_eight_six_two_nine_bit_impossible
    (t L u : Nat) (d : Nat → Nat) (hL : 6≤L) (hu : u<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[8,6,2,9,4*u]) : False := by
  obtain ⟨e,K,he,hKL,hno⟩ :=
    (kOneMainAccepted% actual_nongrowing_five_relation)
      t L 8 6 2 9 (4*u) d hL hd hp (by
        intro q K ha hK hip
        exact (kOneMainAccepted% forward_small_second_nongrowing)
          8 6 [2,9,4*u] (by decide) (by decide) (by decide) q K ha hK hip)
  have hs := eight_six_two_nine_bit_nongrowing_source u hu _ hno
  exact actual_four_three_one_four_bit_impossible (t-1) K u e (by omega) hu he hs

private theorem actual_sixteen_twelve_four_nine_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[16,12,4,9,0]) : False := by
  obtain ⟨e,K,he,hKL,hno⟩ :=
    (kOneMainAccepted% actual_nongrowing_five_relation)
      t L 16 12 4 9 0 d hL hd hp (by
        intro q K ha _hK hip
        have hh : nextColumns q K 0=16 :=
          congrArg (fun xs : List Nat => xs.headD 0) hip
        exact forward_head_gt_ten_nongrowing q K ha (by omega))
  have hs := sixteen_twelve_four_nine_zero_nongrowing_source _ hno
  exact actual_eight_six_two_four_ten_impossible (t-1) K e (by omega) he hs

private theorem actual_sixteen_twelve_four_eighteen_bit_impossible
    (t L u : Nat) (d : Nat → Nat) (hL : 6≤L) (hu : u<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[16,12,4,18,9*u]) : False := by
  obtain ⟨e,K,he,hKL,hno⟩ :=
    (kOneMainAccepted% actual_nongrowing_five_relation)
      t L 16 12 4 18 (9*u) d hL hd hp (by
        intro q K ha _hK hip
        have hh : nextColumns q K 0=16 :=
          congrArg (fun xs : List Nat => xs.headD 0) hip
        exact forward_head_gt_ten_nongrowing q K ha (by omega))
  have hs := sixteen_twelve_four_eighteen_bit_nongrowing_source u hu _ hno
  exact actual_eight_six_two_nine_bit_impossible (t-1) K u e (by omega) hu he hs

private theorem actual_sixteen_twelve_thirteen_eighteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[16,12,13,18]) : False := by
  obtain ⟨e,K,_he,_hKL,hno⟩ :=
    (kOneMainAccepted% actual_nongrowing_four_relation)
      t L 16 12 13 18 d hL hd hp (by
        intro q K ha _hK hip
        have hh : nextColumns q K 0=16 :=
          congrArg (fun xs : List Nat => xs.headD 0) hip
        exact forward_head_gt_ten_nongrowing q K ha (by omega))
  exact sixteen_twelve_thirteen_eighteen_nongrowing_false
    (wordPrefix (columnSum e K) 4) hno

theorem actual_fifteen_zero_sixteen_six_nine_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[15,0,16,6,9]) : False := by
  have ha : Admissible L (columnSum d L) := canonical_admissible _ _ _ hd
  have h1 : columnSum d L 1=0 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h4 : columnSum d L 4=9 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hL7 : 7≤L := by
    by_cases hh : 7≤L
    · exact hh
    · have hidx : L-1-1=4 := by omega
      have href := ha.2.2.2.1 1 (by omega)
      rw [hidx,h1,h4] at href
      omega
  have hp2 : wordPrefix (columnSum d L) 2=[15,0] :=
    congrArg (fun xs : List Nat => xs.take 2) hp
  have old := actual_fifteen_zero_two_predecessor_history t L d hL hd hp2
  obtain ⟨u,K,e,J,hu,he,hKL,hJK,_hJ,_hnextu,_hnexte,hmapu,hmape,
    hng,hgrow,_hup,hep,_hageu,_hagee⟩ := old.2.2.2
  let q := columnSum u K
  let v := columnSum e J
  have hq : Admissible K q := canonical_admissible _ _ _ hu
  have hv : Admissible J v := canonical_admissible _ _ _ he
  have hJ6 : 6≤J := by omega
  change DecimalDigits.carry q K=0 at hng
  change DecimalDigits.carry v J=1 at hgrow
  have hip := ((kOneMainAccepted% image_five) q K L d (by omega) hmapu).trans hp
  have hno := nongrowing_prefix q K 5 [15,0,16,6,9] hq (by omega) hng hip
  obtain ⟨E,hE,hsource⟩ := fifteen_zero_sixteen_six_nine_nongrowing_source _ hno
  have hnext := ((kOneMainAccepted% image_five) v J K u (by omega) hmape).trans hsource
  have hf := (kOneMainAccepted% growing_five_frame)
    7 10 7 13 E (by decide) (by decide) v J hv (by omega) hgrow hnext
  have hv1 : v 1=12 := congrArg (fun xs : List Nat => xs.getD 1 0) hep
  have hsecond : (segment v 1 4).headD 0=12 := hv1
  obtain ⟨p,r,D,hpbit,hrbit,hpr,hs,hlast⟩ :=
    seven_ten_seven_thirteen_growing_source E hE _ hf.2 hsecond
  have hq1 : v 1=12 := congrArg (fun xs : List Nat => xs.getD 0 0) hs
  have hq2 : v 2=4+9*p := congrArg (fun xs : List Nat => xs.getD 1 0) hs
  have hq3 : v 3=9+9*r := congrArg (fun xs : List Nat => xs.getD 2 0) hs
  have hq4 : v 4=D := congrArg (fun xs : List Nat => xs.getD 3 0) hs
  have hpv : wordPrefix v 5=[16,12,4+9*p,9+9*r,D] := by
    rw [(kOneMainAccepted% prefix_five),hf.1,hq1,hq2,hq3,hq4]
  have hp0 : p=0 := by
    by_cases hh : p=0
    · exact hh
    · have hp1 : p=1 := by omega
      have hr1 : r=1 := by omega
      have hpv4 := congrArg (fun xs : List Nat => xs.take 4) hpv
      change wordPrefix v 4=[16,12,4+9*p,9+9*r] at hpv4
      have hbad : wordPrefix v 4=[16,12,13,18] := by
        simpa only [hp1,hr1,Nat.reduceMul,Nat.reduceAdd] using hpv4
      exact False.elim (actual_sixteen_twelve_thirteen_eighteen_impossible
        ((t-1)-1) J e (by omega) he hbad)
  rcases hlast with hzero | ⟨n,hn,hr1,hDn⟩
  · have hbad : wordPrefix v 5=[16,12,4,9,0] := by
      simpa only [hp0,hzero.1,hzero.2,Nat.mul_zero,Nat.add_zero] using hpv
    exact actual_sixteen_twelve_four_nine_zero_impossible
      ((t-1)-1) J e hJ6 he hbad
  · have hbad : wordPrefix v 5=[16,12,4,18,9*n] := by
      simpa only [hp0,hr1,hDn,Nat.reduceMul,Nat.reduceAdd] using hpv
    exact actual_sixteen_twelve_four_eighteen_bit_impossible
      ((t-1)-1) J n e hJ6 hn he hbad

theorem upper_fifth_actual_incoming_impossible
    (t L b n : Nat) (d : Nat → Nat)
    (old : UpperFifthActualIncomingHistory t L b n d) : False := by
  have current := refine_upper_fifth_actual_third_one t L b n d old
  obtain ⟨_u,_K,w,J,k,_hu,hw,_hKL,_hJK,hJ,_hnextu,_hnextw,
    _hmapu,_hmapw,_hng,_hgrow,_hk,_hup,hwp,_hageu,_hagew,hk1,_hnew⟩ :=
    current.2.2.2.2.2.2
  have hp5 := congrArg (fun xs : List Nat => xs.take 5) hwp
  change wordPrefix (columnSum w J) 5=[15,0,7+9*k,6,9] at hp5
  have hbad : wordPrefix (columnSum w J) 5=[15,0,16,6,9] := by
    simpa only [hk1,Nat.reduceMul,Nat.reduceAdd] using hp5
  exact actual_fifteen_zero_sixteen_six_nine_impossible
    ((t-1)-1) J w hJ hw hbad

theorem actual_twelve_twelve_upper_fifth_impossible
    (t L b n : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hb : b<2) (hn : n<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[12,12,15,7,13,6+2*b+9*n]) :
    False := by
  exact upper_fifth_actual_incoming_impossible t L b n d
    (actual_lower_bit_upper_fifth_incoming t L b n d hL hb hn hd hp)

#print axioms Actual196FifteenZeroSixteenSixNineObstruction.actual_fifteen_zero_sixteen_six_nine_impossible
#print axioms Actual196FifteenZeroSixteenSixNineObstruction.upper_fifth_actual_incoming_impossible
#print axioms Actual196FifteenZeroSixteenSixNineObstruction.actual_twelve_twelve_upper_fifth_impossible

end Actual196FifteenZeroSixteenSixNineObstruction
