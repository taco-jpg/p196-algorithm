import P196.Foundations.LychrelDigitSums

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace P196.Direct196Nongrowth.NongrowingFourTenSmallFuture

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Direct196Nongrowth

private theorem ng_emission (q : Nat → Nat) (L i : Nat)
    (hng : carry q L = 0) :
    nextColumns q L i = output q i + backOutput q L i := by
  simp only [nextColumns, hng, if_true, columnSum, reflected, backOutput]

private theorem ng_relation (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hng : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i+1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i+1) := by
  have ef := column_equation q i
  have eb := back_column_equation q L i ha.2.2.2.1 hi
  have ee := ng_emission q L i hng
  omega

private theorem low_bit (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i ≤ L) : carry q i ≤ 1 :=
  carry_bounded q L hq.2.2.1 i hi

private theorem low_bounds (q : Nat → Nat) (i : Nat) :
    10 * carry q (i+1) ≤ q i + carry q i ∧
    q i + carry q i ≤ 10 * carry q (i+1) + 9 := by
  have he := column_equation q i
  have ho := output_bounded q i
  omega

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L hq.2.2.1 (L-i) (Nat.sub_le _ _)

private theorem back_bounds (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    10 * backCarry q L i ≤ q i + backCarry q L (i+1) ∧
    q i + backCarry q L (i+1) ≤ 10 * backCarry q L i + 9 := by
  have he := back_column_equation q L i ha.2.2.2.1 hi
  have ho := output_bounded q (L-1-i)
  change backOutput q L i ≤ 9 at ho
  omega

private theorem growth_identity (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hg : carry q N = 1)
    (hi0 : 0 < i) (hi : i < N) :
    nextColumns q N i + 10 * carry q (N-(i-1)) =
      output q i + q (i-1) + carry q (N-i) := by
  have he := next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg
  have hc := column_equation q i
  have hind : N-i+1 = N-(i-1) := by omega
  rw [hind] at he
  omega

theorem physical_four_ten_small_future
    (d u r q s : Nat → Nat) (N i : Nat)
    (hd : Admissible N d) (hu : Admissible N u)
    (hr : Admissible N r) (hq : Admissible N q)
    (hi0 : 0<i) (hi : i<N)
    (hDNG : carry d N=0) (hUNG : carry u N=0)
    (hRNG : carry r N=0) (hQGrow : carry q N=1)
    (hDU : nextColumns d N i=u i)
    (hUR : nextColumns u N i=r i)
    (hRQ : nextColumns r N i=q i)
    (hQS : nextColumns q N i=s i)
    (hD : d i=4)
    (hLow : carry d i=0 ∧ carry u i=1 ∧ carry r i=1 ∧ carry q i=1)
    (hBack : backCarry d N i=0 ∧ backCarry u N i=0 ∧ backCarry r N i=1)
    (hPrevious : q (i-1)=10) (hPreviousBack : backCarry q N (i-1)=1)
    (hSmall : s i≤4) :
    u i=9 ∧ r i=9 ∧ q i=0 ∧ s i=1 ∧
    carry d (i+1)=0 ∧ carry u (i+1)=1 ∧
    carry r (i+1)=1 ∧ carry q (i+1)=0 ∧
    backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧
    backCarry r N (i+1)=1 ∧ backCarry q N i=0 := by
  obtain ⟨hDL,hUL,hRL,hQL⟩ := hLow
  obtain ⟨hDB,hUB,hRB⟩ := hBack
  have hBackBit_d_current : backCarry d N i≤1 := back_bit d N i hd
  have hLowBit_d_current : carry d i≤1 := low_bit d N i hd (by omega)
  have hBackBit_d_next : backCarry d N (i+1)≤1 := back_bit d N (i+1) hd
  have hLowBit_d_next : carry d (i+1)≤1 := low_bit d N (i+1) hd (by omega)
  have hCoeff_d : d i≤18 := hd.2.2.1 i hi
  have hOutput_d : output d i≤9 := output_bounded d i
  have hLow_d :
      10*carry d (i+1)≤d i+carry d i ∧
      d i+carry d i≤10*carry d (i+1)+9 := low_bounds d i
  have hBack_d :
      10*backCarry d N i≤d i+backCarry d N (i+1) ∧
      d i+backCarry d N (i+1)≤10*backCarry d N i+9 :=
    back_bounds d N i hd hi
  have hColumn_d :
      output d i+10*carry d (i+1)=d i+carry d i := column_equation d i
  have hBackBit_u_current : backCarry u N i≤1 := back_bit u N i hu
  have hLowBit_u_current : carry u i≤1 := low_bit u N i hu (by omega)
  have hBackBit_u_next : backCarry u N (i+1)≤1 := back_bit u N (i+1) hu
  have hLowBit_u_next : carry u (i+1)≤1 := low_bit u N (i+1) hu (by omega)
  have hCoeff_u : u i≤18 := hu.2.2.1 i hi
  have hOutput_u : output u i≤9 := output_bounded u i
  have hLow_u :
      10*carry u (i+1)≤u i+carry u i ∧
      u i+carry u i≤10*carry u (i+1)+9 := low_bounds u i
  have hBack_u :
      10*backCarry u N i≤u i+backCarry u N (i+1) ∧
      u i+backCarry u N (i+1)≤10*backCarry u N i+9 :=
    back_bounds u N i hu hi
  have hColumn_u :
      output u i+10*carry u (i+1)=u i+carry u i := column_equation u i
  have hBackBit_r_current : backCarry r N i≤1 := back_bit r N i hr
  have hLowBit_r_current : carry r i≤1 := low_bit r N i hr (by omega)
  have hBackBit_r_next : backCarry r N (i+1)≤1 := back_bit r N (i+1) hr
  have hLowBit_r_next : carry r (i+1)≤1 := low_bit r N (i+1) hr (by omega)
  have hCoeff_r : r i≤18 := hr.2.2.1 i hi
  have hOutput_r : output r i≤9 := output_bounded r i
  have hLow_r :
      10*carry r (i+1)≤r i+carry r i ∧
      r i+carry r i≤10*carry r (i+1)+9 := low_bounds r i
  have hBack_r :
      10*backCarry r N i≤r i+backCarry r N (i+1) ∧
      r i+backCarry r N (i+1)≤10*backCarry r N i+9 :=
    back_bounds r N i hr hi
  have hColumn_r :
      output r i+10*carry r (i+1)=r i+carry r i := column_equation r i
  have hBackBit_q_current : backCarry q N i≤1 := back_bit q N i hq
  have hLowBit_q_current : carry q i≤1 := low_bit q N i hq (by omega)
  have hBackBit_q_next : backCarry q N (i+1)≤1 := back_bit q N (i+1) hq
  have hLowBit_q_next : carry q (i+1)≤1 := low_bit q N (i+1) hq (by omega)
  have hCoeff_q : q i≤18 := hq.2.2.1 i hi
  have hOutput_q : output q i≤9 := output_bounded q i
  have hLow_q :
      10*carry q (i+1)≤q i+carry q i ∧
      q i+carry q i≤10*carry q (i+1)+9 := low_bounds q i
  have hBack_q :
      10*backCarry q N i≤q i+backCarry q N (i+1) ∧
      q i+backCarry q N (i+1)≤10*backCarry q N i+9 :=
    back_bounds q N i hq hi
  have hColumn_q :
      output q i+10*carry q (i+1)=q i+carry q i := column_equation q i
  have hStep_d := ng_relation d N i hd hi hDNG
  rw [hDU] at hStep_d
  have hStep_u := ng_relation u N i hu hi hUNG
  rw [hUR] at hStep_u
  have hStep_r := ng_relation r N i hr hi hRNG
  rw [hRQ] at hStep_r
  have hStep_q := growth_identity q N i hq hQGrow hi0 hi
  change nextColumns q N i+10*backCarry q N (i-1)=
    output q i+q (i-1)+backCarry q N i at hStep_q
  rw [hQS,hPrevious,hPreviousBack] at hStep_q
  have hDLNext : carry d (i+1)=0 := by omega
  have hUForm : u i=8+backCarry d N (i+1) := by omega
  have hULower : 8≤u i := by omega
  have hUUpper : u i≤9 := by omega
  have hUNine : u i=9 := by
    by_cases hEight : u i=8
    · have hULNext : carry u (i+1)=0 := by omega
      have hRForm : r i=17+backCarry u N (i+1) := by omega
      have hRLower : 17≤r i := by omega
      have hRLNext : carry r (i+1)=1 := by omega
      have hQLower : 15≤q i := by omega
      have hQLNext : carry q (i+1)=1 := by omega
      have hQOutputLower : 6≤output q i := by omega
      have hQB : backCarry q N i=1 := by omega
      omega
    · omega
  have hDBNext : backCarry d N (i+1)=1 := by omega
  have hUBNext : backCarry u N (i+1)=0 := by omega
  have hULNext : carry u (i+1)=1 := by omega
  have hRNine : r i=9 := by omega
  have hRBNext : backCarry r N (i+1)=1 := by omega
  have hRLNext : carry r (i+1)=1 := by omega
  have hQZero : q i=0 := by omega
  have hQB : backCarry q N i=0 := by omega
  have hQLNext : carry q (i+1)=0 := by omega
  have hQOutput : output q i=1 := by omega
  have hSOne : s i=1 := by omega
  exact ⟨hUNine,hRNine,hQZero,hSOne,hDLNext,hULNext,hRLNext,hQLNext,
    hDBNext,hUBNext,hRBNext,hQB⟩

theorem nongrowing_two_zero_backs_small
    (s v : Nat → Nat) (N i : Nat)
    (hs : Admissible N s) (hv : Admissible N v)
    (hi : i<N) (hNG : carry s N=0)
    (hSV : nextColumns s N i=v i)
    (hLow : carry s i=0)
    (hSBack : backCarry s N i=0) (hVBack : backCarry v N i=0) :
    s i≤4 ∧ carry s (i+1)=0 ∧ v i≤9 ∧
    v i=2*s i+backCarry s N (i+1) := by
  have hSB : backCarry s N (i+1)≤1 := back_bit s N (i+1) hs
  have hVB : backCarry v N (i+1)≤1 := back_bit v N (i+1) hv
  have hLowBounds :
      10*carry s (i+1)≤s i+carry s i ∧
      s i+carry s i≤10*carry s (i+1)+9 := low_bounds s i
  have hBackS :
      10*backCarry s N i≤s i+backCarry s N (i+1) ∧
      s i+backCarry s N (i+1)≤10*backCarry s N i+9 :=
    back_bounds s N i hs hi
  have hBackV :
      10*backCarry v N i≤v i+backCarry v N (i+1) ∧
      v i+backCarry v N (i+1)≤10*backCarry v N i+9 :=
    back_bounds v N i hv hi
  have hStep := ng_relation s N i hs hi hNG
  rw [hSV] at hStep
  have hSUpper : s i≤9 := by omega
  have hVUpper : v i≤9 := by omega
  have hNextLow : carry s (i+1)=0 := by omega
  have hValue : v i=2*s i+backCarry s N (i+1) := by omega
  have hSmall : s i≤4 := by omega
  exact ⟨hSmall,hNextLow,hVUpper,hValue⟩

end P196.Direct196Nongrowth.NongrowingFourTenSmallFuture
