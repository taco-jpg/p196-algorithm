import P196.Foundations.LychrelDigitSums
import P196.Direct196Nongrowth.GrowingMatchedOffset

/-! SOURCE_ONLY_UNCOMPILED.
The SAME one-step output prefix [1,7,10,14] forces its fifth coefficient
to be at most9 and fixes the retained source/low/reflected ports.
Reuse the admitted full14 offset theorem at6 then4. No source occurrence,
additional guard, new width premise, or native acceptance is asserted.
-/
namespace P196.Direct196Nongrowth.IncomingOneSevenTenFourteenFifthUpper
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem scalar_window (digit c value : Nat)
    (hd : digit ≤ 9) (he : digit + 10*c = value) :
    10*c ≤ value ∧ value ≤ 9+10*c := by
  omega

private theorem low_window (q : Nat → Nat) (i : Nat) :
    10*carry q (i+1) ≤ q i+carry q i ∧
      q i+carry q i ≤ 9+10*carry q (i+1) := by
  exact scalar_window (output q i) (carry q (i+1))
    (q i+carry q i) (output_bounded q i) (column_equation q i)

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

private theorem scalar_outer_one (a c : Nat)
    (ha : 0<a) (hc : c≤1) (he : 1+10*c=a+1) :
    a=10 ∧ c=1 := by
  omega

private theorem scalar_fourteen_ports (a c b n : Nat)
    (ha : a≤18) (hn : n≤1)
    (hHigh : a+b≤9+10*c)
    (he : 14+10*(c+b)=a+(4+9*b)+b+n) :
    a=9 ∧ c=0 ∧ b=0 ∧ n=1 := by
  have hSum : a+n=10+10*c := by omega
  have hC : c=0 := by omega
  have hA : a=9 := by omega
  have hB : b=0 := by omega
  have hN : n=1 := by omega
  exact ⟨hA,hC,hB,hN⟩

private theorem scalar_reflected_nine_one (digit n : Nat)
    (hn : n≤1) (he : digit+10=9+n) : n=1 := by
  omega

private theorem scalar_fifth_upper (u a c : Nat)
    (hHigh : a≤9+10*c)
    (he : u+10*(c+1)=a+9+1) : u≤9 := by
  omega

/-- A literal incoming [1,7,10,14] prefix retains exact source ports and
bounds the fifth coefficient on the same a,N. N=5 remains in the domain. -/
theorem incoming_one_seven_ten_fourteen_fifth_upper
    (a : Nat → Nat) (N : Nat) (ha : Admissible N a) (hN : 5≤N)
    (h0 : nextColumns a N 0=1)
    (h1 : nextColumns a N 1=7)
    (h2 : nextColumns a N 2=10)
    (h3 : nextColumns a N 3=14) :
    a 2=4 ∧ a 3=9 ∧
    carry a 3=0 ∧ carry a 4=0 ∧
    backCarry a N 2=0 ∧ backCarry a N 3=1 ∧ backCarry a N 4=1 ∧
    nextColumns a N 4≤9 := by
  have hFinal := carry_bounded a N ha.2.2.1 N (Nat.le_refl N)
  have hGrow : carry a N=1 := by
    by_cases hZero : carry a N=0
    · have hBack0 : backCarry a N 0=0 := by
        simpa only [backCarry, Nat.sub_zero] using hZero
      have hBackEq := back_column_equation a N 0 ha.2.2.2.1 ha.1
      have hBackBound : backOutput a N 0≤9 :=
        output_bounded a (N-1-0)
      rw [hBack0] at hBackEq
      have hA0Bound : a 0≤9 := by omega
      have hLowEq := column_equation a 0
      change output a 0+10*carry a 1=a 0 at hLowEq
      have hCarry1 : carry a 1=0 := by omega
      have hCarry0 : carry a 0=0 := rfl
      have hNoGrow := next_column_no_overflow a N 0 ha.1 ha.2.2.2.1 hZero
      simp only [Nat.zero_add, Nat.sub_zero, hCarry0, hCarry1, hZero,
        h0, Nat.mul_zero, Nat.add_zero] at hNoGrow
      have hPos : 0<a 0 := ha.2.1
      omega
    · omega
  have hOuter := next_column_overflow_outer a N ha.1 hGrow
  rw [h0] at hOuter
  have hLowOneBound := carry_bounded a N ha.2.2.1 1 (by omega)
  obtain ⟨hA0,hLow1⟩ := scalar_outer_one (a 0) (carry a 1)
    ha.2.1 hLowOneBound hOuter
  have hBack0 : backCarry a N 0=1 := by
    simpa only [backCarry, Nat.sub_zero] using hGrow
  have hSix :=
    P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset
      a N 1 1 6 1 ha ⟨by decide,by omega⟩ hGrow
      (by simpa only [Nat.sub_self] using hA0) hLow1
      (by simpa only [Nat.sub_self] using hBack0) h1 ⟨by decide,by decide⟩
  have hFour :=
    P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset
      a N 2 6 4 (backCarry a N 1) ha ⟨by decide,by omega⟩ hGrow
      hSix.1 hSix.2 rfl h2 ⟨by decide,by decide⟩
  have hThree := growing_balance a N 3 ha (by decide) (by omega) hGrow
  change nextColumns a N 3+10*(carry a 4+backCarry a N 2)=
    a 3+a 2+carry a 3+backCarry a N 3 at hThree
  rw [h3,hFour.1,hFour.2] at hThree
  have hHighThree := (low_window a 3).2
  rw [hFour.2] at hHighThree
  obtain ⟨hAThree,hLowFour,hBackTwo,hBackThree⟩ :=
    scalar_fourteen_ports (a 3) (carry a 4)
      (backCarry a N 2) (backCarry a N 3)
      (ha.2.2.1 3 (by omega))
      (backCarry_bounded a N 3 ha.2.2.1) hHighThree hThree
  have hATwo : a 2=4 := by
    simpa only [hBackTwo,Nat.mul_zero,Nat.add_zero] using hFour.1
  have hLowThree : carry a 3=0 := hFour.2.trans hBackTwo
  have hBackEq := back_column_equation a N 3 ha.2.2.2.1 (by omega)
  change backOutput a N 3+10*backCarry a N 3=
    a 3+backCarry a N 4 at hBackEq
  rw [hAThree,hBackThree] at hBackEq
  have hBackFour : backCarry a N 4=1 :=
    scalar_reflected_nine_one (backOutput a N 3) (backCarry a N 4)
      (backCarry_bounded a N 4 ha.2.2.1)
      (by simpa only [Nat.mul_one] using hBackEq)
  have hFourColumn := growing_balance a N 4 ha (by decide) (by omega) hGrow
  change nextColumns a N 4+10*(carry a 5+backCarry a N 3)=
    a 4+a 3+carry a 4+backCarry a N 4 at hFourColumn
  rw [hAThree,hLowFour,hBackThree,hBackFour] at hFourColumn
  have hHighFour := (low_window a 4).2
  rw [hLowFour,Nat.add_zero] at hHighFour
  have hFifth := scalar_fifth_upper (nextColumns a N 4) (a 4) (carry a 5)
    hHighFour (by simpa only [Nat.add_zero] using hFourColumn)
  exact ⟨hATwo,hAThree,hLowThree,hLowFour,hBackTwo,hBackThree,hBackFour,hFifth⟩

#print axioms incoming_one_seven_ten_fourteen_fifth_upper
end P196.Direct196Nongrowth.IncomingOneSevenTenFourteenFifthUpper
