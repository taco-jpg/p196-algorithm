import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Incoming (1,7,16) forces a digit-sized fourth
coefficient. All reflected carries use explicit finite-width indices. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open Lychrel196 DecimalDigits FoldedDecimal
namespace P196.Direct196Nongrowth.IncomingOneSevenSixteen

private theorem no_overflow_outer_ge_two (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hc : carry q L = 0) : 2 ≤ nextColumns q L 0 := by
  have ht := folded_carry_transition q L 0 ha.1 ha.2.2.2.1
  have he := folded_emission_no_overflow q L 0 ha.1 ha.2.2.2.1 hc
  have hb := carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hq := ha.2.1
  have hz : carry q 0 = 0 := rfl
  simp only [Nat.sub_zero, Nat.zero_add, hz] at ht he
  rw [hc] at ht
  omega

/-- With overflowing outer output 2, the delayed leading digit is at
most 2, so the following pair coefficient cannot exceed 11. -/

private theorem ordinary_window (p : Nat → Nat) (i : Nat) :
    10*carry p (i+1)≤p i+carry p i ∧
    p i+carry p i≤10*carry p (i+1)+9 := by
  have he := column_equation p i
  have hb := output_bounded p i
  omega

private theorem reflected_window (p : Nat → Nat) (N i : Nat)
    (hs : ∀ j, j<N → p j=p (N-1-j)) (hi : i<N) :
    10*carry p (N-i)≤p i+carry p (N-1-i) ∧
    p i+carry p (N-1-i)≤10*carry p (N-i)+9 := by
  have he := column_equation p (N-1-i)
  have hb := output_bounded p (N-1-i)
  have hIndex : N-1-i+1=N-i := by omega
  rw [hIndex, ← hs i hi] at he
  omega

private theorem outer_one_forces_ten (a c : Nat)
    (hPositive : 0<a) (hBound : a≤18) (hBit : c≤1)
    (hEq : 1+10*c=a+1) : a=10 ∧ c=1 := by
  omega

private theorem second_seven_profiles (a l b z : Nat)
    (hA : a≤18) (hL : l≤1) (hB : b≤1) (hZ : z≤1)
    (hOrd : 10*l≤a+1 ∧ a+1≤10*l+9)
    (hRef : 10*b≤a+z ∧ a+z≤10*b+9)
    (hEq : 7+10*(l+1)=a+10+1+b) :
    (a=6 ∧ l=0 ∧ b=0) ∨ (a=15 ∧ l=1 ∧ b=1) := by
  have hLCases : l=0 ∨ l=1 := by omega
  have hBCases : b=0 ∨ b=1 := by omega
  rcases hLCases with hl | hl <;>
    rcases hBCases with hb | hb <;> omega

private theorem sixteen_after_six (a l b : Nat)
    (hA : a≤18) (hB : b≤1) (hOrd : a≤10*l+9)
    (hEq : 16+10*l=a+6+b) :
    a=9 ∧ l=0 ∧ b=1 := by
  omega

private theorem sixteen_after_fifteen_false (a l b : Nat)
    (hA : a≤18) (hB : b≤1) (hOrd : a+1≤10*l+9)
    (hEq : 16+10*(l+1)=a+15+1+b) : False := by
  omega

private theorem nine_reflected_one_next (b : Nat)
    (hB : b≤1) (hLower : 10≤9+b) : b=1 := by
  omega

theorem incoming_one_seven_sixteen_fourth_bound
    (p : Nat → Nat) (N : Nat) (hp : Admissible N p) (hN : 4≤N)
    (hPrefix : nextColumns p N 0=1 ∧ nextColumns p N 1=7 ∧
      nextColumns p N 2=16) :
    nextColumns p N 3≤9 := by
  rcases hPrefix with ⟨h0,h1,h2⟩
  have hGrowBit : carry p N≤1 :=
    carry_bounded p N hp.2.2.1 N (Nat.le_refl N)
  have hGrow : carry p N=1 := by
    by_cases hZero : carry p N=0
    · have hOuter := no_overflow_outer_ge_two p N hp hZero
      omega
    · omega
  have hOuter := next_column_overflow_outer p N hp.1 hGrow
  have hP0Bound : p 0≤18 := hp.2.2.1 0 (by omega)
  have hLow1Bit : carry p 1≤1 :=
    carry_bounded p N hp.2.2.1 1 (by omega)
  obtain ⟨hP0,hLow1⟩ := outer_one_forces_ten (p 0) (carry p 1)
    hp.2.1 hP0Bound hLow1Bit (by simpa only [h0] using hOuter)
  have hLow2Bit : carry p 2≤1 :=
    carry_bounded p N hp.2.2.1 2 (by omega)
  have hRef1Bit : carry p (N-1)≤1 :=
    carry_bounded p N hp.2.2.1 (N-1) (Nat.sub_le _ _)
  have hRef2Bit : carry p (N-2)≤1 :=
    carry_bounded p N hp.2.2.1 (N-2) (Nat.sub_le _ _)
  have hRef3Bit : carry p (N-3)≤1 :=
    carry_bounded p N hp.2.2.1 (N-3) (Nat.sub_le _ _)
  have hP1Bound : p 1≤18 := hp.2.2.1 1 (by omega)
  have hOrd1 : 10*carry p 2≤p 1+1 ∧ p 1+1≤10*carry p 2+9 := by
    simpa only [hLow1] using ordinary_window p 1
  have hRef1 : 10*carry p (N-1)≤p 1+carry p (N-2) ∧
      p 1+carry p (N-2)≤10*carry p (N-1)+9 := by
    simpa only [Nat.sub_sub] using
      reflected_window p N 1 hp.2.2.2.1 (by omega)
  have hIndex1 : N-1+1=N := by omega
  have hEq1 : 7+10*(carry p 2+1)=p 1+10+1+carry p (N-1) := by
    simpa only [h1,hP0,hLow1,hIndex1,hGrow] using
      next_column_overflow_interior p N 1 (by omega) (by omega)
        hp.2.2.2.1 hGrow
  have hSecond := second_seven_profiles (p 1) (carry p 2)
    (carry p (N-1)) (carry p (N-2))
    hP1Bound hLow2Bit hRef1Bit hRef2Bit hOrd1 hRef1 hEq1
  have hP2Bound : p 2≤18 := hp.2.2.1 2 (by omega)
  have hOrd2 : 10*carry p 3≤p 2+carry p 2 ∧
      p 2+carry p 2≤10*carry p 3+9 := ordinary_window p 2
  have hRef2 : 10*carry p (N-2)≤p 2+carry p (N-3) ∧
      p 2+carry p (N-3)≤10*carry p (N-2)+9 := by
    simpa only [Nat.sub_sub] using
      reflected_window p N 2 hp.2.2.2.1 (by omega)
  have hIndex2 : N-2+1=N-1 := by omega
  have hEq2 : 16+10*(carry p 3+carry p (N-1))=
      p 2+p 1+carry p 2+carry p (N-2) := by
    simpa only [h2,hIndex2] using
      next_column_overflow_interior p N 2 (by omega) (by omega)
        hp.2.2.2.1 hGrow
  have hP2Ports : p 2=9 ∧ carry p 3=0 ∧ carry p (N-2)=1 := by
    rcases hSecond with hSix | hFifteen
    · exact sixteen_after_six (p 2) (carry p 3) (carry p (N-2))
        hP2Bound hRef2Bit
        (by simpa only [hSix.2.1,Nat.add_zero] using hOrd2.2)
        (by simpa only [hSix.1,hSix.2.1,hSix.2.2,Nat.add_zero] using hEq2)
    · exact False.elim (sixteen_after_fifteen_false
        (p 2) (carry p 3) (carry p (N-2)) hP2Bound hRef2Bit
        (by simpa only [hFifteen.2.1] using hOrd2.2)
        (by simpa only [hFifteen.1,hFifteen.2.1,hFifteen.2.2] using hEq2))
  have hRef3 : carry p (N-3)=1 :=
    nine_reflected_one_next (carry p (N-3)) hRef3Bit
      (by simpa only [hP2Ports.1,hP2Ports.2.2,Nat.mul_one] using hRef2.1)
  have hEmission := folded_emission_overflow p N 3 (by omega) hGrow
  have hDelay := folded_delay_update p N 2 (by omega) hp.2.2.2.1
  have hSub : N-1-2=N-3 := by omega
  rw [hSub,hP2Ports.1,hRef3] at hDelay
  change extended p N (N-3)=0 at hDelay
  calc
    nextColumns p N 3=(p 3+carry p 3)%10 := by
      simpa only [hDelay,Nat.add_zero] using hEmission
    _≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))

end P196.Direct196Nongrowth.IncomingOneSevenSixteen
