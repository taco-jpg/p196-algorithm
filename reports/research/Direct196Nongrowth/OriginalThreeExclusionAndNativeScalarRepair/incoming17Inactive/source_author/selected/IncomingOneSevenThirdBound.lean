import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. An incoming (1,7) pair has third coefficient at most16.
The predecessor's third-column room is derived; all reflected indices remain explicit.
Five private physical/profile helpers are literal copies of IncomingOneSevenSixteen. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open Lychrel196 DecimalDigits FoldedDecimal
namespace P196.Direct196Nongrowth.IncomingOneSevenThirdBound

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

private theorem third_after_six (o n z b : Nat)
    (hb : b≤1) (hz : z≤10*n+9)
    (he : o+10*n=z+6+b) : o≤16 := by
  omega

private theorem third_after_fifteen (o n z b : Nat)
    (hb : b≤1) (hz : z≤10*n+9)
    (he : o+10*(n+1)=z+15+b) : o≤15 := by
  omega

theorem incoming_one_seven_third_bound
    (p : Nat → Nat) (N : Nat) (hp : Admissible N p) (hN : 2≤N)
    (hPrefix : nextColumns p N 0=1 ∧ nextColumns p N 1=7) :
    nextColumns p N 2≤16 := by
  rcases hPrefix with ⟨h0,h1⟩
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
  have hN3 : 3≤N := by
    by_cases hTwo : N=2
    · have hSym := hp.2.2.2.1 0 hp.1
      have hIndex : N-1-0=1 := by omega
      rw [hIndex] at hSym
      rcases hSecond with hSix | hFifteen <;> omega
    · omega
  have hOrd2 : p 2+carry p 2≤10*carry p 3+9 :=
    (ordinary_window p 2).2
  have hIndex2 : N-2+1=N-1 := by omega
  have hEq2 : nextColumns p N 2+10*(carry p 3+carry p (N-1))=
      (p 2+carry p 2)+p 1+carry p (N-2) := by
    simpa only [hIndex2,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      next_column_overflow_interior p N 2 (by omega) (by omega)
        hp.2.2.2.1 hGrow
  rcases hSecond with hSix | hFifteen
  · exact third_after_six (nextColumns p N 2) (carry p 3)
      (p 2+carry p 2) (carry p (N-2)) hRef2Bit hOrd2
      (by simpa only [hSix.1,hSix.2.2,Nat.add_zero] using hEq2)
  · have hBound : nextColumns p N 2≤15 :=
      third_after_fifteen (nextColumns p N 2) (carry p 3)
        (p 2+carry p 2) (carry p (N-2)) hRef2Bit hOrd2
        (by simpa only [hFifteen.1,hFifteen.2.2] using hEq2)
    exact Nat.le_trans hBound (by decide : (15 : Nat)≤16)

end P196.Direct196Nongrowth.IncomingOneSevenThirdBound
