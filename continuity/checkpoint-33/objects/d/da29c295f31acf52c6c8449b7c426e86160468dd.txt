import Lean
import P196.Actual196C2BOneJZeroPositiveBoundaryScalar

/-!
Retained low seventh-column successor alternatives.
For C6=9 and C7=12 or13 the terminal guard forces S5=7,
and the same R has R5=3 and R6=0. This is a conditional
correlation; no impossibility of the R prefix is assumed.
The two elementary accepted carry helpers are reused.
-/
namespace Actual196C2BOneLowSeventhTerminalScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "lowSeventhScalarAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196C2BOneJZeroPositiveBoundaryScalar
    (`Actual196C2BOneJZeroPositiveBoundaryScalar ++ n.getId)))

theorem nine_low_seventh_terminal_fields
    (c7 b6 b7 d5 d6 r5 r6 s5 rc7 rc8 rb6 rb7 rb8 rd6 rd7 rr5 rr6 : Nat)
    (hc7 : c7=12 ∨ c7=13)
    (hrc7 : rc7≤1) (hrc8 : rc8≤1) (hrb8 : rb8≤1)
    (hrd7 : rd7≤1) (hrr6 : rr6≤1)
    (hCr6 : SevenColumn.carry 9 rc7=1)
    (hB6 : b6=SevenColumn.lowDigit 9 0+SevenColumn.lowDigit 9 rc7)
    (hB7 : b7=SevenColumn.lowDigit c7 0+SevenColumn.lowDigit c7 rc8)
    (hBr6 : SevenColumn.carry b6 rb7=rb6)
    (hBr7 : SevenColumn.carry b7 rb8=rb7)
    (hD5 : d5=SevenColumn.lowDigit 15 1+SevenColumn.lowDigit 15 rb6)
    (hD6 : d6=SevenColumn.lowDigit b6 1+SevenColumn.lowDigit b6 rb7)
    (hDr6 : SevenColumn.carry d6 rd7=rd6)
    (hR5 : r5=SevenColumn.lowDigit d5 0+SevenColumn.lowDigit d5 rd6)
    (hR6 : r6=SevenColumn.lowDigit d6 (SevenColumn.carry d5 0)+
      SevenColumn.lowDigit d6 rd7)
    (hRr5 : SevenColumn.carry r5 rr6=rr5)
    (hS5 : s5=SevenColumn.lowDigit r5 0+SevenColumn.lowDigit 4 rr5)
    (hterminal : s5=7 ∨ s5=8) :
    r5=3 ∧ r6=0 ∧ s5=7 ∧ rb6=0 ∧ rb7=0 ∧ rd6=1 ∧ rd7=1 ∧
      b6=9 ∧ b7≤7 ∧ d5=11 ∧ d6=9 := by
  have hrc1 : rc7=1 :=
    (lowSeventhScalarAccepted% carry_nine_one) rc7 hrc7 hCr6
  have hb6 : b6=9 := by
    simpa only [hrc1,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hB6
  have hb7 : b7≤7 := by
    rcases hc7 with h12 | h13
    · rw [h12] at hB7
      unfold SevenColumn.lowDigit at hB7
      omega
    · rw [h13] at hB7
      unfold SevenColumn.lowDigit at hB7
      omega
  have hrb7 : rb7=0 := by
    rw [(lowSeventhScalarAccepted% carry_small) b7 rb8 (by omega) hrb8] at hBr7
    exact hBr7.symm
  have hrb6 : rb6=0 := by
    simpa only [hb6,hrb7,SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv]
      using hBr6.symm
  have hd5 : d5=11 := by
    simpa only [hrb6,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hD5
  have hd6 : d6=9 := by
    simpa only [hb6,hrb7,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hD6
  have hrd : rd6=rd7 := by
    rw [hd6] at hDr6
    unfold SevenColumn.carry at hDr6
    omega
  have hrd6 : rd6≤1 := by omega
  have hr5 : r5=2+rd6 := by
    rw [hd5] at hR5
    unfold SevenColumn.lowDigit at hR5
    omega
  have hrr5 : rr5=0 := by
    rw [(lowSeventhScalarAccepted% carry_small) r5 rr6 (by omega) hrr6] at hRr5
    exact hRr5.symm
  have hs5 : s5=6+rd6 := by
    rw [hrr5] at hS5
    unfold SevenColumn.lowDigit at hS5
    omega
  have hrd1 : rd6=1 := by omega
  have hrd7one : rd7=1 := by omega
  have hr6 : r6=0 := by
    simpa only [hd6,hd5,hrd7one,SevenColumn.lowDigit,SevenColumn.carry,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hR6
  exact ⟨by omega,hr6,by omega,hrb6,hrb7,hrd1,hrd7one,hb6,hb7,hd5,hd6⟩

#print axioms nine_low_seventh_terminal_fields
end Actual196C2BOneLowSeventhTerminalScalar
