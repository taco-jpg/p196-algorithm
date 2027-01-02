import P196.Foundations.LychrelDigitSums

/-! Uncompiled Lean 4.19 draft: conditional arithmetic balance and concrete
    original-step example. The general digit/borrow bridge is paper-only. -/
namespace NestedOverlapBorrowTransfer

theorem stepBalance (P R K V Q J N : Nat)
    (hn : N = P * R * K)
    (hr : Lychrel196.reverse10 N + Q * J = P * R * V) :
    Lychrel196.step N + Q * J = P * R * (K + V) := by
  unfold Lychrel196.step
  rw [Nat.mul_add]
  calc
    N + Lychrel196.reverse10 N + Q * J =
        N + (Lychrel196.reverse10 N + Q * J) := by omega
    _ = P * R * K + P * R * V := by rw [hr, hn]

theorem exceptionalBalance (P R K V Q D out : Nat)
    (h : out + Q * R = P * R * (K + V))
    (hd : P * (K + V) = Q + D) :
    out = R * D := by
  have h' : out + Q * R = Q * R + R * D := by
    calc
      out + Q * R = P * R * (K + V) := h
      _ = R * (P * (K + V)) := by ac_rfl
      _ = R * (Q + D) := by rw [hd]
      _ = Q * R + R * D := by rw [Nat.mul_add, Nat.mul_comm R Q]
  omega

theorem concreteExit :
    Lychrel196.step 1090901808909 = 10188982899810 := by decide

theorem concreteEntranceSafe :
    ¬ Lychrel196.Palindrome 1090901808909 := by decide

theorem concreteExitSafe :
    ¬ Lychrel196.Palindrome 10188982899810 := by decide

theorem concreteRankRetained : 9999 ∣ 10188982899810 := by decide

end NestedOverlapBorrowTransfer
