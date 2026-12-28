import P196.Foundations.LychrelDigitSums
namespace P196.Research.RefinedRowsScalarIsolated
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

def ElevenTwelveNextRows (u v w q a b c : Nat) : Prop :=
  (u = 7 ∧ v = 15 ∧ w = 10 ∧ q = 1 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
  (u = 7 ∧ v = 15 ∧ w = 11 ∧ q = 2 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
  (u = 7 ∧ v = 15 ∧ w = 11 ∧ q = 3 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
  (u = 7 ∧ v = 16 ∧ w = 13 ∧ q = 6 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
  (u = 7 ∧ v = 16 ∧ w = 13 ∧ q = 7 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
  (u = 8 ∧ v = 17 ∧ w = 14 ∧ q = 8 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
  (u = 8 ∧ v = 17 ∧ w = 15 ∧ q = 10 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
  (u = 8 ∧ v = 17 ∧ w = 15 ∧ q = 11 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
  (u = 8 ∧ v = 18 ∧ w = 16 ∧ q = 12 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
  (u = 8 ∧ v = 18 ∧ w = 17 ∧ q = 15 ∧ a = 1 ∧ b = 1 ∧ c = 1)

def ElevenTwelveRefinedRows (u q x : Nat) : Prop :=
  (u = 7 ∧ q = 2 ∧ 5 ≤ x ∧ x ≤ 7) ∨
  (u = 7 ∧ q = 3 ∧ 7 ≤ x ∧ x ≤ 9) ∨
  (u = 8 ∧ q = 10 ∧ x = 6) ∨
  (u = 8 ∧ q = 11 ∧ 7 ≤ x ∧ x ≤ 9) ∨
  (u = 8 ∧ q = 12 ∧ (x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 14))

theorem refined_rows_scalar
    (u v w q a b c x y z k aa bb cc : Nat)
    (hRows : ElevenTwelveNextRows u v w q a b c)
    (hBounds : (u = 7 → 5 ≤ x ∧ x ≤ 14) ∧
      (u = 8 → 6 ≤ x ∧ x ≤ 15))
    (haa : aa ≤ 1) (hbb : bb ≤ 1) (hcc : cc ≤ 1)
    (hu : a = (x + aa) / 10)
    (ht : b = (y + bb) / 10)
    (hr : c = (z + cc) / 10)
    (hy : y = x % 10 + (x + aa) % 10)
    (hz : z = (y + 1) % 10 + (y + bb) % 10)
    (hk : k = (z + 1) % 10 + (z + cc) % 10)
    (hFuture : (q = 6 → k ≠ 1 ∧ k ≠ 2) ∧ (q = 10 → k ≠ 9)) :
    ElevenTwelveRefinedRows u q x := by
  have hBad6 : q ≠ 6 ∨ (k ≠ 1 ∧ k ≠ 2) := by
    by_cases hq : q = 6
    · exact Or.inr (hFuture.1 hq)
    · exact Or.inl hq
  have hBad10 : q ≠ 10 ∨ k ≠ 9 := by
    by_cases hq : q = 10
    · exact Or.inr (hFuture.2 hq)
    · exact Or.inl hq
  have hRange : (u = 7 ∧ 5 ≤ x ∧ x ≤ 14) ∨
      (u = 8 ∧ 6 ≤ x ∧ x ≤ 15) := by
    have huCases : u = 7 ∨ u = 8 := by
      unfold ElevenTwelveNextRows at hRows
      omega
    rcases huCases with huCase | huCase
    · exact Or.inl ⟨huCase, hBounds.1 huCase⟩
    · exact Or.inr ⟨huCase, hBounds.2 huCase⟩
  have hAA : aa = 0 ∨ aa = 1 := by omega
  have hBB : bb = 0 ∨ bb = 1 := by omega
  have hCC : cc = 0 ∨ cc = 1 := by omega
  unfold ElevenTwelveNextRows at hRows
  unfold ElevenTwelveRefinedRows
  rcases hRows with hRows | hRows | hRows | hRows | hRows |
    hRows | hRows | hRows | hRows | hRows <;>
    rcases hAA with hAA | hAA <;>
    rcases hBB with hBB | hBB <;>
    rcases hCC with hCC | hCC <;>
    subst aa bb cc <;> omega


#print axioms refined_rows_scalar
end P196.Research.RefinedRowsScalarIsolated
