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

private theorem carry_bit_cases (x : Nat) (hx : x ≤ 1) : x = 0 ∨ x = 1 := by
  omega

private theorem five_fifteen_cases (x : Nat) (hLo : 5 ≤ x) (hHi : x ≤ 15) :
    x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 := by
  omega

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
  rcases hRows with
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have xr := hBounds.1 rfl
    have xl : 5 ≤ x := xr.1
    have xh : x ≤ 15 := Nat.le_trans xr.2 (by decide)
    rcases five_fifteen_cases x xl xh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases carry_bit_cases aa haa with rfl | rfl <;>
      rcases carry_bit_cases bb hbb with rfl | rfl <;>
      rcases carry_bit_cases cc hcc with rfl | rfl <;>
      subst y z k <;> simp [ElevenTwelveRefinedRows] at hu ht hr hBounds hFuture ⊢
  · have xr := hBounds.1 rfl
    have xl : 5 ≤ x := xr.1
    have xh : x ≤ 15 := Nat.le_trans xr.2 (by decide)
    rcases five_fifteen_cases x xl xh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases carry_bit_cases aa haa with rfl | rfl <;>
      rcases carry_bit_cases bb hbb with rfl | rfl <;>
      rcases carry_bit_cases cc hcc with rfl | rfl <;>
      subst y z k <;> simp [ElevenTwelveRefinedRows] at hu ht hr hBounds hFuture ⊢
  · have xr := hBounds.1 rfl
    have xl : 5 ≤ x := xr.1
    have xh : x ≤ 15 := Nat.le_trans xr.2 (by decide)
    rcases five_fifteen_cases x xl xh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases carry_bit_cases aa haa with rfl | rfl <;>
      rcases carry_bit_cases bb hbb with rfl | rfl <;>
      rcases carry_bit_cases cc hcc with rfl | rfl <;>
      subst y z k <;> simp [ElevenTwelveRefinedRows] at hu ht hr hBounds hFuture ⊢
  · have xr := hBounds.1 rfl
    have xl : 5 ≤ x := xr.1
    have xh : x ≤ 15 := Nat.le_trans xr.2 (by decide)
    rcases five_fifteen_cases x xl xh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases carry_bit_cases aa haa with rfl | rfl <;>
      rcases carry_bit_cases bb hbb with rfl | rfl <;>
      rcases carry_bit_cases cc hcc with rfl | rfl <;>
      subst y z k <;> simp [ElevenTwelveRefinedRows] at hu ht hr hBounds hFuture ⊢
  · have xr := hBounds.1 rfl
    have xl : 5 ≤ x := xr.1
    have xh : x ≤ 15 := Nat.le_trans xr.2 (by decide)
    rcases five_fifteen_cases x xl xh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases carry_bit_cases aa haa with rfl | rfl <;>
      rcases carry_bit_cases bb hbb with rfl | rfl <;>
      rcases carry_bit_cases cc hcc with rfl | rfl <;>
      subst y z k <;> simp [ElevenTwelveRefinedRows] at hu ht hr hBounds hFuture ⊢
  · have xr := hBounds.2 rfl
    have xl : 5 ≤ x := Nat.le_trans (by decide : 5 ≤ 6) xr.1
    have xh : x ≤ 15 := xr.2
    rcases five_fifteen_cases x xl xh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases carry_bit_cases aa haa with rfl | rfl <;>
      rcases carry_bit_cases bb hbb with rfl | rfl <;>
      rcases carry_bit_cases cc hcc with rfl | rfl <;>
      subst y z k <;> simp [ElevenTwelveRefinedRows] at hu ht hr hBounds hFuture ⊢
  · have xr := hBounds.2 rfl
    have xl : 5 ≤ x := Nat.le_trans (by decide : 5 ≤ 6) xr.1
    have xh : x ≤ 15 := xr.2
    rcases five_fifteen_cases x xl xh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases carry_bit_cases aa haa with rfl | rfl <;>
      rcases carry_bit_cases bb hbb with rfl | rfl <;>
      rcases carry_bit_cases cc hcc with rfl | rfl <;>
      subst y z k <;> simp [ElevenTwelveRefinedRows] at hu ht hr hBounds hFuture ⊢
  · have xr := hBounds.2 rfl
    have xl : 5 ≤ x := Nat.le_trans (by decide : 5 ≤ 6) xr.1
    have xh : x ≤ 15 := xr.2
    rcases five_fifteen_cases x xl xh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases carry_bit_cases aa haa with rfl | rfl <;>
      rcases carry_bit_cases bb hbb with rfl | rfl <;>
      rcases carry_bit_cases cc hcc with rfl | rfl <;>
      subst y z k <;> simp [ElevenTwelveRefinedRows] at hu ht hr hBounds hFuture ⊢
  · have xr := hBounds.2 rfl
    have xl : 5 ≤ x := Nat.le_trans (by decide : 5 ≤ 6) xr.1
    have xh : x ≤ 15 := xr.2
    rcases five_fifteen_cases x xl xh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases carry_bit_cases aa haa with rfl | rfl <;>
      rcases carry_bit_cases bb hbb with rfl | rfl <;>
      rcases carry_bit_cases cc hcc with rfl | rfl <;>
      subst y z k <;> simp [ElevenTwelveRefinedRows] at hu ht hr hBounds hFuture ⊢
  · have xr := hBounds.2 rfl
    have xl : 5 ≤ x := Nat.le_trans (by decide : 5 ≤ 6) xr.1
    have xh : x ≤ 15 := xr.2
    rcases five_fifteen_cases x xl xh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases carry_bit_cases aa haa with rfl | rfl <;>
      rcases carry_bit_cases bb hbb with rfl | rfl <;>
      rcases carry_bit_cases cc hcc with rfl | rfl <;>
      subst y z k <;> simp [ElevenTwelveRefinedRows] at hu ht hr hBounds hFuture ⊢


#print axioms refined_rows_scalar
end P196.Research.RefinedRowsScalarIsolated
