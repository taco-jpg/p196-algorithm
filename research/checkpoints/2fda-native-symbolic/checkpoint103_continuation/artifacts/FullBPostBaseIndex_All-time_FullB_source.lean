import P196.Actual196FullBExclusion
import P196.Direct196Overflow.Finite110

/-! Remove only the time threshold from the complete-B exclusion.
Finite110 covers the early next-palindrome time; this module performs
no palindrome test and reconstructs no earlier finite proof. -/
namespace Actual196FullBAllTimes

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Overflow

set_option autoImplicit false
set_option Elab.async false

private theorem target_binary (m i : Nat) :
    (ZeroGapB.target m 11).getD i 0=0 ∨
      (ZeroGapB.target m 11).getD i 0=11 := by
  rw [List.getD_eq_getElem?_getD]
  cases hget : (ZeroGapB.target m 11)[i]? with
  | none => exact Or.inl rfl
  | some a =>
      have hm := List.mem_of_getElem? hget
      simp only [ZeroGapB.target,List.mem_cons,List.mem_append,
        List.mem_replicate,List.not_mem_nil,or_false] at hm
      change a=0 ∨ a=11
      omega

/-- The complete B word supplies its own next palindrome. -/
theorem full_B_next_palindrome (t L m : Nat) (d : Nat → Nat)
    (hL : L=m+4) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m+4)=ZeroGapB.target m 11) :
    Palindrome (orbit 196 (t+1)) := by
  subst L
  have hhead : columnSum d (m+4) 0=11 := by
    simpa [ZeroGapB.target] using
      ZeroGapBWhole.prefix_value (columnSum d (m+4)) (m+4) _ hp 0 (by omega)
  have hbinary : ∀ i, i<m+4 →
      columnSum d (m+4) i=0 ∨ columnSum d (m+4) i=11 := by
    intro i hi
    rw [ZeroGapBWhole.prefix_value (columnSum d (m+4)) (m+4) _ hp i hi]
    exact target_binary m i
  have hs := (step_palindrome_iff d (m+4) hd.1 hd.2.1 hd.2.2.1).mpr
    (Or.inr ⟨hhead,hbinary⟩)
  rw [hd.2.2.2] at hs
  exact hs

/-- Complete B with a gap at least four is absent at every actual time.
The supplied canonical digits and width are unchanged in both branches. -/
theorem actual_full_B_impossible (t L m : Nat) (d : Nat → Nat)
    (hm : 4≤m) (hL : L=m+4)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m+4)=ZeroGapB.target m 11) : False := by
  by_cases ht : 105≤t
  · exact Actual196FullBExclusion.actual_full_B_impossible t L m d ht hm hL hd hp
  · exact Finite110.no_palindrome_through_110 (t+1) (by omega)
      (full_B_next_palindrome t L m d hL hd hp)

#print axioms full_B_next_palindrome
#print axioms actual_full_B_impossible

end Actual196FullBAllTimes
