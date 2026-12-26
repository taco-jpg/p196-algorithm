import Init.Data.Array.Lemmas

/-! Source-only lookup transport proposal for the existing Query13 seed-repair owner.

The array, index and fallback are unchanged.  Lean 4.19's array optional
lookup tests the array's size; its list optional lookup is structural.
This transport permits an alternative proof of an original literal
lookup without forcing the array-size comparison first.  It does not
locate the original stack overflow or establish a runtime improvement.
No concrete lookup, seed, old object or native gate is run here.
-/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.LookupListTransport

set_option autoImplicit false
universe u
variable {α : Type u}

theorem array_getD_toList (a : Array α) (i : Nat) (d : α) :
    a.getD i d = a.toList.getD i d := by
  simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
    Array.getElem?_toList]

theorem array_getD_prefix (a : Array α) (pre suf : List α)
    (i : Nat) (d : α) (hs : a.toList = pre ++ suf)
    (hi : i < pre.length) :
    a.getD i d = pre.getD i d := by
  rw [array_getD_toList, hs]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem array_getD_suffix (a : Array α) (pre suf : List α)
    (i : Nat) (d : α) (hs : a.toList = pre ++ suf)
    (hi : pre.length ≤ i) :
    a.getD i d = suf.getD (i - pre.length) d := by
  rw [array_getD_toList, hs]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

#print axioms array_getD_toList
#print axioms array_getD_prefix
#print axioms array_getD_suffix

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.LookupListTransport
