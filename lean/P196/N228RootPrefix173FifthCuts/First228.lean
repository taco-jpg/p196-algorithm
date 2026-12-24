import P196.N228RootPrefix173FifthCuts.Opening
import P196.N228ClosingPrefix173Sixth.AllWidths

namespace N228RootPrefix173FifthCuts
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem root_bounded (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) :
    bounded (Q (76*k.val)) := by
  have hl := (literal_first228_iff_original Q).mpr h
  have ht : 76*k.val<228 := by omega
  have he := hl (76*k.val) ht
  simpa only [Nat.mod_eq_of_lt ht] using he.1

/-- The actual incoming width and sixth-cell inequalities eliminate the
    complete fifth-cell prefix, including every physical short-word case. -/
theorem first228_no_prefix17311318 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [17,3,1,13,18]++T := by
  intro hroot
  have hn := N228ClosingPrefix173Sixth.first228_prefix1731_width_seven
    Q h k 13 18 T hroot (Or.inl rfl) (by decide)
  cases T with
  | nil =>
    rw [hroot] at hn
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero] at hn
    omega
  | cons y U =>
    have hr : Q (76*k.val)=[17,3,1,13,18,y]++U := by simpa using hroot
    have hs := N228ClosingPrefix173Sixth.first228_prefix1731_sixth_all_widths
      Q h k 13 18 y U hr (Or.inl rfl) (by decide)
    have hlo : 18≤y+2 := (hs.1 rfl).1 (by decide)
    have hb := root_bounded Q h k
    rw [hr] at hb
    have hhi : y≤18 := hb y (by simp)
    have hy : y=16 ∨ y=17 ∨ y=18 := by omega
    exact first228_no_selected_sixths Q h k
      ⟨[17,3,1,13,18,y],seed13 y hy,U,hr⟩

theorem first228_no_prefix1731155 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [17,3,1,15,5]++T := by
  intro hroot
  have hn := N228ClosingPrefix173Sixth.first228_prefix1731_width_seven
    Q h k 15 5 T hroot (Or.inr rfl) (by decide)
  cases T with
  | nil =>
    rw [hroot] at hn
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero] at hn
    omega
  | cons y U =>
    have hr : Q (76*k.val)=[17,3,1,15,5,y]++U := by simpa using hroot
    have hs := N228ClosingPrefix173Sixth.first228_prefix1731_sixth_all_widths
      Q h k 15 5 y U hr (Or.inr rfl) (by decide)
    have hy0 : y+2≤5 ∨ y=9 := (hs.2 rfl).2 (by decide)
    have hy : y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=9 := by omega
    exact first228_no_selected_sixths Q h k
      ⟨[17,3,1,15,5,y],seed15 y hy,U,hr⟩

#print axioms first228_no_prefix17311318
#print axioms first228_no_prefix1731155
end N228RootPrefix173FifthCuts
