import P196.N228ClosingHead18.MinimumWidth
import P196.N228ReturningRootPairs.SharpFirst228
import P196.N228ClosingPair1814.First228
import P196.N228RootPrefix1817.AllWidths

namespace N228ClosingHead18
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- The actual short-width bridge and previously checked pair exclusions
leave exactly these two necessary second-coefficient possibilities.
No existence or exclusion claim is made for either remaining pair. -/
theorem first228_head18_second (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (b : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=18::b::T) : b=16 ∨ b=18 := by
  have hw := first228_head18_minimum_width Q h k (b::T) hroot
  cases T with
  | nil => simp [hroot] at hw
  | cons c T =>
    have hp := N228ReturningRootPairs.first228_root_pairs Q h k 18 b c T hroot
    have hb : b=14 ∨ b=16 ∨ b=17 ∨ b=18 := by
      simpa [N228ReturningRootPairs.rootPairs] using hp
    rcases hb with hb|hb|hb|hb
    · subst b
      exact False.elim (N228ClosingPair1814.first228_no_pair1814 Q h k (c::T) hroot)
    · exact Or.inl hb
    · subst b
      have he := N228RootPrefix1817.first228_no_prefix1817_all_widths Q h k (c::T)
      exact False.elim (he (by simpa using hroot))
    · exact Or.inr hb

/-- A head18 root has an actual third cell and second coefficient16 or18.
The three original lap words remain independently indexed. -/
theorem first228_head18_shape (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=18::T) :
    ∃ b c U, Q (76*k.val)=18::b::c::U ∧ (b=16 ∨ b=18) := by
  have hw := first228_head18_minimum_width Q h k T hroot
  cases T with
  | nil => simp [hroot] at hw
  | cons b T =>
    cases T with
    | nil => simp [hroot] at hw
    | cons c U =>
      exact ⟨b,c,U,hroot,first228_head18_second Q h k b (c::U) hroot⟩

#print axioms first228_head18_second
#print axioms first228_head18_shape
end N228ClosingHead18
