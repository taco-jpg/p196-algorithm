import P196.N228RootPrefix173Combined.Nine
import P196.N228ClosingPrefix173.MinimumWidth

namespace N228RootPrefix173Combined
set_option Elab.async false
set_option maxHeartbeats 8000000

theorem first228_no_prefix173117 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val)≠[17,3,1,17]++T := by
  intro hroot
  have hw := N228ClosingPrefix173.first228_prefix173_minimum_width
    Q h k (1::17::T) hroot
  exact N228RootPrefix173117.first228_no_prefix173117_width_five
    Q h k T hw hroot

theorem first228_pair173_nine_all_widths (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (c d : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=[17,3,c,d]++T) : (c,d)∈ninePairs := by
  have hw := N228ClosingPrefix173.first228_prefix173_minimum_width
    Q h k (c::d::T) hroot
  exact first228_pair173_nine Q h k c d T hroot hw

/--Any original root beginning17,3 has a physical fifth cell and one of nine
possible third/fourth pairs. The conclusion leaves later coefficients unspecified.-/
theorem first228_prefix173_shape (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=17::3::T) :
    ∃ c d e U, T=c::d::e::U ∧ (c,d)∈ninePairs := by
  have hw := N228ClosingPrefix173.first228_prefix173_minimum_width Q h k T hroot
  cases T with
  | nil => simp [hroot] at hw
  | cons c C =>
    cases C with
    | nil => simp [hroot] at hw
    | cons d D =>
      cases D with
      | nil => simp [hroot] at hw
      | cons e E =>
        exact ⟨c,d,e,E,rfl,first228_pair173_nine_all_widths Q h k c d (e::E) hroot⟩

#print axioms first228_no_prefix173117
#print axioms first228_pair173_nine_all_widths
#print axioms first228_prefix173_shape
end N228RootPrefix173Combined
