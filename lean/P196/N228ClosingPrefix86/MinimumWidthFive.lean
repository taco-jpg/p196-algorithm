import P196.N228ClosingPrefix86.ShortTail
import P196.N228ClosingHead18.MinimumWidthFive

namespace N228ClosingPrefix86
set_option Elab.async false
set_option maxHeartbeats 200000

/-- The actual 8,6 root has a physical fifth coefficient. Reuse the checked
global width-four exclusion at the same independent root, without a new
finite certificate or any identification between the three lap words. -/
theorem first228_prefix86_tail_length_three (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val) = [8,6]++T) : 3≤T.length := by
  have h2 := first228_prefix86_tail_length Q h k T hroot
  have hn := N228ClosingHead18.first228_root_width_ne_four Q h k
  rw [hroot] at hn
  simp only [List.length_append,List.length_cons,List.length_nil] at hn
  omega

#print axioms first228_prefix86_tail_length_three
end N228ClosingPrefix86
