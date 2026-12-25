import P196.N228RootPrefix17416.ThreeFifthsExclusion
import P196.N228RootPrefix17416.LowFourthExclusion

namespace N228RootPrefix17416
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The same actual root has a physical fourth nine, then a physical fifth
in twelve through fourteen. Both physical-cell facts cover short tails;
the opening certificates exclude all remaining cases at each independent lap. -/
theorem first228_no_prefix17416
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3)
    (T : List Nat) : Q (76*k.val) ≠ [17,4,16]++T := by
  intro hroot
  obtain ⟨U,hT⟩ := first228_prefix17416_fourth_nine Q h k T hroot
  apply first228_no_prefix174169 Q h k U
  simpa only [hT,List.cons_append,List.nil_append] using hroot

#print axioms first228_no_prefix17416
end N228RootPrefix17416

