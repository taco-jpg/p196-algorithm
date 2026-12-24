import P196.N228RootPrefix173EvenFourths.Opening
import P196.N228ClosingPrefix173.FifthOne
import P196.N228RootPrefix173Combined.Recovery

namespace N228RootPrefix173EvenFourths
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The closing fifth-cell alphabet has empty intersection with the
    twelve-edge opening family, at each independent original root. -/
theorem first228_no_prefix173114 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [17,3,1,14] ++ T := by
  intro hroot
  obtain ⟨x,U,hT,hx⟩ :=
    N228ClosingPrefix173.first228_prefix17314_shape Q h k T hroot
  subst T
  exact first228_no_selected_fifths Q h k
    ⟨[17,3,1,14,x],seed14 x hx,U,hroot⟩

theorem first228_no_prefix173116 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [17,3,1,16] ++ T := by
  intro hroot
  obtain ⟨x,U,hT,hx⟩ :=
    N228ClosingPrefix173.first228_prefix17316_shape Q h k T hroot
  subst T
  exact first228_no_selected_fifths Q h k
    ⟨[17,3,1,16,x],seed16 x hx,U,hroot⟩

def sevenPairs : List (Nat × Nat) :=
  [(1,13),(1,15),(6,0),(6,1),(6,2),(6,10),(6,11)]

/-- No physical-width, mass or equality-between-roots premise is added. -/
theorem first228_pair173_seven (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (c d : Nat) (T : List Nat)
    (hroot : Q (76*k.val) = [17,3,c,d] ++ T) :
    (c,d) ∈ sevenPairs := by
  have hp := N228RootPrefix173Combined.first228_pair173_nine_all_widths
    Q h k c d T hroot
  have h14 : ¬(c=1 ∧ d=14) := by
    rintro ⟨rfl,rfl⟩
    exact first228_no_prefix173114 Q h k T hroot
  have h16 : ¬(c=1 ∧ d=16) := by
    rintro ⟨rfl,rfl⟩
    exact first228_no_prefix173116 Q h k T hroot
  simp only [N228RootPrefix173Combined.ninePairs,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp
  all_goals
    rcases hp with ⟨hc,hd⟩
    simp_all [sevenPairs]

theorem first228_prefix173_seven_shape (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val) = 17::3::T) :
    ∃ c d e U, T=c::d::e::U ∧ (c,d) ∈ sevenPairs := by
  obtain ⟨c,d,e,U,hT,_⟩ :=
    N228RootPrefix173Combined.first228_prefix173_shape Q h k T hroot
  refine ⟨c,d,e,U,hT,?_⟩
  apply first228_pair173_seven Q h k c d (e::U)
  simpa only [hT] using hroot

#print axioms first228_no_prefix173114
#print axioms first228_no_prefix173116
#print axioms first228_pair173_seven
#print axioms first228_prefix173_seven_shape
end N228RootPrefix173EvenFourths
