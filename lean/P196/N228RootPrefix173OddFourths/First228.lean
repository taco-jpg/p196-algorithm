import P196.N228RootPrefix173OddFourths.Opening
import P196.N228RootPrefix173Combined.Recovery

namespace N228RootPrefix173OddFourths
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem first228_no_prefix173113_bad (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3)
    (x : Nat) (hx : x ∈ bad13) (T : List Nat) :
    Q (76*k.val) ≠ [17,3,1,13,x] ++ T := by
  intro hroot
  exact first228_no_selected_fifths Q h k
    ⟨[17,3,1,13,x],seed13 x hx,T,hroot⟩

/-- The fifth cell exists at every independent original root and avoids
    the displayed forbidden set, with no extra width or mass premise. -/
theorem first228_prefix173113_shape (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val) = [17,3,1,13] ++ T) :
    ∃ x U, T=x::U ∧ x ∉ bad13 := by
  obtain ⟨c,d,x,U,hT,_⟩ :=
    N228RootPrefix173Combined.first228_prefix173_shape
      Q h k (1::13::T) (by simpa using hroot)
  simp only [List.cons.injEq] at hT
  rcases hT with ⟨hc,hd,hT⟩
  subst c
  subst d
  refine ⟨x,U,hT,?_⟩
  intro hx
  apply first228_no_prefix173113_bad Q h k x hx U
  simpa only [hT] using hroot

#print axioms first228_no_prefix173113_bad
#print axioms first228_prefix173113_shape

theorem first228_no_prefix173115_bad (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3)
    (x : Nat) (hx : x ∈ bad15) (T : List Nat) :
    Q (76*k.val) ≠ [17,3,1,15,x] ++ T := by
  intro hroot
  exact first228_no_selected_fifths Q h k
    ⟨[17,3,1,15,x],seed15 x hx,T,hroot⟩

/-- The fifth cell exists at every independent original root and avoids
    the displayed forbidden set, with no extra width or mass premise. -/
theorem first228_prefix173115_shape (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val) = [17,3,1,15] ++ T) :
    ∃ x U, T=x::U ∧ x ∉ bad15 := by
  obtain ⟨c,d,x,U,hT,_⟩ :=
    N228RootPrefix173Combined.first228_prefix173_shape
      Q h k (1::15::T) (by simpa using hroot)
  simp only [List.cons.injEq] at hT
  rcases hT with ⟨hc,hd,hT⟩
  subst c
  subst d
  refine ⟨x,U,hT,?_⟩
  intro hx
  apply first228_no_prefix173115_bad Q h k x hx U
  simpa only [hT] using hroot

#print axioms first228_no_prefix173115_bad
#print axioms first228_prefix173115_shape

end N228RootPrefix173OddFourths
