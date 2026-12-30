import P196.W20ScalarT240.Terminal21EightTenTailAlgebra

namespace W20ScalarT240.Terminal17FifteenEightRefined
open ExceptionalPrefix Terminal76Boundary Terminal17FifteenEightNine
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def SeventhPairs (y a : Nat) : Prop :=
  (y,a)∈[(10,0),(10,1),(12,0),(12,1),(14,1),(15,0),(16,1),(17,0)]

theorem thirteen_coalesces (b : Fin 2) :
    seven19 (13 : Fin 19) (0 : Fin 2) b=[6,7,14,11,6,12,16] := by
  revert b
  decide +kernel

theorem seventeen_one_coalesces (b : Fin 2) :
    seven19 (17 : Fin 19) (1 : Fin 2) b=[6,7,14,11,6,12,16] := by
  revert b
  decide +kernel

private theorem coalesced_tail (c d : Fin 2) :
    (step 20 ((step 19 [6,7,14,11,6,12,16] c.val).take 7) d.val).take 6=
      [9,5,13,8,10,9+c.val] := by
  revert c d
  decide +kernel

private theorem low_nine_selection (c e : Nat) (gate : (9+c+e)/10=0) :
    c=0 ∧ e=0 := by omega

theorem coalesced_source_forces_nine
    (y : Fin 19) (a b c d e : Fin 2)
    (choice : (y.val=13 ∧ a.val=0) ∨ (y.val=17 ∧ a.val=1))
    (gate : ((six21 y a b c d).getD 5 0+e.val)/10=0) :
    (six21 y a b c d).getD 5 0=9 ∧ c.val=0 ∧ e.val=0 := by
  have q19 : seven19 y a b=[6,7,14,11,6,12,16] := by
    rcases choice with h | h
    · have yy : y=(13 : Fin 19) := Fin.ext h.1
      have aa : a=(0 : Fin 2) := Fin.ext h.2
      simpa only [yy,aa] using thirteen_coalesces b
    · have yy : y=(17 : Fin 19) := Fin.ext h.1
      have aa : a=(1 : Fin 2) := Fin.ext h.2
      simpa only [yy,aa] using seventeen_one_coalesces b
  have q21 : six21 y a b c d=[9,5,13,8,10,9+c.val] := by
    change (step 20 ((step 19 (seven19 y a b) c.val).take 7) d.val).take 6=_
    rw [q19]
    exact coalesced_tail c d
  have value : (six21 y a b c d).getD 5 0=9+c.val := by rw [q21]; rfl
  have typed : (9+c.val+e.val)/10=0 := by rw [←value]; exact gate
  obtain ⟨cz,ez⟩ := low_nine_selection c.val e.val typed
  refine ⟨?_,cz,ez⟩
  simpa only [cz] using value

theorem refined_seventh_pairs (y a : Nat)
    (old : Terminal17FifteenEightTen.SeventhPairs y a)
    (exclude : ¬((y=13 ∧ a=0) ∨ (y=17 ∧ a=1))) : SeventhPairs y a := by
  simp only [Terminal17FifteenEightTen.SeventhPairs,List.mem_cons,List.not_mem_nil,
    Prod.mk.injEq,or_false] at old
  simp only [SeventhPairs,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false]
  omega

theorem selected_sixth_values (z a b c d q : Nat)
    (selected : Terminal21EightTenTail.HighSixthCases z a b c d q)
    (exclude : z≠9) : z∈[6,7,8] := by
  unfold Terminal21EightTenTail.HighSixthCases at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem seventh_not_thirteen (y a : Nat) (p : SeventhPairs y a) : y≠13 := by
  simp only [SeventhPairs,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at p
  omega

theorem seventh_seventeen_cut_zero (y a : Nat) (p : SeventhPairs y a) (hy : y=17) :
    a=0 := by
  simp only [SeventhPairs,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at p
  omega

#print axioms thirteen_coalesces
#print axioms seventeen_one_coalesces
#print axioms coalesced_source_forces_nine
#print axioms refined_seventh_pairs
#print axioms selected_sixth_values
#print axioms seventh_not_thirteen
#print axioms seventh_seventeen_cut_zero
end W20ScalarT240.Terminal17FifteenEightRefined
