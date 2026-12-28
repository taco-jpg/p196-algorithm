import P196.W20ScalarT240.Terminal53Finite

namespace W20ScalarT240.Terminal49HistoryJoin
open PrefixWindow45.Terminal53
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def JoinedThird (u v x : Nat) : Prop :=
  (u=0 ∧ v=0 ∧ (x=5 ∨ x=6)) ∨
  (u=0 ∧ v=1 ∧ x∈[6,7,8,9]) ∨
  (u=1 ∧ v=1 ∧ x=9)

private theorem list_slots (a x b y : Nat) (h : [10,a,x]=[10,b,y]) :
    a=b ∧ x=y := by
  exact ⟨congrArg (fun q : List Nat => q.getD 1 0) h,
    congrArg (fun q : List Nat => q.getD 2 0) h⟩

theorem table_join (u v : Fin 2) (x : Nat)
    (member : [10,6+2*v.val-5*u.val,x]∈terminalDomain 49)
    (excluded : [10,6+2*v.val-5*u.val,x]≠[10,6,4]) :
    JoinedThird u.val v.val x := by
  have hu : u.val≤1 := Nat.le_of_lt_succ u.isLt
  have hv : v.val≤1 := Nat.le_of_lt_succ v.isLt
  change [10,6+2*v.val-5*u.val,x]∈
    [[10,3,9],[10,6,4],[10,6,5],[10,6,6],
     [10,8,6],[10,8,7],[10,8,8],[10,8,9]] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h | h | h | h | h | h | h | h
  · obtain ⟨hs,hx⟩ := list_slots _ _ _ _ h
    exact Or.inr (Or.inr ⟨by omega,by omega,hx⟩)
  · exact False.elim (excluded h)
  · obtain ⟨hs,hx⟩ := list_slots _ _ _ _ h
    exact Or.inl ⟨by omega,by omega,Or.inl hx⟩
  · obtain ⟨hs,hx⟩ := list_slots _ _ _ _ h
    exact Or.inl ⟨by omega,by omega,Or.inr hx⟩
  · obtain ⟨hs,hx⟩ := list_slots _ _ _ _ h
    exact Or.inr (Or.inl ⟨by omega,by omega,by simp [hx]⟩)
  · obtain ⟨hs,hx⟩ := list_slots _ _ _ _ h
    exact Or.inr (Or.inl ⟨by omega,by omega,by simp [hx]⟩)
  · obtain ⟨hs,hx⟩ := list_slots _ _ _ _ h
    exact Or.inr (Or.inl ⟨by omega,by omega,by simp [hx]⟩)
  · obtain ⟨hs,hx⟩ := list_slots _ _ _ _ h
    exact Or.inr (Or.inl ⟨by omega,by omega,by simp [hx]⟩)

theorem joined_third_range (u v x : Nat) (h : JoinedThird u v x) :
    x∈[5,6,7,8,9] := by
  rcases h with ⟨_,_,hx | hx⟩ | ⟨_,_,hx⟩ | ⟨_,_,hx⟩
  · simp [hx]
  · simp [hx]
  · exact List.mem_cons_of_mem 5 hx
  · simp [hx]

theorem joined_one_nine (u v x : Nat) (h : JoinedThird u v x) (hu : u=1) :
    v=1 ∧ x=9 := by
  rcases h with h | h | h
  · omega
  · omega
  · exact h.2

#print axioms table_join
#print axioms joined_third_range
#print axioms joined_one_nine
end W20ScalarT240.Terminal49HistoryJoin
