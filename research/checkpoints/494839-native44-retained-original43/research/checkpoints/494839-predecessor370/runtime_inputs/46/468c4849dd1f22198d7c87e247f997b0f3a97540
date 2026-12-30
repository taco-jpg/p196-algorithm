import P196.W20ScalarT240.Terminal17LowFourthProjection

namespace W20ScalarT240.Terminal21SelectedFuture
open ExceptionalPrefix Terminal76Boundary Terminal17LowFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def SelectedEntry (r e : Nat) : Prop :=
  (r=11 ∧ e=0) ∨ (r=13 ∧ e=0) ∨ (r=13 ∧ e=1) ∨
  (r=17 ∧ e=1) ∨ (r=18 ∧ e=0)

def FutureProfile (r e c d : Nat) (q22 q23 q24 q25 : List Nat) : Prop :=
  (r=11 ∧ e=0 ∧ c=0 ∧ d=0 ∧
    q22=[18,11,2] ∧ q23=[16,11,4] ∧ q24=[14,3,9] ∧ q25=[8,12]) ∨
  (r=13 ∧ e=0 ∧ c=1 ∧
    q22=[18,11,6] ∧ q23=[16,11,8] ∧ q24=[14,3,18] ∧ q25=[8,12]) ∨
  (r=13 ∧ e=1 ∧ c=0 ∧ d=0 ∧
    q22=[18,11,7] ∧ q23=[16,11,9] ∧ q24=[14,3,9] ∧ q25=[8,12]) ∨
  (r=17 ∧ e=1 ∧ c=1 ∧
    q22=[18,11,15] ∧ q23=[16,11,8] ∧ q24=[14,3,18] ∧ q25=[8,12]) ∨
  (r=18 ∧ e=0 ∧ c=0 ∧ d=0 ∧
    q22=[18,11,16] ∧ q23=[16,11,9] ∧ q24=[14,3,9] ∧ q25=[8,12])

theorem selected_entry
    (w a c e : Nat) (q18 q19 q20 q21 : List Nat)
    (selected : SelectedHighProfile w a c e q18 q19 q20 q21)
    (hc : c≤1) (he : e≤1) : SelectedEntry (q21.getD 2 0) e := by
  rcases selected with p | p | p
  · rcases p with ⟨_,_,_,e0,_,_,_,q⟩
    rw [q]
    change SelectedEntry 11 e
    exact Or.inl ⟨rfl,e0⟩
  · rcases p with ⟨_,_,_,_,_,_,q⟩
    rw [q]
    change SelectedEntry 13 e
    have ecases : e=0 ∨ e=1 := by omega
    rcases ecases with e0 | e1
    · exact Or.inr (Or.inl ⟨rfl,e0⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,e1⟩))
  · rcases p with ⟨_,_,ec,_,_,_,q⟩
    rw [q]
    change SelectedEntry (17+c) e
    have ccases : c=0 ∨ c=1 := by omega
    rcases ccases with c0 | c1
    · have e1 : e=1 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,e1⟩)))
    · have e0 : e=0 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,e0⟩)))

private theorem step22_two (b : Nat) (hb : b≤1) :
    (step 22 [18,11,2] b).take 3=[16,11,4] := by
  have cases : b=0 ∨ b=1 := by omega
  rcases cases with rfl | rfl <;> rfl

private theorem step22_six (b : Nat) (hb : b≤1) :
    (step 22 [18,11,6] b).take 3=[16,11,8] := by
  have cases : b=0 ∨ b=1 := by omega
  rcases cases with rfl | rfl <;> rfl

private theorem step22_seven (b : Nat) (hb : b≤1) :
    (step 22 [18,11,7] b).take 3=[16,11,9] := by
  have cases : b=0 ∨ b=1 := by omega
  rcases cases with rfl | rfl <;> rfl

private theorem step22_fifteen (b : Nat) (hb : b≤1) :
    (step 22 [18,11,15] b).take 3=[16,11,8] := by
  have cases : b=0 ∨ b=1 := by omega
  rcases cases with rfl | rfl <;> rfl

private theorem step22_sixteen (b : Nat) (hb : b≤1) :
    (step 22 [18,11,16] b).take 3=[16,11,9] := by
  have cases : b=0 ∨ b=1 := by omega
  rcases cases with rfl | rfl <;> rfl

private theorem four_row_branch
    (q22 q23 q24 q25 : List Nat) (C r e c d : Nat)
    (rows : Terminal21TripleFuture.RowsProfile q22 q23 q24 q25 C r e c d)
    (eq23 : q23=[16,11,4]) : c=0 ∧ q24=[14,3,9] ∧ d=0 := by
  rcases rows.2.2.2.1 with p | p | p
  · exact p.2
  · have bad := eq23.symm.trans p.1
    simp at bad
  · have bad := eq23.symm.trans p.1
    simp at bad

private theorem eight_row_branch
    (q22 q23 q24 q25 : List Nat) (C r e c d : Nat)
    (rows : Terminal21TripleFuture.RowsProfile q22 q23 q24 q25 C r e c d)
    (eq23 : q23=[16,11,8]) : c=1 ∧ q24=[14,3,18] := by
  rcases rows.2.2.2.1 with p | p | p
  · have bad := eq23.symm.trans p.1
    simp at bad
  · exact p.2
  · have bad := eq23.symm.trans p.1
    simp at bad

private theorem nine_row_branch
    (q22 q23 q24 q25 : List Nat) (C r e c d : Nat)
    (rows : Terminal21TripleFuture.RowsProfile q22 q23 q24 q25 C r e c d)
    (eq23 : q23=[16,11,9]) : c=0 ∧ q24=[14,3,9] ∧ d=0 := by
  rcases rows.2.2.2.1 with p | p | p
  · have bad := eq23.symm.trans p.1
    simp at bad
  · have bad := eq23.symm.trans p.1
    simp at bad
  · exact p.2

theorem entry_future
    (r e b C c d : Nat) (q22 q23 q24 q25 : List Nat)
    (entry : SelectedEntry r e)
    (rows : Terminal21TripleFuture.RowsProfile q22 q23 q24 q25 C r e c d)
    (hb : b≤1) (edge22 : q23=(step 22 q22 b).take 3) :
    FutureProfile r e c d q22 q23 q24 q25 := by
  rcases entry with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have eq22 : q22=[18,11,2] := rows.2.2.1
    have eq23 : q23=[16,11,4] :=
      edge22.trans (by rw [eq22]; exact step22_two b hb)
    have ports := four_row_branch q22 q23 q24 q25 C 11 0 c d rows eq23
    exact Or.inl ⟨rfl,rfl,ports.1,ports.2.2,eq22,eq23,ports.2.1,rows.2.2.2.2⟩
  · have eq22 : q22=[18,11,6] := rows.2.2.1
    have eq23 : q23=[16,11,8] :=
      edge22.trans (by rw [eq22]; exact step22_six b hb)
    have ports := eight_row_branch q22 q23 q24 q25 C 13 0 c d rows eq23
    exact Or.inr (Or.inl ⟨rfl,rfl,ports.1,eq22,eq23,ports.2,rows.2.2.2.2⟩)
  · have eq22 : q22=[18,11,7] := rows.2.2.1
    have eq23 : q23=[16,11,9] :=
      edge22.trans (by rw [eq22]; exact step22_seven b hb)
    have ports := nine_row_branch q22 q23 q24 q25 C 13 1 c d rows eq23
    exact Or.inr (Or.inr (Or.inl
      ⟨rfl,rfl,ports.1,ports.2.2,eq22,eq23,ports.2.1,rows.2.2.2.2⟩))
  · have eq22 : q22=[18,11,15] := rows.2.2.1
    have eq23 : q23=[16,11,8] :=
      edge22.trans (by rw [eq22]; exact step22_fifteen b hb)
    have ports := eight_row_branch q22 q23 q24 q25 C 17 1 c d rows eq23
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl,rfl,ports.1,eq22,eq23,ports.2,rows.2.2.2.2⟩)))
  · have eq22 : q22=[18,11,16] := rows.2.2.1
    have eq23 : q23=[16,11,9] :=
      edge22.trans (by rw [eq22]; exact step22_sixteen b hb)
    have ports := nine_row_branch q22 q23 q24 q25 C 18 0 c d rows eq23
    exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨rfl,rfl,ports.1,ports.2.2,eq22,eq23,ports.2.1,rows.2.2.2.2⟩)))

theorem selected_future
    (w a c19 e21 b22 C c23 d24 : Nat)
    (q18 q19 q20 q21 q22 q23 q24 q25 : List Nat)
    (selected : SelectedHighProfile w a c19 e21 q18 q19 q20 q21)
    (hc19 : c19≤1)
    (rows : Terminal21TripleFuture.RowsProfile q22 q23 q24 q25
      C (q21.getD 2 0) e21 c23 d24)
    (hb22 : b22≤1) (edge22 : q23=(step 22 q22 b22).take 3) :
    FutureProfile (q21.getD 2 0) e21 c23 d24 q22 q23 q24 q25 := by
  have he21 : e21≤1 := by
    rcases rows.2.1 with p | p | p | p | p | p <;> omega
  have entry := selected_entry w a c19 e21 q18 q19 q20 q21 selected hc19 he21
  exact entry_future (q21.getD 2 0) e21 b22 C c23 d24
    q22 q23 q24 q25 entry rows hb22 edge22

theorem profile_cut23
    (r e c d : Nat) (q22 q23 q24 q25 : List Nat)
    (profile : FutureProfile r e c d q22 q23 q24 q25) :
    c=1 ↔ ((r=13 ∧ e=0) ∨ r=17) := by
  rcases profile with p | p | p | p | p <;> omega

theorem profile_cut24
    (r e c d : Nat) (q22 q23 q24 q25 : List Nat)
    (profile : FutureProfile r e c d q22 q23 q24 q25) (hc : c=0) : d=0 := by
  rcases profile with p | p | p | p | p <;> omega

#print axioms selected_entry
#print axioms entry_future
#print axioms selected_future
#print axioms profile_cut23
#print axioms profile_cut24
end W20ScalarT240.Terminal21SelectedFuture
