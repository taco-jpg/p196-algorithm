import P196.W20ScalarT240.Terminal21ThirteenLowFourthActual
import P196.W20ScalarT240.Terminal25TwoValues

namespace W20ScalarT240.Terminal21ThirteenLowFourth
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def ReducedProfile (v a b c d : Nat) (q22 q23 q24 q25 : List Nat) : Prop :=
  b≤1 ∧ c≤1 ∧ d≤1 ∧
  ((((v=1 ∧ a=1 ∧ q22=[18,11,6,4]) ∨
     (v=6 ∧ a=0 ∧ q22=[18,11,6,13])) ∧ c=1 ∧
      q23=[16,11,8,10] ∧ q24=[14,3,18,1] ∧ q25=[8,12,10]) ∨
   (((v=2 ∧ a=1 ∧ q22=[18,11,6,6]) ∨
     (v=7 ∧ a=0 ∧ q22=[18,11,6,15])) ∧ c=1 ∧
      q23=[16,11,8,12] ∧ q24=[14,3,18,5] ∧ q25=[8,12,14]) ∨
   (((v=4 ∧ a=0 ∧ b=0 ∧ q22=[18,11,6,9]) ∨
     (v=9 ∧ a=0 ∧ b=0 ∧ q22=[18,11,6,9]) ∨
     (v=8 ∧ a=1 ∧ q22=[18,11,6,18])) ∧ c=0 ∧
      q23=[16,11,8,15] ∧ q24=[14,3,18,10] ∧ q25=[8,12,10]))

def ReducedFourthCover (v a : Nat) : Prop :=
  (v=1 ∧ a=1) ∨ (v=2 ∧ a=1) ∨ (v=4 ∧ a=0) ∨
  (v=6 ∧ a=0) ∨ (v=7 ∧ a=0) ∨ (v=8 ∧ a=1) ∨ (v=9 ∧ a=0)

private theorem third_value (q : List Nat) (r : Nat) (h : q=[8,12,r]) :
    q.getD 2 0=r := by rw [h]; rfl

private theorem eleven_incompatible (r : Nat) (hr : r=11)
    (cover : r=10 ∨ r=14) : False := by omega

private theorem above_fourteen_incompatible (r c : Nat) (hr : r=15+c)
    (cover : r=10 ∨ r=14) : False := by omega

private theorem small_increment_zero (r c : Nat) (hc : c≤1)
    (hr : r=10+c) (cover : r=10 ∨ r=14) : c=0 := by omega

theorem profile_reduce (v a b c d : Nat) (q22 q23 q24 q25 : List Nat)
    (p : Profile v a b c d q22 q23 q24 q25)
    (cover : q25.getD 2 0=10 ∨ q25.getD 2 0=14) :
    ReducedProfile v a b c d q22 q23 q24 q25 := by
  have cb := p.2.1
  refine ⟨p.1,p.2.1,p.2.2.1,?_⟩
  rcases p.2.2.2 with h | h | h | h | h
  · exact Or.inl h
  · rcases h with ⟨_choices,_c,_q23,_q24,q25eq⟩
    have r := third_value q25 11 q25eq
    exact False.elim (eleven_incompatible (q25.getD 2 0) r cover)
  · exact Or.inr (Or.inl h)
  · rcases h with ⟨_choices,_q23,_q24,q25eq⟩
    have r := third_value q25 (15+c) q25eq
    exact False.elim (above_fourteen_incompatible (q25.getD 2 0) c r cover)
  · rcases h with ⟨choices,q23eq,q24eq,q25eq⟩
    have r := third_value q25 (10+c) q25eq
    have c0 : c=0 := small_increment_zero (q25.getD 2 0) c cb r cover
    exact Or.inr (Or.inr ⟨choices,c0,q23eq,
      by simpa only [c0,Nat.add_zero] using q24eq,
      by simpa only [c0,Nat.add_zero] using q25eq⟩)

theorem reduced_fourth_cover (v a b c d : Nat) (q22 q23 q24 q25 : List Nat)
    (p : ReducedProfile v a b c d q22 q23 q24 q25) : ReducedFourthCover v a := by
  unfold ReducedFourthCover
  rcases p.2.2.2 with h | h | h
  · rcases h.1 with h | h
    · exact Or.inl ⟨h.1,h.2.1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1⟩)))
  · rcases h.1 with h | h
    · exact Or.inr (Or.inl ⟨h.1,h.2.1⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1⟩))))
  · rcases h.1 with h | h | h
    · exact Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1,h.2.1⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1⟩)))))

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

def ActualReducedRows (rows : List (List Nat)) (base : Nat) : Prop :=
  ReducedProfile ((rows.getD (base+21) []).getD 3 0)
    (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4)
    (highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 4)
    (highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4)
    (highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 4)
    ((rows.getD (base+22) []).take 4) ((rows.getD (base+23) []).take 4)
    ((rows.getD (base+24) []).take 4) ((rows.getD (base+25) []).take 3)

structure ReducedActualProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ActualProfile rows base
  reduced : ActualReducedRows rows base

theorem caps_low11_high13_fourth_reduced_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    ReducedActualProfile rows base := by
  have prior := caps_low11_high13_fourth_profile width rows hc base hb k11 hentry h13one
  have cover := Terminal25TwoValues.caps_phase25_two_values width rows hc base hb
  have reduced : ActualReducedRows rows base := profile_reduce
    _ _ _ _ _ _ _ _ _ prior.1
    (by simpa only [take_getD _ 3 2 (by decide)] using cover)
  exact ⟨prior,reduced⟩

theorem caps_low11_high13_fourth_reduced_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    ReducedFourthCover ((rows.getD (base+21) []).getD 3 0)
      (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4) := by
  exact reduced_fourth_cover _ _ _ _ _ _ _ _ _
    (caps_low11_high13_fourth_reduced_profile width rows hc base hb k11 hentry h13one).reduced

#print axioms profile_reduce
#print axioms reduced_fourth_cover
#print axioms caps_low11_high13_fourth_reduced_profile
#print axioms caps_low11_high13_fourth_reduced_cover
end W20ScalarT240.Terminal21ThirteenLowFourth
