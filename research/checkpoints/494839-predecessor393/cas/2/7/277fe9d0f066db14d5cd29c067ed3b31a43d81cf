import P196.W20ScalarT240.Terminal13LowFifthActual
import P196.W20ScalarT240.Terminal15LowFifthDeadEnd

namespace W20ScalarT240.Terminal13LowFifthClosed
open ColumnNormalization Terminal13LowFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem profile_high_twelve
    (k v a b c d e : Nat) (q14 q15 q16 q17 : List Nat)
    (p : Profile k v a b c d e q14 q15 q16 q17)
    (h17 : q17=[10,7,8,12]) :
    c=0 ∧ d=0 ∧ q15=[8,11,6,11,14] ∧ q16=[17,2,14,3,9] := by
  rcases p with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
  all_goals first
  | rcases p with ⟨_,_,_,hc,hd,_,h15,h16,_⟩
    exact ⟨hc,hd,h15,h16⟩
  | rcases p with ⟨_,_,_,_,_,_,_,_,q⟩
    simp_all
  | rcases p with ⟨_,_,_,_,_,_,_,q⟩
    simp_all

theorem profile_high_seventeen
    (k v a b c d e : Nat) (q14 q15 q16 q17 : List Nat)
    (p : Profile k v a b c d e q14 q15 q16 q17) (hk : k=1) :
    q17=[10,7,8,11] ∨ q17=[10,7,8,12] := by
  rcases p with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
  all_goals first
  | omega
  | rcases p with ⟨_,_,_,_,_,_,_,q⟩
    exact Or.inl q
  | rcases p with ⟨_,_,_,_,_,_,_,_,q⟩
    exact Or.inr q

theorem caps_phase17_low_eight_twelve_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h17 : (rows.getD (base+17) []).take 4=[10,7,8,12]) :
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=1 := by
  obtain ⟨k,v,a,b,c,d,e,_ka,_vv,_aa,_ba,ca,da,ea,_q13,p⟩ :=
    caps_phase13_low_fifth_profile width rows hc base hb hw k11 hentry
  obtain ⟨c0,d0,q15,q16⟩ := profile_high_twelve k.val v.val a.val b.val c.val d.val e.val _ _ _ _ p h17
  have eb := e.isLt
  have e1 : e.val=1 := by
    rcases (by omega : e.val=0 ∨ e.val=1) with e0 | e1
    · exact False.elim (Terminal15LowFifthDeadEnd.caps_phase15_81161114_excluded width rows hc base hb hw
        q15 q16 (ca.symm.trans c0) (da.symm.trans d0) (ea.symm.trans e0))
    · exact e1
  exact ea.symm.trans e1

theorem caps_phase17_low_eight_fourth_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    (rows.getD (base+17) []).take 4=[10,7,8,11] ∨
    ((rows.getD (base+17) []).take 4=[10,7,8,12] ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=1) := by
  obtain ⟨k,v,a,b,c,d,e,ka,_vv,_aa,_ba,_ca,_da,_ea,_q13,p⟩ :=
    caps_phase13_low_fifth_profile width rows hc base hb hw k11 hentry
  have k1 : k.val=1 := ka.trans h13one
  rcases profile_high_seventeen k.val v.val a.val b.val c.val d.val e.val _ _ _ _ p k1 with eleven | twelve
  · exact Or.inl eleven
  · exact Or.inr ⟨twelve,caps_phase17_low_eight_twelve_one width rows hc base hb hw k11 hentry twelve⟩

#print axioms profile_high_twelve
#print axioms profile_high_seventeen
#print axioms caps_phase17_low_eight_twelve_one
#print axioms caps_phase17_low_eight_fourth_refined
end W20ScalarT240.Terminal13LowFifthClosed
