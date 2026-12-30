import P196.W20ScalarT240.Terminal13LowFifthClosed
import P196.W20ScalarT240.Terminal17LowFourthActual
import P196.W20ScalarT240.Terminal17LowFourthProjection

namespace W20ScalarT240.Terminal13LowFifthFuture
open ColumnNormalization Terminal17LowFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

theorem caps_low11_high13_selected
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    SelectedHighProfile ((rows.getD (base+17) []).getD 3 0)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4)
      (highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 4)
      (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3)
      ((rows.getD (base+18) []).take 4) ((rows.getD (base+19) []).take 4)
      ((rows.getD (base+20) []).take 4) ((rows.getD (base+21) []).take 3) := by
  obtain ⟨k,w,q17,_h17,p⟩ := caps_phase11_low_seventeen_fourth
    width rows hc base hb (by omega) k11 hentry
  have restriction := Terminal13LowFifthClosed.caps_phase17_low_eight_fourth_refined
    width rows hc base hb hw k11 hentry h13one
  have gate : k.val=1 ∧ (w=11 ∨ (w=12 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=1)) := by
    rcases restriction with eleven | twelve
    · have keq := congrArg (fun q : List Nat => q.getD 2 0) (q17.symm.trans eleven)
      have weq := congrArg (fun q : List Nat => q.getD 3 0) (q17.symm.trans eleven)
      change 6+2*k.val=8 at keq
      change w=11 at weq
      exact ⟨by omega,Or.inl weq⟩
    · have keq := congrArg (fun q : List Nat => q.getD 2 0) (q17.symm.trans twelve.1)
      have weq := congrArg (fun q : List Nat => q.getD 3 0) (q17.symm.trans twelve.1)
      change 6+2*k.val=8 at keq
      change w=12 at weq
      exact ⟨by omega,Or.inr ⟨weq,twelve.2⟩⟩
  have selected := profile_high_selected k.val w _ _ _ _ _ _ _ _ _ p gate.1 gate.2
  have wa := congrArg (fun q : List Nat => q.getD 3 0) q17
  dsimp only at wa
  rw [take_getD _ 4 3 (by decide)] at wa
  change (rows.getD (base+17) []).getD 3 0=w at wa
  simpa only [←wa] using selected

theorem caps_low11_high13_third_exact
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    (rows.getD (base+21) []).getD 2 0=11 ∨
    (rows.getD (base+21) []).getD 2 0=13 ∨
    (rows.getD (base+21) []).getD 2 0=17+
      highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 4 := by
  have selected := caps_low11_high13_selected width rows hc base hb hw k11 hentry h13one
  rcases selected with p | p | p
  · rcases p with ⟨_,_,_,_,_,_,_,q⟩
    have third := congrArg (fun r : List Nat => r.getD 2 0) q
    dsimp only at third
    rw [take_getD _ 3 2 (by decide)] at third
    exact Or.inl third
  · rcases p with ⟨_,_,_,_,_,_,q⟩
    have third := congrArg (fun r : List Nat => r.getD 2 0) q
    dsimp only at third
    rw [take_getD _ 3 2 (by decide)] at third
    exact Or.inr (Or.inl third)
  · rcases p with ⟨_,_,_,_,_,_,q⟩
    have third := congrArg (fun r : List Nat => r.getD 2 0) q
    dsimp only at third
    rw [take_getD _ 3 2 (by decide)] at third
    exact Or.inr (Or.inr third)

theorem caps_low11_high13_third_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    (rows.getD (base+21) []).getD 2 0=11 ∨ (rows.getD (base+21) []).getD 2 0=13 ∨
    (rows.getD (base+21) []).getD 2 0=17 ∨ (rows.getD (base+21) []).getD 2 0=18 := by
  have t := caps_low11_high13_third_exact width rows hc base hb hw k11 hentry h13one
  have ports := edge_ports width (base+19) _ _
    (actual_edge width rows hc (base+19) (by omega))
  have bound := ports.2.2.2.2.1 4
  omega

theorem caps_low11_high13_third_ne_fifteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    (rows.getD (base+21) []).getD 2 0≠15 := by
  have t := caps_low11_high13_third_exact width rows hc base hb hw k11 hentry h13one
  omega

#print axioms caps_low11_high13_selected
#print axioms caps_low11_high13_third_exact
#print axioms caps_low11_high13_third_cover
#print axioms caps_low11_high13_third_ne_fifteen
end W20ScalarT240.Terminal13LowFifthFuture
