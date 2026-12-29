import P196.W20ScalarT240.Terminal53TwoFifteenRefinedAlgebra
import P196.W20ScalarT240.Terminal53TwoFourthLateActual
import P196.W20ScalarT240.Terminal53RemainingReturnActual
import P196.W20ScalarT240.Terminal56FifteenProfileActual
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal53TwoFifteenRefined
open ExceptionalPrefix ColumnNormalization Terminal53TwoFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤65) : base+s<240 := by
  omega

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem actual_cut3
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 4≤width)
    (p : List Nat) (hp : (rows.getD t []).take 4=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) 4) :
    highCarryAt (rows.getD t []) (scalarCarry t) 3=(p.getD 3 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : 3<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 3<4) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 3 =
        ((rows.getD t []).getD 3 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 4)/10 :=
      highCarryAt_eq _ _ 3 hi
    _ = (p.getD 3 0+a.val)/10 := by
      rw [take_value _ _ 4 3 (by decide) hp,←ha]

private theorem remaining_zero (a c : Nat) (q : List Nat)
    (h : Terminal53RemainingReturn.Result 0 a c q) :
    a=1 ∧ c=1 ∧ q=[14,12,15] := by
  rcases h with h | h
  · exact ⟨h.2.1,h.2.2.1,h.2.2.2⟩
  · have impossible : (0 : Nat)=1 := h.1
    omega

/-- All three accepted histories refer to the same physical rows and base.
The old cut3 witnesses and new cut4 witnesses remain distinct. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d : Fin 2) : Prop where
  prior : Terminal53TwoFourth.ActualProfile rows base x a b c d
  late_not_mem : x.val∉[3,8]
  remaining : ∃ A B C D : Fin 2,
    Terminal53RemainingReturn.ActualProfile rows base (0 : Fin 5) A B C D
  incoming : ∃ z : Fin 10, ∃ u w : Fin 19, ∃ C D : Fin 2,
    Terminal56FifteenProfile.IncomingProfile rows base z u w C D
  cut53_three : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3=1
  cut55_three : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3=1
  q56_three : (rows.getD (base+56) []).take 3=[14,12,15]
  gate53 : (x.val+a.val)/10=1
  incoming_gate : Terminal56FifteenProfile.IncomingSelection
    ((row55 x a b).getD 2 0) ((row55 x a b).getD 3 0)
    c.val ((row56 x a b c).getD 3 0)
  moving_gate : Terminal56FifteenProfile.MovingSelection
    ((row56 x a b c).getD 3 0) d.val ((row57 x a b c d).getD 2 0)
  selected : Selection x.val a.val b.val c.val d.val
    ((row56 x a b c).getD 3 0) ((row57 x a b c d).getD 2 0)

/-- Join the existing fourth-column profile with the accepted remaining
source53 return and the accepted full incoming55/moving56 profile. -/
theorem caps_phase53_two_fifteen_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,2]) :
    ∃ x : Fin 19, ∃ a b c d : Fin 2,
      ActualProfile rows base x a b c d := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5)
    (caps_width_five width rows hc)
  obtain ⟨x,a,b,c,d,p,late⟩ :=
    Terminal53TwoFourthLate.caps_phase53_two_fourth_late_profile
      width rows hc base hb hentry
  have entry0 : (rows.getD (base+53) []).take 3=
      Terminal53RemainingReturn.row53 (0 : Fin 5) := hentry
  obtain ⟨A,B,C,D,old⟩ :=
    Terminal53RemainingReturn.caps_phase53_remaining_return_profile
      width rows hc base hb (0 : Fin 5) entry0
  have zero := remaining_zero A.val C.val _ old.scalar
  have cut53_three : highCarryAt (rows.getD (base+53) [])
      (scalarCarry (base+53)) 3=1 := old.acut.symm.trans zero.1
  have cut55_three : highCarryAt (rows.getD (base+55) [])
      (scalarCarry (base+55)) 3=1 := old.ccut.symm.trans zero.2.1
  have q56_three : (rows.getD (base+56) []).take 3=[14,12,15] :=
    old.q56.trans zero.2.2
  obtain ⟨z55,x55,w56,c55,d56,inc⟩ :=
    Terminal56FifteenProfile.caps_phase56_fifteen_incoming_profile
      width rows hc base hb q56_three
  have gate53 : (x.val+a.val)/10=1 := by
    have link := actual_cut3 width rows hc (base+53)
      (phase_lt base 53 hb (by decide)) hw4 [12,10,2,x.val] p.q53 a p.acut
    change highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3=
      (x.val+a.val)/10 at link
    exact link.symm.trans cut53_three

  have z55row : (row55 x a b).getD 2 0=z55.val :=
    (take_value _ _ 4 2 (by decide) p.q55).symm.trans inc.zval.symm
  have x55row : (row55 x a b).getD 3 0=x55.val :=
    (take_value _ _ 4 3 (by decide) p.q55).symm.trans inc.xval.symm
  have w56row : (row56 x a b c).getD 3 0=w56.val :=
    (take_value _ _ 4 3 (by decide) p.q56).symm.trans inc.moving.wval.symm
  have c55same : c.val=c55.val := p.ccut.trans inc.ccut.symm
  have d56same : d.val=d56.val := p.dcut.trans inc.moving.dcut.symm
  have z57row : (row57 x a b c d).getD 2 0=
      (rows.getD (base+57) []).getD 2 0 :=
    (take_value _ _ 3 2 (by decide) p.q57).symm
  have incoming_gate : Terminal56FifteenProfile.IncomingSelection
      ((row55 x a b).getD 2 0) ((row55 x a b).getD 3 0)
      c.val ((row56 x a b c).getD 3 0) := by
    simpa only [z55row,x55row,c55same,w56row] using inc.scalar
  have moving_gate : Terminal56FifteenProfile.MovingSelection
      ((row56 x a b c).getD 3 0) d.val ((row57 x a b c d).getD 2 0) := by
    simpa only [w56row,d56same,z57row] using inc.moving.selection
  have chosen := certificate x a b c d gate53 incoming_gate moving_gate
  exact ⟨x,a,b,c,d,{
    prior := p,
    late_not_mem := late,
    remaining := ⟨A,B,C,D,old⟩,
    incoming := ⟨z55,x55,w56,c55,d56,inc⟩,
    cut53_three := cut53_three,
    cut55_three := cut55_three,
    q56_three := q56_three,
    gate53 := gate53,
    incoming_gate := incoming_gate,
    moving_gate := moving_gate,
    selected := chosen }⟩

/-- The eight alternatives retain all four actual cut4 coordinates, with
free coordinates left unconstrained inside the corresponding alternative. -/
theorem caps_phase53_two_fifteen_refined_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,2]) :
    Selection
      ((rows.getD (base+53) []).getD 3 0)
      (highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4)
      (highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4)
      (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4)
      (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4)
      ((rows.getD (base+56) []).getD 3 0)
      ((rows.getD (base+57) []).getD 2 0) := by
  obtain ⟨x,a,b,c,d,p⟩ :=
    caps_phase53_two_fifteen_refined_profile width rows hc base hb hentry
  have value56 : (rows.getD (base+56) []).getD 3 0=
      (row56 x a b c).getD 3 0 :=
    take_value _ _ 4 3 (by decide) p.prior.q56
  have value57 : (rows.getD (base+57) []).getD 2 0=
      (row57 x a b c d).getD 2 0 :=
    take_value _ _ 3 2 (by decide) p.prior.q57
  simpa only [←value56,←value57,p.prior.xval,p.prior.acut,p.prior.bcut,
    p.prior.ccut,p.prior.dcut] using p.selected

theorem caps_phase53_two_fifteen_refined_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,2]) :
    (rows.getD (base+53) []).getD 3 0∈[9,11,12,14,16,18] :=
  selected_values _ _ _ _ _ _ _
    (caps_phase53_two_fifteen_refined_ports width rows hc base hb hentry)

#print axioms caps_phase53_two_fifteen_refined_profile
#print axioms caps_phase53_two_fifteen_refined_ports
#print axioms caps_phase53_two_fifteen_refined_values
end W20ScalarT240.Terminal53TwoFifteenRefined
