import P196.W20ScalarT240.Terminal53TwelveIncomingAlgebra
import P196.W20ScalarT240.Terminal53IncomingBoundsActual

namespace W20ScalarT240.Terminal53TwelveIncoming
open Terminal53IncomingBounds ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_take_value := p196TwelveIncomingValue
elab "p196TwelveIncomingCrop" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53IncomingBoundsActual
    `W20ScalarT240.Terminal53IncomingBounds.crop_three)
private abbrev crop_three := p196TwelveIncomingCrop

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (s t u v : Fin 19) (d : Fin 2) : Prop where
  prior : Terminal53IncomingBounds.ActualProfile rows base s t u v d
  entry53 : (rows.getD (base+53) []).take 3=[12,14,12]
  source_coordinates :
    ((t.val=6 ∧ low3 s.val t.val=0) ∨
      (t.val=15 ∧ low3 s.val t.val=1)) ∧
    (u.val=6 ∨ u.val=15)
  source_fourth :
    (rows.getD (base+52) []).getD 3 0=6 ∨
      (rows.getD (base+52) []).getD 3 0=15
  fourth53_upper : (rows.getD (base+53) []).getD 3 0≤16
  sixteen_ports : (rows.getD (base+53) []).getD 3 0=16 →
    (rows.getD (base+52) []).getD 3 0=6 ∧
    (rows.getD (base+52) []).getD 4 0=9 ∧
    highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 5=1

theorem profile_from_incoming
    (rows : List (List Nat)) (base : Nat)
    (s t u v : Fin 19) (d : Fin 2)
    (prior : Terminal53IncomingBounds.ActualProfile rows base s t u v d)
    (entry : (rows.getD (base+53) []).take 3=[12,14,12]) :
    ActualProfile rows base s t u v d := by
  have model3 : (row53 s.val t.val u.val v.val d.val).take 3=[12,14,12] :=
    (crop_three _ _ prior.q53).symm.trans entry
  have hu : u.val≤18 := Nat.le_of_lt_succ u.isLt
  have hv : v.val≤18 := Nat.le_of_lt_succ v.isLt
  have hd : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have selected := source_coordinates s.val t.val u.val v.val d.val
    prior.source hu hv hd model3
  have value : (rows.getD (base+53) []).getD 3 0=
      (row53 s.val t.val u.val v.val d.val).getD 3 0 :=
    actual_take_value _ _ 4 3 (by decide) prior.q53
  have upper : (rows.getD (base+53) []).getD 3 0≤16 := by
    rw [value]
    exact fourth_upper s.val t.val u.val v.val d.val
      prior.source hu hv hd model3
  have source_fourth :
      (rows.getD (base+52) []).getD 3 0=6 ∨
        (rows.getD (base+52) []).getD 3 0=15 := by
    simpa only [prior.uval] using selected.2
  refine {
    prior := prior
    entry53 := entry
    source_coordinates := selected
    source_fourth := source_fourth
    fourth53_upper := upper
    sixteen_ports := ?_ }
  intro h16
  have model16 : (row53 s.val t.val u.val v.val d.val).getD 3 0=16 :=
    value.symm.trans h16
  have ports := sixteen_ports s.val t.val u.val v.val d.val
    prior.source hu hv hd model3 model16
  exact ⟨prior.uval.symm.trans ports.1,
    prior.vval.symm.trans ports.2.1,prior.dcut.symm.trans ports.2.2⟩

theorem caps_phase53_twelve_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+53) []).take 3=[12,14,12]) :
    ∃ s t u v : Fin 19, ∃ d : Fin 2, ActualProfile rows base s t u v d := by
  obtain ⟨s,t,u,v,d,prior⟩ :=
    Terminal53IncomingBounds.caps_phase52_incoming53_profile width rows hc base hb
  exact ⟨s,t,u,v,d,profile_from_incoming rows base s t u v d prior entry⟩

theorem caps_phase53_twelve_fourth_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+53) []).take 3=[12,14,12]) :
    (rows.getD (base+53) []).getD 3 0≤16 := by
  obtain ⟨s,t,u,v,d,p⟩ := caps_phase53_twelve_incoming_profile
    width rows hc base hb entry
  exact p.fourth53_upper

theorem caps_phase53_twelve_sixteen_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+53) []).take 3=[12,14,12])
    (h16 : (rows.getD (base+53) []).getD 3 0=16) :
    (rows.getD (base+52) []).getD 3 0=6 ∧
    (rows.getD (base+52) []).getD 4 0=9 ∧
    highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 5=1 := by
  obtain ⟨s,t,u,v,d,p⟩ := caps_phase53_twelve_incoming_profile
    width rows hc base hb entry
  exact p.sixteen_ports h16

#print axioms profile_from_incoming
#print axioms caps_phase53_twelve_incoming_profile
#print axioms caps_phase53_twelve_fourth_upper
#print axioms caps_phase53_twelve_sixteen_ports
end W20ScalarT240.Terminal53TwelveIncoming
