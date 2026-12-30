import P196.W20ScalarT240.Terminal53TwelveIncomingActual
import P196.W20ScalarT240.Terminal53TwelveFourthActual
import P196.W20ScalarT240.Terminal56FifteenTenClosedActual

namespace W20ScalarT240.Terminal53TwelveFourthRefined
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev take_value := p196TwelveIncomingValue

def Selection (x a b c d w t : Nat) : Prop :=
  (x=11 ∧ a=0 ∧ c=1 ∧ d=0 ∧ w=9 ∧ t=5) ∨
  (x=11 ∧ a=1 ∧ c=1 ∧ w=1 ∧ t=7) ∨
  (x=13 ∧ a=1 ∧ c=1 ∧ d=0 ∧ w=9 ∧ t=5) ∨
  (x=15 ∧ a=1 ∧ c=1 ∧ d=0 ∧ w=9 ∧ t=5) ∨
  (x=16 ∧ a=0 ∧ c=1 ∧ w=1 ∧ t=7)

theorem selected_refined (x a b c d w t : Nat)
    (prior : Terminal53TwelveFourth.Selection x a b c d w t)
    (upper : x≤16) (not_ten : w≠10) :
    Selection x a b c d w t := by
  simp only [Terminal53TwelveFourth.Selection] at prior
  simp only [Selection]
  rcases prior with h | h | h | h | h | h | h | h <;> omega

private theorem selected_values (x a b c d w t : Nat)
    (h : Selection x a b c d w t) : x∈[11,13,15,16] := by
  simp only [Selection] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d : Fin 2) : Prop where
  outgoing : Terminal53TwelveFourth.ActualProfile rows base x a b c d
  incoming : ∃ s t u v : Fin 19, ∃ e : Fin 2,
    Terminal53TwelveIncoming.ActualProfile rows base s t u v e
  global : Terminal56FifteenGlobal.ActualProfile rows base
  q56_one_or_nine :
    (rows.getD (base+56) []).take 4=[14,12,15,1] ∨
      (rows.getD (base+56) []).take 4=[14,12,15,9]
  selected : Selection x.val a.val b.val c.val d.val
    ((Terminal53TwelveFourth.row56 x a b c).getD 3 0)
    ((Terminal53TwelveFourth.row57 x a b c d).getD 2 0)
  fourth53_values : (rows.getD (base+53) []).getD 3 0∈[11,13,15,16]
  sixteen_ports : (rows.getD (base+53) []).getD 3 0=16 →
    (rows.getD (base+52) []).getD 3 0=6 ∧
    (rows.getD (base+52) []).getD 4 0=9 ∧
    ColumnNormalization.highCarryAt
      (rows.getD (base+52) []) (scalarCarry (base+52)) 5=1

theorem caps_phase53_twelve_fourth_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+53) []).take 3=[12,14,12]) :
    ∃ x : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base x a b c d := by
  obtain ⟨x,a,b,c,d,outgoing⟩ :=
    Terminal53TwelveFourth.caps_phase53_twelve_fourth_profile
      width rows hc base hb entry
  obtain ⟨s,t,u,v,e,incoming⟩ :=
    Terminal53TwelveIncoming.caps_phase53_twelve_incoming_profile
      width rows hc base hb entry
  have global := Terminal56FifteenGlobal.caps_fifteen_global_profile
    width rows hc base hb
  have q56 := Terminal56FifteenTenClosed.caps_phase56_one_or_nine_prefix
    width rows hc base hb
  have upper : x.val≤16 := by
    rw [outgoing.xval]
    exact incoming.fourth53_upper
  have actual_not_ten : (rows.getD (base+56) []).getD 3 0≠10 := by
    rcases q56 with one | nine
    · have value := take_value _ _ 4 3 (by decide) one
      change (rows.getD (base+56) []).getD 3 0=1 at value
      omega
    · have value := take_value _ _ 4 3 (by decide) nine
      change (rows.getD (base+56) []).getD 3 0=9 at value
      omega
  have model_value : (rows.getD (base+56) []).getD 3 0=
      (Terminal53TwelveFourth.row56 x a b c).getD 3 0 :=
    take_value _ _ 4 3 (by decide) outgoing.q56
  have not_ten : (Terminal53TwelveFourth.row56 x a b c).getD 3 0≠10 := by
    intro h
    exact actual_not_ten (model_value.trans h)
  have selected := selected_refined x.val a.val b.val c.val d.val _ _
    outgoing.selected upper not_ten
  have values : (rows.getD (base+53) []).getD 3 0∈[11,13,15,16] := by
    simpa only [outgoing.xval] using selected_values _ _ _ _ _ _ _ selected
  exact ⟨x,a,b,c,d,{
    outgoing := outgoing
    incoming := ⟨s,t,u,v,e,incoming⟩
    global := global
    q56_one_or_nine := q56
    selected := selected
    fourth53_values := values
    sixteen_ports := incoming.sixteen_ports }⟩

theorem caps_phase53_twelve_fourth_refined_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+53) []).take 3=[12,14,12]) :
    (rows.getD (base+53) []).getD 3 0∈[11,13,15,16] := by
  obtain ⟨x,a,b,c,d,p⟩ := caps_phase53_twelve_fourth_refined_profile
    width rows hc base hb entry
  exact p.fourth53_values

#print axioms selected_refined
#print axioms caps_phase53_twelve_fourth_refined_profile
#print axioms caps_phase53_twelve_fourth_refined_values
end W20ScalarT240.Terminal53TwelveFourthRefined
