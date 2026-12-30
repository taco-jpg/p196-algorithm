import P196.W20ScalarT240.Terminal53TwoClosedAlgebra
import P196.W20ScalarT240.Terminal53TwoFifteenRefinedActual
import P196.W20ScalarT240.Terminal53IncomingBoundsActual
import P196.W20ScalarT240.Terminal56FifteenTenClosedActual

namespace W20ScalarT240.Terminal53TwoClosed
open ColumnNormalization Terminal53IncomingBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

/-- The full accepted incoming52 profile is retained, with only the new
third53two inverse appended. All source coordinates and suffixes stay actual. -/
structure Incoming52Profile (rows : List (List Nat)) (base : Nat)
    (s t u v : Fin 19) (g : Fin 2) : Prop where
  prior : Terminal53IncomingBounds.ActualProfile rows base s t u v g
  incoming_choices :
    (u.val=0 ∧ (low3 s.val t.val=0 ∨ low3 s.val t.val=1)) ∨
    (u.val=9 ∧ low3 s.val t.val=1 ∧ (v.val+g.val)/10=1)

private theorem incoming_data
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,2]) :
    ∃ s t u v : Fin 19, ∃ g : Fin 2,
      Incoming52Profile rows base s t u v g ∧
        (rows.getD (base+53) []).getD 3 0≤10 := by
  obtain ⟨s,t,u,v,g,p⟩ :=
    caps_phase52_incoming53_profile width rows hc base hb
  have coordinates := coordinate_image s.val t.val u.val v.val g.val
  have second : second53 s.val t.val (Terminal53IncomingBounds.cut3 u.val v.val g.val)=10 :=
    coordinates.1.symm.trans
      ((take_value _ _ 4 1 (by decide) p.q53).symm.trans
        (take_value _ _ 3 1 (by decide) hentry))
  have third : third53 s.val t.val u.val
      (Terminal53IncomingBounds.cut3 u.val v.val g.val)=2 :=
    coordinates.2.1.symm.trans
      ((take_value _ _ 4 2 (by decide) p.q53).symm.trans
        (take_value _ _ 3 2 (by decide) hentry))
  have hu : u.val≤18 := Nat.le_of_lt_succ u.isLt
  have hv : v.val≤18 := Nat.le_of_lt_succ v.isLt
  have hg : g.val≤1 := Nat.le_of_lt_succ g.isLt
  have choices := two_source s.val t.val u.val v.val g.val
    p.source hu hv hg second third
  have bound := fourth_upper s.val t.val u.val v.val g.val
    p.source hu hv hg second third
  have upper : (rows.getD (base+53) []).getD 3 0≤10 := by
    rw [take_value _ _ 4 3 (by decide) p.q53,coordinates.2.2]
    exact bound
  refine ⟨s,t,u,v,g,?_,upper⟩
  exact {
    prior := p,
    incoming_choices := choices }

theorem caps_phase53_two_fourth_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,2]) :
    (rows.getD (base+53) []).getD 3 0≤10 := by
  obtain ⟨s,t,u,v,g,p,upper⟩ := incoming_data width rows hc base hb hentry
  exact upper

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d : Fin 2) : Prop where
  prior : Terminal53TwoFifteenRefined.ActualProfile rows base x a b c d
  incoming52 : ∃ s t u v : Fin 19, ∃ g : Fin 2,
    Incoming52Profile rows base s t u v g
  fourth_upper : (rows.getD (base+53) []).getD 3 0≤10
  fourth_nine : (rows.getD (base+53) []).getD 3 0=9
  cut53_four : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4=1
  cut54_four : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4=0
  cut55_four : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=0
  q53 : (rows.getD (base+53) []).take 4=[12,10,2,9]
  q56 : (rows.getD (base+56) []).take 4=[14,12,15,10]
  third57 : (rows.getD (base+57) []).getD 2 0=7

theorem caps_phase53_two_small_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,2]) :
    ∃ x : Fin 19, ∃ a b c d : Fin 2,
      ActualProfile rows base x a b c d := by
  obtain ⟨s,t,u,v,g,inc52,upper⟩ := incoming_data width rows hc base hb hentry
  obtain ⟨x,a,b,c,d,p⟩ :=
    Terminal53TwoFifteenRefined.caps_phase53_two_fifteen_refined_profile
      width rows hc base hb hentry
  have xupper : x.val≤10 := by
    simpa only [p.prior.xval] using upper
  have selected := selected_small x.val a.val b.val c.val d.val _ _ p.selected xupper
  have fourth_nine : (rows.getD (base+53) []).getD 3 0=9 :=
    p.prior.xval.symm.trans selected.1
  have cut53_four : highCarryAt (rows.getD (base+53) [])
      (scalarCarry (base+53)) 4=1 :=
    p.prior.acut.symm.trans selected.2.1
  have cut54_four : highCarryAt (rows.getD (base+54) [])
      (scalarCarry (base+54)) 4=0 :=
    p.prior.bcut.symm.trans selected.2.2.1
  have cut55_four : highCarryAt (rows.getD (base+55) [])
      (scalarCarry (base+55)) 4=0 :=
    p.prior.ccut.symm.trans selected.2.2.2.1
  have q53 : (rows.getD (base+53) []).take 4=[12,10,2,9] := by
    simpa only [selected.1] using p.prior.q53
  have fourth56 : (rows.getD (base+56) []).getD 3 0=10 :=
    (take_value _ _ 4 3 (by decide) p.prior.q56).trans selected.2.2.2.2.1
  have third57 : (rows.getD (base+57) []).getD 2 0=7 :=
    (take_value _ _ 3 2 (by decide) p.prior.q57).trans selected.2.2.2.2.2
  obtain ⟨z55,x55,w56,c55,d56,inc⟩ := p.incoming
  have wten : w56.val=10 := inc.moving.wval.trans fourth56
  have q56 : (rows.getD (base+56) []).take 4=[14,12,15,10] := by
    simpa only [wten] using inc.moving.q56
  exact ⟨x,a,b,c,d,{
    prior := p,
    incoming52 := ⟨s,t,u,v,g,inc52⟩,
    fourth_upper := upper,
    fourth_nine := fourth_nine,
    cut53_four := cut53_four,
    cut54_four := cut54_four,
    cut55_four := cut55_four,
    q53 := q53,
    q56 := q56,
    third57 := third57 }⟩

/-- Original caps/base and the actual53 triple only. The full incoming52
and outgoing53..57 histories yield the existing generic56-ten obstruction. -/
theorem caps_phase53_two_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,2]) : False := by
  obtain ⟨x,a,b,c,d,p⟩ :=
    caps_phase53_two_small_profile width rows hc base hb hentry
  exact Terminal56FifteenTenClosed.caps_phase56_fifteen_ten_excluded
    width rows hc base hb p.q56

#print axioms caps_phase53_two_fourth_upper
#print axioms caps_phase53_two_small_profile
#print axioms caps_phase53_two_excluded
end W20ScalarT240.Terminal53TwoClosed
