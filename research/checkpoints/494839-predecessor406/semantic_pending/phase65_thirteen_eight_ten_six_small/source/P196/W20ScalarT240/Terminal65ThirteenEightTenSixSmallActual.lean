import Lean
import P196.W20ScalarT240.Terminal65ThirteenEightTenSixSmallAlgebra
import P196.W20ScalarT240.Terminal65ThirteenEightTenSixHighActual

namespace W20ScalarT240.Terminal65ThirteenEightTenSixSmall
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p19665SixPortsEdge
private abbrev phase_lt := p19665SixPortsPhase
private abbrev actual_forward := p19665SixPortsForward
private abbrev take_succ_getD := p19665SixPortsExtend
private abbrev take_value := p19665SixPortsValue
private abbrev actual_cut := p19665SixPortsCut

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev X (rows : List (List Nat)) (base s i : Nat) : Nat := (Q rows base s).getD i 0
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (z : Fin 19) (a b c d : Fin 2) : Prop where
  prior : Terminal65ThirteenEightTenSixHigh.ActualProfile width rows base
  width_six : 6≤width
  zval : z.val=X rows base 65 5
  acut : a.val=H rows base 65 6
  bcut : b.val=H rows base 66 6
  ccut : c.val=H rows base 67 6
  dcut : d.val=H rows base 68 6
  q65 : (Q rows base 65).take 6=[5,13,8,10,6,z.val]
  q66 : (Q rows base 66).take 6=row66 z a
  q67 : (Q rows base 67).take 6=row67 z a b
  q68 : (Q rows base 68).take 6=row68 z a b c
  q69 : (Q rows base 69).take 5=row69 z a b c d
  source_upper : z.val≤11
  source_gate : (z.val+a.val)/10=1
  selected : Result z a b c d
  image69 : X rows base 69 4=
    fifth69 (sixth68 (sixth67 (sixth66 z.val a.val) b.val) c.val) d.val
  fifth_lower : 1≤X rows base 69 4
  fifth_upper : X rows base 69 4≤10

theorem caps_phase65_thirteen_eight_ten_six_small_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 65).take 5=[5,13,8,10,6])
    (upper65 : X rows base 65 5≤11) :
    ∃ z : Fin 19, ∃ a b c d : Fin 2, ActualProfile width rows base z a b c d := by
  have prior := Terminal65ThirteenEightTenSixHigh.caps_phase65_thirteen_eight_ten_six_high_profile
    width rows hc base hb entry
  have hw6 := Terminal65ThirteenEightTenSixPorts.caps_phase65_fifth_six_width_six
    width rows hc base hb entry
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc _ (phase_lt base 65 hb (by decide)))
  let z0 := X rows base 65 5
  have raw65 : (Q rows base 65).take 6=[5,13,8,10,6,z0] := by
    calc
      _ = (Q rows base 65).take 5 ++ [z0] :=
        take_succ_getD _ 5 (by rw [ports65.1]; omega)
      _ = [5,13,8,10,6,z0] := by rw [entry]; rfl
  have zb : z0≤18 := ports65.2.2.1 z0
    (List.mem_of_mem_take (by rw [raw65]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have q65 : (Q rows base 65).take 6=[5,13,8,10,6,z.val] := raw65
  obtain ⟨a,acut,out65⟩ := actual_forward width rows hc base hb
    65 (by decide) 6 (by decide) hw6 6 (by decide)
  have q66 : (Q rows base 66).take 6=row66 z a := by
    simpa only [ActualPrefixForward.forwardPrefix,step,q65,row66] using out65
  obtain ⟨b,bcut,out66⟩ := actual_forward width rows hc base hb
    66 (by decide) 6 (by decide) hw6 6 (by decide)
  have q67 : (Q rows base 67).take 6=row67 z a b := by
    simpa only [ActualPrefixForward.forwardPrefix,step,q66,row67] using out66
  obtain ⟨c,ccut,out67⟩ := actual_forward width rows hc base hb
    67 (by decide) 6 (by decide) hw6 6 (by decide)
  have q68 : (Q rows base 68).take 6=row68 z a b c := by
    simpa only [ActualPrefixForward.forwardPrefix,step,q67,row68] using out67
  obtain ⟨d,dcut,out68⟩ := actual_forward width rows hc base hb
    68 (by decide) 6 (by decide) hw6 5 (by decide)
  have q69 : (Q rows base 69).take 5=row69 z a b c d := by
    simpa only [ActualPrefixForward.forwardPrefix,step,q68,row69] using out68
  have rec65 := actual_cut width rows hc (base+65)
    (phase_lt base 65 hb (by decide)) 5 hw6 _ q65 a acut
  have gate65 : (z.val+a.val)/10=1 := rec65.symm.trans prior.cut65_one
  have upperZ : z.val≤11 := upper65
  have selected := certificate z a b c d upperZ gate65
  have model69 : row69 z a b c d=
      [12,10,1,2,fifth69 (sixth68 (sixth67 (sixth66 z.val a.val) b.val) c.val) d.val] :=
    selected.2.2.2.1
  have image69 : X rows base 69 4=
      fifth69 (sixth68 (sixth67 (sixth66 z.val a.val) b.val) c.val) d.val :=
    take_value _ _ 5 4 (by decide) (q69.trans model69)
  have bound69 := selected_fifth_bounds z a b c d selected
  have actualValue : X rows base 69 4=(row69 z a b c d).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q69
  have lower69 : 1≤X rows base 69 4 := by rw [actualValue]; exact bound69.1
  have upper69 : X rows base 69 4≤10 := by rw [actualValue]; exact bound69.2
  exact ⟨z,a,b,c,d,{
    prior := prior
    width_six := hw6
    zval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q65 := q65
    q66 := q66
    q67 := q67
    q68 := q68
    q69 := q69
    source_upper := upperZ
    source_gate := gate65
    selected := selected
    image69 := image69
    fifth_lower := lower69
    fifth_upper := upper69 }⟩

theorem caps_phase65_thirteen_eight_ten_six_small_future69
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 65).take 5=[5,13,8,10,6])
    (upper65 : X rows base 65 5≤11) :
    (Q rows base 69).take 4=[12,10,1,2] ∧
      1≤X rows base 69 4 ∧ X rows base 69 4≤10 := by
  obtain ⟨z,a,b,c,d,p⟩ := caps_phase65_thirteen_eight_ten_six_small_profile
    width rows hc base hb entry upper65
  exact ⟨p.prior.q69,p.fifth_lower,p.fifth_upper⟩

#print axioms caps_phase65_thirteen_eight_ten_six_small_profile
#print axioms caps_phase65_thirteen_eight_ten_six_small_future69
end W20ScalarT240.Terminal65ThirteenEightTenSixSmall
