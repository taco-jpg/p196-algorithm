import Lean
import P196.W20ScalarT240.Terminal57SevenThirteenActual
import P196.W20ScalarT240.Terminal56FifteenProfileActual
import P196.W20ScalarT240.Terminal53TwoFourthActual

namespace W20ScalarT240.Terminal57SevenSix
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SevenSixEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.actual_edge)
private abbrev actual_edge := p196SevenSixEdge
elab "p196SevenSixExtend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.take_succ_getD)
private abbrev take_succ_getD := p196SevenSixExtend
elab "p196SevenSixValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.take_value)
private abbrev take_value := p196SevenSixValue
elab "p196SevenSixForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53TwoFourthActual
    `W20ScalarT240.Terminal53TwoFourth.actual_forward)
private abbrev actual_forward := p196SevenSixForward

/-- Coordinates: fourth57, cut57four, second61, third61, cut61three, cut65two. -/
def Selected (x a y z e t : Nat) : Prop :=
  (x,a,y,z,e,t)∈[(3,0,6,4,0,0),(4,0,6,8,1,0),
    (7,1,6,4,0,0),(8,1,6,8,1,0)]

private theorem fifth_image_upper (w p a : Nat)
    (hw : w=1 ∨ w=10) (hp : p≤18) (ha : a≤1) :
    ((step 56 [14,12,15,w,p] a).take 4).getD 3 0≤11 := by
  have hq : (p+a)/10≤1 := by omega
  rcases hw with rfl | rfl
  · change p%10+(1+(p+a)/10)%10≤11
    have hm := Nat.mod_lt p (by decide : 0<10)
    have hs : (1+(p+a)/10)%10≤2 := by omega
    omega
  · change (p+1)%10+(10+(p+a)/10)%10≤11
    have hm := Nat.mod_lt (p+1) (by decide : 0<10)
    have hs : (10+(p+a)/10)%10≤1 := by omega
    omega

private theorem filter_selected (x a y z e t : Nat)
    (h : Terminal57SevenThirteen.Selected x a y z e t) (upper : x≤11) :
    Selected x a y z e t := by
  simp only [Terminal57SevenThirteen.Selected,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals simp_all [Selected]

private theorem selected_values (x a y z e t : Nat)
    (h : Selected x a y z e t) : y=6 ∧ z∈[4,8] := by
  simp only [Selected,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals exact ⟨rfl,by decide⟩

structure MovingProfile (rows : List (List Nat)) (base : Nat)
    (w p : Fin 19) (d k : Fin 2) : Prop where
  prior : ∃ z : Fin 10, ∃ u : Fin 19, ∃ e : Fin 2,
    Terminal56FifteenProfile.IncomingProfile rows base z u w e d
  source_w : w.val=1 ∨ w.val=10
  pval : p.val=(rows.getD (base+56) []).getD 4 0
  dcut : d.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4
  kcut : k.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 5
  linked_cut : d.val=(p.val+k.val)/10
  q56 : (rows.getD (base+56) []).take 5=[14,12,15,w.val,p.val]
  q57 : (rows.getD (base+57) []).take 4=
    (step 56 [14,12,15,w.val,p.val] k.val).take 4
  fourth57_upper : (rows.getD (base+57) []).getD 3 0≤11

theorem caps_phase56_fifteen_seven_moving_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry56 : (rows.getD (base+56) []).take 3=[14,12,15])
    (entry57 : (rows.getD (base+57) []).take 3=[8,9,7]) :
    ∃ w p : Fin 19, ∃ d k : Fin 2, MovingProfile rows base w p d k := by
  obtain ⟨z,u,w,e,d,inc⟩ :=
    Terminal56FifteenProfile.caps_phase56_fifteen_incoming_profile
      width rows hc base hb entry56
  have seven : (rows.getD (base+57) []).getD 2 0=7 :=
    take_value _ _ 3 2 (by decide) entry57
  have source_w : w.val=1 ∨ w.val=10 := by
    have h := inc.moving.selection
    simp only [Terminal56FifteenProfile.MovingSelection,List.mem_cons,
      List.not_mem_nil,or_false,Prod.mk.injEq] at h
    omega
  have hw5 := caps_width_five width rows hc
  have ports56 := edge_ports width (base+56) _ _
    (actual_edge width rows hc (base+56) (by omega))
  let pv := (rows.getD (base+56) []).getD 4 0
  have raw56 : (rows.getD (base+56) []).take 5=
      [14,12,15,w.val,pv] := by
    calc
      _ = (rows.getD (base+56) []).take 4 ++ [pv] :=
        take_succ_getD _ 4 (by rw [ports56.1]; omega)
      _ = [14,12,15,w.val,pv] :=
        congrArg (fun q : List Nat => q ++ [pv]) inc.moving.q56
  have pb : pv≤18 := ports56.2.2.1 pv
    (List.mem_of_mem_take (by rw [raw56]; simp))
  let p : Fin 19 := ⟨pv,Nat.lt_succ_of_le pb⟩
  have q56 : (rows.getD (base+56) []).take 5=
      [14,12,15,w.val,p.val] := raw56
  obtain ⟨k,kcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 5 (by decide) hw5 4 (by decide)
  have q57 : (rows.getD (base+57) []).take 4=
      (step 56 [14,12,15,w.val,p.val] k.val).take 4 := by
    simpa only [q56] using out56
  have link := highCarryAt_eq (rows.getD (base+56) []) (scalarCarry (base+56)) 4
    (by rw [ports56.1]; omega)
  rw [take_value _ _ 5 4 (by decide) q56,←kcut] at link
  change highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4=
    (p.val+k.val)/10 at link
  have upper : (rows.getD (base+57) []).getD 3 0≤11 := by
    rw [take_value _ _ 4 3 (by decide) q57]
    exact fifth_image_upper w.val p.val k.val source_w
      (Nat.le_of_lt_succ p.isLt) (Nat.le_of_lt_succ k.isLt)
  exact ⟨w,p,d,k,{
    prior := ⟨z,u,e,inc⟩,
    source_w := source_w,
    pval := rfl,
    dcut := inc.moving.dcut,
    kcut := kcut,
    linked_cut := inc.moving.dcut.trans link,
    q56 := q56,
    q57 := q57,
    fourth57_upper := upper }⟩

structure ActualProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal57SevenThirteen.ActualProfile rows base
  moving : ∃ w p : Fin 19, ∃ d k : Fin 2, MovingProfile rows base w p d k
  fourth57_upper : (rows.getD (base+57) []).getD 3 0≤11
  selected : Selected ((rows.getD (base+57) []).getD 3 0)
    (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4)
    ((rows.getD (base+61) []).getD 1 0)
    ((rows.getD (base+61) []).getD 2 0)
    (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3)
    (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 2)
  second61 : (rows.getD (base+61) []).getD 1 0=6
  third61 : (rows.getD (base+61) []).getD 2 0∈[4,8]

theorem profile_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry56 : (rows.getD (base+56) []).take 3=[14,12,15])
    (entry57 : (rows.getD (base+57) []).take 3=[8,9,7])
    (prior : Terminal57SevenThirteen.ActualProfile rows base) :
    ActualProfile rows base := by
  obtain ⟨w,p,d,k,moving⟩ := caps_phase56_fifteen_seven_moving_profile
    width rows hc base hb entry56 entry57
  have selected := filter_selected _ _ _ _ _ _ prior.selected moving.fourth57_upper
  have values := selected_values _ _ _ _ _ _ selected
  exact {
    prior := prior,
    moving := ⟨w,p,d,k,moving⟩,
    fourth57_upper := moving.fourth57_upper,
    selected := selected,
    second61 := values.1,
    third61 := values.2 }

theorem caps_phase57_seven_six_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry56 : (rows.getD (base+56) []).take 3=[14,12,15])
    (entry57 : (rows.getD (base+57) []).take 3=[8,9,7]) :
    ActualProfile rows base :=
  profile_refined width rows hc base hb entry56 entry57
    (Terminal57SevenThirteen.caps_phase57_seven_thirteen_profile
      width rows hc base hb entry57)

#print axioms caps_phase56_fifteen_seven_moving_profile
#print axioms profile_refined
#print axioms caps_phase57_seven_six_profile
end W20ScalarT240.Terminal57SevenSix
