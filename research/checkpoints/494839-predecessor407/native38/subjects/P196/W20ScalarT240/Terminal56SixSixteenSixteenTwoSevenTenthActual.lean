import Lean
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenTenthAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenIncomingActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightIncomingActual
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenTenth
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196TwoSevenTenthEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSixthActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoSixth.actual_edge)
private abbrev actual_edge := p196TwoSevenTenthEdge

elab "p196TwoSevenTenthPhase" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSixthActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoSixth.phase_lt)
private abbrev phase_lt := p196TwoSevenTenthPhase

elab "p196TwoSevenTenthForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSixthActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoSixth.actual_forward)
private abbrev actual_forward := p196TwoSevenTenthForward

elab "p196TwoSevenTenthValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSixthActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoSixth.take_value)
private abbrev take_value := p196TwoSevenTenthValue

elab "p196TwoSevenTenthCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSixthActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoSixth.actual_cut)
private abbrev actual_cut := p196TwoSevenTenthCut

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev X (rows : List (List Nat)) (base s i : Nat) : Nat := (Q rows base s).getD i 0
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i
abbrev L (rows : List (List Nat)) (base s i : Nat) : Nat :=
  lowCarryAt (Q rows base s) (leftLow (base+s) (cut (base+s))) i

private theorem extend_observed
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s n : Nat) (hs : s≤69) (hw : n+1≤width)
    (p : List Nat) (hp : (Q rows base s).take n=p) :
    (Q rows base s).take (n+1)=p ++ [X rows base s n] := by
  have ports := edge_ports width (base+s) _ _
    (actual_edge width rows hc _ (phase_lt base s hb hs))
  have index : n<(Q rows base s).length := by rw [ports.1]; omega
  rw [take_succ_getD _ n index,hp]

theorem caps_phase52_tenth_nine_width_eleven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw10 : 10≤width) (htenth : X rows base 52 9=9) : 11≤width := by
  by_cases wide : 11≤width
  · exact wide
  · have widthTen : width=10 := by omega
    subst width
    have physical := caps_scalar_tail 10 rows hc (base+52)
      (phase_lt base 52 hb (by decide))
    change X rows base 52 9=scalar (base+52) at physical
    rw [htenth] at physical
    exact False.elim (by
      rcases hb with rfl | rfl | rfl
      · change (9 : Nat)=2 at physical
        omega
      · change (9 : Nat)=8 at physical
        omega
      · change (9 : Nat)=14 at physical
        omega)

structure ColumnProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (v : Fin 10) (e a b c : Fin 2) : Prop where
  prior : Terminal56SixSixteenSixteenTwoSevenIncoming.OriginalProfile width rows base
  width_eleven : 11≤width
  vval : v.val=X rows base 52 10
  ecut : e.val=H rows base 52 11
  acut : a.val=H rows base 53 10
  bcut : b.val=H rows base 54 10
  ccut : c.val=H rows base 55 10
  q52 : (Q rows base 52).take 11=(Q rows base 52).take 10 ++ [v.val]
  q53 : (Q rows base 53).take 10=[12,10,5,6,7,6,4,10,7,X rows base 53 9]
  q54 : (Q rows base 54).take 10=[5,1,11,12,14,12,9,0,16,X rows base 54 9]
  q55 : (Q rows base 55).take 10=[7,6,3,5,8,8,2,10,7,X rows base 55 9]
  image52 : X rows base 53 9=tenth53 v.val
  image53 : (Q rows base 54).take 10=
    (step 53 [12,10,5,6,7,6,4,10,7,X rows base 53 9] a.val).take 10
  image54 : (Q rows base 55).take 10=
    (step 54 [5,1,11,12,14,12,9,0,16,X rows base 54 9] b.val).take 10
  formula54 : X rows base 54 9=tenth54 (X rows base 53 9) a.val
  formula55 : X rows base 55 9=tenth55 (X rows base 54 9) b.val
  cut52_ten : (v.val+e.val)/10=0
  cut53_nine : (X rows base 53 9+a.val)/10=1
  cut54_nine : H rows base 54 9=(X rows base 54 9+b.val)/10
  cut55_nine : (X rows base 55 9+c.val)/10=1
  selected : SourcePorts v.val (X rows base 53 9) a.val
    (H rows base 54 9) (X rows base 55 9) c.val

private theorem caps_tenth_column_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal56SixSixteenSixteenTwoSevenIncoming.OriginalProfile width rows base) :
    ∃ (v : Fin 10) (e a b c : Fin 2), ColumnProfile width rows base v e a b c := by
  have hw11 := caps_phase52_tenth_nine_width_eleven
    width rows hc base hb prior.width_ten prior.incoming.tenth52
  have hw10 : 10≤width := by omega
  have ports52 := edge_ports width (base+52) _ _
    (actual_edge width rows hc _ (phase_lt base 52 hb (by decide)))
  have index10 : 10<(Q rows base 52).length := by rw [ports52.1]; omega
  have index9 : 9<(Q rows base 52).length := by omega
  have index8 : 8<(Q rows base 52).length := by omega
  have low9 : L rows base 52 9=1 := by
    rw [lowCarryAt_succ _ _ 8 index8,prior.incoming.ninth52]
    have bound := ports52.2.2.2.1 8
    omega
  have low10 : L rows base 52 10=1 := by
    rw [lowCarryAt_succ _ _ 9 index9,prior.incoming.tenth52,low9]
  have cut52 : (X rows base 52 10+H rows base 52 11)/10=0 :=
    (highCarryAt_eq (Q rows base 52) (scalarCarry (base+52)) 10 index10).symm.trans
      prior.incoming.cut52_ten
  let e : Fin 2 := ⟨H rows base 52 11,Nat.lt_succ_of_le (ports52.2.2.2.2.1 11)⟩
  let v : Fin 10 := ⟨X rows base 52 10,by omega⟩
  have image52 := Terminal56SixSixteenSixteenTwoEightIncoming.caps_moving52_reflected
    width rows hc base hb 9 (by omega)
  change X rows base 53 9=(X rows base 52 10+L rows base 52 10)%10+
    (X rows base 52 9+(X rows base 52 10+H rows base 52 11)/10)%10 at image52
  rw [low10,prior.incoming.tenth52,cut52] at image52
  change X rows base 53 9=tenth53 v.val at image52
  have q52 : (Q rows base 52).take 11=(Q rows base 52).take 10 ++ [v.val] := by
    exact extend_observed width rows hc base hb 52 10 (by decide) hw11 _ rfl
  obtain ⟨a0,b0,c0,d0,e0,f0,g0,h0,i0,j0,k0,old⟩ := prior.columns
  have old53 : (Q rows base 53).take 9=[12,10,5,6,7,6,4,10,7] := by
    simpa only [prior.ninth53] using old.q53
  have old54 : (Q rows base 54).take 9=[5,1,11,12,14,12,9,0,16] := by
    simpa only [prior.ninth54] using old.q54
  have old55 : (Q rows base 55).take 9=[7,6,3,5,8,8,2,10,7] := by
    simpa only [prior.ninth55] using old.q55
  have q53 : (Q rows base 53).take 10=[12,10,5,6,7,6,4,10,7,X rows base 53 9] := by
    simpa only using extend_observed width rows hc base hb 53 9 (by decide) hw10 _ old53
  have q54 : (Q rows base 54).take 10=[5,1,11,12,14,12,9,0,16,X rows base 54 9] := by
    simpa only using extend_observed width rows hc base hb 54 9 (by decide) hw10 _ old54
  have q55 : (Q rows base 55).take 10=[7,6,3,5,8,8,2,10,7,X rows base 55 9] := by
    simpa only using extend_observed width rows hc base hb 55 9 (by decide) hw10 _ old55
  obtain ⟨a,acut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 10 (by decide) hw10 10 (by decide)
  have image53 : (Q rows base 54).take 10=
      (step 53 [12,10,5,6,7,6,4,10,7,X rows base 53 9] a.val).take 10 := by
    simpa only [forwardPrefix,q53] using out53
  have formula54 : X rows base 54 9=tenth54 (X rows base 53 9) a.val :=
    (take_value _ _ 10 9 (by decide) image53).trans
      (tenth54_image (X rows base 53 9) a.val)
  obtain ⟨b,bcut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 10 (by decide) hw10 10 (by decide)
  have image54 : (Q rows base 55).take 10=
      (step 54 [5,1,11,12,14,12,9,0,16,X rows base 54 9] b.val).take 10 := by
    simpa only [forwardPrefix,q54] using out54
  have formula55 : X rows base 55 9=tenth55 (X rows base 54 9) b.val :=
    (take_value _ _ 10 9 (by decide) image54).trans
      (tenth55_image (X rows base 54 9) b.val)
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc _ (phase_lt base 55 hb (by decide)))
  let c : Fin 2 := ⟨H rows base 55 10,Nat.lt_succ_of_le (ports55.2.2.2.2.1 10)⟩
  have ccut : c.val=H rows base 55 10 := rfl
  have cut53 : (X rows base 53 9+a.val)/10=1 :=
    (actual_cut width rows hc (base+53) (phase_lt base 53 hb (by decide))
      9 hw10 _ q53 a acut).symm.trans prior.cut53_nine
  have cut54 : H rows base 54 9=(X rows base 54 9+b.val)/10 :=
    actual_cut width rows hc (base+54) (phase_lt base 54 hb (by decide))
      9 hw10 _ q54 b bcut
  have cut55 : (X rows base 55 9+c.val)/10=1 :=
    (actual_cut width rows hc (base+55) (phase_lt base 55 hb (by decide))
      9 hw10 _ q55 c ccut).symm.trans prior.cut55_nine
  have picked0 := source_ports v a b c (X rows base 53 9) (X rows base 54 9)
    (X rows base 55 9) image52 formula54 formula55 cut53 cut55
  have picked : SourcePorts v.val (X rows base 53 9) a.val
      (H rows base 54 9) (X rows base 55 9) c.val := by
    rw [cut54]
    exact picked0
  exact ⟨v,e,a,b,c,{
    prior := prior
    width_eleven := hw11
    vval := rfl
    ecut := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    q52 := q52
    q53 := q53
    q54 := q54
    q55 := q55
    image52 := image52
    image53 := image53
    image54 := image54
    formula54 := formula54
    formula55 := formula55
    cut52_ten := cut52
    cut53_nine := cut53
    cut54_nine := cut54
    cut55_nine := cut55
    selected := picked
  }⟩

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenSixteenTwoSevenIncoming.OriginalProfile width rows base
  columns : ∃ (v : Fin 10) (e a b c : Fin 2), ColumnProfile width rows base v e a b c
  width_eleven : 11≤width
  selected : SourcePorts (X rows base 52 10) (X rows base 53 9) (H rows base 53 10)
    (H rows base 54 9) (X rows base 55 9) (H rows base 55 10)
  eleventh52 : X rows base 52 10∈[1,2,3,4,5,6,7,8]
  tenth53 : X rows base 53 9∈[11,12,13,14,15,16,17,18]
  tenth55 : X rows base 55 9∈[9,10,11,12,13,14,15]

theorem caps_phase56_six_sixteen_sixteen_two_seven_tenth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)
    (hTwo : X rows base 55 6=2) (hSeven : X rows base 61 5=7) :
    OriginalProfile width rows base := by
  have prior := Terminal56SixSixteenSixteenTwoSevenIncoming.caps_phase56_six_sixteen_sixteen_two_seven_incoming_profile
    width rows hc base hb h56 h16 hSixteen hTwo hSeven
  obtain ⟨v,e,a,b,c,columns⟩ := caps_tenth_column_profile width rows hc base hb prior
  have selected : SourcePorts (X rows base 52 10) (X rows base 53 9) (H rows base 53 10)
      (H rows base 54 9) (X rows base 55 9) (H rows base 55 10) := by
    simpa only [columns.vval,columns.acut,columns.ccut] using columns.selected
  have values := source_values _ _ _ _ _ _ selected
  exact {
    prior := prior
    columns := ⟨v,e,a,b,c,columns⟩
    width_eleven := columns.width_eleven
    selected := selected
    eleventh52 := values.1
    tenth53 := values.2.1
    tenth55 := values.2.2 }

theorem caps_phase56_six_sixteen_sixteen_two_seven_tenth_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)
    (hTwo : X rows base 55 6=2) (hSeven : X rows base 61 5=7) :
    (X rows base 53 9=14 → H rows base 53 10=0) ∧
    (X rows base 53 9=15 → H rows base 53 10=1) ∧
    (X rows base 55 9=9 → H rows base 55 10=1) := by
  have p := caps_phase56_six_sixteen_sixteen_two_seven_tenth_profile
    width rows hc base hb h56 h16 hSixteen hTwo hSeven
  exact ⟨source_fourteen _ _ _ _ _ _ p.selected,
    source_fifteen _ _ _ _ _ _ p.selected,source_nine _ _ _ _ _ _ p.selected⟩

#print axioms caps_phase52_tenth_nine_width_eleven
#print axioms caps_phase56_six_sixteen_sixteen_two_seven_tenth_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_seven_tenth_ports

end W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenTenth
