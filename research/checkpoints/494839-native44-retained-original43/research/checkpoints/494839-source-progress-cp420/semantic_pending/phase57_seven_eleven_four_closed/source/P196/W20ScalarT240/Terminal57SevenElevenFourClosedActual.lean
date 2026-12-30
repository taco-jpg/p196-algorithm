import Lean
import P196.W20ScalarT240.Terminal57SevenElevenFourClosedAlgebra
import P196.W20ScalarT240.Terminal57SevenElevenEightClosedActual

namespace W20ScalarT240.Terminal57SevenElevenFourClosed
open ColumnNormalization Terminal76Boundary
open Terminal56SixSixteenSixteenTwoEightIncoming
open Terminal57SevenElevenEightClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SevenElevenFourEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.actual_edge)
private abbrev actual_edge := p196SevenElevenFourEdge
elab "p196SevenElevenFourValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.take_value)
private abbrev take_value := p196SevenElevenFourValue
elab "p196SevenElevenFourExtend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.take_succ_getD)
private abbrev take_succ_getD := p196SevenElevenFourExtend
elab "p196SevenElevenFourBound" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53IncomingBoundsActual
    `W20ScalarT240.Terminal53IncomingBounds.getD_bound)
private abbrev getD_bound := p196SevenElevenFourBound
elab "p196SevenElevenFourForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53TwoFourthActual
    `W20ScalarT240.Terminal53TwoFourth.actual_forward)
private abbrev actual_forward := p196SevenElevenFourForward

private theorem phase_edge
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤56) :
    edgeB width (base+s) (Q rows base s) (Q rows base (s+1))=true := by
  have ht : base+s<240 := by omega
  have hn : base+s+1<240 := by omega
  have he := actual_edge width rows hc (base+s) ht
  rw [Nat.mod_eq_of_lt hn] at he
  simpa only [Nat.add_assoc] using he

private theorem extend_five (q prefix : List Nat) (hw : 6≤q.length)
    (entry : q.take 5=prefix) :
    q.take 6=prefix ++ [q.getD 5 0] := by
  calc
    _ = q.take 5 ++ [q.getD 5 0] := take_succ_getD q 5 (by omega)
    _ = prefix ++ [q.getD 5 0] := congrArg (fun s => s ++ [q.getD 5 0]) entry

structure IncomingProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (s t u v w : Fin 19) (d e : Fin 2) : Prop where
  prior : Terminal57SevenElevenEightClosed.IncomingProfile width rows base s t u v d
  entry53 : (Q rows base 53).take 5=[12,14,12,11,13]
  width_six : 6≤width
  wval : w.val=(Q rows base 52).getD 5 0
  ecut : e.val=H rows base 52 6
  linked52_five : d.val=(w.val+e.val)/10
  low52_five : L rows base 52 5=(v.val+L rows base 52 4)/10
  image53_fifth : (Q rows base 53).getD 4 0=
    (w.val+(v.val+L rows base 52 4)/10)%10+(v.val+(w.val+e.val)/10)%10
  source_sixth52 : w.val=8 ∨ w.val=17
  boundary : width=6 → base=80 ∧ (Q rows base 53).getD 5 0=16
  interior : 7≤width →
    H rows base 52 6=((Q rows base 52).getD 6 0+H rows base 52 7)/10 ∧
    (Q rows base 53).getD 5 0=
      ((Q rows base 52).getD 6 0+L rows base 52 6)%10+(w.val+e.val)%10
  sixth53_lower : 7≤(Q rows base 53).getD 5 0

theorem caps_phase53_twelve_eleven_thirteen_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 53).take 5=[12,14,12,11,13]) :
    ∃ s t u v w : Fin 19, ∃ d e : Fin 2,
      IncomingProfile width rows base s t u v w d e := by
  have entry4 : (Q rows base 53).take 4=[12,14,12,11] := by
    simpa only [List.take_take] using congrArg (List.take 4) entry
  have value53 : (Q rows base 53).getD 4 0=13 :=
    take_value _ _ 5 4 (by decide) entry
  obtain ⟨s,t,u,v,d,prior⟩ :=
    Terminal57SevenElevenEightClosed.caps_phase53_twelve_eleven_fifth_profile
      width rows hc base hb entry4
  have hw5 := prior.width_five
  have hw6 : 6≤width := by
    by_cases hw : width=5
    · have last := (prior.boundary hw).2
      omega
    · omega
  have ports52 := edge_ports width (base+52) _ _
    (phase_edge width rows hc base hb 52 (by decide))
  let w : Fin 19 := ⟨(Q rows base 52).getD 5 0,by
    have bound := getD_bound (Q rows base 52) 5 ports52.2.2.1
    omega⟩
  let e : Fin 2 := ⟨H rows base 52 6,by
    have bound := ports52.2.2.2.2.1 6
    change H rows base 52 6≤1 at bound
    omega⟩
  have wval : w.val=(Q rows base 52).getD 5 0 := rfl
  have ecut : e.val=H rows base 52 6 := rfl
  have linked : d.val=(w.val+e.val)/10 := by
    calc
      d.val = H rows base 52 5 := prior.prior.prior.dcut
      _ = (w.val+e.val)/10 := by
        simpa only [wval,ecut] using (prior.interior hw6).1
  have low5 : L rows base 52 5=(v.val+L rows base 52 4)/10 := by
    have hi : 4<(Q rows base 52).length := by rw [ports52.1]; omega
    have low := lowCarryAt_succ (Q rows base 52) (leftLow (base+52) (cut (base+52))) 4 hi
    change L rows base 52 5=
      ((Q rows base 52).getD 4 0+L rows base 52 4)/10 at low
    rw [←prior.prior.prior.vval] at low
    exact low
  have image : (Q rows base 53).getD 4 0=
      (w.val+(v.val+L rows base 52 4)/10)%10+(v.val+(w.val+e.val)/10)%10 := by
    have h := (prior.interior hw6).2
    rw [←wval,low5,linked] at h
    exact h
  have lowBound := ports52.2.2.2.1 4
  change L rows base 52 4≤1 at lowBound
  have selected := incoming_thirteen_sixth v.val w.val e.val (L rows base 52 4)
    prior.source_fifth52 (Nat.le_of_lt_succ w.isLt) (Nat.le_of_lt_succ e.isLt)
    lowBound (image.symm.trans value53)
  have values : (Q rows base 52).getD 5 0=8 ∨
      (Q rows base 52).getD 5 0=17 := by
    simpa only [wval] using selected
  have boundary : width=6 → base=80 ∧ (Q rows base 53).getD 5 0=16 := by
    intro hw
    have tail52 := caps_scalar_tail width rows hc (base+52) (by omega)
    have tail53 := caps_scalar_tail width rows hc (base+53) (by omega)
    change (Q rows base 52).getD (width-1) 0=scalar (base+52) at tail52
    change (Q rows base 53).getD (width-1) 0=scalar (base+53) at tail53
    rw [hw] at tail52 tail53
    rcases hb with rfl | rfl | rfl
    · change (Q rows 0 52).getD 5 0=2 at tail52
      omega
    · change (Q rows 80 53).getD 5 0=16 at tail53
      exact ⟨rfl,tail53⟩
    · change (Q rows 160 52).getD 5 0=14 at tail52
      omega
  have interior : 7≤width →
      H rows base 52 6=((Q rows base 52).getD 6 0+H rows base 52 7)/10 ∧
      (Q rows base 53).getD 5 0=
        ((Q rows base 52).getD 6 0+L rows base 52 6)%10+(w.val+e.val)%10 := by
    intro hw7
    have hi : 6<(Q rows base 52).length := by rw [ports52.1]; omega
    have linked6 := highCarryAt_eq (Q rows base 52) (scalarCarry (base+52)) 6 hi
    change H rows base 52 6=
      ((Q rows base 52).getD 6 0+H rows base 52 7)/10 at linked6
    have reflected := caps_moving52_reflected width rows hc base hb 5 (by omega)
    change (Q rows base 53).getD 5 0=
      ((Q rows base 52).getD 6 0+L rows base 52 6)%10+
        ((Q rows base 52).getD 5 0+
          ((Q rows base 52).getD 6 0+H rows base 52 7)/10)%10 at reflected
    rw [←linked6,←ecut,←wval] at reflected
    exact ⟨linked6,reflected⟩
  have lower : 7≤(Q rows base 53).getD 5 0 := by
    by_cases hw : width=6
    · have last := (boundary hw).2
      omega
    · have hw7 : 7≤width := by omega
      rw [(interior hw7).2]
      exact reflected_sixth_lower w.val _ _ e.val selected (Nat.le_of_lt_succ e.isLt)
  exact ⟨s,t,u,v,w,d,e,{
    prior := prior
    entry53 := entry
    width_six := hw6
    wval := wval
    ecut := ecut
    linked52_five := linked
    low52_five := low5
    image53_fifth := image
    source_sixth52 := selected
    boundary := boundary
    interior := interior
    sixth53_lower := lower }⟩

theorem caps_phase53_twelve_eleven_thirteen_sixth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 53).take 5=[12,14,12,11,13]) :
    7≤(Q rows base 53).getD 5 0 := by
  obtain ⟨s,t,u,v,w,d,e,p⟩ :=
    caps_phase53_twelve_eleven_thirteen_sixth_profile width rows hc base hb entry
  exact p.sixth53_lower

/-- Generic actual zero-gate obstruction; no phase57 or old cut4 premise. -/
theorem caps_phase53_twelve_eleven_thirteen_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry53 : (Q rows base 53).take 5=[12,14,12,11,13])
    (entry54 : (Q rows base 54).take 5=[5,10,6,4,7])
    (cut53 : H rows base 53 5=0) (cut55 : H rows base 55 5=0) : False := by
  obtain ⟨s,t,u,v,w,d,e,inc⟩ :=
    caps_phase53_twelve_eleven_thirteen_sixth_profile width rows hc base hb entry53
  have hw := inc.width_six
  have ports53 := edge_ports width (base+53) _ _
    (phase_edge width rows hc base hb 53 (by decide))
  have ports54 := edge_ports width (base+54) _ _
    (phase_edge width rows hc base hb 54 (by decide))
  have ports55 := edge_ports width (base+55) _ _
    (phase_edge width rows hc base hb 55 (by decide))
  have q53 : (Q rows base 53).take 6=
      [12,14,12,11,13,(Q rows base 53).getD 5 0] :=
    extend_five _ _ (by rw [ports53.1]; exact hw) entry53
  have q54 : (Q rows base 54).take 6=
      [5,10,6,4,7,(Q rows base 54).getD 5 0] :=
    extend_five _ _ (by rw [ports54.1]; exact hw) entry54
  obtain ⟨a,acut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 6 (by decide) hw 6 (by decide)
  obtain ⟨b,bcut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 6 (by decide) hw 6 (by decide)
  let c : Fin 2 := ⟨H rows base 55 6,by
    have bound := ports55.2.2.2.2.1 6
    change H rows base 55 6≤1 at bound
    omega⟩
  have ccut : c.val=H rows base 55 6 := rfl
  have image53 : (Q rows base 54).take 6=
      (step 53 [12,14,12,11,13,(Q rows base 53).getD 5 0] a.val).take 6 := by
    simpa only [q53] using out53
  have image54 : (Q rows base 55).take 6=
      (step 54 [5,10,6,4,7,(Q rows base 54).getD 5 0] b.val).take 6 := by
    simpa only [q54] using out54
  have sixth54 : (Q rows base 54).getD 5 0=next54 ((Q rows base 53).getD 5 0) a.val :=
    (take_value _ _ 6 5 (by decide) image53).trans (sixth54_image _ _)
  have sixth55 : (Q rows base 55).getD 5 0=late55 ((Q rows base 54).getD 5 0) b.val :=
    (take_value _ _ 6 5 (by decide) image54).trans (sixth55_image _ _)
  have source : ((Q rows base 53).getD 5 0+a.val)/10=0 := by
    have hi : 5<(Q rows base 53).length := by rw [ports53.1]; omega
    have linked := highCarryAt_eq (Q rows base 53) (scalarCarry (base+53)) 5 hi
    change H rows base 53 5=
      ((Q rows base 53).getD 5 0+H rows base 53 6)/10 at linked
    rw [cut53,←acut] at linked
    exact linked.symm
  have target : (late55 (next54 ((Q rows base 53).getD 5 0) a.val) b.val+c.val)/10=0 := by
    have hi : 5<(Q rows base 55).length := by rw [ports55.1]; omega
    have linked := highCarryAt_eq (Q rows base 55) (scalarCarry (base+55)) 5 hi
    change H rows base 55 5=
      ((Q rows base 55).getD 5 0+H rows base 55 6)/10 at linked
    rw [cut55,←ccut,sixth55,sixth54] at linked
    exact linked.symm
  exact zero_contradiction ((Q rows base 53).getD 5 0) a.val b.val c.val
    inc.sixth53_lower (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)
    (Nat.le_of_lt_succ c.isLt) source target

theorem profile_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (a b c d : Fin 2)
    (p : Terminal57SevenElevenEightClosed.NextProfile width rows base a b c d)
    (four : (Q rows base 57).getD 3 0=4) : False := by
  have middle := p.linked55
  rw [p.fifth55,p.fifth54] at middle
  have last := p.fourth57.symm.trans four
  rw [p.fifth56,p.fifth55,p.fifth54] at last
  have ports := four_ports ((Q rows base 53).getD 4 0) a.val b.val c.val d.val
    p.fifth53_upper (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)
    (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt) p.linked53 middle last
  rcases ports with ⟨z13,a0,c0,u7,_v11,_w3⟩
  have q53 : (Q rows base 53).take 5=[12,14,12,11,13] := by
    simpa only [z13] using p.q53
  have value54 : (Q rows base 54).getD 4 0=7 := p.fifth54.trans u7
  have q54 : (Q rows base 54).take 5=[5,10,6,4,7] := by
    simpa only [value54] using p.q54
  exact caps_phase53_twelve_eleven_thirteen_zero_excluded width rows hc base hb
    q53 q54 (p.acut.symm.trans a0) (p.ccut.symm.trans c0)

theorem caps_phase57_seven_fourth_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry57 : (Q rows base 57).take 3=[8,9,7])
    (four : (Q rows base 57).getD 3 0=4) : False := by
  obtain ⟨a,b,c,d,p⟩ :=
    Terminal57SevenElevenEightClosed.caps_phase57_seven_eleven_next_profile
      width rows hc base hb entry57
  exact profile_four_excluded width rows hc base hb a b c d p four

def Selected (x a y z e t : Nat) : Prop :=
  (x,a,y,z,e,t)∈[(3,0,6,4,0,0),(7,1,6,4,0,0)]

private theorem without_four (x a y z e t : Nat)
    (prior : Terminal57SevenElevenEightClosed.Selected x a y z e t)
    (nfour : x≠4) : Selected x a y z e t := by
  simp only [Terminal57SevenElevenEightClosed.Selected,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at prior
  simp only [Selected,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  omega

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal57SevenElevenEightClosed.ActualProfile width rows base
  selected : Selected ((Q rows base 57).getD 3 0)
    (H rows base 57 4) ((Q rows base 61).getD 1 0)
    ((Q rows base 61).getD 2 0) (H rows base 61 3) (H rows base 65 2)
  fourth57 : (Q rows base 57).getD 3 0∈[3,7]
  future61 : (Q rows base 61).getD 1 0=6 ∧
    (Q rows base 61).getD 2 0=4 ∧ H rows base 61 3=0 ∧ H rows base 65 2=0

theorem caps_phase57_seven_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry57 : (Q rows base 57).take 3=[8,9,7]) :
    ActualProfile width rows base := by
  have prior := Terminal57SevenElevenEightClosed.caps_phase57_seven_refined_profile
    width rows hc base hb entry57
  have nfour : (Q rows base 57).getD 3 0≠4 :=
    fun four => caps_phase57_seven_fourth_four_excluded width rows hc base hb entry57 four
  have selected := without_four _ _ _ _ _ _ prior.selected nfour
  have values : (Q rows base 57).getD 3 0∈[3,7] := by
    have h := selected
    simp only [Selected,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have future : (Q rows base 61).getD 1 0=6 ∧
      (Q rows base 61).getD 2 0=4 ∧ H rows base 61 3=0 ∧ H rows base 65 2=0 := by
    have h := selected
    simp only [Selected,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    omega
  exact ⟨prior,selected,values,future⟩

theorem caps_phase57_seven_fourth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry57 : (Q rows base 57).take 3=[8,9,7]) :
    (Q rows base 57).getD 3 0∈[3,7] :=
  (caps_phase57_seven_refined_profile width rows hc base hb entry57).fourth57

theorem caps_phase57_seven_sixty_one_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry57 : (Q rows base 57).take 3=[8,9,7]) :
    (Q rows base 61).getD 1 0=6 ∧ (Q rows base 61).getD 2 0=4 ∧
      H rows base 61 3=0 ∧ H rows base 65 2=0 :=
  (caps_phase57_seven_refined_profile width rows hc base hb entry57).future61

#print axioms caps_phase53_twelve_eleven_thirteen_sixth_profile
#print axioms caps_phase53_twelve_eleven_thirteen_sixth_lower
#print axioms caps_phase53_twelve_eleven_thirteen_zero_excluded
#print axioms profile_four_excluded
#print axioms caps_phase57_seven_fourth_four_excluded
#print axioms caps_phase57_seven_refined_profile
#print axioms caps_phase57_seven_fourth_values
#print axioms caps_phase57_seven_sixty_one_ports
end W20ScalarT240.Terminal57SevenElevenFourClosed
