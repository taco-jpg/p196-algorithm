import Lean
import P196.W20ScalarT240.Terminal57SevenElevenThreeClosedAlgebra
import P196.W20ScalarT240.Terminal57SevenElevenFourClosedActual
import P196.W20ScalarT240.Terminal57SevenFourthFifthActual

namespace W20ScalarT240.Terminal57SevenElevenThreeClosed
open ColumnNormalization Terminal76Boundary
open Terminal56SixSixteenSixteenTwoEightIncoming
open Terminal57SevenElevenEightClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SevenElevenThreeEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.actual_edge)
private abbrev actual_edge := p196SevenElevenThreeEdge
elab "p196SevenElevenThreeValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.take_value)
private abbrev take_value := p196SevenElevenThreeValue
elab "p196SevenElevenThreeExtend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.take_succ_getD)
private abbrev take_succ_getD := p196SevenElevenThreeExtend
elab "p196SevenElevenThreeBound" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53IncomingBoundsActual
    `W20ScalarT240.Terminal53IncomingBounds.getD_bound)
private abbrev getD_bound := p196SevenElevenThreeBound
elab "p196SevenElevenThreeForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57SevenFourthFifthActual
    `W20ScalarT240.Terminal57SevenFourthFifth.actual_forward)
private abbrev actual_forward := p196SevenElevenThreeForward
elab "p196SevenElevenThreeLaterUpper" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57SevenFourthFifthActual
    `W20ScalarT240.Terminal57SevenFourthFifth.later_upper)
private abbrev later_upper := p196SevenElevenThreeLaterUpper

private theorem phase_edge
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤64) :
    edgeB width (base+s) (Q rows base s) (Q rows base (s+1))=true := by
  have ht : base+s<240 := by omega
  have hn : base+s+1<240 := by omega
  have he := actual_edge width rows hc (base+s) ht
  rw [Nat.mod_eq_of_lt hn] at he
  simpa only [Nat.add_assoc] using he

private theorem extend_four (q prefix : List Nat) (hw : 5≤q.length)
    (entry : q.take 4=prefix) :
    q.take 5=prefix ++ [q.getD 4 0] := by
  calc
    _ = q.take 4 ++ [q.getD 4 0] := take_succ_getD q 4 (by omega)
    _ = prefix ++ [q.getD 4 0] := congrArg (fun s => s ++ [q.getD 4 0]) entry

private theorem extend_five (q prefix : List Nat) (hw : 6≤q.length)
    (entry : q.take 5=prefix) :
    q.take 6=prefix ++ [q.getD 5 0] := by
  calc
    _ = q.take 5 ++ [q.getD 5 0] := take_succ_getD q 5 (by omega)
    _ = prefix ++ [q.getD 5 0] := congrArg (fun s => s ++ [q.getD 5 0]) entry

structure FutureProfile (rows : List (List Nat)) (base : Nat)
    (z : Fin 19) (a b c d : Fin 2) : Prop where
  prior57 : Terminal57SixtyFive.Actual57Profile rows base 9
  later61 : ∃ r : Fin 19, ∃ A B C D : Fin 2,
    Terminal61SixFourFourth.ActualProfile rows base r A B C D
  zval : z.val=(Q rows base 57).getD 4 0
  acut : a.val=H rows base 57 5
  bcut : b.val=H rows base 58 5
  ccut : c.val=H rows base 59 5
  dcut : d.val=H rows base 60 5
  q57 : (Q rows base 57).take 5=[8,9,7,3,z.val]
  q58 : (Q rows base 58).take 5=[16,18,14,6,(Q rows base 58).getD 4 0]
  q59 : (Q rows base 59).take 5=[15,16,14,11,(Q rows base 59).getD 4 0]
  q60 : (Q rows base 60).take 5=[11,14,10,3,(Q rows base 60).getD 4 0]
  entry61 : (Q rows base 61).take 3=[7,6,4]
  image57 : (Q rows base 58).take 5=(step 57 [8,9,7,3,z.val] a.val).take 5
  image58 : (Q rows base 59).take 5=
    (step 58 [16,18,14,6,(Q rows base 58).getD 4 0] b.val).take 5
  image59 : (Q rows base 60).take 5=
    (step 59 [15,16,14,11,(Q rows base 59).getD 4 0] c.val).take 5
  image60 : (Q rows base 61).take 4=
    (step 60 [11,14,10,3,(Q rows base 60).getD 4 0] d.val).take 4
  fifth58 : (Q rows base 58).getD 4 0=late58 z.val a.val
  fifth59 : (Q rows base 59).getD 4 0=late59 ((Q rows base 58).getD 4 0) b.val
  fifth60 : (Q rows base 60).getD 4 0=late60 ((Q rows base 59).getD 4 0) c.val
  fourth61 : (Q rows base 61).getD 3 0=late61 ((Q rows base 60).getD 4 0) d.val
  cut57_four : H rows base 57 4=0
  cut59_four : H rows base 59 4=0
  linked57 : (z.val+a.val)/10=0
  linked59 : ((Q rows base 59).getD 4 0+c.val)/10=0
  upper61 : (Q rows base 61).getD 3 0≤8
  fifth57_zero : z.val=0

theorem caps_phase57_three_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 57).take 4=[8,9,7,3]) :
    ∃ z : Fin 19, ∃ a b c d : Fin 2, FutureProfile rows base z a b c d := by
  have entry3 : (Q rows base 57).take 3=[8,9,7] := by
    simpa only [List.take_take] using congrArg (List.take 3) entry
  have x3 : (Q rows base 57).getD 3 0=3 :=
    take_value _ _ 4 3 (by decide) entry
  have prior := Terminal57SixtyFive.caps_phase57_refined_profile
    width rows hc base hb 9 (Or.inr rfl) entry3
  have selected := prior.selection
  rw [x3] at selected
  have ports : H rows base 57 4=0 ∧
      (Q rows base 61).getD 1 0=6 ∧ (Q rows base 61).getD 2 0=4 := by
    simp only [Terminal57SixtyFive.Selection57,List.mem_cons,
      List.not_mem_nil,or_false,Prod.mk.injEq] at selected
    change highCarryAt (Q rows base 57) (scalarCarry (base+57)) 4=0 ∧
      (Q rows base 61).getD 1 0=6 ∧ (Q rows base 61).getD 2 0=4
    omega
  obtain ⟨x,A,B,C,D,old⟩ := prior.earlier57
  have xv : x.val=3 := old.fourth57_eq.trans x3
  have av : A.val=0 := old.carry57_eq.trans ports.1
  have xe : x=(3 : Fin 19) := Fin.ext xv
  have ae : A=(0 : Fin 2) := Fin.ext av
  have rowsOld := old_three_rows B C D
  have q58four : (Q rows base 58).take 4=[16,18,14,6] := by
    have h := old.prefix58
    rw [xe,ae] at h
    exact h.trans rowsOld.1
  have q59four : (Q rows base 59).take 4=[15,16,14,11] := by
    have h := old.prefix59
    rw [xe,ae] at h
    exact h.trans rowsOld.2.1
  have q60raw : (Q rows base 60).take 4=[11,14,10,3+C.val] := by
    have h := old.prefix60
    rw [xe,ae] at h
    exact h.trans rowsOld.2.2.1
  have q61raw : (Q rows base 61).take 3=[7,6,4+C.val] := by
    have h := old.prefix61
    rw [xe,ae] at h
    exact h.trans rowsOld.2.2.2
  have cv : C.val=0 := by
    have value := take_value _ _ 3 2 (by decide) q61raw
    change (Q rows base 61).getD 2 0=4+C.val at value
    rw [ports.2.2] at value
    omega
  have cut59 : H rows base 59 4=0 := old.carry59_eq.symm.trans cv
  have q60four : (Q rows base 60).take 4=[11,14,10,3] := by
    simpa only [cv,Nat.add_zero] using q60raw
  have entry61 : (Q rows base 61).take 3=[7,6,4] := by
    simpa only [cv,Nat.add_zero] using q61raw
  obtain ⟨r,E,F,G,J,later61⟩ :=
    Terminal61SixFourFourth.caps_phase61_six_four_fourth_profile
      width rows hc base hb entry61
  have finite_upper := later_upper _ _
    (Terminal61SixFourFourth.profile_pairs _ _ _ _ _ _ _ _ later61.scalar)
  have upper61 : (Q rows base 61).getD 3 0≤8 := by
    rw [←later61.rval]
    exact finite_upper
  have hw := caps_width_five width rows hc
  have edge57 := edge_ports width (base+57) _ _ (phase_edge width rows hc base hb 57 (by decide))
  have edge58 := edge_ports width (base+58) _ _ (phase_edge width rows hc base hb 58 (by decide))
  have edge59 := edge_ports width (base+59) _ _ (phase_edge width rows hc base hb 59 (by decide))
  have edge60 := edge_ports width (base+60) _ _ (phase_edge width rows hc base hb 60 (by decide))
  let z : Fin 19 := ⟨(Q rows base 57).getD 4 0,by
    have bound := getD_bound (Q rows base 57) 4 edge57.2.2.1
    omega⟩
  have zval : z.val=(Q rows base 57).getD 4 0 := rfl
  have q57 : (Q rows base 57).take 5=[8,9,7,3,z.val] :=
    extend_four _ _ (by rw [edge57.1]; exact hw) entry
  have q58 : (Q rows base 58).take 5=[16,18,14,6,(Q rows base 58).getD 4 0] :=
    extend_four _ _ (by rw [edge58.1]; exact hw) q58four
  have q59 : (Q rows base 59).take 5=[15,16,14,11,(Q rows base 59).getD 4 0] :=
    extend_four _ _ (by rw [edge59.1]; exact hw) q59four
  have q60 : (Q rows base 60).take 5=[11,14,10,3,(Q rows base 60).getD 4 0] :=
    extend_four _ _ (by rw [edge60.1]; exact hw) q60four
  obtain ⟨a,acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 5 (by decide) hw 5 (by decide)
  obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 5 (by decide) hw 5 (by decide)
  obtain ⟨c,ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 5 (by decide) hw 5 (by decide)
  obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 5 (by decide) hw 4 (by decide)
  have image57 : (Q rows base 58).take 5=(step 57 [8,9,7,3,z.val] a.val).take 5 := by
    change (Q rows base 58).take 5=(step 57 ((Q rows base 57).take 5) a.val).take 5 at out57
    simpa only [q57] using out57
  have image58 : (Q rows base 59).take 5=
      (step 58 [16,18,14,6,(Q rows base 58).getD 4 0] b.val).take 5 := by
    change (Q rows base 59).take 5=(step 58 ((Q rows base 58).take 5) b.val).take 5 at out58
    simpa only [q58] using out58
  have image59 : (Q rows base 60).take 5=
      (step 59 [15,16,14,11,(Q rows base 59).getD 4 0] c.val).take 5 := by
    change (Q rows base 60).take 5=(step 59 ((Q rows base 59).take 5) c.val).take 5 at out59
    simpa only [q59] using out59
  have image60 : (Q rows base 61).take 4=
      (step 60 [11,14,10,3,(Q rows base 60).getD 4 0] d.val).take 4 := by
    change (Q rows base 61).take 4=(step 60 ((Q rows base 60).take 5) d.val).take 4 at out60
    simpa only [q60] using out60
  have f58 : (Q rows base 58).getD 4 0=late58 z.val a.val :=
    (take_value _ _ 5 4 (by decide) image57).trans (fifth58_image _ _)
  have f59 : (Q rows base 59).getD 4 0=late59 ((Q rows base 58).getD 4 0) b.val :=
    (take_value _ _ 5 4 (by decide) image58).trans (fifth59_image _ _)
  have f60 : (Q rows base 60).getD 4 0=late60 ((Q rows base 59).getD 4 0) c.val :=
    (take_value _ _ 5 4 (by decide) image59).trans (fifth60_image _ _)
  have f61 : (Q rows base 61).getD 3 0=late61 ((Q rows base 60).getD 4 0) d.val :=
    (take_value _ _ 4 3 (by decide) image60).trans (fourth61_image _ _)
  have linked57 : (z.val+a.val)/10=0 := by
    have hi : 4<(Q rows base 57).length := by rw [edge57.1]; omega
    have h := highCarryAt_eq (Q rows base 57) (scalarCarry (base+57)) 4 hi
    change H rows base 57 4=((Q rows base 57).getD 4 0+H rows base 57 5)/10 at h
    rw [ports.1,←zval,←acut] at h
    exact h.symm
  have linked59 : ((Q rows base 59).getD 4 0+c.val)/10=0 := by
    have hi : 4<(Q rows base 59).length := by rw [edge59.1]; omega
    have h := highCarryAt_eq (Q rows base 59) (scalarCarry (base+59)) 4 hi
    change H rows base 59 4=((Q rows base 59).getD 4 0+H rows base 59 5)/10 at h
    rw [cut59,←ccut] at h
    exact h.symm
  have middle := linked59
  rw [f59,f58] at middle
  have last := upper61
  rw [f61,f60,f59,f58] at last
  have zero := future_zero z.val a.val b.val c.val d.val
    (Nat.le_of_lt_succ z.isLt) (Nat.le_of_lt_succ a.isLt)
    (Nat.le_of_lt_succ b.isLt) (Nat.le_of_lt_succ c.isLt)
    (Nat.le_of_lt_succ d.isLt) linked57 middle last
  exact ⟨z,a,b,c,d,{
    prior57 := prior
    later61 := ⟨r,E,F,G,J,later61⟩
    zval := zval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q57 := q57
    q58 := q58
    q59 := q59
    q60 := q60
    entry61 := entry61
    image57 := image57
    image58 := image58
    image59 := image59
    image60 := image60
    fifth58 := f58
    fifth59 := f59
    fifth60 := f60
    fourth61 := f61
    cut57_four := ports.1
    cut59_four := cut59
    linked57 := linked57
    linked59 := linked59
    upper61 := upper61
    fifth57_zero := zero }⟩

theorem caps_phase57_three_fifth_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 57).take 4=[8,9,7,3]) :
    (Q rows base 57).getD 4 0=0 := by
  obtain ⟨z,a,b,c,d,p⟩ := caps_phase57_three_fifth_profile width rows hc base hb entry
  exact p.zval.symm.trans p.fifth57_zero

/-- The incoming phase56 fifth-two row gives a positive actual57 fifth. -/
theorem profile_three_incoming_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (a b c d : Fin 2)
    (p : Terminal57SevenElevenEightClosed.NextProfile width rows base a b c d)
    (three : (Q rows base 57).getD 3 0=3) :
    2≤(Q rows base 57).getD 4 0 := by
  have middle := p.linked55
  rw [p.fifth55,p.fifth54] at middle
  have last := p.fourth57.symm.trans three
  rw [p.fifth56,p.fifth55,p.fifth54] at last
  have forced := three_ports ((Q rows base 53).getD 4 0) a.val b.val c.val d.val
    p.fifth53_upper (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)
    (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt) p.linked53 middle last
  rcases forced with ⟨z12,_a1,_c1,_u6,_v10,w2⟩
  have value56 : (Q rows base 56).getD 4 0=2 := by
    have h := p.fifth56
    rw [p.fifth55,p.fifth54] at h
    exact h.trans w2
  have q56five : (Q rows base 56).take 5=[14,12,15,1,2] := by
    simpa only [value56] using p.q56
  obtain ⟨s,t,u,v,e,inc⟩ := p.incoming52
  have hw5 := p.width_five
  have hw6 : 6≤width := by
    by_cases hw : width=5
    · have last53 := (inc.boundary hw).2
      omega
    · omega
  have ports56 := edge_ports width (base+56) _ _
    (phase_edge width rows hc base hb 56 (by decide))
  let w : Fin 19 := ⟨(Q rows base 56).getD 5 0,by
    have bound := getD_bound (Q rows base 56) 5 ports56.2.2.1
    omega⟩
  have q56six : (Q rows base 56).take 6=[14,12,15,1,2,w.val] :=
    extend_five _ _ (by rw [ports56.1]; exact hw6) q56five
  obtain ⟨D,Dcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 6 (by decide) hw6 5 (by decide)
  change (Q rows base 57).take 5=
    (step 56 ((Q rows base 56).take 6) D.val).take 5 at out56
  have image : (Q rows base 57).take 5=
      (step 56 [14,12,15,1,2,w.val] D.val).take 5 := by
    simpa only [q56six] using out56
  have value := take_value _ _ 5 4 (by decide) image
  rw [value]
  exact incoming_fifth_lower w.val D.val
    (Nat.le_of_lt_succ w.isLt) (Nat.le_of_lt_succ D.isLt)

theorem caps_phase57_seven_fourth_three_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry57 : (Q rows base 57).take 3=[8,9,7])
    (three : (Q rows base 57).getD 3 0=3) : False := by
  obtain ⟨a,b,c,d,p⟩ :=
    Terminal57SevenElevenEightClosed.caps_phase57_seven_eleven_next_profile
      width rows hc base hb entry57
  have lower := profile_three_incoming_lower width rows hc base hb a b c d p three
  have edge57 := edge_ports width (base+57) _ _
    (phase_edge width rows hc base hb 57 (by decide))
  have hw := p.width_five
  have entry4 : (Q rows base 57).take 4=[8,9,7,3] := by
    calc
      _ = (Q rows base 57).take 3 ++ [(Q rows base 57).getD 3 0] :=
        take_succ_getD _ 3 (by rw [edge57.1]; omega)
      _ = [8,9,7,3] := by rw [entry57,three]
  have zero := caps_phase57_three_fifth_zero width rows hc base hb entry4
  omega

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal57SevenElevenFourClosed.ActualProfile width rows base
  fourth57 : (Q rows base 57).getD 3 0=7
  cut57_four : H rows base 57 4=1
  entry57 : (Q rows base 57).take 4=[8,9,7,7]

theorem caps_phase57_seven_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry57 : (Q rows base 57).take 3=[8,9,7]) :
    ActualProfile width rows base := by
  have prior := Terminal57SevenElevenFourClosed.caps_phase57_seven_refined_profile
    width rows hc base hb entry57
  have notThree : (Q rows base 57).getD 3 0≠3 :=
    fun three => caps_phase57_seven_fourth_three_excluded width rows hc base hb entry57 three
  have h := prior.selected
  simp only [Terminal57SevenElevenFourClosed.Selected,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at h
  have fourth : (Q rows base 57).getD 3 0=7 := by omega
  have cut57 : H rows base 57 4=1 := by omega
  have edge57 := edge_ports width (base+57) _ _
    (phase_edge width rows hc base hb 57 (by decide))
  have hw := caps_width_five width rows hc
  have entry4 : (Q rows base 57).take 4=[8,9,7,7] := by
    calc
      _ = (Q rows base 57).take 3 ++ [(Q rows base 57).getD 3 0] :=
        take_succ_getD _ 3 (by rw [edge57.1]; omega)
      _ = [8,9,7,7] := by rw [entry57,fourth]
  exact ⟨prior,fourth,cut57,entry4⟩

theorem caps_phase57_seven_four_prefix
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry57 : (Q rows base 57).take 3=[8,9,7]) :
    (Q rows base 57).take 4=[8,9,7,7] ∧ H rows base 57 4=1 := by
  have p := caps_phase57_seven_refined_profile width rows hc base hb entry57
  exact ⟨p.entry57,p.cut57_four⟩

#print axioms caps_phase57_three_fifth_profile
#print axioms caps_phase57_three_fifth_zero
#print axioms profile_three_incoming_lower
#print axioms caps_phase57_seven_fourth_three_excluded
#print axioms caps_phase57_seven_refined_profile
#print axioms caps_phase57_seven_four_prefix
end W20ScalarT240.Terminal57SevenElevenThreeClosed
